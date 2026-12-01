From mathcomp Require Import finmap all_ssreflect all_algebra.
Import GRing.Theory Num.Theory Order.Theory.
From Polyhedra Require Import hpolyhedron row_submx inner_product polyhedron poly_base affine vector_order barycenter lrel.
From PolyhedraHirsch Require Import high_graph.
(* Import HPolyhedron. *)
Open Scope polyh_scope.

Section Arithmetics.

Definition even (n : nat) := ~~ (odd n).

End Arithmetics.


Section AbstractSimplicialComplex.

Definition simplex (T : finType):= {set T}.
Definition simplicialComplex (T : finType) := {set simplex T}.

Definition isAsc {T : finType} (K : simplicialComplex T) :=
  forall (F G : simplex T), (F \in K) -> (G \subset F) -> (G \in K).

Lemma empty_set_is_asc {T : finType} : @isAsc T set0.
Proof.
  move=> F G HF _.
  by rewrite inE in HF.
Qed.

Definition set_to_asc {T : finType} (J : {set simplex T}) :=
  [set G : simplex T | [exists F : simplex T, (F \in J) && (G \subset F)]].

Lemma in_set_to_ascE {T : finType} (J : {set simplex T}) (G : simplex T) :
  G \in set_to_asc J = [exists F : simplex T, (F \in J) && (G \subset F)].
Proof. by rewrite inE. Qed.

Lemma in_set_to_ascP {T : finType} (J : {set simplex T}) (G : simplex T) :
  reflect (exists F : simplex T, F \in J /\ G \subset F) (G \in set_to_asc J).
Proof.
  rewrite in_set_to_ascE.
  apply: (iffP existsP).
  - move=> [F /andP HF].
    by exists F.
  - move=> [F HF].
    by exists F; apply/andP.
Qed.

Lemma set_to_asc_set0 {T : finType} :
  @set_to_asc T set0 = set0.
Proof.
  apply/setP => x.
  rewrite in_set0.
  apply/in_set_to_ascP.
  move=> [F [HF _]].
  by rewrite in_set0 in HF.
Qed.

Lemma set_to_asc_subset {T : finType} (J : {set simplex T}) :
  {subset J <= set_to_asc J}.
Proof.
  move=> F HF; apply/in_set_to_ascP.
  by exists F.
Qed.

Lemma set_to_asc_closed {T : finType} (J : {set simplex T}) (F : simplex T):
  F \in set_to_asc J -> forall G : simplex T, G \subset F -> G \in set_to_asc J.
Proof.
  move=> /in_set_to_ascP [F0 [HF0J HFF0]] G HGF.
  apply/in_set_to_ascP.
  by exists F0; split=> //; exact: subset_trans HGF HFF0.
Qed.

Lemma set_to_asc_is_asc {T : finType} (J : {set simplex T}) :
  isAsc (set_to_asc J).
Proof.
  move=> F G HF HGF.
  exact: set_to_asc_closed J F HF G HGF.
Qed.

End AbstractSimplicialComplex.


Section Dimension.

Definition sdim {T : finType} (F : simplex T) := #|F|.

Lemma sdimS {T : finType} : 
  {homo (@sdim T) : F G / F \subset G >-> F <= G}.
Proof.
  by move=> F G HFG; apply: subset_leq_card.
Qed.

Definition dim {T : finType} (K : simplicialComplex T) := 
  \max_(F in K) sdim F.

Lemma dim_empty_set_eq0 {T : finType} : @dim T set0 = 0.
Proof.
  rewrite/dim. 
  apply: big_pred0 => x.
  by rewrite inE.
Qed.

Lemma dim_is_geq {T : finType} (K : simplicialComplex T) :
  forall F : simplex T, F \in K -> dim K >= sdim F.
Proof.
  move=> F HFK. by rewrite/dim; exact: leq_bigmax_cond HFK.
Qed.

Lemma dim_argmax {T : finType} (K : simplicialComplex T) (F : simplex T):
  (forall G : simplex T, G \in K -> sdim G <= sdim F) -> F \in K -> sdim F = dim K.
Proof.
  move=> Hmax HFK.
  apply/eqP; rewrite eqn_leq; apply/andP; split=> //.
  - exact: dim_is_geq HFK.
  - by apply/bigmax_leqP.
Qed.

Lemma dim_exists {T : finType} (K : simplicialComplex T) :
  reflect (exists F, F \in K /\ sdim F = dim K) (K != set0).
Proof.
  apply: (iffP idP).
  - move/set0Pn => [F0 HF0K].
    have [F HFK Hmax] := arg_maxnP sdim HF0K.
    exists F. 
    split=> //; exact (dim_argmax K F Hmax HFK).
  - move=> H. case: H=> F [HF _]. by apply/set0Pn; exists F.
Qed.

Definition isDRegular {T : finType} (d : nat) (J : {set simplex T}) :=
  J != set0 /\ forall F : simplex T, F \in J -> sdim F = d.

Lemma dim_regular_set {T : finType} (d : nat) (J : {set simplex T}) :
  isDRegular d J -> dim (set_to_asc J) = d.
Proof.
  move=> [/set0Pn [F HFJ] Hreg].
  apply/eqP; rewrite eqn_leq; apply/andP; split.
  - apply/bigmax_leqP=> G /in_set_to_ascP [F0 [HF0J HGF0]].
    rewrite -(Hreg F0 HF0J).
    exact: sdimS HGF0.
  - rewrite -(Hreg F HFJ).
    exact: dim_is_geq F (set_to_asc_subset J F HFJ).
Qed.

End Dimension.


Section Facets.

Definition facetsOf {T : finType} (K : simplicialComplex T) :=
  [set F : simplex T | (F \in K) && (sdim F == dim K)].

Lemma in_facetsOfE {T : finType} (K : simplicialComplex T) (F : simplex T) :
  F \in facetsOf K = (F \in K) && (sdim F == dim K).
Proof. by rewrite inE. Qed.

Lemma in_facetsOfP {T : finType} (K : simplicialComplex T) (F : simplex T) :
  reflect (F \in K /\ sdim F = dim K) (F \in facetsOf K).
Proof.
  rewrite in_facetsOfE.
  apply: (iffP andP).
  - by move=> [HFK /eqP Hdim]; split.
  - by move=> [HFK /eqP Hdim]; split.
Qed.

Lemma facetsOf_set0 {T : finType} :
  @facetsOf T set0 = set0.
Proof.
  apply/setP => x.
  rewrite in_set0.
  apply/in_facetsOfP.
  move=> [Hx _].
  by rewrite in_set0 in Hx.
Qed.

Lemma facetsOf_subset {T : finType} (K : simplicialComplex T) :
  {subset facetsOf K <= K}.
Proof.
  move=> F /in_facetsOfP HF.
  by case: HF => HF _.
Qed.

Lemma facets_of_set_subset {T : finType} (J : {set simplex T}):
  {subset facetsOf (set_to_asc J) <= J}.
Proof.
  move=> F /in_facetsOfP [HFasc HFdim].
  move/in_set_to_ascP: HFasc => [F0 [HF0J HFF0]].
  have Hcard : sdim F = sdim F0.
  - apply/eqP; rewrite eqn_leq; apply/andP; split.
    - exact: sdimS HFF0.
    - rewrite HFdim. 
      exact: dim_is_geq (set_to_asc_subset J F0 HF0J).
  have /setP Heq := subset_cardP Hcard HFF0. 
  by rewrite Heq.
Qed.
   
Lemma facets_of_set {T : finType} (J : {set simplex T}) :
  (exists d, isDRegular d J) -> facetsOf (set_to_asc J) = J.
Proof.
  move=> [d Hdreg].
  apply/setP=> F.
  apply/idP/idP.
  - by apply: facets_of_set_subset F.
  - move=> HF. apply/in_facetsOfP. split=> //.
    - exact: set_to_asc_subset J F HF.
    - rewrite (dim_regular_set d J Hdreg). case: Hdreg => _ Hreg.
      exact: Hreg F HF.
Qed.

Definition incident_facets {T : finType} (K : simplicialComplex T) (R : simplex T) :=
  [set F in facetsOf K | R \subset F].

Lemma in_incident_facetsE {T : finType} (K : simplicialComplex T) (R : simplex T) (F : simplex T) :
  F \in incident_facets K R = (F \in facetsOf K) && (R \subset F).
Proof. by rewrite inE. Qed.

Lemma in_incident_facetsP {T : finType} (K : simplicialComplex T) (R : simplex T) (F : simplex T) :
  reflect (F \in facetsOf K /\ R \subset F) (F \in incident_facets K R).
Proof.
  by rewrite in_incident_facetsE; apply: (iffP andP).
Qed.

Lemma incident_facets_subset {T : finType} (K : simplicialComplex T) (R : simplex T) :
  {subset incident_facets K R <= facetsOf K}.
Proof.
  move=> F /in_incident_facetsP HF.
  by case: HF => HF _.
Qed.

End Facets.


Section Ridges.

Definition ridgesOf {T : finType} (K : simplicialComplex T) :=
  [set R : simplex T | (R \in K) && (sdim R == (dim K).-1)].

Lemma in_ridgesOfE {T : finType} (K : simplicialComplex T) (R : simplex T) :
  R \in ridgesOf K = (R \in K) && (sdim R == (dim K).-1).
Proof. by rewrite inE. Qed.

Lemma in_ridgesOfP {T : finType} (K : simplicialComplex T) (R : simplex T) :
  reflect (R \in K /\ sdim R = (dim K).-1) (R \in ridgesOf K).
Proof.
  rewrite in_ridgesOfE.
  apply: (iffP andP).
  - by move=> [HFK /eqP Hdim]; split.
  - by move=> [HFK /eqP Hdim]; split.
Qed.

Lemma ridgesOf_subset {T : finType} (K : simplicialComplex T) :
  {subset ridgesOf K <= K}.
Proof.
  move=> F /in_ridgesOfP HF.
  by case: HF => HF _.
Qed.

End Ridges.


Section Cones.

Context (m d : nat) (R : realFieldType).

Variable (normals : 'I_m -> 'cV[R]_d).

Lemma coneS : {homo @cone R d : P Q / (P `<=` Q)%fset >-> P `<=` Q}.
Proof.
  move=> P Q /fsubsetP HPQ.
  apply/poly_leP. 
  move=> z /in_coneP [w HwP Hwz].
  apply/in_coneP. exists w.  
  move/fsubsetP: HwP => HwP.
  apply/fsubsetP=> x Hxw.
  exact: HPQ x (HwP x Hxw). by [].
Qed.

Lemma in_cone (V : {fset 'cV[R]_d}) : {subset V <= cone V}.
Proof.
  move => x x_in_V; apply/in_coneP.
  pose w0 : {fsfun 'cV[R]_d ~> R} := [fsfun y in [fset x] => 1%R].
  have Hw0 : conic w0.
    apply/conicwP => y.
    rewrite /w0 fsfunE.
    case: ifP => _.
    - exact: ler01.
    - exact: lexx.
  pose w : {conic 'cV[R]_d ~> R} := @mkConicFun _ _ w0 Hw0.
  have Hfinsupp : (finsupp w `<=` [fset x])%fset.
  apply/fsubsetP => y Hy.
  rewrite mem_finsupp /w /w0 /= fsfunE in Hy.
  have Hyx : y = x.
    case Hsing: (y \in [fset x]).
    + rewrite in_fset1 in Hsing. by move/eqP in Hsing.
    + rewrite Hsing in Hy. by rewrite eqxx in Hy.
  rewrite Hyx. by rewrite in_fset1 eqxx.
  have Hfinsuppeq : (finsupp w = [fset x]).
    apply/fsetP => y.
    apply/idP/idP.
    + move=> Hy. move/fsubsetP in Hfinsupp. exact: Hfinsupp y Hy.
    + move=> Hy. rewrite in_fset1 in Hy. move/eqP in Hy. rewrite Hy.
      rewrite mem_coffinsupp. rewrite /w /w0 fsfunE. rewrite in_fset1.
      rewrite eqxx. by exact: ltr01.
  exists w. 
  - apply/fsubsetP => y Hy. move/fsubsetP in Hfinsupp.
    have Hyx := Hfinsupp y Hy. rewrite in_fset1 in Hyx. move/eqP in Hyx. 
    by rewrite Hyx.
  - rewrite combineE. rewrite Hfinsuppeq. rewrite big_fset1.
    rewrite /w0 fsfunE. rewrite in_fset1. rewrite eqxx. by rewrite scale1r.
Qed.

Lemma zero_cone (V : {fset 'cV[R]_d}) : 0%R \in cone V.
Proof.
  apply/in_coneP. 
  pose w0 : {fsfun 'cV[R]_d ~> R} := fs0.
  have Hw0 : conic w0.
    apply/conicwP => y.
    by rewrite fsfunE.
  pose w : {conic 'cV[R]_d ~> R} := @mkConicFun _ _ w0 Hw0.
  exists w.
  - rewrite supp_fs0. by apply/fsubsetP => x; rewrite in_fset0.
  - rewrite combineE. rewrite supp_fs0. symmetry. apply big1.
    move=> i _. have Hi := valP i. by rewrite in_fset0 in Hi.
Qed.

Definition normalsOf (F : {set 'I_m}) :=
  [fset (normals i) | i : 'I_m & i \in F]%fset.

Lemma in_normalsOfP (F : {set 'I_m}) (z : 'cV[R]_d) :
  reflect (exists i : 'I_m, i \in F /\ z = (normals i)) (z \in normalsOf F).
Proof.
  apply: (iffP idP).
  - by move/imfsetP=> [i HiF Hiz]; exists i.
  - move => [i [HiF Hiz]]. by apply/imfsetP; exists i.
Qed.

Lemma normalsOfS :
  {homo normalsOf : F G / F \subset G >-> (F `<=` G)%fset}.
Proof.
  move=> F G /subsetP HFG.
  apply/fsubsetP=> z /in_normalsOfP [i [HiF Hiz]].
  apply/in_normalsOfP.
  by exists i; split=> //; exact: HFG HiF.
Qed.

Definition coneOf (F : {set 'I_m}) :=
  cone (normalsOf F).

Lemma in_coneOfP (F : {set 'I_m}) (z : 'cV[R]_d) :
  reflect (exists w : {conic 'cV_d ~> R}, (finsupp w `<=` (normalsOf F))%fset /\ z = combine w)
  (z \in coneOf F).
Proof.
  rewrite/coneOf.
  apply: (iffP idP).
  - by move/in_coneP => [w HwF Hzw]; exists w.
  - move=> [w [HwF Hzw]]. by apply/in_coneP; exists w.
Qed.

Lemma coneOfS :
  {homo coneOf : F G / F \subset G >-> F `<=` G}.
Proof.
  move=> F G HFG. exact: coneS (normalsOf F) (normalsOf G) (normalsOfS F G HFG).
Qed.

Lemma coneOf_subset (F : {set 'I_m}) :
  {subset normalsOf F <= coneOf F}.
Proof. by apply: in_cone. Qed.

Lemma zero_coneOf (F : {set 'I_m}) :
  0%R \in coneOf F.
Proof. by apply: zero_cone. Qed.

End Cones.


Section Genericity.

Context (m d: nat) (R : realFieldType).

Notation simplex_m := (simplex [finType of 'I_m]).
Notation simplicialComplex_m := (simplicialComplex [finType of 'I_m]).

Variable (normals : 'I_m -> 'cV[R]_d) (K : simplicialComplex_m).

Local Notation coneOf := (coneOf m d R normals).

Definition isKGeneric (k : nat) (x : 'cV[R]_d) :=
  forall F : simplex_m, F \in K -> \pdim (coneOf F) < k -> (x \notin coneOf F).

Hypothesis Hasc : (isAsc K).
Hypothesis Hdim : (dim K = d).

End Genericity.


Section OddCoveringTheorem.

Context (m d: nat) (R : realFieldType).

Local Notation simplex_m := (simplex [finType of 'I_m]).
Local Notation simplicialComplex_m := (simplicialComplex [finType of 'I_m]).

Variable (normals : 'I_m -> 'cV[R]_d) (K : simplicialComplex_m).

Local Notation coneOf := (coneOf m d R normals).
Local Notation isKGeneric := (isKGeneric m d R normals K).

Definition normalsAreNonZero :=
  forall i : 'I_m, (normals i <> 0)%R.

Hypothesis Hasc : (isAsc K).
Hypothesis Hdim : (dim K = d).
Hypothesis Hnormals : normalsAreNonZero.

Definition ridgesHaveEvenIncidence :=
  forall R : simplex_m, R \in ridgesOf K -> even #|incident_facets K R|.

Definition conesArePointed :=
  forall F : simplex_m, F \in facetsOf K -> polyhedron.pointed (coneOf F).

Definition existsSpecialPoint :=
  exists z : 'cV[R]_d, isKGeneric (d.+1) z /\ odd #|[set F in facetsOf K | z \in coneOf F]|.

Definition conesCoverSpace :=
    forall x : 'cV[R]_d, exists F : simplex_m, F \in facetsOf K /\ x \in coneOf F.

End OddCoveringTheorem.

(* Elementary proof of Appendix B.

   [pdim_coneOf] identifies the library's polyhedral dimension with one
   plus the rank of the labeled generators.  [coneOf_coefficientsP] keeps
   the labels even when several normals have the same value.

   For a deficient facet, [degenerate_facet_labels_two] starts from a
   ridge containing the crossing point.  The feasible coefficients form
   an interval whose endpoints omit distinct labels.

   [choose_generic_face_spans] perturbs the endpoints away from finitely
   many subspaces.  On the resulting affine segment, a basis coordinate
   has at most one isolated root.  [full_facet_crossing] counts the roots
   at which the segment enters or leaves a full-dimensional facet.

   [segment_covering_parity] counts the same facet-ridge incidences in
   both orders using [exchange_big].  [cover_by_generic_segments] applies
   this parity to a perturbation of a hypothetical uncovered point. *)

Module OddCoveringProof.

Section IndexedCone.

Local Open Scope ring_scope.

Context (m d : nat) (R : realFieldType) (normals : 'I_m -> 'cV[R]_d).

Lemma coneOf_coefficientsP (F : {set 'I_m}) (x : 'cV[R]_d) :
  reflect (exists c : 'I_m -> R,
             (forall i, i \in F -> 0 <= c i) /\
             x = \sum_(i in F) c i *: normals i)
          (x \in coneOf m d R normals F).
Proof.
set S := normalsOf m d R normals F.
apply: (iffP (in_coneOfP m d R normals F x)).
- move=> [w [wS ->]].
  have rep_ex (y : S) : exists i, (i \in F) && (normals i == fsval y).
    have /in_normalsOfP [i [iF ->]] := valP y.
    by exists i; rewrite iF eqxx.
  pose rep (y : S) := xchoose (rep_ex y).
  have repP (y : S) : (rep y \in F) /\ normals (rep y) = fsval y.
    by move: (xchooseP (rep_ex y)) => /andP [iF /eqP ni]; split.
  exists (fun i => \sum_(y : S | rep y == i) w (fsval y)); split.
    by move=> i _; apply: sumr_ge0 => y _; apply: ge0_fconic.
  rewrite (combinewE wS) (partition_big rep (mem F)) /=.
    apply: eq_bigr => i iF; rewrite scaler_suml; apply: eq_bigr.
    by move=> y /eqP <-; rewrite (repP y).2.
  by move=> y _; apply: (repP y).1.
- move=> [c [c0 ->]].
  pose weight (y : 'cV[R]_d) := \sum_(i in F | normals i == y) c i.
  pose w0 : {fsfun 'cV[R]_d ~> R} := [fsfun y in S => weight y].
  have conic_w : conic w0.
    apply/conicwP=> y; rewrite /w0 fsfunE; case: ifP => _ //.
    by apply: sumr_ge0 => i /andP [iF _]; apply: c0.
  pose w := @mkConicFun _ _ w0 conic_w.
  have wS : (finsupp w `<=` S)%fset by apply: finsupp_sub.
  exists w; split=> //; rewrite (combinewE wS).
  transitivity (\sum_(y : S) \sum_(i in F)
    (if normals i == fsval y then c i *: fsval y else 0)).
  + rewrite exchange_big; apply: eq_bigr => i iF.
    have niS : normals i \in S by apply/in_normalsOfP; exists i.
    pose u : S := FSetSub niS.
    rewrite (bigD1 u) //= /u /= eqxx.
    rewrite big1 ?addr0 // => y yu.
    case: ifP => // /eqP h.
    exfalso; move/negP: yu; apply; apply/eqP/val_inj; exact: esym h.
  + apply: eq_bigr => y _; rewrite /w /= /w0 fsfunE (valP y) /weight.
    rewrite scaler_suml big_mkcondr; apply: eq_bigr => i iF.
    by case: ifP => // /eqP ->.
Qed.
End IndexedCone.

Section ConeRank.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.

Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Local Notation C := (coneOf m d R normals).

Definition face_generators (F : {set 'I_m}) : (#|F|).-tuple 'cV[R]_d :=
  [tuple normals (@enum_val _ (mem F) i) | i < #|F|].

Lemma face_generatorsE (F : {set 'I_m}) (i : 'I_#|F|) : (face_generators F)`_i = normals (enum_val i).
Proof. by rewrite /face_generators -tnth_nth tnth_mktuple. Qed.

Lemma face_generatorsP (F : {set 'I_m}) x :
  reflect (exists2 i : 'I_m, i \in F & x = normals i) (x \in face_generators F).
Proof.
apply: (iffP (tnthP (face_generators F) x)).
- move=> [i ->]; exists (enum_val i); first exact: enum_valP.
  by rewrite tnth_mktuple.
- move=> [i hi ->]; exists (enum_rank_in hi i).
  by rewrite tnth_mktuple enum_rankK_in.
Qed.

Lemma coneOf_span F x : x \in C F -> x \in span (face_generators F).
Proof.
move/(coneOf_coefficientsP m d R normals F x)=> [c [_ ->]].
apply: memv_suml => i hi; apply/memvZ/memv_span/face_generatorsP.
by exists i.
Qed.

Lemma pdim_coneOf F : \pdim (C F) = (\dim (span (face_generators F))).+1.
Proof.
pose X := face_generators F.
have zeroF := zero_coneOf m d R normals F.
have inF (x : 'cV[R]_d) : x \in X -> x \in C F.
  move/face_generatorsP => [i hi ->]; apply: coneOf_subset.
  by apply/in_normalsOfP; exists i.
have low := dim_sub_affine zeroF inF.
have norm0 : [seq x - 0 | x <- X] = X.
  transitivity (map id X); last exact: map_id.
  by apply: eq_map => x; rewrite subr0.
rewrite norm0 (adimN0_eq (mk_affine_proper0 _ _)) dir_mk_affine in low.
apply/eqP; rewrite eqn_leq low andbT.
have sub : C F `<=` [affine span X & 0]%:PH.
  apply/poly_leP=> x hx; rewrite affE in_mk_affine subr0.
  exact: coneOf_span hx.
by move: (dimS sub); rewrite hull_affine (adimN0_eq (mk_affine_proper0 _ _)) dir_mk_affine.
Qed.

Lemma pdim_coneOf_le F : (\pdim (C F) <= #|F|.+1)%N.
Proof. by rewrite pdim_coneOf ltnS; have := dim_span (face_generators F); rewrite size_tuple. Qed.

Lemma face_spanS (F G : {set 'I_m}) : F \subset G ->
  (span (face_generators F) <= span (face_generators G))%VS.
Proof.
move/subsetP=> h; apply/sub_span => x /face_generatorsP [i hi ->].
by apply/face_generatorsP; exists i => //; apply: h.
Qed.

Lemma full_face_span F : \pdim (C F) = d.+1 ->
  span (face_generators F) = fullv.
Proof.
rewrite pdim_coneOf => [] [hd]; apply/eqP; rewrite eqEdim subvf hd.
exact: dim_cVn.
Qed.

Lemma full_face_free (F : {set 'I_m}) : #|F| = d -> \pdim (C F) = d.+1 -> free (face_generators F).
Proof. move=> h; rewrite pdim_coneOf /free size_tuple => [] [hd].
by apply/eqP; exact: etrans hd (esym h). Qed.

(* Index coordinates by the original vertex labels, with zero outside F. *)
Definition face_coord (F : {set 'I_m}) i (x : 'cV[R]_d) : R :=
  if @idP (i \in F) is ReflectT hi then
    coord (face_generators F) (enum_rank_in hi i) x else 0.

Lemma face_coordE (F : {set 'I_m}) i (hi : i \in F) x :
  face_coord F i x = coord (face_generators F) (enum_rank_in hi i) x.
Proof.
rewrite /face_coord; case: {-}_ / idP => [hi'|//].
by rewrite (eq_enum_rank_in hi' hi).
Qed.

Lemma face_coord_enum (F : {set 'I_m}) (j : 'I_#|F|) x :
  face_coord F (enum_val j) x = coord (face_generators F) j x.
Proof. by rewrite (face_coordE (enum_valP j)) enum_valK_in. Qed.

Lemma face_coord_sum F c i : free (face_generators F) -> i \in F ->
  face_coord F i (\sum_(j in F) c j *: normals j) = c i.
Proof.
move=> fr hi; rewrite (face_coordE hi) big_enum_val.
under eq_bigr do rewrite -face_generatorsE.
by rewrite coord_sum_free // enum_rankK_in.
Qed.

Lemma face_coord_expand F x : x \in span (face_generators F) ->
  x = \sum_(i in F) face_coord F i x *: normals i.
Proof.
move/coord_span=> h; rewrite big_enum_val; transitivity
  (\sum_i coord (face_generators F) i x *: (face_generators F)`_i) => //.
by apply: eq_bigr => j _; rewrite face_coord_enum face_generatorsE.
Qed.

Lemma full_subfaceP (F G : {set 'I_m}) x : G \subset F -> free (face_generators F) ->
  x \in span (face_generators F) ->
  reflect ((forall i, i \in F -> 0 <= face_coord F i x) /\
           (forall i, i \in F -> i \notin G -> face_coord F i x = 0))
          (x \in C G).
Proof.
move=> GF fr xF; apply: (iffP (coneOf_coefficientsP m d R normals G x)).
- move=> [c [nonneg hx]].
  have e : x = \sum_(i in F) (if i \in G then c i else 0) *: normals i.
    rewrite hx (eq_bigl (fun i => (i \in F) && (i \in G))) /=.
    - rewrite big_mkcondr; apply: eq_bigr => i _.
      by case: ifP => // _; rewrite scale0r.
    - by move=> i; case hi: (i \in G); rewrite ?andbF // (subsetP GF _ hi).
  split=> i hi; rewrite e face_coord_sum //.
  + by case: ifP => //; apply: nonneg.
  + by move/negPf=> ->.
- move=> [pos zeroes]; exists (fun i => face_coord F i x); split.
  + by move=> i hi; apply: pos; apply: (subsetP GF).
  rewrite {1}(face_coord_expand xF).
  rewrite [RHS](eq_bigl (fun i => (i \in F) && (i \in G))) /=.
  + rewrite big_mkcondr; apply: eq_bigr => i hi.
    by case: ifP => // /negbT hin; rewrite zeroes // scale0r.
  + by move=> i; case hi: (i \in G); rewrite ?andbF // (subsetP GF _ hi).
Qed.
End ConeRank.

Section DegenerateFacet.

Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Variables (I : finType) (R : realFieldType).
Variables (j : I) (mu lambda : I -> R).
Hypothesis mu_j : mu j = 0.
Hypothesis lambda_j : lambda j = -1.
Hypothesis mu_pos : forall i, i != j -> 0 < mu i.
Hypothesis lambda_pos : exists i, 0 < lambda i.

(* The added generator has coordinate t. All other coordinates are the
   ones in Appendix B after subtracting t times the linear dependence. *)
Let coord t i := mu i - t * lambda i.
Let feasible t := forall i, 0 <= coord t i.

Lemma pivot_added_coord t : coord t j = t.
Proof. by rewrite /coord mu_j lambda_j mulrN1 sub0r opprK. Qed.

Lemma pivot_interval : exists a k,
  [ /\ 0 < a, k != j, coord a k = 0, feasible a &
       forall t, feasible t -> 0 <= t <= a ].
Proof.
have [i0 pos0] := lambda_pos.
pose pos : pred I := fun i => 0 < lambda i.
pose ratio i := mu i / lambda i.
have pos_i0 : pos i0 := pos0.
have [k pos_k min_k] := arg_minP ratio pos_i0.
have kNj : k != j.
  apply/eqP=> eq_kj; move: pos_k.
  by rewrite /pos eq_kj lambda_j ltr0N1.
have pos_lk : 0 < lambda k := pos_k.
have pos_a : 0 < ratio k := divr_gt0 (mu_pos kNj) pos_lk.
have zero_k : coord (ratio k) k = 0.
  by rewrite /coord /ratio mulfVK ?subrr // gt_eqF.
have feasible_a : feasible (ratio k).
  move=> i; rewrite /coord subr_ge0.
  case: (ltrP 0 (lambda i)) => [pos_li|le0_li].
  - have pos_i : pos i := pos_li.
    by move: (min_k i pos_i); rewrite /ratio ler_pdivl_mulr.
  have le0_prod := mulr_ge0_le0 (ltW pos_a) le0_li.
  apply: le_trans le0_prod _.
  by case: (eqVneq i j) => [->|ij]; [rewrite mu_j | exact: ltW (mu_pos ij)].
exists (ratio k), k; split=> // t ft.
apply/andP; split; first by move: (ft j); rewrite pivot_added_coord.
by rewrite /ratio ler_pdivl_mulr // -subr_ge0; exact: ft.
Qed.

(* At a (d−1)-generic point, no representation omits two labels. The
   feasible coefficient interval consequently has exactly two possible omitted labels. *)
Lemma pivot_two_labels (hits : {set I})
    (hitP : forall i, reflect (exists2 t, feasible t & coord t i = 0) (i \in hits))
    (unique_zero : forall t, feasible t -> forall i k,
      coord t i = 0 -> coord t k = 0 -> i = k) :
  #|hits| = 2%N.
Proof.
have [a [k [a_pos kNj zero_k fa bounds]]] := pivot_interval.
have f0 : feasible 0.
  move=> i; rewrite /coord mul0r subr0.
  by case: (eqVneq i j) => [->|ij]; [rewrite mu_j | exact: ltW (mu_pos ij)].
have j_in : j \in hits by apply/hitP; exists 0 => //; exact: pivot_added_coord.
have k_in : k \in hits by apply/hitP; exists a.
have hitsE : hits = [set j; k].
  apply/setP=> i; apply/idP/idP; last first.
    by rewrite !inE; move/orP=> [/eqP->|/eqP->].
  move/hitP=> [t ft zi].
  case: (eqVneq i j) => [->|ij]; first by rewrite !inE eqxx.
  have /andP [t0 ta] := bounds t ft.
  have mui_pos := mu_pos ij.
  have eq_prod : mu i = t * lambda i by apply/eqP; rewrite -subr_eq0; exact/eqP.
  have pos_li : 0 < lambda i.
    apply/negP=> /negP; rewrite -leNgt => li0.
    have mu0 : mu i <= 0 by rewrite eq_prod; exact: mulr_ge0_le0 t0 li0.
    by move: mu0; rewrite leNgt mui_pos.
  have le_at : a <= t.
    by rewrite -(ler_pmul2r pos_li) -eq_prod -subr_ge0; exact: fa.
  have /eqP teq : t == a by rewrite eq_le ta le_at.
  have zia : coord a i = 0 by rewrite -teq.
  have ik : i = k := @unique_zero a fa i k zia zero_k.
  by rewrite ik !inE eqxx orbT.
by rewrite hitsE cards2 eq_sym kNj.
Qed.

End DegenerateFacet.

Section ConeDegenerate.

Local Open Scope polyh_scope.
Local Open Scope ring_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Variables (m d : nat) (R : realFieldType) (normals : 'I_m -> 'cV[R]_d).
Local Notation gen := (face_generators normals).
Local Notation coneOf := (coneOf m d R normals).
Local Notation coeffP := (coneOf_coefficientsP m d R normals).

Lemma cone_delete_zero (F : {set 'I_m}) i (w : 'I_m -> R) (x : 'cV[R]_d) :
  i \in F -> w i = 0 -> (forall k, k \in F -> 0 <= w k) ->
  x = \sum_(k in F) w k *: normals k -> x \in coneOf (F :\ i).
Proof.
move=> iF wi w0 xw; apply/coeffP; exists w; split.
- move=> k; rewrite !inE => /andP[_ kF]; exact: w0.
- by move: xw; rewrite (big_setD1 i iF) /= wi scale0r add0r.
Qed.

Lemma cone_ridge_coords (F : {set 'I_m}) i (x : 'cV[R]_d) :
  i \in F -> x \in coneOf (F :\ i) -> exists w : 'I_m -> R,
  [ /\ (forall k, k \in F -> 0 <= w k), w i = 0 & x = \sum_(k in F) w k *: normals k ].
Proof.
move=> iF /coeffP [c [c0 xc]].
pose w k := if k == i then 0 else c k.
exists w; split.
- move=> k kF; rewrite /w; case: eqP => // /eqP ki.
  by apply: c0; rewrite !inE ki kF.
- by rewrite /w eqxx.
- rewrite (big_setD1 i iF) /= /w eqxx scale0r add0r xc.
  by apply: eq_bigr => k; rewrite !inE => /andP [/negbTE -> _].
Qed.

Lemma pointed_relation_positive (F : {set 'I_m}) j (f : 'I_m -> R) :
  j \in F -> normals j != 0 -> polyhedron.pointed (coneOf F) ->
  normals j = \sum_(i in F :\ j) f i *: normals i ->
  exists i, (i \in F :\ j) /\ 0 < f i.
Proof.
move=> jF nj0 pt def_j.
case ex: [exists i in F :\ j, 0 < f i]; first by move/exists_inP: ex => [i iG pi]; exists i.
have f0 i : i \in F :\ j -> f i <= 0.
  move=> hi; rewrite leNgt; apply/negP=> fi.
  by move/negP: (negbT ex); apply; apply/exists_inP; exists i.
exfalso; have npt : ~~ polyhedron.pointed (coneOf F); last by rewrite pt in npt.
apply/polyhedron.pointedPn.
exists 0, (normals j) => //; apply/poly_leP=> y; rewrite affE => /in_lineP[t ->].
rewrite add0r; case: (lerP 0 t) => [t0|t0].
- apply/coeffP; exists (fun i => if i == j then t else 0); split.
  + by move=> i _; case: ifP.
  rewrite (big_setD1 j jF) /= eqxx big1 ?addr0 // => i.
  by rewrite !inE => /andP [/negbTE -> _]; rewrite scale0r.
- have subGF : F :\ j \subset F := subsetDl F [set j].
  apply: (poly_leP (coneOfS m d R normals _ _ subGF)); apply/coeffP.
  exists (fun i => t * f i); split.
  + by move=> i hi; exact: mulr_le0 (ltW t0) (f0 _ hi).
  rewrite def_j scaler_sumr; apply: eq_bigr=> i _; exact: scalerA.
Qed.

Variables (K : simplicialComplex [finType of 'I_m]) (x : 'cV[R]_d).
Hypotheses (asc : isAsc K) (generic : isKGeneric m d R normals K d x).

Lemma generic_no_double_zero (F : {set 'I_m}) (w : 'I_m -> R) :
  F \in K -> #|F| = d -> (forall i, i \in F -> 0 <= w i) ->
  x = \sum_(i in F) w i *: normals i -> forall i k, i \in F -> k \in F ->
  w i = 0 -> w k = 0 -> i = k.
Proof.
move=> FK sizeF w0 xw i k iF kF wi wk; case: (eqVneq i k) => [//|ik].
have kGi : k \in F :\ i by rewrite !inE eq_sym ik kF.
have w0G l : l \in F :\ i -> 0 <= w l.
  by rewrite !inE => /andP [_ lF]; apply: w0.
have xwG : x = \sum_(l in F :\ i) w l *: normals l.
  by move: xw; rewrite (big_setD1 i iF) /= wi scale0r add0r.
have xH := cone_delete_zero kGi wk w0G xwG.
pose H := (F :\ i) :\ k.
have HK : H \in K by apply: (@asc F H FK); exact: (subset_trans (subsetDl _ _) (subsetDl _ _)).
have sizeH : d = (#|H|).+2.
  by rewrite -sizeF (cardsD1 i F) iF (cardsD1 k (F :\ i)) kGi.
have smallH : (\pdim (coneOf H) < d)%N.
  rewrite pdim_coneOf [X in (_ < X)%N]sizeH ltnS ltnS; have := dim_span (gen H).
  by rewrite size_tuple.
by exfalso; exact: (negP (@generic H HK smallH) xH).
Qed.

Lemma ridge_basis (F : {set 'I_m}) j :
  F \in K -> #|F| = d -> j \in F -> x \in coneOf (F :\ j) ->
  (\pdim (coneOf F) <= d)%N ->
  free (gen (F :\ j)) /\ normals j \in span (gen (F :\ j)).
Proof.
move=> FK sizeF jF xG smallF; pose G := F :\ j.
have GK : G \in K := @asc F G FK (subsetDl _ _).
have sizeG : d = (#|G|).+1 by rewrite -sizeF (cardsD1 j F) jF.
have largeG : (d <= \pdim (coneOf G))%N.
  rewrite leqNgt; apply/negP => smallG; exact: (negP (@generic G GK smallG) xG).
have bounds : (#|G| <= \dim (span (gen G)))%N.
  by move: largeG; rewrite pdim_coneOf [X in (X <= _)%N]sizeG ltnS.
have frG : free (gen G).
  by rewrite /free size_tuple eqn_leq bounds andbT; have := dim_span (gen G); rewrite size_tuple.
split=> //; have sub : (span (gen G) <= span (gen F))%VS := face_spanS normals (subsetDl _ _).
have eqGF : span (gen G) = span (gen F).
  apply/eqP; rewrite eqEdim sub /=; apply: leq_trans _ bounds.
  by move: smallF; rewrite pdim_coneOf [X in (_ <= X)%N]sizeG ltnS.
rewrite eqGF; apply: memv_span; apply/face_generatorsP; by exists j.
Qed.

Lemma degenerate_facet_labels_two (F : {set 'I_m}) j :
  F \in K -> #|F| = d -> j \in F -> x \in coneOf (F :\ j) ->
  (\pdim (coneOf F) <= d)%N -> polyhedron.pointed (coneOf F) -> normals j != 0 ->
  #|[set i in F | x \in coneOf (F :\ i)]| = 2%N.
Proof.
move=> FK sizeF jF xG smallF pt nj0.
pose G := F :\ j.
have [freeG njG] := ridge_basis FK sizeF jF xG smallF.
have [u [u0 uj xu]] := cone_ridge_coords jF xG.
pose mu i := if i \in F then u i else 1.
pose f i := face_coord normals G i (normals j).
pose lam i := if i == j then -1 else if i \in F then f i else 0.
pose p t i := mu i - t * lam i.
have mu_j : mu j = 0 by rewrite /mu jF.
have lam_j : lam j = -1 by rewrite /lam eqxx.
have p_j t : p t j = t by rewrite /p mu_j lam_j mulrN1 sub0r opprK.
have p_out t i : i \notin F -> p t i = 1.
  move=> niF; have ij : i != j by apply/eqP=> eqij; rewrite eqij jF in niF.
  by rewrite /p /mu /lam (negbTE ij) (negbTE niF) mulr0 subr0.
have mu_pos i : i != j -> 0 < mu i.
  move=> ij; rewrite /mu; case iF: (i \in F); last exact: ltr01.
  rewrite lt_def (u0 _ iF) andbT; apply/eqP=> ui.
  have ei := generic_no_double_zero FK sizeF u0 xu iF jF ui uj.
  by rewrite ei eqxx in ij.
have nf : normals j = \sum_(i in G) f i *: normals i := face_coord_expand njG.
have [l [lG fl]] := pointed_relation_positive jF nj0 pt nf.
have /andP[lNj lF] : (l != j) && (l \in F) by move: lG; rewrite !inE.
have lam_pos : exists i, 0 < lam i by exists l; rewrite /lam (negbTE lNj) lF.
have lam_sum : \sum_(i in F) lam i *: normals i = 0.
  rewrite (big_setD1 j jF) /= lam_j scaleN1r -/G.
  have -> : \sum_(i in G) lam i *: normals i = normals j.
    rewrite [RHS]nf; apply: eq_bigr => i; rewrite !inE => /andP [/negbTE ij iF].
    by rewrite /lam ij iF.
  exact: addNr.
have mu_sum : \sum_(i in F) mu i *: normals i = x.
  rewrite xu; by apply: eq_bigr=> i iF; rewrite /mu iF.
have p_sum t : x = \sum_(i in F) p t i *: normals i.
  rewrite /p; under eq_bigr do rewrite scalerBl -scalerA.
  by rewrite sumrB -scaler_sumr lam_sum scaler0 subr0 mu_sum.
have coords (c : 'I_m -> R) : x = \sum_(i in F) c i *: normals i ->
    forall i, i \in F -> c i = p (c j) i.
  move=> xc; have h := etrans (esym xc) (p_sum (c j)).
  rewrite !(big_setD1 j jF) /= p_j in h.
  have hG := addrI _ h.
  move=> i iF; case: (eqVneq i j) => [->|ij]; first by rewrite p_j.
  have iG : i \in G by rewrite !inE ij iF.
  have hc := congr1 (face_coord normals G i) hG.
  by move: hc; rewrite !face_coord_sum.
have zero_in t i : p t i = 0 -> i \in F.
  move=> zi; case iF: (i \in F) => //.
  have nz : p t i != 0 by rewrite p_out ?oner_eq0 // iF.
  by rewrite zi eqxx in nz.
set hits := [set i in F | x \in coneOf (F :\ i)].
apply: (@pivot_two_labels _ _ j mu lam mu_j lam_j mu_pos lam_pos hits).
- move=> i; rewrite inE; apply: (iffP andP).
  + move=> [iF xD]; have [c [c0 ci xc]] := cone_ridge_coords iF xD.
    exists (c j); last by rewrite -/(p _ _) -(coords _ xc i iF).
    move=> k; change (0 <= p (c j) k); case kF: (k \in F).
    * by rewrite -(coords _ xc k kF); apply: c0.
    * by rewrite p_out ?ler01 // kF.
  + move=> [t ft zi]; change (p t i = 0) in zi.
    have iF := zero_in t i zi.
    split=> //; apply: (cone_delete_zero iF zi _ (p_sum t)).
    by move=> k _; exact: ft.
- move=> t ft i k zi zk; change (p t i = 0) in zi; change (p t k = 0) in zk.
  apply: (generic_no_double_zero FK sizeF _ (p_sum t) (zero_in t i zi) (zero_in t k zk) zi zk).
  by move=> h _; exact: ft.
Qed.

Lemma degenerate_facet_labels_even (F : {set 'I_m}) :
  F \in K -> #|F| = d -> (\pdim (coneOf F) <= d)%N ->
  polyhedron.pointed (coneOf F) -> (forall i, i \in F -> normals i != 0) ->
  even #|[set i in F | x \in coneOf (F :\ i)]|.
Proof.
move=> FK sizeF smallF pt nz; set hits := [set i in F | _].
case: (eqVneq hits set0) => [->|/set0Pn [j hj]]; first by rewrite cards0.
move: hj; rewrite /hits inE => /andP[jF xG].
by rewrite /hits (@degenerate_facet_labels_two F j FK sizeF jF xG smallF pt (nz j jF)).
Qed.

End ConeDegenerate.

Section GenericSegments.

Local Open Scope polyh_scope.
Local Open Scope ring_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Variables (R : realFieldType) (d : nat).
Local Notation V := 'cV[R]_d.

(* A strict inequality which holds at x keeps holding for sufficiently
   small positive steps in each prescribed direction. *)
Definition small_step_stable (P : V -> Prop) :=
  forall x v, P x -> exists e : R, 0 < e /\
    forall t : R, 0 < t -> t < e -> P (x + t *: v).

Lemma small_step_and P Q :
  small_step_stable P -> small_step_stable Q ->
  small_step_stable (fun x => P x /\ Q x).
Proof.
move=> sP sQ x v [Px Qx].
have [e [e0 Pe]] := sP x v Px.
have [h [h0 Qh]] := sQ x v Qx.
exists (Num.min e h); rewrite lt_minr e0 h0; split=> //.
by move=> t t0; rewrite lt_minr => /andP [te th]; split; [apply: Pe | apply: Qh].
Qed.

Lemma small_step_forall (I : eqType) (s : seq I) (P : I -> V -> Prop) :
  (forall i, i \in s -> small_step_stable (P i)) ->
  small_step_stable (fun x => forall i, i \in s -> P i x).
Proof.
elim: s => [|i s IH] HP x v Hx.
- by exists 1; split=> [|t t0 t1 j]; [exact: ltr01 | rewrite in_nil].
- have Pi := HP i (mem_head i s).
  have Ps : small_step_stable (fun x => forall j, j \in s -> P j x).
    apply: IH => j js; apply: HP; by rewrite in_cons js orbT.
  have Hxs : forall j, j \in s -> P j x.
    by move=> j js; apply: Hx; rewrite in_cons js orbT.
  have [e [e0 He]] := small_step_and Pi Ps (x:=x) v (conj (Hx i (mem_head i s)) Hxs).
  exists e; split=> // t t0 te j; case/predU1P => [-> | js].
  + exact: (He t t0 te).1.
  + exact: (He t t0 te).2 j js.
Qed.

Lemma small_step_strict (f : V -> R)
    (affine_step : forall x v t, f (x + t *: v) = f x + t * f v) (b : R) :
  small_step_stable (fun x => f x < b).
Proof.
move=> x v Hx; case: (lerP (f v) 0) => [av0 | av0].
- exists 1; split; first exact: ltr01.
  move=> t t0 _; rewrite affine_step.
  apply: le_lt_trans _ Hx; rewrite ger_addl.
  exact: mulr_ge0_le0 (ltW t0) av0.
- exists ((b - f x) / f v); split.
  + by rewrite divr_gt0 // subr_gt0.
  + move=> t _; by rewrite ltr_pdivl_mulr // ltr_subr_addr affine_step addrC.
Qed.

Lemma small_step_positive (f : V -> R)
    (affine_step : forall x v t, f (x + t *: v) = f x + t * f v) (b : R) :
  small_step_stable (fun x => b < f x).
Proof.
have Nstep x v t : - f (x + t *: v) = - f x + t * (- f v).
  by rewrite affine_step opprD mulrN.
move=> x v Hx; have Hx' : - f x < - b by rewrite ltr_oppl opprK.
have [e [e0 He]] := small_step_strict Nstep v Hx'.
exists e; split=> // t t0 te.
by move: (He t t0 te); rewrite ltr_oppl opprK.
Qed.

Lemma small_step_halfspace (a : V) (b : R) :
  small_step_stable (fun x => vdot a x < b).
Proof. by apply: small_step_strict => x v t; rewrite vdotDr vdotZr. Qed.

Lemma small_step_outside_poly (C : 'poly[R]_d) :
  small_step_stable (fun x => x \notin C).
Proof.
move=> x v; have [B /eqP ->] := is_poly_of_base C.
rewrite in_poly_of_base => /forallPn [i iout].
rewrite polyhedron.notin_hs in iout.
have [e [e0 He]] := small_step_halfspace v iout.
exists e; split=> // t t0 te; rewrite in_poly_of_base; apply/forallPn; exists i.
by rewrite polyhedron.notin_hs; apply: He.
Qed.

Lemma scalar_affine_hit (p q b t : R) :
  q != 0 -> (p + t * q == b) = (t == (b - p) / q).
Proof.
move=> q0; apply/idP/idP.
- by move/eqP=> <-; apply/eqP; rewrite addrAC subrr add0r mulfK.
- by move/eqP=> ->; apply/eqP; rewrite mulfVK // addrC subrK.
Qed.

Lemma small_step_off_hyperplane (a : V) (b : R) :
  small_step_stable (fun x => vdot a x != b).
Proof.
move=> x v xoff.
case av0: (vdot a v == 0).
- exists 1; split; first exact: ltr01.
  by move=> t _ _; rewrite vdotDr vdotZr (eqP av0) mulr0 addr0.
- have nz : vdot a v != 0 by rewrite av0.
  pose r := (b - vdot a x) / vdot a v.
  case Hr: (0 < r).
  + exists r; split=> // t _ tr.
    by rewrite vdotDr vdotZr scalar_affine_hit // -/r (lt_eqF tr).
  + exists 1; split; first exact: ltr01.
    move=> t t0 _; rewrite vdotDr vdotZr scalar_affine_hit // -/r.
    by apply/eqP=> E; move: t0; rewrite E Hr.
Qed.

Lemma perturb_hyperplanes (I : eqType) (s : seq I)
    (a : I -> V) (b : I -> R) :
  (forall i, i \in s -> a i != 0) ->
  forall P : V -> Prop, small_step_stable P ->
  forall x, P x -> exists y, P y /\ forall i, i \in s -> vdot (a i) y != b i.
Proof.
elim: s => [|i s IH] nz P sP x Px.
- by exists x; split=> // j; rewrite in_nil.
- have ni := nz i (mem_head i s).
  have njs j (js : j \in s) : a j != 0.
    by apply: nz; rewrite in_cons js orbT.
  pose Q (y : V) := P y /\ vdot (a i) y != b i.
  have sQ : small_step_stable Q.
    apply: small_step_and sP _. exact: small_step_off_hyperplane.
  have [x' Qx'] : exists x', Q x'.
    case xi: (vdot (a i) x == b i); last by exists x; split=> //; rewrite xi.
    have [e [e0 He]] := sP x (a i) Px.
    have [t0 te] := midf_lt e0.
    pose t : R := (0 + e) / 2.
    exists (x + t *: a i); split; first exact: He t t0 te.
    rewrite vdotDr vdotZr (eqP xi) -{2}[b i]addr0 (inj_eq (addrI _)).
    apply: mulf_neq0; first exact: lt0r_neq0 t0.
    by rewrite vnorm_eq0.
  have [y [[Py yi] ys]] := IH njs Q sQ x' Qx'.
  exists y; split=> // j; case/predU1P => [-> | js]; first exact: yi.
  exact: ys j js.
Qed.

Lemma perturb_affine_subspaces (I : eqType) (s : seq I)
    (U : I -> {vspace V}) (o : I -> V) :
  (forall i, i \in s -> (\dim (U i) < d)%N) ->
  forall P : V -> Prop, small_step_stable P ->
  forall x, P x -> exists y, P y /\ forall i, i \in s -> y - o i \notin U i.
Proof.
move=> low P sP x Px.
pose a i := vpick (U i)^OC%VS.
have nz i (is_ : i \in s) : a i != 0.
  by rewrite /a vpick0 -dimv_eq0 dim_orthv -lt0n subn_gt0 low.
have [y [Py Hy]] := perturb_hyperplanes (a:=a) (fun i => vdot (a i) (o i)) nz sP Px.
exists y; split=> // i is_.
apply/negP=> mem; move/eqP: (Hy i is_); apply.
have az := (orthvP (memv_pick (U i)^OC%VS)) _ mem.
by move: az; rewrite vdotC vdotBr => /eqP; rewrite subr_eq0 => /eqP.
Qed.

Definition segment_point (z u : V) (t : R) := (1 - t) *: z + t *: u.

Lemma segment_point0 z u : segment_point z u 0 = z.
Proof. by rewrite /segment_point subr0 scale1r scale0r addr0. Qed.

Lemma segment_point1 z u : segment_point z u 1 = u.
Proof. by rewrite /segment_point subrr scale0r scale1r add0r. Qed.

Lemma segment_avoids_low_span (U : {vspace V}) z u t :
  z \notin (U + <[u]>)%VS -> t != 1 -> segment_point z u t \notin U.
Proof.
move=> zout t1; apply/negP=> hit; move/negP: zout; apply.
have e0 : 1 - t != 0 by rewrite subr_eq0 eq_sym.
have zsmall : (1 - t) *: z \in (U + <[u]>)%VS.
  rewrite -[X in X \in _](addrK (t *: u) _).
  apply: memvB; first by apply/(subvP (addvSl U _)).
  apply/(subvP (addvSr U _)); exact: memvZ (memv_line u).
by rewrite -(scalerK e0 z); apply: memvZ.
Qed.

Lemma segment_pointE z u t :
  segment_point z u t = z + t *: (u - z).
Proof.
by rewrite /segment_point scalerBl scale1r scalerBr -addrA [(- _) + _]addrC.
Qed.

Lemma segment_subspace_hit_unique (U : {vspace V}) (z u : V) t s :
  u - z \notin U ->
  segment_point z u t \in U -> segment_point z u s \in U -> t = s.
Proof.
move=> transverse hit_t hit_s; case: (eqVneq t s) => // ts.
exfalso; move/negP: transverse; apply.
have ts0 : t - s != 0 by rewrite subr_eq0.
have H : (t - s) *: (u - z) \in U.
  have := memvB hit_t hit_s.
  by rewrite !segment_pointE opprD addrACA subrr add0r scalerBl.
by rewrite -(scalerK ts0 (u - z)); apply: memvZ.
Qed.

Definition segment_poly_hit (z u : V) (C : 'poly[R]_d) :=
  (([segm z & u] `&` C) `>` [poly0])%PH.

Lemma segment_poly_hitP z u C :
  reflect (exists2 t : R, 0 <= t <= 1 & segment_point z u t \in C)
          (segment_poly_hit z u C).
Proof.
rewrite /segment_poly_hit; apply: (iffP (@polyhedron.proper0P R d ([segm z & u] `&` C)%PH)).
- move=> [x]; rewrite in_polyI => /andP [/in_segmP [t t01 ->] xt].
  by exists t.
- move=> [t t01 xt]; exists (segment_point z u t); rewrite in_polyI xt andbT.
  by apply/in_segmP; exists t.
Qed.

Lemma segment_coordinate (z u a : V) t :
  vdot a (segment_point z u t) = vdot a z + t * vdot a (u - z).
Proof.
by rewrite /segment_point (vdotDr a (_ *: z) _) !vdotZr vdotBr mulrBl mul1r mulrBr
           -addrA [(- _) + _]addrC.
Qed.

Definition segment_hit_time (z u a : V) (b : R) :=
  (b - vdot a z) / vdot a (u - z).

Lemma segment_hyperplane_hit (z u a : V) (b t : R) :
  vdot a (u - z) != 0 ->
  (vdot a (segment_point z u t) == b) = (t == segment_hit_time z u a b).
Proof. by move=> nz; rewrite segment_coordinate scalar_affine_hit. Qed.

Lemma finite_segment_hits (I : eqType) (s : seq I) (a : I -> V) (b : I -> R) z u :
  (forall i, i \in s -> vdot (a i) (u - z) != 0) ->
  exists times : seq R, forall t,
    (t \in times) = seq.has (fun i => vdot (a i) (segment_point z u t) == b i) s.
Proof.
move=> transv; exists [seq segment_hit_time z u (a i) (b i) | i <- s] => t.
apply/mapP/hasP.
- by move=> [i ins ->]; exists i => //; rewrite segment_hyperplane_hit ?transv // eqxx.
- move=> [i ins]; rewrite segment_hyperplane_hit ?transv // => /eqP E.
  by exists i.
Qed.

(* The first family gives the walls; the second contains the spans
   the segment must miss entirely. Both endpoints may be moved inside
   prescribed regions described by strict inequalities. *)
Lemma choose_generic_segment (I J : eqType) (walls : seq I) (a : I -> V)
    (thin : seq J) (W : J -> {vspace V}) (P Q : V -> Prop) z0 u0 :
  (forall i, i \in walls -> a i != 0) ->
  (forall j, j \in thin -> (\dim (W j)).+1 < d)%N ->
  small_step_stable P -> P z0 -> small_step_stable Q -> Q u0 ->
  exists z u, P z /\ Q u /\
    (forall i, i \in walls ->
      [ /\ vdot (a i) z != 0, vdot (a i) u != 0 & vdot (a i) (u - z) != 0]) /\
    (forall j, j \in thin -> forall t, segment_point z u t \notin W j).
Proof.
move=> nz dimW sP Pz sQ Qu.
pose off (b : I -> R) (y : V) := forall i, i \in walls -> vdot (a i) y != b i.
have sOff b : small_step_stable (off b).
  by apply: small_step_forall => i _; apply: small_step_off_hyperplane.
pose O := off (fun _ => 0).
have [u1 [Qu1 Ou1]] := perturb_hyperplanes (fun _ => 0) nz sQ Qu.
have dimW' j (jt : j \in thin) : (\dim (W j) < d)%N := ltnW (dimW j jt).
have sQO : small_step_stable (fun x => Q x /\ O x) := small_step_and sQ (sOff _).
have [u [[Qu' Ou] Uu]] := perturb_affine_subspaces (fun _ => 0) dimW' sQO (conj Qu1 Ou1).
pose B i := vdot (a i) u.
have [z1 [Pz1 Oz1]] := perturb_hyperplanes (fun _ => 0) nz sP Pz.
have sPO : small_step_stable (fun x => P x /\ O x) := small_step_and sP (sOff _).
have [z2 [[Pz2 Oz2] Bz2]] := perturb_hyperplanes B nz sPO (conj Pz1 Oz1).
have sPOB := small_step_and sPO (sOff B).
pose W' j := (W j + <[u]>)%VS.
have dimW'' j (jt : j \in thin) : (\dim (W' j) < d)%N.
  apply: leq_ltn_trans _ (dimW j jt).
  apply: leq_trans (dimv_add_leqif _ _) _.
  by rewrite dim_vline; case: (u != 0); rewrite ?addn1 ?addn0.
have [z [[[Pz' Oz] Bz] Uz]] :=
  perturb_affine_subspaces (fun _ => 0) dimW'' sPOB (conj (conj Pz2 Oz2) Bz2).
exists z, u; split=> //; split=> //; split.
- move=> i iw; split; [exact: Oz i iw | exact: Ou i iw | ].
  by rewrite vdotBr subr_eq0 eq_sym; apply: Bz.
- move=> j jt t; case: (eqVneq t 1) => [-> | t1].
  + by rewrite segment_point1; move: (Uu j jt); rewrite subr0.
  + apply: segment_avoids_low_span t1.
    by move: (Uz j jt); rewrite subr0.
Qed.

Lemma choose_generic_face_spans (I : finType) (S : I -> {vspace V})
    (P Q : V -> Prop) z0 u0 :
  small_step_stable P -> P z0 -> small_step_stable Q -> Q u0 ->
  exists z u, P z /\ Q u /\
    (forall i, (\dim (S i) < d)%N ->
      [ /\ z \notin S i, u \notin S i & u - z \notin S i]) /\
    (forall i, ((\dim (S i)).+1 < d)%N ->
      forall t, segment_point z u t \notin S i).
Proof.
move=> sP Pz sQ Qu.
pose walls := enum [pred i | (\dim (S i) < d)%N].
pose thin := enum [pred i | ((\dim (S i)).+1 < d)%N].
pose a i := vpick (S i)^OC%VS.
have nz i (iw : i \in walls) : a i != 0.
  by move: iw; rewrite /walls mem_enum inE /a vpick0 -dimv_eq0
                       dim_orthv -lt0n subn_gt0.
have low i (it : i \in thin) : ((\dim (S i)).+1 < d)%N.
  by move: it; rewrite /thin mem_enum inE.
have [z [u [Pz' [Qu' [W L]]]]] := choose_generic_segment nz low sP Pz sQ Qu.
exists z, u; split=> //; split=> //; split.
- move=> i lt; have iw : i \in walls by rewrite /walls mem_enum inE.
  have off x : vdot (a i) x != 0 -> x \notin S i.
    move=> dx; apply/negP=> xin; move/eqP: dx; apply.
    by rewrite vdotC; exact: (orthvP (memv_pick (S i)^OC%VS)) _ xin.
  by have [wz wu wt] := W i iw; split; apply: off.
- move=> i lt t; apply: L; by rewrite /thin mem_enum inE.
Qed.

End GenericSegments.

Section AffineInequalities.

Local Open Scope ring_scope.

Section LowerWall.
Context {I : finType} {R : realFieldType}.
Variables (lo : pred I) (r : I -> R) (ok : pred R) (l h : R).
Hypothesis necessary : forall t i, ok t -> lo i -> r i <= t.
Hypothesis sufficient : forall s t, s <= t -> ok t ->
  (forall i, lo i -> r i <= s) -> ok s.
Hypothesis avoid_h : forall i, lo i -> r i != h.
Hypothesis simple : forall i j, lo i -> lo j ->
  l < r i < h -> ok (r i) -> r i = r j -> i = j.

Lemma lower_wall_card t0 : l <= t0 <= h -> ok t0 ->
  #|[set i | lo i && (l < r i < h) && ok (r i)]| = (~~ ok l) :> nat.
Proof.
move=> /andP [l0 h0] ok0.
case ok_l: (ok l).
- rewrite /=; apply/eqP; rewrite cards_eq0; apply/eqP/setP=> i.
  rewrite !inE; apply/negP=> /andP [/andP [li /andP [lr _]] _].
  by move: lr; rewrite ltNge (necessary l i ok_l li).
- have bad : ~~ [forall i, lo i ==> (r i <= l)].
    apply/negP => /forallP hall.
    have : ok l by apply: sufficient l0 ok0 _ => i li; exact: (implyP (hall i) li).
    by rewrite ok_l.
  move/forallPn: bad => [i0 /negP hx].
  have [/= lo0 b0] : lo i0 /\ ~~ (r i0 <= l) by move: hx; case: (lo i0); case: (r i0 <= l).

  have [k lok maxk] := arg_maxP r lo0.
  have lk : l < r k by apply: lt_le_trans (maxk i0 lo0); rewrite ltNge.
  have kt : r k <= t0 := necessary t0 k ok0 lok.
  have kh : r k < h by rewrite lt_neqAle avoid_h // (le_trans kt h0).
  have okk : ok (r k) by apply: sufficient kt ok0 _.
  rewrite /=; apply/eqP/cards1P; exists k; apply/setP=> j.
  rewrite !inE; apply/idP/idP.
  + move=> /andP [/andP [loj lrj] okj]; apply/eqP.
    apply: (simple j k loj lok lrj okj).
    apply/eqP; rewrite eq_le; apply/andP; split; [exact: maxk j loj | exact: necessary _ k okj lok].
  + by move/eqP->; rewrite lok lk kh okk.
Qed.
End LowerWall.

Section UpperWall.
Context {I : finType} {R : realFieldType}.
Variables (up : pred I) (r : I -> R) (ok : pred R) (l h : R).
Hypothesis necessary : forall t i, ok t -> up i -> t <= r i.
Hypothesis sufficient : forall s t, t <= s -> ok t ->
  (forall i, up i -> s <= r i) -> ok s.
Hypothesis avoid_l : forall i, up i -> r i != l.
Hypothesis simple : forall i j, up i -> up j ->
  l < r i < h -> ok (r i) -> r i = r j -> i = j.

Lemma upper_wall_card t0 : l <= t0 <= h -> ok t0 ->
  #|[set i | up i && (l < r i < h) && ok (r i)]| = (~~ ok h) :> nat.
Proof.
move=> /andP [l0 h0] ok0.
pose r' i := - r i; pose ok' (t : R) := ok (-t).
have nec t i : ok' t -> up i -> r' i <= t.
  by move=> ot ui; rewrite /r' ler_oppl; exact: necessary _ i ot ui.
have suff_up s t : s <= t -> ok' t -> (forall i, up i -> r' i <= s) -> ok' s.
  move=> st ot lows; apply: (sufficient _ (-t)); rewrite ?ler_opp2 //.
  by move=> i ui; rewrite ler_oppl; apply: lows.
have av i : up i -> r' i != -l by rewrite /r' eqr_opp; apply: avoid_l.
have uniq i j : up i -> up j -> -h < r' i < -l ->
    ok' (r' i) -> r' i = r' j -> i = j.
  rewrite /r' /ok' !opprK !ltr_opp2 andbC.
  by move=> ui uj ij oi /oppr_inj; exact: simple i j ui uj ij oi.
have hmem : -h <= -t0 <= -l by rewrite !ler_opp2 l0 h0.
have okm : ok' (-t0) by rewrite /ok' opprK.
have H := lower_wall_card up r' ok' (-h) (-l) nec suff_up av uniq (-t0) hmem okm.
rewrite /ok' opprK in H; rewrite -H; apply: eq_card => i.
by rewrite !inE /r' !ltr_opp2 opprK [(_ < h) && _]andbC.
Qed.
End UpperWall.

Section SegmentParity.
Context {I : finType} {R : realFieldType} (a b : I -> R).
Definition segment_coord i t := a i + t * b i.
Definition segment_root i := - a i / b i.
Definition segment_inside t := [forall i, 0 <= segment_coord i t].
Definition segment_walls :=
  [set i | (b i != 0) && (0 < segment_root i < 1) &&
           segment_inside (segment_root i)].

Lemma segment_rootK i : b i != 0 -> segment_coord i (segment_root i) = 0.
Proof. by move=> bn; rewrite /segment_coord /segment_root divfK // addrN. Qed.

Lemma segment_lower i t : 0 < b i ->
  (segment_root i <= t) = (0 <= segment_coord i t).
Proof.
by move=> bp; rewrite /segment_root /segment_coord ler_pdivr_mulr // -(ler_add2l (a i) (- a i) (t * b i)) addrN.
Qed.

Lemma segment_upper i t : b i < 0 ->
  (t <= segment_root i) = (0 <= segment_coord i t).
Proof.
by move=> bn; rewrite /segment_root /segment_coord ler_ndivl_mulr // -(ler_add2l (a i) (- a i) (t * b i)) addrN.
Qed.

Hypothesis endpoints :
  forall i, (segment_coord i 0 != 0) && (segment_coord i 1 != 0).
Hypothesis transverse :
  forall t i j, 0 < t < 1 -> segment_inside t ->
  segment_coord i t = 0 -> segment_coord j t = 0 -> i = j.

Lemma segment_facet_parity :
  odd #|segment_walls| = segment_inside 0 (+) segment_inside 1.
Proof.
pose L := [set i | (0 < b i) && (0 < segment_root i < 1) &&
                  segment_inside (segment_root i)].
pose U := [set i | (b i < 0) && (0 < segment_root i < 1) &&
                  segment_inside (segment_root i)].
have cards : #|segment_walls| = (#|L| + #|U|)%N.
  have defE : segment_walls = L :|: U.
    apply/setP=> i; rewrite !inE.
    by case: (ltrgt0P (b i)) => //= _; rewrite ?orbF.

  have LU : L :&: U = set0.
    apply/setP=> i; rewrite !inE; apply/negP=> /andP [/andP [/andP [bp _] _] /andP [/andP [bn _] _]].
    by move: bn; rewrite ltNge ltW.
  by rewrite defE cardsU LU cards0 subn0.
have source (t : R) : 0 <= t <= 1 -> segment_inside t ->
    odd #|segment_walls| = segment_inside 0 (+) segment_inside 1.
  move=> t01 ok.
  have unique i j : b i != 0 -> b j != 0 -> 0 < segment_root i < 1 ->
      segment_inside (segment_root i) -> segment_root i = segment_root j -> i = j.
    move=> bi bj r01 inside rij; apply: (transverse _ i j r01 inside).
    - exact: segment_rootK.
    - by rewrite rij; apply: segment_rootK.
  have avoid i u : b i != 0 -> segment_coord i u != 0 -> segment_root i != u.
    by move=> bi; apply: contra => /eqP <-; rewrite segment_rootK // eqxx.
  have nL u i : segment_inside u -> 0 < b i -> segment_root i <= u.
    by move=> /forallP ok_u bp; rewrite segment_lower.
  have sL s u : s <= u -> segment_inside u ->
      (forall i, 0 < b i -> segment_root i <= s) -> segment_inside s.
    move=> su /forallP h low; apply/forallP=> i.
    case: (ltP 0 (b i)) => [bp|bn]; first by rewrite -segment_lower //; apply: low.
    apply: le_trans (h i) _; rewrite /segment_coord ler_add2l.
    exact (@ler_wnmul2r R (b i) bn u s su).
  have hL i : 0 < b i -> segment_root i != 1.
    by move=> bp; apply: (avoid i 1 (lt0r_neq0 bp)); case/andP: (endpoints i).
  have uL i j : 0 < b i -> 0 < b j -> 0 < segment_root i < 1 ->
      segment_inside (segment_root i) -> segment_root i = segment_root j -> i = j.
    by move=> bp bq; apply: unique; apply: lt0r_neq0.
  have lc := lower_wall_card (fun i => 0 < b i) segment_root segment_inside
                             0 1 nL sL hL uL t t01 ok.
  have nU u i : segment_inside u -> b i < 0 -> u <= segment_root i.
    by move=> /forallP ok_u bn; rewrite segment_upper.
  have sU s u : u <= s -> segment_inside u ->
      (forall i, b i < 0 -> s <= segment_root i) -> segment_inside s.
    move=> us /forallP h high; apply/forallP=> i.
    case: (ltP (b i) 0) => [bn|bp]; first by rewrite -segment_upper //; apply: high.
    apply: le_trans (h i) _; rewrite /segment_coord ler_add2l.
    exact (@ler_wpmul2r R (b i) bp u s us).
  have hU i : b i < 0 -> segment_root i != 0.
    by move=> bn; apply: (avoid i 0 (ltr0_neq0 bn)); case/andP: (endpoints i).
  have uU i j : b i < 0 -> b j < 0 -> 0 < segment_root i < 1 ->
      segment_inside (segment_root i) -> segment_root i = segment_root j -> i = j.
    by move=> bn bm; apply: unique; apply: ltr0_neq0.
  have uc := upper_wall_card (fun i => b i < 0) segment_root segment_inside
                             0 1 nU sU hU uU t t01 ok.
  by rewrite cards lc uc oddD; case: (segment_inside 0); case: (segment_inside 1).
case left: (segment_inside 0).
  by rewrite -left; apply: (source 0) => //; rewrite lexx ler01.
case right: (segment_inside 1).
  by rewrite -left -right; apply: (source 1) => //; rewrite lexx ler01.
case empty: (segment_walls == set0).
  by rewrite (eqP empty) cards0.
have /set0Pn [i iE] : segment_walls != set0 by rewrite empty.
move: iE; rewrite inE => /andP [/andP [_ /andP [ri ir]] oi].
have ri01 : 0 <= segment_root i <= 1 by rewrite (ltW ri) (ltW ir).
by move: (source _ ri01 oi); rewrite left right.
Qed.
End SegmentParity.

End AffineInequalities.

Section FacetCoordinates.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Local Notation C := (coneOf m d R normals).
Local Notation X := (face_generators normals).
Local Notation c := (face_coord normals).

Lemma dim_span_delete (F : {set 'I_m}) i :
  i \in F -> (\dim (span (X (F :\ i))) < #|F|)%N.
Proof.
move=> hi; have h := dim_span (X (F :\ i)); rewrite size_tuple in h.
have e := cardsD1 i F; rewrite hi add1n in e.
by apply: leq_trans (ltnSn _) _; rewrite e ltnS.
Qed.

Lemma face_coord_step (F : {set 'I_m}) i x v t :
  c F i (x + t *: v) = c F i x + t * c F i v.
Proof.
rewrite /face_coord; case: {-}_ / idP => [hi|ni]; first by rewrite linearD linearZ.
by rewrite mulr0 addr0.
Qed.

Lemma face_coord_segment (F : {set 'I_m}) i z u t :
  c F i (segment_point z u t) = c F i z + t * (c F i u - c F i z).
Proof.
rewrite /segment_point /face_coord; case: {-}_ / idP => [hi|ni]; last by rewrite subrr mulr0 addr0.
by rewrite linearD !linearZ /= mulrBl mul1r mulrBr -addrA [(- _) + _]addrC.
Qed.

Lemma span_of_zero_coords (F G : {set 'I_m}) x : x \in span (X F) ->
  (forall i, i \in F -> i \notin G -> c F i x = 0) -> x \in span (X G).
Proof.
move=> xF zeroes; rewrite {1}(face_coord_expand xF); apply: memv_suml => i hi.
case: (boolP (i \in G)) => [ig|ig].
- apply/memvZ/memv_span/face_generatorsP; by exists i.
- by rewrite zeroes // scale0r mem0v.
Qed.

Lemma in_full_faceE (F : {set 'I_m}) x : #|F| = d -> \pdim (C F) = d.+1 ->
  (x \in C F) = [forall i : 'I_#|F|, 0 <= c F (enum_val i) x].
Proof.
move=> cardF fullF.
have xF : x \in span (X F) by rewrite full_face_span // memvf.
have fr := full_face_free cardF fullF.
apply/(full_subfaceP (fintype.subxx F) fr xF)/forallP.
- by move=> [pos _] i; apply: pos; apply: enum_valP.
- move=> pos; split; last by move=> i hi; rewrite hi.
  by move=> i hi; move: (pos (enum_rank_in hi i)); rewrite enum_rankK_in.
Qed.

Lemma in_deleted_faceP (F : {set 'I_m}) i x : #|F| = d -> \pdim (C F) = d.+1 -> i \in F ->
  reflect ((x \in C F) /\ c F i x = 0) (x \in C (F :\ i)).
Proof.
move=> cardF fullF hi; have xF : x \in span (X F) by rewrite full_face_span // memvf.
have fr := full_face_free cardF fullF.
apply: (iffP (full_subfaceP (subD1set _ _) fr xF)).
- move=> [pos z]; split; last by apply: z; rewrite // setD11.
  rewrite in_full_faceE //; apply/forallP=> j; apply: pos; exact: enum_valP.
- move=> [hx zero_i]; move/(full_subfaceP (fintype.subxx F) fr xF): hx => [pos _].
  split=> // j hj; rewrite in_setD1 hj andbT negbK => /eqP ->; exact: zero_i.
Qed.

Variable K : simplicialComplex [finType of 'I_m].
Hypotheses (asc : isAsc K) (dimK : dim K = d).
Local Notation gen := (isKGeneric m d R normals K).

Lemma generic_facet_cell z : gen d.+1 z ->
  exists P : 'cV[R]_d -> Prop, small_step_stable P /\ P z /\
  forall y, P y -> forall F, F \in facetsOf K -> (y \in C F) = (z \in C F).
Proof.
move=> gz.
pose cell (F : {set 'I_m}) (y : 'cV[R]_d) : Prop :=
  if z \in C F then forall i, i \in enum F -> 0 < c F i y else y \notin C F.
pose P y := forall F, F \in enum (facetsOf K) -> cell F y.
have full F (hF : F \in facetsOf K) (hz : z \in C F) : \pdim (C F) = d.+1.
  have /in_facetsOfP [FK _] := hF.
  case: (ltnP (\pdim (C F)) d.+1) => [h|h].
  - by have := gz F FK h; rewrite hz.
  - by apply/eqP; rewrite eqn_leq adim_leSn h.
exists P; split.
- apply: small_step_forall => F _; rewrite /cell; case: (z \in C F).
  + apply: small_step_forall => i _; exact (@small_step_positive R d (c F i) (face_coord_step F i) 0).
  + exact: small_step_outside_poly.
split.
- move=> F; rewrite mem_enum => hF; rewrite /cell.
  case hz: (z \in C F) => //.
  move=> i; rewrite mem_enum => hi.
  have /in_facetsOfP [FK cardF] := hF; rewrite /sdim dimK in cardF.
  have fl := full F hF hz; have hf := hz.
  rewrite (in_full_faceE _ cardF fl) in hf.
  have hz0 := (forallP hf (enum_rank_in hi i)); rewrite enum_rankK_in // in hz0.
  rewrite lt_neqAle hz0 andbT eq_sym; apply/eqP=> h0.
  have delz : z \in C (F :\ i) by apply/(in_deleted_faceP z cardF fl hi).
  have delK := asc FK (subD1set F i).
  have ldim : (\pdim (C (F :\ i)) < d.+1)%N.
    rewrite pdim_coneOf ltnS; have := dim_span_delete hi; by rewrite cardF.
  by move: (gz _ delK ldim); rewrite delz.
- move=> y py F hF; have cp := py F; rewrite mem_enum in cp.
  move: (cp hF); rewrite /cell; case hz: (z \in C F); last exact: negbTE.
  move=> pos; have /in_facetsOfP [_ cardF] := hF; rewrite /sdim dimK in cardF.
  rewrite (in_full_faceE _ cardF (full F hF hz)); apply/forallP=> i.
  apply/ltW/pos; rewrite mem_enum; exact: enum_valP.
Qed.
End FacetCoordinates.

Section FullCrossing.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Local Notation C := (coneOf m d R normals).
Local Notation S F := (span (face_generators normals F)).
Local Notation c := (face_coord normals).
Variables (z u : 'cV[R]_d).
Hypothesis off : forall G, (\dim (S G) < d)%N ->
  [ /\ z \notin S G, u \notin S G & u - z \notin S G].
Hypothesis thin : forall G, ((\dim (S G)).+1 < d)%N ->
  forall t, segment_point z u t \notin S G.

Lemma full_facet_crossing (F : {set 'I_m}) :
  #|F| = d -> \pdim (C F) = d.+1 ->
  (z \in C F) (+) (u \in C F) =
  odd #|[set i in F | segment_poly_hit z u (C (F :\ i))]|.
Proof.
move=> cardF fullF.
pose e := @enum_val _ (mem F).
pose a (j : 'I_#|F|) := c F (e j) z.
pose b (j : 'I_#|F|) := c F (e j) u - a j.
pose path := segment_point z u.
have allF x : x \in S F by rewrite full_face_span // memvf.
have sc j t : segment_coord a b j t = c F (e j) (path t).
  by rewrite /path face_coord_segment.
have inside t : segment_inside a b t = (path t \in C F).
  rewrite in_full_faceE //; apply/forallP/forallP=> h j.
  - by rewrite -sc; exact: h.
  - by rewrite sc; exact: h.
have nz x j : x \notin S (F :\ e j) -> c F (e j) x != 0.
  move=> out; apply/eqP=> cj; move/negP: out; apply.
  apply: span_of_zero_coords (allF x) _ => i hi.
  by rewrite in_setD1 hi andbT negbK => /eqP ->.
have ends j : (segment_coord a b j 0 != 0) && (segment_coord a b j 1 != 0).
  have small : (\dim (S (F :\ e j)) < d)%N.
    by move: (dim_span_delete normals (enum_valP j)); rewrite cardF.
  have [zo uo _] := off small.
  by rewrite !sc /path segment_point0 segment_point1 (nz _ j zo) (nz _ j uo).
have one t i j : 0 < t < 1 -> segment_inside a b t ->
  segment_coord a b i t = 0 -> segment_coord a b j t = 0 -> i = j.
  move=> _ _; rewrite !sc => zi zj.
  case: (eqVneq (e i) (e j)) => [/enum_val_inj //|ij].
  have iF := enum_valP i; have jF := enum_valP j.
  pose G := (F :\ e i) :\ e j.
  have jD : e j \in F :\ e i by rewrite in_setD1 eq_sym ij jF.
  have cardG : #|G|.+2 = d.
    by rewrite -cardF (cardsD1 (e i) F) iF (cardsD1 (e j) (F :\ e i)) jD.
  have dimG : ((\dim (S G)).+1 < d)%N.
    have := dim_span (face_generators normals G); rewrite size_tuple => dG.
    have h : ((\dim (S G)).+1 < #|G|.+2)%N by rewrite !ltnS.
    by rewrite cardG in h.
  exfalso; move/negP: (thin dimG t); apply.
  apply: span_of_zero_coords (allF (path t)) _ => k kF.
  rewrite /G !in_setD1 kF andbT negb_and !negbK.
  by case/orP => /eqP ->.
have wall j : (j \in segment_walls a b) =
    segment_poly_hit z u (C (F :\ e j)).
  rewrite inE; apply/idP/idP.
  - move=> /andP [/andP [bj /andP [rt tr]] wi].
    apply/segment_poly_hitP; exists (segment_root a b j); first by rewrite (ltW rt) (ltW tr).
    apply/(in_deleted_faceP _ cardF fullF (enum_valP j)); split.
    + by rewrite -inside.
    + by rewrite -sc; apply: segment_rootK.
  - move/segment_poly_hitP=> [t /andP [t0 t1] hit].
    move/(in_deleted_faceP _ cardF fullF (enum_valP j)): hit => [xc cz].
    rewrite -sc in cz.
    have [anz anz1] := andP (ends j).
    have bj : b j != 0.
      apply/eqP=> bz; move/eqP: anz; apply.
      by move: cz; rewrite /segment_coord bz !mulr0.
    have tt0 : t != 0 by apply/eqP=> tE; rewrite tE in cz; exact: (negP anz (introT eqP cz)).
    have tt1 : t != 1 by apply/eqP=> tE; rewrite tE in cz; exact: (negP anz1 (introT eqP cz)).
    have tr : t = segment_root a b j.
      apply/eqP; rewrite /segment_root -[(- a j)]add0r -scalar_affine_hit //.
      exact/eqP.
    by rewrite bj -tr inside xc !lt_neqAle [0 == t]eq_sym tt0 tt1 t0 t1.
have imageE : e @: (segment_walls a b) =
      [set i in F | segment_poly_hit z u (C (F :\ i))].
  apply/setP=> i; rewrite !inE; apply/imsetP/andP.
  - move=> [j jw ->]; split; first exact: enum_valP.
    by rewrite -wall.
  - move=> [iF ih]; exists (enum_rank_in iF i).
    + by rewrite wall /e enum_rankK_in.
    + by rewrite /e enum_rankK_in.
rewrite -imageE card_imset //; last exact: enum_val_inj.
by rewrite (segment_facet_parity a b ends one) !inside /path segment_point0 segment_point1.
Qed.
End FullCrossing.

Section PerturbedEndpoints.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.

Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Section GenericCover.
Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Local Notation V := 'cV[R]_d.
Local Notation C := (coneOf m d R normals).
Local Notation S F := (span (face_generators normals F)).
Local Notation Generic := (isKGeneric m d R normals K).

Lemma generic_off_face_spans (x : V) :
  (forall F, (\dim (S F) < d)%N -> x \notin S F) -> Generic d.+1 x.
Proof.
move=> off F _; rewrite pdim_coneOf ltnS => /off H.
by apply/negP=> /coneOf_span xin; move/negP: H; apply.
Qed.

Lemma segment_generic_off_thin_spans (z u : V) :
  (forall F, ((\dim (S F)).+1 < d)%N -> forall t, segment_point z u t \notin S F) ->
  forall t, Generic d (segment_point z u t).
Proof.
move=> off t F _; rewrite pdim_coneOf=> dimF.
by apply/negP=> /coneOf_span xin; move/negP: (off F dimF t); apply.
Qed.

(* Once a segment meets one subface of a deficient facet, every
   other subface it meets is met at exactly the same parameter. *)
Lemma degenerate_subface_hitE (z u : V) (F : {set 'I_m}) (t : R) :
  u - z \notin S F -> 0 <= t <= 1 -> segment_point z u t \in C F ->
  forall G : {set 'I_m}, G \subset F ->
    segment_poly_hit z u (C G) = (segment_point z u t \in C G).
Proof.
move=> dirF t01 tF G GF; apply/idP/idP.
- move/segment_poly_hitP=> [s _ sG].
  have sF := (poly_leP (coneOfS m d R normals G F GF)) _ sG.
  have st := segment_subspace_hit_unique dirF (coneOf_span sF) (coneOf_span tF).
  by rewrite -st.
- by move=> tG; apply/segment_poly_hitP; exists t.
Qed.

Lemma degenerate_segment_labels_even (F : {set 'I_m}) (z u : V) :
  u - z \notin S F ->
  (forall t, Generic d (segment_point z u t)) ->
  (forall x, Generic d x -> even #|[set i in F | x \in C (F :\ i)]|) ->
  even #|[set i in F | segment_poly_hit z u (C (F :\ i))]|.
Proof.
move=> transverse generic local_even.
case meetF: (segment_poly_hit z u (C F)).
- have /segment_poly_hitP [t t01 tF] : segment_poly_hit z u (C F) by rewrite meetF.
  have hitE := degenerate_subface_hitE transverse t01 tF.
  have -> : [set i in F | segment_poly_hit z u (C (F :\ i))] =
            [set i in F | segment_point z u t \in C (F :\ i)].
    by apply/setP=> i; rewrite !inE (hitE _ (subsetDl _ _)).
  exact: local_even _ (generic t).
- have -> : [set i in F | segment_poly_hit z u (C (F :\ i))] = set0.
    apply/setP=> i; rewrite !inE; apply/negP=> /andP[_ /segment_poly_hitP [t t01 tG]].
    have htF : segment_point z u t \in C F.
      exact: (poly_leP (coneOfS m d R normals _ _ (subsetDl F [set i]))) _ tG.
    have ht : segment_poly_hit z u (C F) by apply/segment_poly_hitP; exists t.
    by rewrite meetF in ht.
  by rewrite cards0.
Qed.

Lemma cover_by_generic_segments :
  (forall z, Generic d.+1 z -> exists P : V -> Prop,
    small_step_stable P /\ P z /\
    forall y, P y -> forall F, F \in facetsOf K -> (y \in C F) = (z \in C F)) ->
  (forall z u : V,
    (forall F, (\dim (S F) < d)%N ->
      [ /\ z \notin S F, u \notin S F & u - z \notin S F]) ->
    (forall F, ((\dim (S F)).+1 < d)%N ->
      forall t, segment_point z u t \notin S F) ->
    odd #|[set F in facetsOf K | z \in C F]| =
    odd #|[set F in facetsOf K | u \in C F]|) ->
  existsSpecialPoint m d R normals K -> conesCoverSpace m d R normals K.
Proof.
move=> cell transport [z0 [generic_z odd_z]] u0.
case: (boolP [exists F in facetsOf K, u0 \in C F]) => [/exists_inP [F FK uF] | outside].
  by exists F.
have [P [sP [Pz same]]] := cell z0 generic_z.
pose Q (x : V) := forall F, F \in enum (facetsOf K) -> x \notin C F.
have sQ : small_step_stable Q.
  by apply: small_step_forall => F _; apply: small_step_outside_poly.
have Qu0 : Q u0.
  move=> F; rewrite mem_enum=> FK; apply/negP=> uF; move/negP: outside; apply.
  by apply/exists_inP; exists F.
have [z [u [Pz' [Qu [hi lo]]]]] :=
  choose_generic_face_spans (fun F => S F) sP Pz sQ Qu0.
have at_z : [set F in facetsOf K | z \in C F] = [set F in facetsOf K | z0 \in C F].
  apply/setP=> F; rewrite !inE -!in_facetsOfE; case hF: (F \in facetsOf K)=> //=.
  exact: same _ Pz' F hF.
have at_u : [set F in facetsOf K | u \in C F] = set0.
  apply/setP=> F; rewrite !inE -!in_facetsOfE; case hF: (F \in facetsOf K)=> //=.
  have FK : F \in enum (facetsOf K) by rewrite mem_enum.
  exact: negbTE (Qu F FK).
by move: (transport z u hi lo); rewrite at_z at_u cards0 /= odd_z.
Qed.

End GenericCover.

Lemma odd_covering_zero_dim {m : nat} {R : realFieldType}
    (normals : 'I_m -> 'cV[R]_0) (K : simplicialComplex [finType of 'I_m]) :
  existsSpecialPoint m 0 R normals K -> conesCoverSpace m 0 R normals K.
Proof.
move=> [z [_ hodd]] x.
have nz : [set F in facetsOf K | z \in coneOf m 0 R normals F] != set0.
  by apply/eqP=> E; move: hodd; rewrite E cards0.
move/set0Pn: nz => [F]; rewrite inE => /andP[FK zF]; exists F; split=> //.
have -> : x = z by apply/matrixP=> i j; case: (valP i); rewrite ltn0.
exact: zF.
Qed.

End PerturbedEndpoints.

Section RidgeLabels.

Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Variable T : finType.
Variable K : simplicialComplex T.
Variable F : simplex T.
Variable hit : pred (simplex T).

Lemma ridge_hit_card d :
  0 < d -> isAsc K -> dim K = d -> F \in facetsOf K ->
  #|[set G in [set G in ridgesOf K | hit G] | G \subset F]| =
  #|[set i in F | hit (F :\ i)]|.
Proof.
move=> d0 asc dimK /in_facetsOfP [FK sizeF].
have cardF : #|F| = d by rewrite -dimK.
pose labels := [set i in F | hit (F :\ i)].
have ridge_i i (iF : i \in F) : F :\ i \in ridgesOf K.
  apply/in_ridgesOfP; split; first exact: asc _ _ FK (subsetDl _ _).
  by rewrite /sdim -sizeF /sdim (cardsD1 i F) iF.
have -> : [set G in [set G in ridgesOf K | hit G] | G \subset F] =
          (fun i => F :\ i) @: labels.
  apply/setP=> G; rewrite inE inE; apply/idP/imsetP.
  - move=> /andP [/andP [/in_ridgesOfP [_ gdim] hitG] GF].
    have one : #|F :\: G| == 1.
      by rewrite cardsDS // cardF -/(sdim G) gdim dimK -{1}(prednK d0) subSnn.
    have /cards1P [i FDG] := one.
    have iFG : i \in F :\: G by rewrite FDG inE eqxx.
    have E : F :\ i = G.
      by rewrite -FDG setDDr setDv set0U (setIidPr GF).
    exists i; last by rewrite E.
    by rewrite inE E (setDP iFG).1 hitG.
  - move=> [i]; rewrite /labels inE => /andP [iF hit_i] ->.
    by rewrite ridge_i // hit_i subsetDl.
apply: card_in_imset => i j; rewrite /labels !inE => /andP [iF _] _ E.
apply/eqP; case ij: (i == j) => //.
have ijF : i \in F :\ j by rewrite in_setD1 ij iF.
by move: ijF; rewrite -E in_setD1 eqxx.
Qed.
End RidgeLabels.

Section CrossingParity.

Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

(* Counting modulo two turns the indicator of a finite set into a sum
   in the Boolean group. *)
Lemma odd_filtered_card (I : finType) (A : {set I}) (p : pred I) :
  odd #|[set i in A | p i]| = \big[addb/false]_(i in A) p i.
Proof.
rewrite -sum1_card (big_morph odd oddD (erefl (odd 0))).
rewrite (eq_bigl (fun i => (i \in A) && p i)); last by move=> i; rewrite inE.
by rewrite big_mkcondr; apply: eq_bigr => i _; case: (p i).
Qed.

(* A row is a facet and a column a ridge met at the crossing.
   Each column has even incidence.  The geometric calculation supplies
   the change of membership of each facet, including the degenerate ones. *)
Lemma crossing_parity (I J : finType) (facets : {set I}) (hit : {set J})
    (inc : J -> pred I) (before after : pred I) :
  (forall j, j \in hit -> ~~ odd #|[set i in facets | inc j i]|) ->
  (forall i, i \in facets ->
    before i (+) after i = odd #|[set j in hit | inc j i]|) ->
  odd #|[set i in facets | before i]| = odd #|[set i in facets | after i]|.
Proof.
move=> even_inc change.
have h : (\big[addb/false]_(i in facets) (before i (+) after i)) = false.
  transitivity (\big[addb/false]_(i in facets)
                 \big[addb/false]_(j in hit) inc j i).
    by apply: eq_bigr => i hi; rewrite change // odd_filtered_card.
  rewrite exchange_big; apply: big1 => j hj.
  by rewrite -odd_filtered_card; exact/negbTE/even_inc.
rewrite !odd_filtered_card big_split in h *.
by move: h; case: (\big[addb/false]_(i in facets) before i);
            case: (\big[addb/false]_(i in facets) after i).
Qed.

End CrossingParity.

Section SegmentTransport.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Local Notation C := (coneOf m d R normals).
Local Notation S F := (span (face_generators normals F)).
Hypotheses (asc : isAsc K) (dimK : dim K = d).
Hypothesis nz : normalsAreNonZero m d R normals.
Hypothesis even_inc : ridgesHaveEvenIncidence m K.
Hypothesis pointed : conesArePointed m d R normals K.

(* Count all ridge crossings on the segment.  A full-dimensional facet
   contributes its change of endpoint membership.  A deficient facet has
   no endpoint in its span and contributes zero or two crossed ridges. *)
Lemma segment_covering_parity (z u : 'cV[R]_d) :
  (0 < d)%N ->
  (forall F, (\dim (S F) < d)%N ->
    [ /\ z \notin S F, u \notin S F & u - z \notin S F]) ->
  (forall F, ((\dim (S F)).+1 < d)%N -> forall t, segment_point z u t \notin S F) ->
  odd #|[set F in facetsOf K | z \in C F]| =
  odd #|[set F in facetsOf K | u \in C F]|.
Proof.
move=> pos off thin.
pose hit F := segment_poly_hit z u (C F).
pose T := [set G in ridgesOf K | hit G].
apply: (@crossing_parity _ _ (facetsOf K) T (fun G F => G \subset F)).
- move=> G; rewrite /T inE => /andP [ridgeG _]; exact: even_inc G ridgeG.
- move=> F facetF.
  have /in_facetsOfP [FK cardF] := facetF; rewrite /sdim dimK in cardF.
  rewrite /T (ridge_hit_card _ pos asc dimK facetF).
  case: (ltnP (\dim (S F)) d) => [low|high].
  + have [zo uo dirF] := off F low.
    have zF : z \notin C F by apply/negP=> /coneOf_span sz; exact: (negP zo).
    have uF : u \notin C F by apply/negP=> /coneOf_span su; exact: (negP uo).
    rewrite (negbTE zF) (negbTE uF) /=; apply/esym/negbTE.
    apply: (@degenerate_segment_labels_even m d R normals K F z u dirF).
    * exact: segment_generic_off_thin_spans thin.
    * move=> x gx; apply: (@degenerate_facet_labels_even m d R normals K x asc gx F FK cardF).
      -- by rewrite pdim_coneOf.
      -- exact: pointed F facetF.
      -- by move=> i _; apply/eqP; apply: nz.
  + apply: (@full_facet_crossing m d R normals z u off thin F cardF).
    rewrite pdim_coneOf; congr (_.+1); apply/eqP; rewrite eqn_leq high andbT.
    exact: dim_cVn.
Qed.
End SegmentTransport.

End OddCoveringProof.

Section OddCoveringConclusion.

Context (m d : nat) (R : realFieldType).
Variable (normals : 'I_m -> 'cV[R]_d) (K : simplicialComplex [finType of 'I_m]).
Hypothesis Hasc : isAsc K.
Hypothesis Hdim : dim K = d.
Hypothesis Hnormals : normalsAreNonZero m d R normals.

Local Notation ridgesHaveEvenIncidence := (ridgesHaveEvenIncidence m K).
Local Notation conesArePointed := (conesArePointed m d R normals K).
Local Notation existsSpecialPoint := (existsSpecialPoint m d R normals K).
Local Notation conesCoverSpace := (conesCoverSpace m d R normals K).

Theorem odd_covering_theorem :
  ridgesHaveEvenIncidence -> conesArePointed -> existsSpecialPoint -> conesCoverSpace.
Proof.
move: Hdim Hnormals; case: d normals => [|n] ns dimK nz even_inc pointed.
- exact: OddCoveringProof.odd_covering_zero_dim.
- apply: OddCoveringProof.cover_by_generic_segments.
  + exact: OddCoveringProof.generic_facet_cell Hasc dimK.
  + move=> z u; exact: (@OddCoveringProof.segment_covering_parity m n.+1 R
                         ns K Hasc dimK nz even_inc pointed z u (ltn0Sn n)).
Qed.

End OddCoveringConclusion.
