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


Section OddCoveringCriterion.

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

End OddCoveringCriterion.

(* Appendix B, in the notation of the paper. A cone of geometric rank k
   has polyhedral dimension k.+1 in Coq-Polyhedra.

   [generic_segment_to] fixes u and perturbs the special point without
   changing its covering facets. [finite_cone_crossings] enumerates the
   times when the affine segment meets a ridge cone.

   [degenerate_facet_two_ridges] is the lemma on non-full-dimensional
   cones. Its two ridges are labelled faces of the abstract complex.
   [covering_between_parameters] gives the constancy of S off the crossings.
   [covering_at_one_crossing] proves the symmetric-difference identity
   with the actual ridge set T at one time, including simultaneous hits.
   [parity_along_generic_segment] applies it in chronological order.

   [odd_covering_generic] is the paper theorem. [odd_covering_theorem]
   is its corollary for the finite union of closed cones. *)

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

End GenericSegments.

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

Section DegenerateRidges.

Local Open Scope polyh_scope.
Local Open Scope ring_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Local Notation C := (coneOf m d R normals).

(* Conical Carathéodory, in the single elimination step needed here. *)
Lemma conic_dependence_delete (F : {set 'I_m}) (x : 'cV[R]_d)
    (w r : 'I_m -> R) i :
  (forall j, j \in F -> 0 <= w j) ->
  x = \sum_(j in F) w j *: normals j ->
  \sum_(j in F) r j *: normals j = 0 ->
  i \in F -> 0 < r i ->
  exists2 k, k \in F & x \in C (F :\ k).
Proof.
move=> w0 xw rel iF ri.
pose pos := [pred j | (j \in F) && (0 < r j)].
pose ratio j := w j / r j.
have pi : pos i by rewrite /pos /= iF ri.
have [k pk min_k] := arg_minP ratio pi.
have /andP[kF rk] := pk.
have ratio0 : 0 <= ratio k := divr_ge0 (w0 k kF) (ltW rk).
exists k => //; apply: (@cone_delete_zero m d R normals F k
                          (fun j => w j - ratio k * r j) x kF).
- by rewrite /ratio mulfVK // ?subrr // gt_eqF.
- move=> j jF; rewrite subr_ge0; case: (ltrP 0 (r j)) => [rj|rj].
  + have pj : pos j by rewrite /pos /= jF rj.
    by move: (min_k j pj); rewrite /ratio ler_pdivl_mulr.
  + exact: le_trans (mulr_ge0_le0 ratio0 rj) (w0 _ jF).
- under eq_bigr do rewrite scalerBl -scalerA.
  by rewrite sumrB -scaler_sumr rel scaler0 subr0.
Qed.

Lemma dependent_cone_on_deletion (F : {set 'I_m}) x :
  ~~ free (face_generators normals F) -> x \in C F ->
  exists2 k, k \in F & x \in C (F :\ k).
Proof.
move=> dep /(coneOf_coefficientsP m d R normals F x) [w [w0 xw]].
case: (boolP [exists k in F, x \in C (F :\ k)]) => [/exists_inP // | none].
exfalso; move/negP: dep; apply; apply/freeP=> c rel j.
apply/eqP; case c0 : (c j == 0) => //.
pose i := @enum_val _ (mem F) j.
have iF : i \in F := enum_valP j.
pose r k := c (enum_rank_in iF k).
have ri : r i = c j by rewrite /r /i enum_valK_in.
have relF : \sum_(k in F) r k *: normals k = 0.
  rewrite big_enum_val /r; under eq_bigr do rewrite enum_valK_in -face_generatorsE.
  exact: rel.
have rpos (l : 'I_m -> R) : \sum_(k in F) l k *: normals k = 0 -> 0 < l i -> False.
  move=> l0 li.
  have [k kF hit] := conic_dependence_delete w0 xw l0 iF li.
  by move/negP: none; apply; apply/exists_inP; exists k.
case: (ltrP 0 (c j)) => [posj|negj].
- by exfalso; apply: (rpos r relF); rewrite ri.
- exfalso; apply: (rpos (fun k => - r k)).
  + under eq_bigr do rewrite scaleNr.
    by rewrite sumrN relF oppr0.
  + by rewrite oppr_gt0 ri lt_neqAle c0 negj.
Qed.

Variable K : simplicialComplex [finType of 'I_m].

Lemma degenerate_facet_two_ridges (F : {set 'I_m}) (x : 'cV[R]_d) :
  (0 < d)%N -> isAsc K -> dim K = d -> normalsAreNonZero m d R normals ->
  F \in facetsOf K -> (\pdim (C F) <= d)%N -> polyhedron.pointed (C F) ->
  isKGeneric m d R normals K d x -> x \in C F ->
  #|[set G in [set G in ridgesOf K | x \in C G] | G \subset F]| = 2%N.
Proof.
move=> d0 asc dimK nz facetF smallF pointedF gx xF.
have /in_facetsOfP [FK cardF] := facetF; rewrite /sdim dimK in cardF.
have dep : ~~ free (face_generators normals F).
  rewrite /free size_tuple; apply/eqP=> eqr.
  have eqd := etrans eqr cardF.
  by move: smallF; rewrite pdim_coneOf eqd ltnn.
have [j jF xG] := dependent_cone_on_deletion dep xF.
rewrite (ridge_hit_card _ d0 asc dimK facetF).
apply: (@degenerate_facet_labels_two m d R normals K x asc gx F j FK cardF
          jF xG smallF pointedF).
exact/eqP/nz.
Qed.

End DegenerateRidges.

Section GenericPointsAndSegments.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Local Notation V := 'cV[R]_d.
Local Notation C := (coneOf m d R normals).
Local Notation S F := (span (face_generators normals F)).
Local Notation Generic := (isKGeneric m d R normals K).

(* A generic point stays generic under sufficiently small perturbations. *)
Lemma generic_small_step k : small_step_stable (Generic k).
Proof.
pose faces := enum [pred F in K | (\pdim (C F) < k)%N].
have fs F : (F \in faces) = ((F \in K) && (\pdim (C F) < k)%N).
  by rewrite /faces mem_enum inE.
have s := @small_step_forall R d _ faces (fun F x => x \notin C F)
            (fun F _ => @small_step_outside_poly R d (C F)).
move=> x v gx.
have out : forall F, F \in faces -> x \notin C F.
  by move=> F; rewrite fs => /andP [FK lo]; apply: gx.
have [e [e0 he]] := s x v out.
exists e; split=> // t t0 te F FK lo; apply: (he t t0 te).
by rewrite fs FK lo.
Qed.

(* Finite avoidance in any prescribed neighborhood gives the density
   needed for the closed-cover corollary. *)
Lemma generic_in_cell (P : V -> Prop) x :
  small_step_stable P -> P x -> exists y, P y /\ Generic d.+1 y.
Proof.
move=> sP Px; pose faces := enum [pred F in K | (\dim (S F) < d)%N].
have low F (h : F \in faces) : (\dim (S F) < d)%N.
  by move: h; rewrite /faces mem_enum inE => /andP [_].
have [y [Py off]] := perturb_affine_subspaces (fun _ => 0) low sP Px.
exists y; split=> // F FK; rewrite pdim_coneOf ltnS => lo.
have memF : F \in faces by rewrite /faces mem_enum inE FK lo.
have h := off F memF; rewrite subr0 in h.
by apply/negP=> /coneOf_span xin; move/negP: h; apply.
Qed.

(* Appendix B's linear-path lemma. Keep u fixed, and move only the
   special point inside the region with the same covering facets. *)
Lemma generic_segment_to (asc : isAsc K) (dimK : dim K = d) z0 u :
  Generic d.+1 z0 -> Generic d.+1 u ->
  exists z,
    [ /\ Generic d.+1 z,
         [set F in facetsOf K | z \in C F] = [set F in facetsOf K | z0 \in C F],
         (forall F, F \in K -> (\dim (S F) < d)%N -> u - z \notin S F) &
         forall t : R, 0 <= t <= 1 -> Generic d (segment_point z u t)].
Proof.
move=> gz0 gu.
have [P [sP [Pz0 same]]] := generic_facet_cell asc dimK gz0.
pose J := [finType of (bool * {set 'I_m})%type].
pose U (j : J) := if j.1 then (S j.2 + <[u]>)%VS else S j.2.
pose o (j : J) : V := if j.1 then 0 else u.
pose js := enum [pred j : J | (j.2 \in K) &&
   (if j.1 then ((\dim (S j.2)).+1 < d)%N else (\dim (S j.2) < d)%N)].
have low j (hj : j \in js) : (\dim (U j) < d)%N.
  move: hj; rewrite /js mem_enum inE /U; case: j => [[] F] //= /andP [_ h] //.
  apply: leq_ltn_trans _ h; apply: leq_trans (dimv_add_leqif _ _) _.
  by rewrite dim_vline; case: (u != 0); rewrite ?addn1 ?addn0.
have [z [[Pz gz] off]] := perturb_affine_subspaces o low
    (small_step_and sP (@generic_small_step d.+1)) (conj Pz0 gz0).
exists z; split=> //.
- apply/setP=> F; rewrite !inE -!in_facetsOfE; case hF: (F \in facetsOf K) => //=.
  exact: same _ Pz F hF.
- move=> F FK hF.
  have hf : (false,F) \in js by rewrite /js mem_enum inE /= FK hF.
  by move: (off _ hf); rewrite /U /o /= -opprB memvN.
- move=> t _ F FK; rewrite pdim_coneOf => hF.
  case: (eqVneq t 1) => [-> | t1].
  + rewrite segment_point1; apply: gu FK _; rewrite pdim_coneOf ltnS.
    exact: ltnW hF.
  have hf : (true,F) \in js by rewrite /js mem_enum inE /= FK hF.
  have hz := off _ hf; rewrite /U /o /= subr0 in hz.
  by apply/negP=> /coneOf_span xin; exact: (negP (segment_avoids_low_span hz t1)).
Qed.

(* The statement in the paper concerns generic points. The existing
   public statement is its corollary for the finite union of closed cones. *)
Lemma cover_of_odd_generic :
  (forall u, Generic d.+1 u -> odd #|[set F in facetsOf K | u \in C F]|) ->
  conesCoverSpace m d R normals K.
Proof.
move=> all_odd x.
case: (boolP [exists F in facetsOf K, x \in C F]) => [/exists_inP [F FK xF] | outside].
  by exists F.
pose P y := forall F, F \in enum (facetsOf K) -> y \notin C F.
have sP : small_step_stable P.
  by apply: small_step_forall => F _; exact: small_step_outside_poly.
have Px : P x.
  move=> F; rewrite mem_enum=> FK; apply/negP=> xF; move/negP: outside; apply.
  by apply/exists_inP; exists F.
have [u [Pu gu]] := generic_in_cell sP Px.
have empty : [set F in facetsOf K | u \in C F] = set0.
  apply/setP=> F; rewrite !inE -!in_facetsOfE; case hF: (F \in facetsOf K) => //=.
  have FK : F \in enum (facetsOf K) by rewrite mem_enum.
  exact: negbTE (Pu F FK).
by move: (all_odd u gu); rewrite empty cards0.
Qed.

End GenericPointsAndSegments.

Section ConeCrossings.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {d : nat} {R : realFieldType}.
Local Notation V := 'cV[R]_d.

(* The list consists of intersections with the cones themselves. A line
   transverse to their spans can meet each of these cones at most once. *)
Lemma finite_cone_crossings (I : finType) (walls : {set I})
    (C : I -> 'poly[R]_d) (U : I -> {vspace V}) (z u : V) :
  (forall i x, x \in C i -> x \in U i) ->
  (forall i, i \in walls -> u - z \notin U i) ->
  exists events : seq R, forall t,
    (t \in events) = ((0 < t < 1) && [exists i in walls, segment_point z u t \in C i]).
Proof.
move=> contained transverse.
pose hit i := segment_poly_hit z u (C i).
pose ok i (t : R) := if hit i then segment_point z u t \in C i else t == 0.
have ex i : exists t, ok i t.
  rewrite /ok; case E: (hit i); last by exists 0; rewrite eqxx.
  by move/segment_poly_hitP: E => [t _ ht]; exists t.
pose time i := xchoose (ex i).
have timeP i : ok i (time i) by apply: xchooseP.
exists (undup [seq t <- [seq time i | i <- enum walls] | 0 < t < 1]) => t.
rewrite mem_undup mem_filter; apply/andP/andP=> [[t01 /mapP [i iw et]]|[t01 /exists_inP [i iw ht]]].
- move: iw; rewrite mem_enum => iw; split; first exact: t01.
  apply/exists_inP; exists i => //; rewrite et in t01 *.
  have := timeP i; rewrite /ok; case E: (hit i) => // /eqP ti0.
  by move: t01; rewrite ti0 ltxx.
- split=> //; apply/mapP; exists i; first by rewrite mem_enum.
  have hi : hit i.
    apply/segment_poly_hitP; exists t => //.
    by apply/andP; split; apply/ltW; case/andP: t01.
  have ti := timeP i; rewrite /ok hi in ti.
  exact: segment_subspace_hit_unique (transverse _ iw) (contained _ _ ht) (contained _ _ ti).
Qed.

End ConeCrossings.

Section SweepBreakpoints.

Local Open Scope ring_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {R : realFieldType}.

(* Sort the critical parameters and use the midpoints of successive ones
   as samples. Each successive pair of samples brackets a single parameter.
   If the list is empty, the same local lemma applies at any interior point. *)
Lemma sweep_crossings (events : seq R) (P : R -> bool) :
  (forall t, t \in events -> 0 < t < 1) ->
  (forall a b c, 0 <= a -> a < c -> c < b -> b <= 1 ->
    a \notin events -> b \notin events ->
    (forall t, t \in events -> a < t < b -> t = c) -> P a = P b) ->
  P 0 = P 1.
Proof.
move=> interior step.
have stop : 1 \notin events.
  by apply/negP=> /interior; rewrite ltxx andbF.
have sweep (s : seq R) l : path <%R l s -> 0 <= l < 1 -> l \notin events ->
    (forall t, t \in s -> t < 1) ->
    (forall t, t \in events -> l < t -> t \in s) -> P l = P 1.
  elim: s l => [|c s ih] l.
  - move=> _ /andP [l0 l1] lo _ cover.
    have [lm m1] := midf_lt l1; apply: (step _ _ _ l0 lm m1 (lexx _) lo stop).
    by move=> t te /andP [lt _]; move: (cover t te lt).
  - move=> /= /andP [lc cs] /andP [l0 l1] lo bound cover.
    have c1 : c < 1 by apply/bound/mem_head.
    case: s => [|v s] in ih cs bound cover *.
    + apply: (step _ _ _ l0 lc c1 (lexx _) lo stop) => t te /andP [lt _].
      by move: (cover t te lt); rewrite inE => /eqP.
    + move/andP: cs => [cv vs].
      pose m := (c + v) / 2.
      have [cm mv] : (c < m) * (m < v) by apply: midf_lt.
      have lm := lt_trans lc cm.
      have v1 : v < 1 by apply/bound; rewrite in_cons mem_head orbT.
      have m1 := lt_trans mv v1.
      have tail_ge t : t \in v :: s -> v <= t.
        rewrite in_cons => /orP [/eqP ->|ts]; first exact: lexx.
        apply/ltW; exact: (allP (order_path_min lt_trans vs) _ ts).
      have before_v t (tv : t < v) : t \in c :: v :: s -> t = c.
        rewrite in_cons => /orP [/eqP //|/tail_ge vt].
        by rewrite (le_gtF vt) in tv.
      have mo : m \notin events.
        apply/negP=> me; have mc := before_v m mv (cover _ me lm).
        by move: cm; rewrite mc ltxx.
      transitivity (P m).
      * apply: (step _ _ _ l0 lc cm (ltW m1) lo mo) => t te /andP [lt tm].
        exact: before_v t (lt_trans tm mv) (cover _ te lt).
      * apply: (ih m).
        -- by apply/andP; split.
        -- by rewrite (le_trans l0 (ltW lm)) m1.
        -- exact: mo.
        -- by move=> t ht; apply/bound; rewrite in_cons ht orbT.
        -- move=> t te mt; have := cover _ te (lt_trans lm mt).
           rewrite in_cons => /orP [/eqP tc|//].
           by move: mt; rewrite tc (lt_gtF cm).
pose s := sort <=%R (undup events).
have mems t : (t \in s) = (t \in events) by rewrite /s mem_sort mem_undup.
apply: (sweep s 0).
- rewrite (path_sortedE lt_trans); apply/andP; split.
  + by apply/allP=> t; rewrite mems=> /interior /andP [].
  + by rewrite /s sort_lt_sorted undup_uniq.
- by rewrite lexx ltr01.
- by apply/negP=> /interior; rewrite ltxx.
- by move=> t; rewrite mems => /interior /andP [].
- by move=> t ht _; rewrite mems.
Qed.

End SweepBreakpoints.

Section LocalConeBoundary.
Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

(* Along a ray leaving a polyhedral cone, the first vanishing coefficient
   is the smallest positive ratio.  Starting on its boundary is permitted
   when every initially vanishing coefficient points inward. *)
Lemma affine_first_exit {R : realFieldType} {I : finType} (A B : I -> R) j :
  (forall i, 0 <= A i) -> (forall i, A i = 0 -> 0 <= B i) -> A j + B j < 0 ->
  exists a k, [ /\ 0 < a < 1, (forall i, 0 <= A i + a * B i) & A k + a * B k = 0].
Proof.
move=> A0 inward out.
pose neg : pred I := fun i => B i < 0.
pose ratio i := A i / -B i.
have lowj : B j <= A j + B j by rewrite ler_addr.
have nj : neg j := le_lt_trans lowj out.
have [k nk min_k] := arg_minP ratio nj.
have nk0 : B k < 0 := nk.
have nk' : 0 < -B k by rewrite oppr_gt0.
have ak0 : 0 < A k.
  rewrite lt_neqAle (A0 k) andbT eq_sym; apply/eqP=> az.
  by move: (inward k az); rewrite leNgt nk0.
have rk0 : 0 < ratio k := divr_gt0 ak0 nk'.
have rj1 : ratio j < 1.
  have nj0 : 0 < -B j by rewrite oppr_gt0.
  by rewrite /ratio ltr_pdivr_mulr // mul1r -subr_lt0 opprK.
exists (ratio k), k; split.
- by rewrite rk0 (le_lt_trans (min_k _ nj) rj1).
- move=> i; case: (ltrP (B i) 0) => [bi|bi]; last exact: addr_ge0 (A0 i) (mulr_ge0 (ltW rk0) bi).
  have h := min_k i bi; move: h.
  by rewrite [in ratio i]/ratio ler_pdivl_mulr ?oppr_gt0 // mulrN -subr_ge0 opprK.
- apply/eqP; rewrite addr_eq0 -mulrN; exact/eqP/esym/mulfVK/lt0r_neq0.
Qed.

Lemma affine_between {R : realFieldType} (r s q : R) :
  r != s -> 0 < q < 1 ->
  (r < r + q * (s-r) < s) || (s < r + q * (s-r) < r).
Proof.
move=> ne /andP[q0 q1]; case: (ltrgtP r s) => [rs|sr|e]; last by rewrite e eqxx in ne.
- apply/orP; left; have pos : 0 < s-r by rewrite subr_gt0.
  by rewrite ltr_addl -ltr_subr_addl pmulr_lgt0 // gtr_pmull // q0 q1.
- apply/orP; right; have neg : s-r < 0 by rewrite subr_lt0.
  by rewrite -ltr_subl_addl gtr_addl ltr_nmull // nmulr_llt0 // q0 q1.
Qed.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Local Notation C := (coneOf m d R normals).
Local Notation S F := (span (face_generators normals F)).
Local Notation c := (face_coord normals).
Local Notation Generic := (isKGeneric m d R normals K).
Hypothesis asc : isAsc K.
Variables z u : 'cV[R]_d.
Local Notation p := (segment_point z u).

Lemma full_facet_at_ridge_crossing (F : {set 'I_m}) (l t h : R) :
  F \in K -> #|F| = d -> \pdim (C F) = d.+1 -> l < t < h ->
  Generic d.+1 (p l) -> Generic d.+1 (p h) -> Generic d (p t) ->
  (forall G, G \in K -> (\dim (S G) < d)%N -> u - z \notin S G) ->
  (forall i s, i \in F -> l < s < h -> p s \in C (F :\ i) -> s = t) ->
  #|[set i in F | p t \in C (F :\ i)]| = ((p l \in C F) (+) (p h \in C F)) :> nat.
Proof.
move=> FK sizeF fullF /andP[lt th] gl gh gt transverse isolated.
have spanF x : x \in S F by rewrite full_face_span // memvf.
have small i (iF : i \in F) : (\dim (S (F :\ i)) < d)%N.
  by move: (dim_span_delete normals iF); rewrite sizeF.
have ridgeK i (iF : i \in F) : F :\ i \in K := @asc _ _ FK (subD1set _ _).
have on_span i x (iF : i \in F) : c F i x = 0 -> x \in S (F :\ i).
  move=> zero; apply: span_of_zero_coords (spanF x) _ => j jF.
  by rewrite in_setD1 jF andbT negbK => /eqP ->.
have coords x : reflect (forall i, i \in F -> 0 <= c F i x) (x \in C F).
  rewrite in_full_faceE //; apply: (iffP forallP).
  - by move=> pos i iF; move: (pos (enum_rank_in iF i)); rewrite enum_rankK_in.
  - by move=> pos j; apply: pos; exact: enum_valP.
have strict x (gx : Generic d.+1 x) (xin : x \in C F) i (iF : i \in F) :
    0 < c F i x.
  rewrite lt_neqAle (elimT (coords x) xin i iF) andbT eq_sym; apply/eqP=> zero.
  have hit : x \in C (F :\ i) by apply/(in_deleted_faceP x sizeF fullF iF).
  have rankD : (\pdim (C (F :\ i)) < d.+1)%N by rewrite pdim_coneOf ltnS; apply: small.
  exact: (negP (gx _ (ridgeK i iF) rankD) hit).
have transfer r s : l <= r <= h -> l <= s <= h -> (r = t \/ s = t) -> r != s ->
  p r \in C F -> (forall i, i \in F -> c F i (p r) = 0 -> 0 <= c F i (p s)) ->
  p s \in C F.
  move=> /andP[lr rh] /andP[ls sh] cut rs inside inward.
  case at_s: (p s \in C F) => //; exfalso.
  pose e := @enum_val _ (mem F).
  pose A (i : 'I_#|F|) := c F (e i) (p r).
  pose B (i : 'I_#|F|) := c F (e i) (p s) - A i.
  have A0 i : 0 <= A i := elimT (coords _) inside _ (enum_valP i).
  have B0 i : A i = 0 -> 0 <= B i.
    by move=> zi; rewrite /B zi subr0; apply: inward (enum_valP i) zi.
  have /forallPn[j neg] : ~~ [forall i : 'I_#|F|, 0 <= c F (e i) (p s)].
    by rewrite -in_full_faceE // at_s.
  have out : A j + B j < 0 by rewrite /B addrC subrK ltNge.
  have [q [k [q01 pos zk]]] := affine_first_exit A0 B0 out.
  pose v := r + q * (s-r).
  have E i : c F (e i) (p v) = A i + q * B i.
    rewrite /v /B /A !face_coord_segment mulrDl opprD addrACA subrr add0r.
    by rewrite -mulrBl mulrA addrA.
  have at_v : p v \in C F.
    by rewrite in_full_faceE //; apply/forallP=> i; rewrite -/(e i) E.
  have hit : p v \in C (F :\ e k).
    by apply/(in_deleted_faceP _ sizeF fullF (enum_valP k)); split=> //; rewrite E.
  have inner a b (la : l <= a) (bh : b <= h) :
      a < v < b -> (a = t \/ b = t) -> False.
    move=> /andP[av vb] at_cut.
    have bounds : l < v < h by rewrite (le_lt_trans la av) (lt_le_trans vb bh).
    have vt := isolated (e k) v (enum_valP k) bounds hit.
    by case: at_cut => eq; [move: av | move: vb]; rewrite eq vt ltxx.
  move/orP: (affine_between rs q01) => [rv|sv].
  - exact: inner _ _ lr sh rv cut.
  - apply: (inner _ _ ls rh sv); by case: cut; [right | left].
have il : l <= l <= h by rewrite lexx (ltW (lt_trans lt th)).
have itv : l <= t <= h by rewrite (ltW lt) (ltW th).
have ih : l <= h <= h by rewrite lexx (ltW (lt_trans lt th)).
pose hits := [set i in F | p t \in C (F :\ i)].
case mid : (p t \in C F); last first.
- have outside r (ir : l <= r <= h) (rt : r != t) (gr : Generic d.+1 (p r)) :
    p r \notin C F.
    apply/negP=> xin.
    have ht : p t \in C F.
      apply: (transfer r t ir itv (or_intror erefl) rt xin)=> i iF zi.
      by move: (strict _ gr xin i iF); rewrite zi ltxx.
    by rewrite mid in ht.
  have empty : hits = set0.
    apply/setP=> k; rewrite /hits !inE; apply/negP=> /andP[_ xD].
    by move: (poly_leP (coneOfS m d R normals _ _ (subD1set F k)) _ xD); rewrite mid.
  by rewrite -/hits empty cards0 (negbTE (outside l il (negbT (lt_eqF lt)) gl))
             (negbTE (outside h ih (negbT (gt_eqF th)) gh)).
have nonneg := elimT (coords _) mid.
have hitE i (iF : i \in F) : (p t \in C (F :\ i)) = (c F i (p t) == 0).
  by apply/(in_deleted_faceP _ sizeF fullF iF)/eqP => [[_ ->]|->].
case: (eqVneq hits set0) => [empty|/set0Pn [j jhit]].
- have inside s (is_ : l <= s <= h) (ts : t != s) : p s \in C F.
    apply: (transfer t s itv is_ (or_introl erefl) ts mid)=> i iF zi.
    have : i \in hits by rewrite /hits inE iF hitE // zi eqxx.
    by rewrite empty inE.
  by rewrite -/hits empty cards0 (inside l il (negbT (gt_eqF lt))) (inside h ih (negbT (lt_eqF th))).
- move: jhit; rewrite /hits inE => /andP[jF jhit].
  have zj : c F j (p t) = 0 by apply/eqP; rewrite -hitE.
  have unique i (iF : i \in F) (zi : c F i (p t) = 0) : i = j.
    apply: (@generic_no_double_zero m d R normals K (p t) asc gt F
          (fun k => c F k (p t)) FK sizeF nonneg _ i j iF jF zi zj).
    exact: face_coord_expand (spanF _).
  have singleton : hits = [set j].
    apply/setP=> i; rewrite /hits !inE; apply/andP/eqP.
    + by move=> [iF]; rewrite hitE // => /eqP; apply: unique.
    + by move=> ->.
  have side s (hs : l <= s <= h) (ts : t != s) :
      (p s \in C F) = (0 <= c F j (p s)).
    apply/(coords _)/idP=> [hF|good]; first exact: hF j jF.
    apply/(coords _); apply: (transfer t s itv hs (or_introl erefl) ts mid) => i iF zi.
    by rewrite (unique i iF zi).
  pose slope := c F j u - c F j z.
  have slopeE : c F j (u - z) = slope.
    rewrite /slope /face_coord; case: {-}_ / idP => [ok|no]; first by rewrite linearB.
    by rewrite subrr.
  have bn : slope != 0.
    apply/eqP=> bz; have zi : c F j (u-z) = 0 by rewrite slopeE.
    exact: (negP (transverse _ (ridgeK j jF) (small j jF)) (on_span j _ jF zi)).
  have form s : c F j (p s) = (s-t) * slope.
    by move: zj; rewrite !face_coord_segment -/slope mulrBl => /eqP; rewrite addr_eq0 => /eqP ->; rewrite addrC.
  rewrite -/hits singleton cards1 (side l il (negbT (gt_eqF lt))) (side h ih (negbT (lt_eqF th))) !form.
  case: (ltrgt0P slope) => [bp|bm|bz]; last by rewrite bz eqxx in bn.
  + by rewrite !pmulr_lge0 // !subr_ge0 (lt_geF lt) (ltW th).
  + by rewrite !nmulr_lge0 // !subr_le0 (lt_geF th) (ltW lt).
Qed.
End LocalConeBoundary.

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

End CrossingParity.

Section LocalCrossingIncidences.

Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.
Local Open Scope nat_scope.
Local Close Scope fset_scope.

Variables (I J : finType) (A : {set I}) (T : {set J}).
Variables (full before after : pred I) (inc : J -> pred I).

Let SB := [set F in A | before F].
Let SA := [set F in A | after F].
Let row F := [set G in T | inc G F].
Let column G := [set F in A | full F && inc G F].

Hypothesis full_change : forall F, F \in A -> full F ->
  #|row F| = (before F (+) after F : nat).
Hypothesis deficient_change : forall F, F \in A -> ~~ full F ->
  [/\ ~~ before F, ~~ after F & even #|row F|].

Lemma crossing_changedE F : (F \in (SB :\: SA) :|: (SA :\: SB)) =
                  ((F \in A) && (before F (+) after F)).
Proof. by rewrite /SB /SA !inE; case: (F \in A); case: (before F); case: (after F). Qed.

(* The symmetric difference is the union appearing in Appendix B. *)
Lemma crossing_symmetric_difference :
  (SB :\: SA) :|: (SA :\: SB) = \bigcup_(G in T) column G.
Proof.
apply/setP=> F; rewrite crossing_changedE; apply/andP/bigcupP.
- move=> [FA change]; have fF : full F.
    case eF: (full F) => //; have [b a _] := deficient_change FA (negbT eF).
    by move: change; rewrite (negbTE b) (negbTE a).
  have row1 : #|row F| == 1 by rewrite full_change // change.
  have /cards1P [G single] := row1.
  have hG : G \in row F by rewrite single inE eqxx.
  move: hG; rewrite /row inE => /andP[GT GF].
  by exists G => //; rewrite /column inE FA fF GF.
- move=> [G GT]; rewrite /column inE => /andP[FA /andP[fF GF]].
  split=> //; have gin : G \in row F by rewrite /row inE GT GF.
  have bigger : (0 < #|row F|)%N by apply/card_gt0P; exists G.
  by move: bigger; rewrite full_change //; case: (before F (+) after F).
Qed.

Lemma crossing_union_disjoint G H : G \in T -> H \in T -> G != H ->
  [disjoint column G & column H].
Proof.
move=> GT HT GH; apply/pred0Pn=> -[F]; rewrite inE /column !inE.
move=> /andP[/andP[FA /andP[fF GF]] /andP[_ /andP[_ HF]]].
have Gmem : G \in row F by rewrite /row inE GT GF.
have Hmem : H \in row F by rewrite /row inE HT HF.
have subset2 : [set G; H] \subset row F.
  by rewrite subUset !sub1set Gmem Hmem.
have := subset_leq_card subset2; rewrite cards2 GH full_change //.
by case: (before F (+) after F).
Qed.

Hypothesis even_incidence : forall G, G \in T -> even #|[set F in A | inc G F]|.

(* Each full-dimensional facet in the union contributes one incidence.
   The deficient facets each contribute an even number.  Counting by ridge
   then gives the parity before and after the crossing. *)
Lemma crossing_same_parity : odd #|SB| = odd #|SA|.
Proof.
pose deficient := [set F in A | ~~ full F].
pose other G := [set F in deficient | inc G F].
have card_union : #|\bigcup_(G in T) column G| = \sum_(G in T) #|column G|.
  rewrite [\bigcup_(_ in T) _]big_enum_val [RHS]big_enum_val -sum1_card.
  rewrite partition_disjoint_bigcup.
  - by apply: eq_bigr => G _; rewrite sum1_card.
  - move=> g h gh; apply: crossing_union_disjoint; try exact: enum_valP.
    by rewrite (inj_eq enum_val_inj).
have column_parity G (GT : G \in T) : odd #|column G| = odd #|other G|.
  pose allG := [set F in A | inc G F].
  pose fullset := [set F | full F].
  have e1 : allG :&: fullset = column G.
    by apply/setP=> F; rewrite /allG /fullset /column !inE andbA (andbAC _ (inc G F)).
  have e2 : allG :\: fullset = other G.
    by apply/setP=> F; rewrite /allG /fullset /other /deficient !inE andbA (andbC _ (F \in A)).
  have e : odd (#|column G| + #|other G|) = false.
    by rewrite -e1 -e2 cardsID; exact: negbTE (even_incidence GT).
  by move: e; rewrite oddD; case: (odd #|column G|); case: (odd #|other G|).
have parity : odd #|(SB :\: SA) :|: (SA :\: SB)| = false.
  rewrite crossing_symmetric_difference card_union (big_morph odd oddD (erefl (odd 0))).
  under eq_bigr => G GT do rewrite (column_parity G GT) /other odd_filtered_card.
  rewrite exchange_big; apply: big1 => F.
  rewrite /deficient inE => /andP[FA fF]; rewrite -odd_filtered_card.
  by have [_ _ e] := deficient_change FA fF; exact: negbTE e.
have sym : (SB :\: SA) :|: (SA :\: SB) = [set F in A | before F (+) after F].
  by apply/setP=> F; rewrite crossing_changedE inE.
move: parity; rewrite sym /SB /SA !odd_filtered_card big_split.
by case: (\big[addb/false]_(F in A) before F); case: (\big[addb/false]_(F in A) after F).
Qed.

Lemma single_crossing_count :
  ((SB :\: SA) :|: (SA :\: SB) = \bigcup_(G in T) column G) /\
  odd #|SB| = odd #|SA|.
Proof. by split; [exact: crossing_symmetric_difference | exact: crossing_same_parity]. Qed.

End LocalCrossingIncidences.

Section CrossingAtOnePoint.

Local Open Scope ring_scope.
Local Close Scope fset_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Local Notation C := (coneOf m d R normals).
Local Notation S F := (span (face_generators normals F)).
Local Notation Generic := (isKGeneric m d R normals K).

(* S(t) and T(t) are the sets of labelled facets and ridges in Appendix B. *)
Definition covering_facets (x : 'cV[R]_d) := [set F in facetsOf K | x \in C F].
Definition crossing_ridges (x : 'cV[R]_d) := [set G in ridgesOf K | x \in C G].

Hypotheses (asc : isAsc K) (dimK : dim K = d) (d0 : (0 < d)%N).
Hypothesis nz : normalsAreNonZero m d R normals.
Hypothesis even_inc : ridgesHaveEvenIncidence m K.
Hypothesis pointed : conesArePointed m d R normals K.
Variables z u : 'cV[R]_d.
Local Notation path := (segment_point z u).
Hypothesis transverse : forall F, F \in K -> (\dim (S F) < d)%N -> u - z \notin S F.

(* Appendix B, symmetric-difference identity. Several labelled ridges can
   be crossed simultaneously at the single parameter t. *)
Lemma covering_at_one_crossing l h t :
  Generic d.+1 (path l) -> Generic d.+1 (path h) -> Generic d (path t) ->
  l < t < h ->
  (forall s, l < s < h -> forall G, G \in ridgesOf K -> path s \in C G -> s = t) ->
  let A := covering_facets (path l) in
  let B := covering_facets (path h) in
  ((A :\: B) :|: (B :\: A) =
      \bigcup_(G in crossing_ridges (path t))
        [set F in facetsOf K | (\pdim (C F) == d.+1) && (G \subset F)]) /\
  odd #|A| = odd #|B|.
Proof.
move=> gl gh gt lth only /=.
apply: single_crossing_count.
- move=> F facetF /eqP fullF.
  have /in_facetsOfP [FK cardF] := facetF; rewrite /sdim dimK in cardF.
  rewrite /crossing_ridges (ridge_hit_card _ d0 asc dimK facetF).
  apply: (full_facet_at_ridge_crossing asc FK cardF fullF lth gl gh gt transverse).
  move=> i s iF sh hit; apply: (only s sh _ _ hit).
  apply/in_ridgesOfP; split; first exact: (@asc _ _ FK (subD1set _ _)).
  by rewrite /sdim dimK -cardF (cardsD1 i F) iF.
- move=> F facetF nfull.
  have /in_facetsOfP [FK _] := facetF.
  have small : (\pdim (C F) < d.+1)%N by rewrite ltn_neqAle nfull adim_leSn.
  split; [exact: gl _ FK small | exact: gh _ FK small | ].
  case hx: (path t \in C F).
  + by rewrite /crossing_ridges
      (degenerate_facet_two_ridges d0 asc dimK nz facetF small (@pointed F facetF) gt hx).
  + have empty : [set G in crossing_ridges (path t) | G \subset F] = set0.
      apply/setP=> G; rewrite in_set0 inE; apply/negP=> /andP [hr sub].
      move: hr; rewrite /crossing_ridges inE => /andP [_ xG].
      by move: (poly_leP (coneOfS m d R normals _ _ sub) _ xG); rewrite hx.
    by rewrite empty cards0.
- move=> G; rewrite /crossing_ridges inE => /andP [ridgeG _].
  exact: (@even_inc G ridgeG).
Qed.

End CrossingAtOnePoint.

Section BetweenParameters.
Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Local Notation C := (coneOf m d R normals).
Local Notation S F := (span (face_generators normals F)).
Local Notation Generic := (isKGeneric m d R normals K).
Hypotheses (asc : isAsc K) (dimK : dim K = d).
Variables z u : 'cV[R]_d.
Local Notation p := (segment_point z u).

Lemma covering_between_parameters (a b : R) :
  0 <= a -> a < b -> b <= 1 ->
  Generic d.+1 (p a) -> Generic d.+1 (p b) ->
  (forall t, 0 <= t <= 1 -> Generic d (p t)) ->
  (forall G, G \in K -> (\dim (S G) < d)%N -> u - z \notin S G) ->
  (forall t, a < t < b -> forall G, G \in ridgesOf K -> p t \notin C G) ->
  [set F in facetsOf K | p a \in C F] = [set F in facetsOf K | p b \in C F].
Proof.
move=> a0 ab b1 ga gb thin transverse no_ridge.
pose t := (a + b) / 2.
have [at_ tb] : (a < t) * (t < b) := midf_lt ab.
have atb : a < t < b by rewrite at_ tb.
have gt : Generic d (p t) by apply: thin; rewrite (le_trans a0 (ltW at_)) (le_trans (ltW tb) b1).
apply/setP=> F; rewrite !inE -!in_facetsOfE; case facetF: (F \in facetsOf K) => //=.
have /in_facetsOfP [FK sizeF] := facetF; rewrite /sdim dimK in sizeF.
case: (ltnP (\pdim (C F)) d.+1) => [small|big].
  by rewrite (negbTE (ga F FK small)) (negbTE (gb F FK small)).
have fullF : \pdim (C F) = d.+1 by apply/eqP; rewrite eqn_leq big adim_leSn.
have no_hit i s (iF : i \in F) (asb : a < s < b) : p s \notin C (F :\ i).
  apply: (no_ridge s asb (F :\ i)); apply/in_ridgesOfP; split; first exact: (@asc _ _ FK (subD1set _ _)).
  by rewrite /sdim dimK -sizeF (cardsD1 i F) iF.
have isolated i s (iF : i \in F) (asb : a < s < b) : p s \in C (F :\ i) -> s = t.
  by move=> hit; exfalso; exact: (negP (no_hit i s iF asb) hit).
have empty : [set i in F | p t \in C (F :\ i)] = set0.
  apply/setP=> i; rewrite !inE; apply/negP=> /andP[iF hit]; exact: (negP (no_hit i t iF atb) hit).
have change := full_facet_at_ridge_crossing asc FK sizeF fullF atb ga gb gt transverse isolated.
by move: change; rewrite empty cards0; case: (p a \in C F); case: (p b \in C F).
Qed.
End BetweenParameters.

Section RidgeEvents.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Local Notation C := (coneOf m d R normals).
Local Notation Generic := (isKGeneric m d R normals K).

(* At a (d-1)-generic point, belonging to a deficient cone is precisely
   belonging to a ridge cone. A deficient facet reduces to a ridge by the
   conical Carathéodory elimination. *)
Lemma non_generic_ridge_event (x : 'cV[R]_d) :
  (0 < d)%N -> isAsc K -> dim K = d -> Generic d x ->
  [exists F in K, ((\pdim (C F) < d.+1)%N && (x \in C F))] =
  [exists G in ridgesOf K, x \in C G].
Proof.
move=> d0 asc dimK gx; apply/exists_inP/exists_inP.
- move=> [F FK /andP [small xF]].
  have card_le : (#|F| <= d)%N by rewrite -dimK; exact: dim_is_geq FK.
  case: (eqVneq #|F| d) => [cardF|less].
  + have dep : ~~ free (face_generators normals F).
      rewrite /free size_tuple; apply/eqP=> eqr.
      by move: small; rewrite pdim_coneOf eqr cardF ltnn.
    have [i iF xi] := dependent_cone_on_deletion dep xF.
    exists (F :\ i) => //; apply/in_ridgesOfP; split.
    * exact: asc _ _ FK (subD1set F i).
    * by rewrite /sdim dimK -cardF (cardsD1 i F) iF.
  + have ltF : (#|F| < d)%N by rewrite ltn_neqAle less card_le.
    have rank_high : (d <= \pdim (C F))%N.
      case: (ltnP (\pdim (C F)) d) => [too_small|//].
      by move: (gx F FK too_small); rewrite xF.
    have low_card : (d <= #|F|.+1)%N := leq_trans rank_high (pdim_coneOf_le normals F).
    have sizeF : #|F|.+1 = d by apply/eqP; rewrite eqn_leq ltF low_card.
    exists F => //; apply/in_ridgesOfP; split=> //; by rewrite dimK -sizeF.
- move=> [G /in_ridgesOfP [GK cardG] xG]; exists G => //; rewrite xG andbT.
  apply: leq_ltn_trans (pdim_coneOf_le normals G) _.
  by rewrite -/(sdim G) cardG dimK (prednK d0).
Qed.

End RidgeEvents.

Section SweepConeCrossings.

Local Open Scope ring_scope.
Local Open Scope polyh_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Hypotheses (asc : isAsc K) (dimK : dim K = d) (d0 : (0 < d)%N).
Local Notation S F := (span (face_generators normals F)).
Local Notation C := (coneOf m d R normals).
Local Notation Generic := (isKGeneric m d R normals K).

(* Between the actual breakpoints the samples are d-generic. Group all
   simultaneous ridge hits into one application of the crossing formula. *)
Lemma sweep_cone_crossings (z u : 'cV[R]_d) (P : R -> bool) :
  Generic d.+1 z -> Generic d.+1 u ->
  (forall t, 0 <= t <= 1 -> Generic d (segment_point z u t)) ->
  (forall G, G \in K -> (\dim (S G) < d)%N -> u - z \notin S G) ->
  (forall l h c, Generic d.+1 (segment_point z u l) ->
    Generic d.+1 (segment_point z u h) -> Generic d (segment_point z u c) ->
    l < c < h ->
    (forall s, l < s < h -> forall G, G \in ridgesOf K ->
       segment_point z u s \in C G -> s = c) ->
    0 <= l -> h <= 1 -> P l = P h) -> P 0 = P 1.
Proof.
move=> gz gu thin transverse local_step.
have dirG G (ridgeG : G \in ridgesOf K) : u - z \notin S G.
  have /in_ridgesOfP [GK cardG] := ridgeG; apply: transverse GK _.
  rewrite -ltnS -pdim_coneOf.
  apply: leq_ltn_trans (pdim_coneOf_le normals G) _.
  by rewrite -/(sdim G) cardG dimK (prednK d0).
have [events times] :=
  @finite_cone_crossings d R _ (ridgesOf K) C (fun G => S G) z u
    (fun G x => @coneOf_span m d R normals G x) dirG.
have generic_sample t : 0 <= t <= 1 -> t \notin events ->
    Generic d.+1 (segment_point z u t).
  move=> t01 not_event; have /andP [t0 t1] := t01.
  case: (eqVneq t 0) => [->|tn0]; first by rewrite segment_point0.
  case: (eqVneq t 1) => [->|tn1]; first by rewrite segment_point1.
  have interior_t : 0 < t < 1 by rewrite !lt_neqAle [0 == t]eq_sym tn0 tn1 t0 t1.
  move: not_event; rewrite times interior_t /= -(non_generic_ridge_event d0 asc dimK (thin t t01)).
  move=> /negP no_hit G GK low; apply/negP=> xG; apply: no_hit.
  by apply/exists_inP; exists G => //; rewrite low xG.
apply: (sweep_crossings (events := events)).
- by move=> t; rewrite times => /andP [].
- move=> l h c l0 lc ch h1 lo ho one.
  have lh := lt_trans lc ch.
  apply: (local_step l h c).
  + apply: generic_sample lo; by rewrite l0 (le_trans (ltW lh) h1).
  + apply: generic_sample ho; by rewrite h1 (le_trans l0 (ltW lh)).
  + apply: thin; by rewrite (le_trans l0 (ltW lc)) (le_trans (ltW ch) h1).
  + by rewrite lc ch.
  + move=> t /andP [lt th] G ridgeG tG.
    apply: one; last by rewrite lt th.
    rewrite times (le_lt_trans l0 lt) (lt_le_trans th h1) /=.
    by apply/exists_inP; exists G.
  + exact: l0.
  + exact: h1.
Qed.

End SweepConeCrossings.

Section ParityAlongSegment.

Local Open Scope ring_scope.
Local Set Implicit Arguments.
Local Unset Strict Implicit.
Local Unset Printing Implicit Defensive.

Context {m d : nat} {R : realFieldType} (normals : 'I_m -> 'cV[R]_d).
Variable K : simplicialComplex [finType of 'I_m].
Local Notation C := (coneOf m d R normals).
Local Notation S F := (span (face_generators normals F)).
Local Notation Generic := (isKGeneric m d R normals K).
Local Notation covered := (covering_facets normals K).

Lemma parity_along_generic_segment (asc : isAsc K) (dimK : dim K = d)
    (d0 : (0 < d)%N) (nz : normalsAreNonZero m d R normals)
    (even_inc : ridgesHaveEvenIncidence m K) (pointed : conesArePointed m d R normals K)
    (z u : 'cV[R]_d) :
  Generic d.+1 z -> Generic d.+1 u ->
  (forall t, 0 <= t <= 1 -> Generic d (segment_point z u t)) ->
  (forall G, G \in K -> (\dim (S G) < d)%N -> u - z \notin S G) ->
  odd #|covered z| = odd #|covered u|.
Proof.
move=> gz gu thin dir; pose p := segment_point z u.
pose P t := odd #|covered (p t)|.
suffices eq01 : P 0 = P 1 by move: eq01; rewrite /P /p segment_point0 segment_point1.
apply: (@sweep_cone_crossings m d R normals K asc dimK d0 z u P gz gu thin dir).
move=> l h t gl gh gt /andP [lt th] only l0 h1.
have lth : l < t < h by rewrite lt th.
case: (boolP [exists G in ridgesOf K, p t \in C G]) => [hit | no_hit].
- exact: (covering_at_one_crossing asc dimK d0 nz even_inc pointed dir gl gh gt lth only).2.
- have same : covered (p l) = covered (p h).
    apply: (@covering_between_parameters m d R normals K asc dimK z u l h l0
              (lt_trans lt th) h1 gl gh thin dir).
    move=> s sh G ridgeG; apply/negP=> sG.
    move/negP: no_hit; apply; apply/exists_inP; exists G => //.
    by rewrite -(only s sh G ridgeG sG).
  by rewrite /P same.
Qed.

End ParityAlongSegment.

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

(* The odd-covering theorem as stated in the paper. *)
Theorem odd_covering_generic :
  ridgesHaveEvenIncidence -> conesArePointed -> existsSpecialPoint ->
  forall u, isKGeneric m d R normals K d.+1 u ->
    odd #|[set F in facetsOf K | u \in coneOf m d R normals F]|.
Proof.
move=> even_inc pointed [z0 [gz0 odd_z0]] u gu.
case: (posnP d) => [dz | d0].
- have uz : u = z0.
    apply/matrixP=> i j; exfalso.
    have dp := leq_ltn_trans (leq0n _) (ltn_ord i).
    by rewrite dz in dp.
  by rewrite uz.
- have [z [gz same dir thin]] := OddCoveringProof.generic_segment_to Hasc Hdim gz0 gu.
  have parity := OddCoveringProof.parity_along_generic_segment Hasc Hdim d0
                   Hnormals even_inc pointed gz gu thin dir.
  by move: parity; rewrite /OddCoveringProof.covering_facets same odd_z0 => <-.
Qed.

Theorem odd_covering_theorem :
  ridgesHaveEvenIncidence -> conesArePointed -> existsSpecialPoint -> conesCoverSpace.
Proof.
move=> even_inc pointed special.
apply: OddCoveringProof.cover_of_odd_generic.
exact: odd_covering_generic even_inc pointed special.
Qed.

End OddCoveringConclusion.
