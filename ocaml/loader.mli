exception Malformed of int64 * string

val load : string ->
  Uint63.t * (Uint63.t * (Extracted_checker.inequalities *
    (Extracted_checker.bVertices *
     ((Extracted_checker.bGraph * Extracted_checker.bFacets) *
      ((Extracted_checker.bGraph *
        (Uint63.t Native_array.t Native_array.t * Uint63.t Native_array.t Native_array.t)) *
       Extracted_checker.root)))))

(* The distance certificate: the source vertex and the distance of every
   vertex from it. *)
val load_distances : string -> Uint63.t * Uint63.t Native_array.t
