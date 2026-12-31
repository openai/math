module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Beam
public import OAI.NumberTheory.Langlands.DG.PostH

/-!
# Reflecting signals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open DG.Brand

variable {A B C D : DGCat.{0}} {T : DG.Shape} {M : Type}
variable {U : Enh A (T ⤇ C)} {V : Enh A (T ⤇ D)} {F : Enh C D}
variable {X Y : A.Obj} {w : Brand (Enh A (T ⤇ D))}


lemma bounce (h : Fits w ((F.post T).comp U) V) (f : M → (X ⟶ Y)) (t) :
    Beam (vertex t (vertex X w))
      (fun i => F.h.map (atV (U.h.map (f i)) t))
      (fun i => atV (V.h.map (f i)) t) := by
  refine ⟨(h.vertex X).vertex t,_,(h.vertex Y).vertex t, fun i => ?_⟩
  have b := (vertex_natural h (f i)).vertex t
  rewrite [DGCat.Obj.comp_h_map, atV_post_enh] at b
  exact b

lemma bounce₂ {N : Enh A B} {V : Enh B (T ⤇ D)}
    (h : Fits w ((F.post T).comp U) (V.comp N)) (f : M → (X ⟶ Y)) (t) :
    Beam (vertex t (vertex X w))
      (fun i => F.h.map (atV (U.h.map (f i)) t))
      (fun i => atV (V.h.map (N.h.map (f i))) t) := by
  simpa only [DGCat.Obj.comp_h_map] using! bounce h f t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
