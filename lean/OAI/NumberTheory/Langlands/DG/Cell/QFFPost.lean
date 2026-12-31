module

public import OAI.NumberTheory.Langlands.DG.Cell.PostTri
public import OAI.NumberTheory.Langlands.DG.Cell.Range

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


variable {C : DGCat} {D : DGCat}

theorem post_range {x y : Diag K C} (F : Strict C D)
    {p} (r : Horizon K p)
    (h : ∀ i j n, p n → Function.Bijective ((@F.map (x.ob i) (y.ob j)).homology n)) :
    ∀ n, p n → Function.Bijective ((postP F x y).homology n) :=
  (triangular_map F x y).range r h

theorem qff_post {F : Strict C D} (h : F.QFF) (K : Shape) : (F.post K).QFF :=
  fun x y => (triangular_map F x y).quasiIso (fun _ _ => h _ _)

end Cell
end OAI.NumberTheory.Langlands.DG
