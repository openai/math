module

public import OAI.NumberTheory.Langlands.DG.DGVertex
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.ShiftH
import OAI.NumberTheory.Langlands.DG.Diag.Stable

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Diag

/-!
Levelwise cones and shifts.
-/

variable {K : Shape} {D : DGCat}

theorem cone {x y : Diag K D} (f : (K ⤇ D).Z x y)
    (c : ∀ i, D.Cone ((vert D i).zmap f)) :
    ∃ l : (K ⤇ D).Cone f, l.obj.ob = (fun i => (c i).obj) ∧
      ∀ i, (vert D i).cone l = c i :=
  cone' f c

theorem shift (x : Diag K D) (n) (s : ∀ i, D.Shift (x.ob i) n) :
    ∃ l : (K ⤇ D).Shift x n, l.obj.ob = (fun i => (s i).obj) ∧
      ∀ i, l.map (vert D i) = s i :=
  shift' x n s

end Diag
end OAI.NumberTheory.Langlands.DG
