module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Iso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.BQCone

/-!
# Homotopy rule for M
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Hom

variable {X Y : M.Obj} {k : ℤ}

/-- Diagram arrow with a nullhomotopy maps to zero. -/
lemma m_null (f : X.Hom Y k) (h : DMat X.X Y.X)
    (deg : h.Deg X.deg Y.deg (k - 1))
    (eq : f.mat = X.δ ≫ₘ h + sg k • h ≫ₘ Y.δ) :
    f.m = 0 := by
  let g := X.id.view.desc h f deg (by rw [eq]; simp)
  have fac : g.pre X.id.ι = f := ext (X.id.view.inr_desc ..)
  have : Subsingleton X.id.cone.BQ := by
    have e := X.id.lesBQ.bijective_iff.mp (by rw [BQ_id]; exact Function.bijective_id)
    exact ⟨fun x y => (e x).trans (e y).symm⟩
  rw [← fac,m_pre,M.zero_of_left g.m,M.comp_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Hom
