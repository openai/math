module

public import OAI.NumberTheory.Langlands.EN.LiftGeo
import OAI.NumberTheory.Langlands.ResidualBasic

/-!
# Metric consequences of lift of a geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN.LiftGeo

variable {C : Ac.{0}} [Tensor C] [Rows C] {K : LabelKit}
  {G : Geo K} {S : LMS C} {F : SGFun K.groupoid (Row.core C)}
  (L : LiftGeo G S F) {A : Lab K}

theorem dist_map_le (x y : State G A) : dist (L.map x) (L.map y) ≤ dist x y :=
  (L.hasResidual A).dist_le x y

theorem continuous (A) : Continuous (L.map (A := A)) := (L.hasResidual A).continuous

theorem map_interp (x y : State G A) (t : ℝ) :
    L.map (interp x y t) = interp (L.map x) (L.map y) t :=
  (L.hasResidual A).map_interp x y t

theorem tight_iff (x : State G A) : L.Tight x ↔ residual L.map x 0 = 0 := by
  rw [(L.hasResidual A).residual_eq_zero_iff, L.map_zero, Tight]

theorem pairing_map_of_tight {x : State G A} (hx : L.Tight x) (y : State G A) :
    pairing (L.map x) (L.map y) = pairing x y :=
  (L.hasResidual A).pairing_of_zero (L.map_zero A) ((L.tight_iff x).mp hx) y

theorem dist_map_of_tight {x y : State G A} (hx : L.Tight x) (hy : L.Tight y) :
    dist (L.map x) (L.map y) = dist x y := by
  rw [← (L.hasResidual A).residual_eq_zero_iff]
  apply (L.hasResidual A).residual_trans ((L.tight_iff x).mp hx)
  rwa [residual_comm, ← L.tight_iff]

theorem tight_zero : L.Tight (0 : State G A) := by
  simp [Tight, L.map_zero]

theorem tight_anchor (A) (t : ℝ) : L.Tight (anchor G A t) :=
  L.dist_anchor A t

theorem isometric_iff : L.Isometric ↔ ∀ {A} (x : State G A), L.Tight x := by
  constructor
  · intro h A x
    exact (L.tight_iff x).mpr (((L.hasResidual A).residual_eq_zero_iff ..).mpr (h x 0))
  · intro h A x y
    exact L.dist_map_of_tight (h x) (h y)

end OAI.NumberTheory.Langlands.EN.LiftGeo
