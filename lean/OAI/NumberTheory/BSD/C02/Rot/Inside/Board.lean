module

public import OAI.NumberTheory.BSD.C02.Rot.Inside.Spec
public import OAI.NumberTheory.BSD.C02.Rot.Twist.Triangle

import OAI.NumberTheory.BSD.C02.Rot.Inside.Flat
import OAI.NumberTheory.BSD.C02.Rot.Inside.Step
import OAI.NumberTheory.HeckeWeil.T.Prices
import OAI.NumberTheory.HeckeWeil.Flats.Proof

/-! ## Board milestone: assemble HW Euclidean prices and tripod induction -/

namespace OAI.NumberTheory.BSD.C02.Rot.Inside

open HeckeWeil.T

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem start₀ [Nontrivial E] (F : NF) : Possible F (X := E) dist (fun _ _ => True) := by
  let := HeckeWeil.Flats.api
  obtain ⟨H,h⟩ := anchor (E := E) (K := F)
  exact Flat.possible (H := H) {
    dense := fun w => completion_dense (.inf w)
    thermal := fun k t => h.thermal k (Flat.temp t)
  }

private theorem start (F : NF) : Possible F (X := E) dist (fun _ _ => True) := by
  refine (start₀ (WithLp 2 (E × ℝ)) F).map (f := fun x => WithLp.toLp _ (x,0)) ?_ ?_
    (fun _ _ _ => trivial)
  · intro x y
    rw [Site.dist_prod₂]
    simp [Real.sqrt_sq dist_nonneg]
  · intro r _ x
    simp [← WithLp.toLp_smul]

public theorem milestone [Twist.TriangleFull] : BoardPF :=
  induction_board start

end OAI.NumberTheory.BSD.C02.Rot.Inside
