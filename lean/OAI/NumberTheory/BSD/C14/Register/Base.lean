module

public import OAI.NumberTheory.BSD.C14.Register.Realize
public import OAI.NumberTheory.BSD.C14.Register.Detector
public import OAI.NumberTheory.ShaFiniteness.Flags.Basis

import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Cat.Neutral.ClosureN
import OAI.NumberTheory.BSD.Cat.NVol
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Base tensor dual cuts, neutrality, normalization

Test for clear cuts using the continuous detector and normalize
it; the test result is stable under spectating.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C14.Word

variable {A : AC} [A.Tensor] (w : Word A)

abbrev Leaf (S) := (w.base S).DCut

def coeff (S : Sites A) : ℝ := (w.base S).rank⁻¹

theorem base_pos (S) : 0 < (w.base S).rank :=
  vol_tensor_pos (X := fun i : S => (w.cell i).fiber) fun i => w.pos_cell i

theorem coeff_pos (S) : 0 < w.coeff S := inv_pos.mpr (w.base_pos S)

theorem total_leaf (S) : total (w.Leaf S) = (w.base S).rank :=
  DCut.len_top

theorem coeff_total (S) : w.coeff S * total (w.Leaf S) = 1 := by
  rw [total_leaf, coeff, inv_mul_cancel₀ (w.base_pos S).ne']

variable {S T U : Sites A}

/-- Box of cuts, transported to the base tensor. -/
def combine (d : Disjoint S T) (h : S ∪ T = U)
    (x : w.Leaf S) (y : w.Leaf T) : w.Leaf U :=
  (w.merge d h).hom.dcomap (x ⊗ᵈ y)

theorem coeff_merge (d : Disjoint S T) (h : S ∪ T = U) :
    w.coeff U = w.coeff S * w.coeff T := by
  unfold coeff
  rw [← (w.real_merge d h).iso.rank_eq, AC.Bundle.rank_tens, mul_inv]

theorem coeff_spectate (d : Disjoint S T) (h : S ∪ T = U) :
    w.coeff U * (w.base T).rank = w.coeff S := by
  rw [w.coeff_merge d h, mul_assoc, ← total_leaf, coeff_total, mul_one]

/-- Normalized probe price. -/
def detector (S) (x : w.Leaf S) : ℝ :=
  w.coeff S * (w.base S).probePrice (ofDual x)

theorem detector_lip (S) (x y) :
    dist (w.detector S x) (w.detector S y) ≤ w.coeff S * dist x y := by
  unfold detector
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (w.coeff_pos _), ← Real.dist_eq]
  exact mul_le_mul_of_nonneg_left ((w.base S).probePrice_lip ..) (w.coeff_pos S).le

variable [A.Tilted]

theorem base_neutral (S) : (w.base S).Neutral :=
  AC.Bundle.Neutral.tensor (B := fun i : S => w.cell i) (fun i => w.neutral_cell i)

theorem via_neutral {X} (e : X ≅ᵦ w.base S) : X.Neutral :=
  (w.base_neutral S).iso e.symm

theorem detector_zero (S) (x) : w.detector S x = 0 ↔ (w.base S).DClear x := by
  rw [detector, mul_eq_zero, or_iff_right (w.coeff_pos S).ne',
    AC.Bundle.probePrice_zero (w.base_neutral S)]
  rfl

theorem detector_spectate (d : Disjoint S T) (h : S ∪ T = U) (x) :
    w.detector U (w.combine d h x ⊤) = w.detector S x := by
  unfold detector
  change w.coeff U * (w.base U).probePrice
    ((w.real_merge d h).iso.fiber.hom.map ((ofDual x).cross ⊥)) = _
  rw [AC.Bundle.probePrice_map, Cut.cross_bot,
    AC.Bundle.probePrice_spectate _ (w.base_neutral T),
    ← mul_assoc, w.coeff_spectate d h]

theorem clear_iff {X} (e : X ≅ᵦ w.base S) (x) :
    (w.base S).DClear (e.fiber.hom.dcomap x) ↔ X.DClear x := by
  change (w.base S).Clear (e.fiber.hom.map (ofDual x)) ↔ X.Clear (ofDual x)
  rw [← AC.Bundle.probePrice_zero (w.base_neutral S), AC.Bundle.probePrice_map,
    AC.Bundle.probePrice_zero (w.via_neutral e)]

theorem clear_basis (S) : IsBasisLattice {x : w.Leaf S | (w.base S).DClear x} where
  bot_mem := (w.base_neutral S).clear_top
  top_mem := (w.base_neutral S).clear_bot
  infClosed := by
    intro a ha b hb
    exact AC.Bundle.Clear.sup (X := ofDual a) (Y := ofDual b) ha hb
  supClosed := by
    intro a ha b hb
    exact AC.Bundle.Clear.inf (X := ofDual a) (Y := ofDual b) ha hb

end OAI.NumberTheory.BSD.C14.Word
