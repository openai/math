module

public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Fr.Shell
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.Fr.Long
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Deep
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
Closing the frame interface.
-/

public section
namespace OAI.NumberTheory.Langlands.Fr

open ArithmeticGeometry.Langlands

open Matrix Digit LatticeModifications.Period

variable (p : ℕ) [Fact p.Prime]


theorem shapeAPI : ShapeAPI p where
  present_surj g b := present_surjective g b
  ker_dp h := ker_preimage _ _ h
  map_ker_dp h := ker_image _ _ h
  shape_deep {_} _ _ g b {_} hd := shape_of_deep g b hd
  shape_map_le := shape_carries
  boxOut_shape {ι} _ _ {g b d X Y} hbg hX hY hX' := by
    have hk : LinearMap.ker (dp g b) ≤ Y.comap (cols (rat g).val) := by
      rw [ker_preimage _ _ hbg]
      exact Submodule.comap_mono (le_trans le_sup_left hY)
    have h : (X.comap (cols (rat g).val)).map (cols (rat g).val) ⊔ Y = X ⊔ Y := by
      conv_rhs =>
        rw [← lift_span g hX hX', sup_assoc, sup_eq_right.mpr (deep_le_span.trans hY)]
    rw [shape, shape, boxOut_map_eq _ _ hk, ← boxOut_map, ← boxOut_sup_left,
      h, boxOut_sup_left]

section

variable {p} [ShellAPI] {ι : Type} [Fintype ι] [DecidableEq ι]
  {g b : GL ι ℚ_[p]} {M : ℝ → Fr p ι} {t : ℝ}

attribute [local instance] shapeAPI spanAPI degreeAPI

open MeasureTheory

private lemma path_cost (h : Bounds g b M t) (ht : 0 ≤ t) :
    (physical p (Rel g b)).cost (path g b M t) = t * rate g M := by
  let G := physical p (Rel g b)
  let f (u : ℝ) := Real.exp u * boxGap p (std p _) (path g b M t u)
  have hf : IntegrableOn f (slit p) :=
    ShellFacts.integrable_gap isShellOn_std (h.path_valid ht)
  have e (u : ℝ) (hu : u ∈ slit p) : f u + t * deg (rat g) = t * deg (M u) := by
    let d := t * Real.exp (-u)
    have hd : 0 ≤ d := mul_nonneg ht (Real.exp_pos _).le
    have eq : boxGap p (std p _) (path g b M t u) =
        d * ((deg (M u) : ℝ) - deg (rat g)) := by
      rw [← raw_rat g b d, path, raw, raw, boxGap, boxOut_shape h.le le_rfl
        (h.lower u hu).span deep_le_span]
      exact boxGap_span hd (h.upper u hu)
    have em : Real.exp u * d = t := by
      unfold d
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    unfold f
    rw [eq, ← mul_assoc, em]
    ring
  have hw := (h.path_window ht).lo
  change G.gap _ (G.delta 0 G.std) = 0 at hw
  rw [G.delta_zero] at hw
  rw [Geometry.cost, hw, sub_zero, rate, ← height_const, height, height, mul_sub]
  change (∫ u in slit p, f u) = _
  rw [← integral_const_mul, ← integral_const_mul, eq_sub_iff_add_eq,
    ← integral_add hf (integrableOn_const (by simp [slit]))]
  apply setIntegral_congr_fun measurableSet_Ioc
  exact e

end

theorem api [ShellAPI] : Fr.API p where
  toDegreeAPI := degreeAPI p
  toSpanAPI := spanAPI p
  toShapeAPI := shapeAPI p
  path_ray h := by
    let := shapeAPI p
    exact
      { window := fun ht => (h.mono ht.2).path_window ht.1
        cost := fun ht => path_cost (h.mono ht.2) ht.1
        rank_clip := fun hs hst ht => (h.mono ht).path_clip hs hst }

end OAI.NumberTheory.Langlands.Fr
