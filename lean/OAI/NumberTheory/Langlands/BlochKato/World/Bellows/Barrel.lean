module

public import OAI.NumberTheory.Langlands.BlochKato.World.Bellows.Stair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Paying
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FitsTuple

/-!
# An eligible winding barrel on each stair floor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World.Bellows

open Analysis.Langlands

open ArithmeticIntersections Price GaloisReciprocity.Winding ProbabilityTheory _root_.MeasureTheory

variable {F : GField} {f : Recipe F} {w T s M : ℝ} {b : ℝ → ℝ}
open scoped NNReal

/-- Surface budget for the ideal mask of shape b after the Gaussian
has been standardized. s is the allowed slope in that parametrization. -/
structure Barrel (w T s M : ℝ) (f : Recipe F) (b : ℝ → ℝ) : Prop where
  recipe : Air.Mono f
  thick (i z) : Age.u z * f i z ≤ T
  mass : M * ∑ i, (f i).mass ≤ w
  range (t) : b t ∈ Set.Icc 0 M
  mono : Monotone b
  lip {t u} : t ≤ u → b u - b t ≤ s * (u - t)

theorem recipe_smul_mono {c d : ℝ≥0} {g : Recipe F} (h : c ≤ d) (h' : f ≤ g) :
    c • f ≤ d • g :=
  fun i z => mul_le_mul h (h' i z) ((f i).nonneg_apply _) d.prop

theorem pane_smul (f : Recipe F) (I : Stepper) (i) {x : ℝ} (hx : 0 ≤ x) :
    stamp I i (x * tread f I i) = (x.toNNReal • pane f I) i := by
  ext z
  simp only [Pi.smul_apply,pane,Profile.smul_apply,stamp_apply,Real.coe_toNNReal _ hx]
  rw [max_eq_left (mul_nonneg hx (tread_nonneg ..)),max_eq_left (tread_nonneg ..)]
  split <;> simp

namespace Barrel
variable (h : Barrel w T s M f b)
include h

theorem nonneg : 0 ≤ M := (h.range 0).1.trans (h.range 0).2

theorem fits : FitsTuple w (M.toNNReal • f) where
  mass := by
    simpa only [Pi.smul_apply,Profile.mass_smul,Real.coe_toNNReal _ h.nonneg,
      ← Finset.mul_sum] using h.mass
  pair {i j} n := by
    suffices M.toNNReal • f i ⊓ M.toNNReal • f j = 0 by rw [Pi.smul_apply,Pi.smul_apply,
      this,Profile.mass_zero]
    refine le_antisymm (fun z => ?_) (by exact fun z => Profile.nonneg_apply ..)
    rw [Profile.inf_apply, Profile.smul_apply,Profile.smul_apply, Profile.zero_apply]
    by_cases hi : f i z = 0
    · rw [hi,mul_zero]; exact min_le_left ..
    · rw [show f j z = 0 from not_ne_iff.mp (fun hn =>
        n ((h.recipe.label hi).symm.trans (h.recipe.label hn))),mul_zero]
      exact min_le_right ..

theorem pane_fits (I : Stepper) {x} (hx : x ≤ M) :
    FitsTuple w (x.toNNReal • pane f I) :=
  h.fits.mono (recipe_smul_mono (Real.toNNReal_le_toNNReal hx) (pane_le f I))

theorem pane_thick (I : Stepper) (i) :
    I.upper * tread f I i ≤ T :=
  (mul_le_mul_of_nonneg_left (tread_le f I.hi_mem i) I.upper_pos.le).trans (h.thick i (Multiplicative.ofAdd I.hi,i))

theorem eligible (I : Stepper) :
    Eligible I w (T * s) (fun i => M * tread f I i) (fun i t => b t * tread f I i) where
  mass := by
    simpa only [pane_smul _ _ _ h.nonneg] using (h.pane_fits I le_rfl).mass
  nonneg i t := mul_nonneg (h.range t).1 (tread_nonneg ..)
  le i t := mul_le_mul_of_nonneg_right (h.range t).2 (tread_nonneg ..)
  mono i _ _ he := mul_le_mul_of_nonneg_right (h.mono he) (tread_nonneg ..)
  lip i {t u} ht := by
    rw [← sub_mul, mul_comm _ (tread ..), ← mul_assoc,mul_assoc T]
    exact mul_le_mul (h.pane_thick I i) (h.lip ht) (sub_nonneg.mpr (h.mono ht))
      ((mul_nonneg I.upper_pos.le (tread_nonneg ..)).trans (h.pane_thick I i))

theorem stair_fits {u : Finset Stepper} (hu : Mesh u) :
    FitsTuple w (∑ I : u, M.toNNReal • pane f I) := by
  rw [← Finset.smul_sum]
  exact h.fits.mono (recipe_smul_mono le_rfl (stair_le f hu))

end Barrel

end OAI.NumberTheory.Langlands.BlochKato.World.Bellows
