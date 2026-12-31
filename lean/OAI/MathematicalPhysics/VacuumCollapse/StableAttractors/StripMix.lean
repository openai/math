module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Smooth interpolation along a sequence

Evaluate at any real "time" t; the key feature is the shift identity
(interpolating the shifted sequence is the same as shifting time).

Used on log-radius strips in [V], e.g. Cycle.Stitch on frames.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StripMix

set_option autoImplicit false

open Filter Topology
open scoped FastAdditive

def wgt (i : ℤ) (t : ℝ) := Real.smoothTransition (3*(t-i)-1)

section stitch
variable {F : Type} [AddCommGroup F] [Module ℝ F]

/-- Two-neighbor interpolation. Locally in t, a fixed pair works. -/
def mix (t : ℝ) (u : ℤ → F) :=
  let i := ⌊t⌋
  (1-wgt i t) • u i + wgt i t • u (i+1)

theorem mix_shift (t : ℝ) (j : ℤ) (u : ℤ → F) :
    mix (t+j) u = mix t (fun i => u (j+i)) := by
  simp only [mix, wgt, Int.floor_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]
  rw [← add_assoc, add_comm _ j]

theorem mix_local (t : ℝ) :
    let i := ⌊t⌋
    ∀ᶠ r in 𝓝 t, ∀ u : ℤ → F, mix r u = (1-wgt i r) • u i + wgt i r • u (i+1) := by
  intro i
  have lo : i - 1/4 < t := (sub_lt_self _ (by norm_num)).trans_le (Int.floor_le t)
  have hi : t < i + 1 := Int.lt_floor_add_one t
  filter_upwards [lt_mem_nhds lo, gt_mem_nhds hi] with r l h u
  simp only [mix]
  rcases le_or_gt (i:ℝ) r with e|e
  · rw [Int.floor_eq_iff.mpr ⟨e, h⟩]
  have hi : ⌊r⌋ = i-1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith only [l, e]
  have a : wgt i r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith only [e])
  have b : wgt (i-1) r = 1 :=
    Real.smoothTransition.one_of_one_le (by push_cast; linarith only [l])
  rw [hi]
  simp [a, b]

theorem mix_const (t : ℝ) (u : F) : mix t (fun _ => u) = u := by
  simp [mix, ← add_smul]

end stitch

theorem wgt_reg {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞}
    {z₀ : Z} (i) {p : Z → ℝ} (hp : CAt n p z₀) :
    CAt n (fun x => wgt i (p x)) z₀ :=
  Real.smoothTransition.contDiffAt.comp _ ((contDiffAt_const.mul
    (hp.sub contDiffAt_const)).sub contDiffAt_const)

section

variable {F Z ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z ι]
  {n : ℕ∞}

/-- The basic continuity-on-jets calculation (we also need this with a phase variable
for gas). -/
theorem mix_cv {u : ℋ (ℤ → Z → F)} {u₀ : ℤ → Z → F}
    {z : ℋ Z} {z₀ : Z} (hu : ∀ i, CvJet n (u i) z (u₀ i) z₀)
    (hz : Cv z z₀) {p : Z → ℝ} (hp : CAt n p z₀) :
    CvJet n (fun x => mix (p x) (fun i => u i x)) z
      (fun x => mix (p x) (fun i => u₀ i x)) z₀ := by
  let i := ⌊p z₀⌋
  have hw := wgt_reg i hp
  have a := (CvJet.fixed (contDiffAt_const (c := (1:ℝ)) |>.sub hw) hz).smul (hu i)
  have b := (CvJet.fixed hw hz).smul (hu (i+1))
  have e := hp.continuousAt.eventually (mix_local (F := F) (p z₀))
  refine (a.add b).congr ?_ (e.mono fun _ h => h _)
  evt [hz.eventually e.eventually_nhds] with h
  exact h.mono (fun _ l => l _)

end

section

variable {d : ℕ}

/-- The mixing parameter used on octave strips. -/
def octave (x : X d) := Real.log (len x) / Real.log 2

theorem octave_reg {n : ℕ∞} {x : X d} (hx : x ≠ 0) : CAt n octave x :=
  ((contDiffAt_len hx).log (len_ne_zero.mpr hx)).div_const _

theorem octave_shift {x : X d} (hx : x ≠ 0) (j : ℤ) :
    octave ((2:ℝ)^j • x) = octave x + j := by
  have ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold octave
  rw [len_smul, abs_of_pos (by positivity), Real.log_mul (by positivity)
    (len_ne_zero.mpr hx), Real.log_zpow, add_div, mul_div_cancel_right₀ _ ne, add_comm]

end

/-- Slow sequences: limits unchanged on translating a bounded number of strips. -/
theorem cv_shift {F : Type} [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {y : ℋ (ℤ → F)} (slow : ∀ j : ℋ ℤ, Cv (y (j+1) - y j) 0)
    {j : ℋ ℤ} {z : F} (c : Cv (y j) z) (l : ℤ) : Cv (y (l+j)) z := by
  simp only [add_comm l]
  induction l using Int.induction_on with
  | zero => simpa using c
  | succ i ih =>
    simpa [← add_assoc] using (slow (j+i)).add ih
  | pred i ih =>
    simpa [← add_sub_assoc] using ih.sub (slow (j + (-i:ℤ) - 1))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StripMix
