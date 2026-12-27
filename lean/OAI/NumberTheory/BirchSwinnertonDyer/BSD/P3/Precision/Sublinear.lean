module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Precision.Rate

/-! Subexponential scalings for asymptotic precision. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter BSD.P3.Vol
open scoped ENNReal Topology

namespace BSD.P3.Precision

def Sublinear (r : ℕ → ℝ) : Prop := Tendsto (fun n => r n / n) atTop (𝓝 0)

namespace Sublinear

variable {f g : ℕ → ℝ}

theorem const (c : ℝ) : Sublinear (fun _ => c) := by
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem add (hf : Sublinear f) (hg : Sublinear g) : Sublinear (fun n => f n + g n) := by
  simpa [Sublinear, add_div] using Tendsto.add hf hg

theorem neg (hf : Sublinear f) : Sublinear (fun n => -f n) := by
  simpa [Sublinear, neg_div] using Tendsto.neg hf

theorem max (hf : Sublinear f) (hg : Sublinear g) : Sublinear (fun n => max (f n) (g n)) := by
  unfold Sublinear at *
  have l := hf.max hg
  simpa [max_div_div_right] using l

theorem eventually_le_mul (hf : Sublinear f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, f n ≤ ε * n := by
  unfold Sublinear at hf
  filter_upwards [hf.eventually (ge_mem_nhds hε), eventually_gt_atTop 0] with n hn hn'
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn')).mp hn

theorem negl_ofReal (hf : Sublinear f) : Negl (fun n => ENNReal.ofReal (f n)) := by
  have h := ENNReal.tendsto_ofReal hf
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast]

end Sublinear

theorem diagonal (g : ℕ → ℝ → ℝ≥0∞)
    (h : ∀ ε > (0:ℝ), Negl (fun n => g n (ε*n))) :
    ∃ r, Sublinear r ∧ Negl (fun n => g n (r n)) := by
  classical
  let v := fun k : ℕ => (1:ℝ) / (k+1)
  have vp (k) : 0 < v k := by unfold v; positivity
  let p := fun n k => g n (v k*n) / n ≤ ENNReal.ofReal (v k)
  have hp (k : ℕ) : ∀ᶠ n in atTop, p n k :=
    ENNReal.tendsto_nhds_zero.mp (h _ (vp k)) _ (ENNReal.ofReal_pos.mpr (vp k))
  let a := fun n => Nat.findGreatest (p n) n
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hp k, eventually_ge_atTop k] with n hn hn'
    exact Nat.le_findGreatest hn' hn
  have hv : Tendsto (fun n => v (a n)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ha
  refine ⟨fun n => v (a n)*n, hv.congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne').symm
  · have hv' := ENNReal.tendsto_ofReal hv
    rw [ENNReal.ofReal_zero] at hv'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv'
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hp 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le _) hn

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]
variable {X Y : ℕ → C}

theorem hasRate_iff {f : ∀ n : ℕ, X n ⟶ Y n} {r : ℝ} :
    HasRate r f ↔ ∃ s, Sublinear s ∧ Negl (fun n => ocost (f n) (r*n + s n)) := by
  constructor
  · intro h
    refine diagonal (fun n t => ocost (f n) (r*n + t)) ?_
    intro ε hε
    simpa only [add_mul] using h (r+ε) (by linarith)
  · rintro ⟨s, hs, hs'⟩ t ht
    refine Negl.mono hs' ?_
    filter_upwards [hs.eventually_le_mul (sub_pos.mpr ht)] with n hn
    exact ocost_mono _ (by linarith)

end BSD.P3.Precision

end OAI.NumberTheory.BirchSwinnertonDyer
