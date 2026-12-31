module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.AndVelocityEstimates
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.AsymptoticField.Tropical.LargeParameterEstimates
import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CavityDisplay.Vantage


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.DifferentialForms.SolenoidalCutoff
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CavityDisplay

open Set Filter Topology Metric
open scoped FastVector ContDiff

open Analysis.AsymptoticField PhysicalCascade

/-! ## Display -/

namespace Display

abbrev K := 4 * Bog.totalCost

lemma one_le : 1 ≤ K := by
  pay [Bog.one_le_totalCost]

variable [Scale] [p : Params] {i : ℕ} {f : VF} {x : R3}

lemma cut_pos : 0 < cut i := div_pos (scalePower_pos ..) (by norm_num)
lemma half_pos : 0 < cut i / 2 := _root_.half_pos cut_pos
lemma half_lt : cut i / 2 < cut i := half_lt_self cut_pos
lemma cabin_lt : cabin i < cut i / 2 := by
  have h : 0 < acr 1067 i := scalePower_pos ..
  unfold cabin cut
  linarith only [h]

abbrev width (i : ℕ) := cut i / 2 / Bog.totalCost

lemma full : Bog.On ℝ (display i) (closedBall 0 (cut i)) univ K (width i) := by
  simpa only [Bog.trimCost_half _ cut_pos, sub_half] using!
    Bog.trim_full ℝ 0 (half_pos (i := i)) half_lt

lemma tail :
    Bog.On ℝ (display i) (closedBall 0 (cut i) \ ball 0 (cut i / 2))
      (ball 0 (cut i / 2))ᶜ K (width i) := by
  simpa only [Bog.trimCost_half _ cut_pos, sub_half] using!
    Bog.trim_tail ℝ 0 (half_pos (i := i)) half_lt

lemma support : Function.support (display i f) ⊆ closedBall 0 (cut i) :=
  Bog.trim_support half_pos half_lt

lemma germ (hx : ‖x‖ < cut i / 2) : display i f =ᶠ[𝓝 x] f := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact Bog.trim_inside half_pos half_lt (mem_closedBall_zero_iff.mpr hy.le)

lemma smooth {k} (hk : k ≤ ∞) (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (display i f) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    full.smooth hk (fun _ _ => hf.contDiffAt) _ trivial

lemma sol (hf : ContDiff ℝ 1 f) (hs : coordDivergence f = 0) : coordDivergence (display i f) = 0 :=
  Bog.trim_solution half_pos half_lt (fun _ _ => hf.contDiffAt)
    (fun y _ => congrFun hs y)

/-- The point itself (if observed), and exterior trim inputs. -/
def footprint (i : ℕ) (x : R3) : Set R3 :=
  {y | ‖y‖ ≤ cut i ∧ (y = x ∨ cabin i < ‖y‖)}

private lemma annulus : closedBall 0 (cut i) \ ball 0 (cut i / 2) ⊆ footprint i x :=
  fun _ h => ⟨mem_closedBall_zero_iff.mp h.1, .inr (cabin_lt.trans_le
    (le_of_not_gt fun hh => h.2 (mem_ball_zero_iff.mpr hh)))⟩

lemma bound (hf : Continuous f) {A} (ha : ∀ y ∈ footprint i x, ‖f y‖ ≤ A) :
    ‖display i f x‖ ≤ K * A := by
  by_cases hx : ‖x‖ < cut i / 2
  · rw [(germ hx).self_of_nhds]
    have h := ha x ⟨(hx.trans half_lt).le, .inl rfl⟩
    exact h.trans (le_mul_of_one_le_left ((norm_nonneg _).trans h) one_le)
  · exact tail.norm_le hf.continuousOn (fun _ h => ha _ (annulus h)) _
      (fun h => hx (mem_ball_zero_iff.mp h))

lemma jetAt {r} (hr : 0 ≤ r) (hs : r ≤ width i) {k A}
    (ha : JetBoundOn k 2 r f (footprint i x) A) :
    JetBoundAt k 2 r (display i f) x (K * A) := by
  by_cases hx : ‖x‖ < cut i / 2
  · have h := ha x ⟨(hx.trans half_lt).le, .inl rfl⟩
    exact (h.congr (germ hx)).weaken (le_mul_of_one_le_left h.nonneg one_le)
  · exact tail.jetOn le_rfl hr hs (ha.subset annulus) _
      (fun h => hx (mem_ball_zero_iff.mp h))

lemma aperture [KernelTheory] [Separated p] [Funded i]
    (hx : ‖x‖ ≤ cash 218 i / 10) :
    biotSavart 0 (display i f) =ᶠ[𝓝 x] biotSavart (cash 218 i) (display i f) := by
  have hx' : ‖x‖ < cash 218 i / 8 :=
    hx.trans_lt (div_lt_div_of_pos_left (scalePower_pos ..) (by norm_num) (by norm_num))
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx')] with y hy
  symm
  apply biotSavart_near
  intro z hz
  rw [mem_closedBall, dist_eq_norm]
  bank [show ‖y‖ < _ from hy, mem_closedBall_zero_iff.mp (support hz)]

lemma reach (hx : ‖x‖ ≤ 0.015 * cash 218 i)
    {y} (hy : y ∈ closedBall x (3 * cash 218 i / 8)) : ‖y‖ ≤ 0.39 * cash 218 i := by
  rw [mem_closedBall, dist_eq_norm] at hy
  linarith only [hx, hy, norm_sub_norm_le y x]

end Display

/-! ## Fixed display prices -/

section

variable [Scale] [p : Params] {i : ℕ}

lemma display_sub {f g : VF} (hf : Continuous f) (hg : Continuous g) :
    display i (f - g) = display i f - display i g := by
  have e := Display.full (i := i) |>.add (show ContinuousOn (f - g) _ from
    (hf.sub hg).continuousOn) hg.continuousOn
  rw [sub_add_cancel] at e
  exact eq_sub_iff_add_eq.mpr (funext fun _ => (e trivial).symm)

class Display.Ready (i : ℕ) : Prop where
  bog : Bog.totalCost ≤ cash 1100 i

lemma Display.ready : Ev i, Display.Ready i :=
  (holds_le_scalePower (p.S_pos 1100) Bog.totalCost).mono (fun _ h => ⟨h⟩)

variable [Separated p] [Funded i] [Display.Ready i]

lemma display_K : Display.K ≤ rc i := by
  bank [Bog.one_le_totalCost, Display.Ready.bog (i := i)]

lemma display_jet {k A} (hk : k ≤ 1000200) {f : VF} {x}
    (hf : JetBoundOn k 1 1 f (Display.footprint i x) A) :
    JetBoundAt k 1 1 (display i f) x (big 353 i * (Display.K * A)) := by
  have hw : 1 ≤ Display.width i := by
    bank [Display.Ready.bog (i := i), Bog.one_le_totalCost]
  exact convert_jet (Display.jetAt zero_le_one hw (hf.mono le_rfl (by norm_num) le_rfl))
    (hk.trans (by decide)) (by bank)

end

/-! ## Clearance -/

variable [Scale] [p : Params] [Separated p] {i : ℕ}

lemma Usable.inside [Funded i] {x y : R3} {r}
    (h : Usable i r) (hx : ‖x‖ ≤ 0.39 * cash 218 i) (hy : y ∈ closedBall x r) :
    ‖y‖ < cash 218 i / 2 := by
  rw [mem_closedBall, dist_eq_norm] at hy
  refine ((norm_le_norm_sub_add y x).trans (add_le_add (hy.trans h.2) hx)).trans_lt ?_
  linarith only [show 10 < cash 218 i by bank]

variable [Almanac] [Stamped i] {t : ℝ} {x y : R3}

/-- Clearance of the core-deletion footprint. While writing, the Main seal
has a much better modulus than needed for posing. -/
theorem writer_guard [Funded i] (ht : t ∈ wakes i) (he : t ≤ 0.18)
    (hr : ‖y - x‖ ≤ writerRad i) :
    D i t y ≤ D i t x + 0.01 := by
  have h : ‖x‖ - ‖y‖ ≤ 0.01 * dRad i :=
    (norm_sub_norm_le ..).trans
      ((norm_sub_rev ..).trans_le (hr.trans (by bank)))
  have hdiv := (div_le_iff₀ (show 0 < dRad i from scalePower_pos _ _)).mpr h
  rw [sub_div] at hdiv
  rw [Stamped.rounds ht (he.trans (le_add_of_le_of_nonneg (by norm_num) (by bank)))]
  unfold halo
  rw [← max_add_add_right, ← min_add_add_right]
  exact max_le_max (by norm_num) (min_le_min (by norm_num) (by linarith only [hdiv]))

theorem post_guard (ht : t ∈ wakes i) (hr : ‖y - x‖ ≤ postRad i) :
    D i t y ≤ D i t x + 0.01 := by
  have h := Stamped.d.near ht ht
    (by rw [sub_self, abs_zero]; exact inv_nonneg.mpr (scalePower_pos _ _).le)
    (hr.trans (inv_anti₀ (scalePower_pos _ _) (scalePower_mono (by separate) _)))
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.trans (by separate)))

end StableCascade.CavityDisplay

end

end OAI.MathematicalPhysics.NavierStokes
