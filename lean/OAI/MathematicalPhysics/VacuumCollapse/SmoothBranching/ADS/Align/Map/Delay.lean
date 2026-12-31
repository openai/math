module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Blend

/-!
# EF delay

We transition to an Eddington–Finkelstein convention near the small body.
This file concerns the effect away from core radii. All in Canvas coordinates,
with physical past-oriented clock. The raw mass term `massDiag` in the
physical metric becomes the outgoing term `massFront` (in the region
before we cut the delay off). We also allow a final time translation
by an infinitesimal, to center on a chosen event.

`Delay.API` (contract, used after diagonalization) gives this comparison
and the transfer of background properties for `Backdrop` and `World`:
all-time solution, limits, estimates through the wall.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Delay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Canvas Launch Ultra Set Filter
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

/-- Time covector. -/
def ds : V 4 := tx 1 0

/-- Spatial radius covector. -/
def dr (p : V 4) : V 4 := tx 0 (dir (sp p))

def cut (χ : ℝ) : ℝ := 1 - switchFn (χ - 0.2)

theorem smooth_cut [BlendAPI] : ContDiff ℝ ∞ cut :=
  contDiff_const.sub (BlendAPI.switch.smooth.comp (contDiff_id.sub contDiff_const))

theorem cut_one [BlendAPI] {χ : ℝ} (h : χ ≤ 0.3) : cut χ = 1 := by
  rw [cut, BlendAPI.switch.low _ (by linarith only [h]), sub_zero]

theorem cut_zero [BlendAPI] {χ : ℝ} (h : 0.6 ≤ χ) : cut χ = 0 := by
  rw [cut, BlendAPI.switch.high _ (by linarith only [h]), sub_self]

variable [Request] [Design]

section
variable [Moment]

/-- Leading mass term before delay. -/
def massDiag (μ : ℝ) (p : V 4) : Mat 4 4 :=
  (2 * μ * (m / rad (sp p))) •
    (Matrix.vecMulVec ds ds + Matrix.vecMulVec (dr p) (dr p))

def delay (μ : ℝ) (p : V 4) : V 4 :=
  tx (p 0 + cut (rad (sp p)) * (m * massDelay μ (rad (sp p) / m))) (sp p)

def after (μ : ℝ) (g : V 4 → Mat 4 4) : V 4 → Mat 4 4 :=
  Coord.pullback (delay μ) g

@[simp] lemma sp_delay (μ : ℝ) (p : V 4) : sp (delay μ p) = sp p :=
  sp_tx ..

theorem delay_far [BlendAPI] {p : V 4} (hp : 0.6 < rad (sp p)) (μ : ℝ) :
    delay μ =ᶠ[𝓝 p] id := by
  have hc : Continuous (fun q : V 4 => rad (sp q)) := continuous_rad.comp continuous_sp
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  rw [delay, cut_zero hq.le, zero_mul, add_zero, tx_sp, id_eq]

theorem after_far [BlendAPI] [Gauge.API] {p : V 4} (hp : 0.6 < rad (sp p)) (μ : ℝ)
    (g : V 4 → Mat 4 4) : after μ g =ᶠ[𝓝 p] g := by
  have h : Gauge.Agree ⟨delay μ, fun _ => 1⟩ Gauge.ident p := ⟨delay_far hp μ, .rfl⟩
  have he := Gauge.API.agree_act h g
  rw [Gauge.API.ident_act] at he
  filter_upwards [he] with q hq
  simpa only [after, Gauge.act, one_pow, one_smul] using hq

end

variable [Scene]

/-- All-time outer limits and interior equation. -/
structure FarWorld (g : Hy (V 4 → Mat 4 4)) : Prop where
  solution {p : Hy (V 4)} : m ≺ rad (sp p) → Ev (rad (sp p) ≤ π / 2) →
    Ev (Solution 1 ∞ g p)
  ann_limit {p : Hy (V 4)} : m ≺ rad (sp p) → rad (sp p) ≺ 1 →
    ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A (fun q => phys 1 g (win p q) - eta 4) 0
  macro_limit {p : Hy (V 4)} : 1 ≲ rad (sp p) → Ev (rad (sp p) ≤ π / 2) →
    ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A (g - emptyMetric) p

structure Input (g f : Hy (V 4 → Mat 4 4)) (μ : Hy ℝ) : Prop
    extends FarWorld g where
  mass : μ - 1 ≺ 1
  fill_close {p : Hy (V 4)} : Ev (p ∈ Canvas.tube 0.65) →
    AllJetAt .base (M ^ (0.435 : ℝ)) (f - emptyMetric) p
  fill_center {s : Hy ℝ} : Ev (|s| ≤ 0.65) → ‖f (tx s 0) - eta 4‖ ≲[bh] m
  leading {p : Hy (V 4)} :
    Ev (rad (sp p) ≤ 0.2 ∧ |p 0| ≤ 0.6) →
    m ≺[bh] rad (sp p) →
    AllJetAt bh (m + (m / rad (sp p)) ^ 2)
      ((phys 1 g - phys 1 f - massDiag μ) ∘ win p) 0
  far {p : Hy (V 4)} : Ev (p ∈ Canvas.tube 0.6 ∧ 0.1 ≤ rad (sp p)) →
    AllJetAt bh m (g - f) p

structure Output (g f : Hy (V 4 → Mat 4 4)) (μ : Hy ℝ) : Prop
    extends FarWorld g where
  leading {p : Hy (V 4)} :
    Ev (rad (sp p) ≤ 0.2 ∧ |p 0| ≤ 0.5 ∧ |p 0| ≤ 10^10 * rad (sp p)) →
    m ≺[bh] rad (sp p) →
    AllJetAt bh (m + (m / rad (sp p)) ^ 2)
      ((phys 1 g - phys 1 f - massFront μ) ∘ win p) 0
  far {p : Hy (V 4)} : Ev (p ∈ Canvas.tube 0.5 ∧ 0.1 ≤ rad (sp p)) →
    AllJetAt bh m (g - f) p

class API : Prop where
  transfer {g f : Hy (V 4 → Mat 4 4)} {μ : Hy ℝ} (h : Input g f μ)
    {e : Hy ℝ} (he : e ≺ 1)
    {g' : Hy (V 4 → Mat 4 4)}
    (hg : ∀ p : Hy (V 4), m ≺ rad (sp p) → Ev (rad (sp p) ≤ π / 2) →
      Ev (g' =ᶠ[𝓝 p] shift e (after μ g))) :
    Output g' (shift e f) μ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Delay
