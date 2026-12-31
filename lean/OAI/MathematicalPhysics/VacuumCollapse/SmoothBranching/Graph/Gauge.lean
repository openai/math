module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Char

/-!
# Height gauges in the expanding chamber

Transfer the output of the HJ construction to an actual radial graph. See Ai
(post-calibration construction), Aj (the height layer), Al (repair).

* In an affine height gauge (moving with the shrinking layer),
  the support function for normalized causal velocities gives an
  HJ equation for a null graph.
* Classical solutions give barriers. The spatial characteristic
  field (partial derivative in momentum, with sign and scaling)
  is tangent to the sphere and lifts to a normalized optimal
  velocity.
* The solution selected by backward extension from finite
  *launches* (not an arbitrary ancient solution) yields the brief
  past of the pre region, using the brief past beyond the layer.

Main transfer via the contract `GaugeAPI`. This file also includes
basic coordinate lemmas useful when *constructing* gauges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter World RadGraph
open scoped ContDiff Topology Matrix.Norms.Elementwise

local notation "X" => V 3
local notation "Y" => HJ.Fiber (V 3)

/-- Time and angle dependent affine height gauge. -/
structure Gauge where
  center : ℝ × X → ℝ
  scale : ℝ × X → ℝ

namespace Gauge

variable (s : Gauge)

/-- Radius corresponding to height z. Larger heights go towards pre. -/
def radius (t : ℝ) (x : X) (z : ℝ) : ℝ := s.center (t, x) - s.scale (t, x) * z

/-- Point at given height and angle (`rad x = 1`). -/
def place (t : ℝ) (x : X) (z : ℝ) : V 4 := tx t (s.radius t x z • x)

def height (p : V 4) : ℝ := (s.center (base p) - rad (sp p)) / s.scale (base p)

/-- Graph of HJ height, as a radial front. -/
def front (u : ℝ × X → Y) : RadGraph where
  r y := s.radius y.1 y.2 (u y).1

/-- Brief past beyond the layer. -/
def Far (g : V 4 → Mat 4 4) (o : ℝ) : Prop :=
  ∀ ε > 0, ∃ D, ∀ p q, (Lor.ofSlice g).Causal (chamber (Iio o)) q p → 1 < s.height p →
    ε ≤ s.center (base p) - rad (sp p) → p 0 - q 0 ≤ D

/-- Hypotheses for the graph transfer and smooth-cap argument. The momentum
passed to H is the slope multiplied by τ. H is required to compute
the support function only in the height box and on the sphere. -/
structure Valid (g : V 4 → Mat 4 4) (o τ : ℝ) (H : ℝ × X × Y → ℝ) : Prop where
  center_cd : ContDiff ℝ ∞ s.center
  scale_cd : ContDiff ℝ ∞ s.scale
  pos : ∀ y, 0 < s.scale y
  width {t x z} : t < o → rad x = 1 → |z| ≤ 1 → s.radius t x z ∈ Ioo rim stop
  shrinks : ∀ ε > 0, ∀ᶠ t in atBot, ∀ x, rad x = 1 → s.scale (t, x) ≤ ε
  far : s.Far g o
  support (t x z) (p : X →L[ℝ] ℝ) : t < o → rad x = 1 → |z| ≤ 1 →
    let P := s.place t x z
    IsGreatest ((fun v => fderiv ℝ s.height P v - τ⁻¹ * p (fderiv ℝ base P v).2) ''
      {v | (Cone.ofSlice (g P)).causal v ∧ v 0 = 1}) (H (t, x, z, p))
  smooth (t x z p) : t < o → rad x = 1 → |z| ≤ 1 →
    ContDiffAt ℝ ∞ g (s.place t x z) → ContDiffAt ℝ ∞ (HJ.char τ H) (t, x, z, p)

/-- Conclusions for the HJ radial front from an ancient solution. -/
structure Transfer (g : V 4 → Mat 4 4) (o τ : ℝ) (H : ℝ × X × Y → ℝ) (J : ℕ)
    (u : ℝ × X → Y) : Prop where
  reg : (s.front u).Reg J (Iio o)
  outflow : (s.front u).Outflow g (Iio o)
  brief : (s.front u).BriefPast g (Iio o)
  tangent {t x} : t < o → rad x = 1 → x ⬝ᵥ (HJ.char τ H (t, x, u (t, x))).1 = 0
  causal {t x} : t < o → rad x = 1 →
    let v := (HJ.char τ H (t, x, u (t, x))).1
    (Cone.ofSlice (g ((s.front u).pt (t, x)))).causal
      (fderiv ℝ (s.front u).pt (t, x) (1, v))

end Gauge

class GaugeAPI : Prop where
  transfer {s : Gauge} {g : V 4 → Mat 4 4} {o τ : ℝ} {H : ℝ × X × Y → ℝ}
      {J : ℕ} {T : ℝ} {cap : Set X} {R : ℝ} {u : ℝ × X → Y}
      (hs : s.Valid g o τ H)
      (hg : ∀ p ∈ chamber (Iio o), ContDiffAt ℝ 1 g p ∧ ∀ᶠ q in 𝓝 p, Sliced (g q))
      (hout : HJ.Output τ H J T cap R u) (ho : o ≤ T) (hJ : 2 ≤ J) (hr : HJ.Reg τ H) :
    s.Transfer g o τ H J u

namespace Gauge
namespace Valid
export GaugeAPI (transfer)
end Valid

variable {s : Gauge} {t z : ℝ} {x : V 3} {p : V 4}

@[simp] lemma place_time (s : Gauge) (t x z) : s.place t x z 0 = t := rfl

lemma sp_place (s : Gauge) (t x z) : sp (s.place t x z) = s.radius t x z • x := sp_tx ..

lemma rad_place (hx : rad x = 1) (hr : 0 < s.radius t x z) :
    rad (sp (s.place t x z)) = s.radius t x z := by
  rw [sp_place, rad_smul, hx, mul_one, abs_of_pos hr]

lemma base_place (hx : rad x = 1) (hr : 0 < s.radius t x z) :
    base (s.place t x z) = (t, x) := by
  rw [base, place_time, sp_place, angle_smul hr, angle_eq hx]

lemma radius_height (hs : s.scale (base p) ≠ 0) :
    s.radius (base p).1 (base p).2 (s.height p) = rad (sp p) := by
  rw [radius, Prod.mk.eta, height, mul_div_cancel₀ _ hs, sub_sub_cancel]

lemma place_height (hs : s.scale (base p) ≠ 0) :
    s.place (base p).1 (base p).2 (s.height p) = p := by
  rw [place, radius_height hs]
  exact (congrArg (tx _) (rad_smul_angle _)).trans (tx_sp _)

lemma height_place (hx : rad x = 1) (hr : 0 < s.radius t x z) (hs : s.scale (t, x) ≠ 0) :
    s.height (s.place t x z) = z := by
  rw [height, base_place hx hr, rad_place hx hr, radius, sub_sub_cancel,
    mul_div_cancel_left₀ _ hs]

lemma front_pt (s : Gauge) (u : ℝ × X → Y) (y : ℝ × X) :
    (s.front u).pt y = s.place y.1 y.2 (u y).1 := rfl

lemma front_gap (u : ℝ × X → Y) (hs : s.scale (base p) ≠ 0) :
    (s.front u).gap p = s.scale (base p) * ((u (base p)).1 - s.height p) := by
  change rad (sp p) - (s.center (base p) - _) = _
  rw [height, mul_sub, mul_div_cancel₀ _ hs]
  ring

lemma front_gap_neg (u : ℝ × X → Y) (hs : 0 < s.scale (base p)) :
    (s.front u).gap p < 0 ↔ (u (base p)).1 < s.height p := by
  rw [front_gap u hs.ne', ← smul_eq_mul, smul_neg_iff_of_pos_left hs, sub_neg]

lemma height_cd {k : ℕ∞ω} (hp : sp p ≠ 0) (hc : ContDiffAt ℝ k s.center (base p))
    (hd : ContDiffAt ℝ k s.scale (base p)) (hs : s.scale (base p) ≠ 0) :
    ContDiffAt ℝ k s.height p :=
  let hb := cd_base (k := k) hp
  have hrad : ContDiffAt ℝ k (fun q => rad (sp q)) p :=
    (contDiffAt_rad hp).comp p (txCLE 3).symm.contDiff.contDiffAt.snd
  ((hc.comp p hb).sub hrad).div (hd.comp p hb) hs

lemma front_cd {u : ℝ × X → Y} {y : ℝ × X} {k : ℕ∞ω}
    (hc : ContDiffAt ℝ k s.center y) (hd : ContDiffAt ℝ k s.scale y)
    (hu : ContDiffAt ℝ k u y) :
    ContDiffAt ℝ k (s.front u).r y :=
  hc.sub (hd.mul hu.fst)

lemma fderiv_height (hp : sp p ≠ 0) (hc : ContDiffAt ℝ 1 s.center (base p))
    (hd : ContDiffAt ℝ 1 s.scale (base p)) (hs : s.scale (base p) ≠ 0)
    (v : V 4) :
    s.scale (base p) * fderiv ℝ s.height p v =
      fderiv ℝ s.center (base p) (fderiv ℝ base p v) -
        s.height p * fderiv ℝ s.scale (base p) (fderiv ℝ base p v) -
        fderiv ℝ (fun q => rad (sp q)) p v := by
  have hb : DifferentiableAt ℝ base p := (cd_base hp).differentiableAt one_ne_zero
  have hr : DifferentiableAt ℝ (fun q => rad (sp q)) p :=
    ((contDiffAt_rad hp).comp p (txCLE 3).symm.contDiff.contDiffAt.snd).differentiableAt
      one_ne_zero
  have hh := (height_cd hp hc hd hs).differentiableAt one_ne_zero
  replace hc := hc.differentiableAt one_ne_zero
  replace hd := hd.differentiableAt one_ne_zero
  have hrhs := (hc.hasFDerivAt.comp p hb.hasFDerivAt).sub hr.hasFDerivAt
  have hlhs := (hd.hasFDerivAt.comp p hb.hasFDerivAt).mul hh.hasFDerivAt
  have he : (s.scale ∘ base) * s.height =ᶠ[𝓝 p] (s.center ∘ base) - (fun q => rad (sp q)) := by
    filter_upwards [(hd.comp p hb).continuousAt.eventually_ne hs] with q hq
    exact mul_div_cancel₀ _ hq
  have he' := DFunLike.congr_fun (hlhs.unique (hrhs.congr_of_eventuallyEq he)) v
  simp at he'
  linarith only [he']

end Gauge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
