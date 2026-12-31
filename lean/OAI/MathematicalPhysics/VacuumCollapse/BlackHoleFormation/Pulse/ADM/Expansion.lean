module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADMCharge
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# First-order metric at spatial infinity

On the spacelike cone near v*x=1 in advanced null coordinates,
at every large scale r, the conformal metric is the flat sky metric
plus r⁻¹ times a profile depending smoothly on the final charges,
plus a lower order symbol. Here "every scale" is expressed with no
derivatives in r: we estimate full Cartesian spacetime jets on the
rescaled patch v≈x≈1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

open Set Filter Kerr SmoothBranching.Ultra
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

def patch : Set (V 4) :=
  {z | |z 0 - 1| < 0.001 ∧ |x z - 1| < 0.001}

lemma isOpen_patch : IsOpen patch :=
  (isOpen_lt ((continuous_apply 0).sub continuous_const).abs continuous_const).inter
    (isOpen_lt (continuous_x.sub continuous_const).abs continuous_const)

lemma patch_bounds {z} (hz : z ∈ patch) :
    x z ∈ Ioo 0 2 ∧ z 0 * x z ∈ Ioo 0.997 1.003 := by
  obtain ⟨hv, hx⟩ := hz
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add] at hv hx
  have p : (0 : ℝ) < -0.001 + 1 := by norm_num
  refine ⟨⟨p.trans hx.1, hx.2.trans (by norm_num)⟩, ?_, ?_⟩
  · exact lt_trans (by norm_num) (mul_lt_mul'' hv.1 hx.1 p.le p.le)
  · exact (mul_lt_mul'' hv.2 hx.2 (p.trans hv.1).le (p.trans hx.1).le).trans (by norm_num)

lemma lt_two {z} (hz : z ∈ patch) : x z < 2 := (patch_bounds hz).1.2

lemma Charge.Smooth.const {c : Charge} (hc : c.Smooth) : Charge.Joint (fun _ => c) :=
  fun z q hq => (hc q hq).comp (z, q) contDiffAt_snd

structure Expansion where
  g : Charge → V 4 → Mat 4 4
  ext {c d} : (∀ q, q ≠ 0 → c q = d q) → g c = g d
  sch {c : Charge} {m : ℝ} : c.Sch m → ∀ z ∈ patch, ∀ u v,
    bil (g c z) u v = 2 * m * x z ^ 3 * u 0 * v 0
  smooth {c : ℝ × ℝ → Charge} (hc : Charge.Joint c)
    (w : ℝ × ℝ) (z) : z ∈ patch →
      ContDiffAt ℝ ∞ (Function.uncurry (g ∘ c)) (w, z)

lemma Expansion.cd (E : Expansion) {c : Charge} (hc : c.Smooth)
    {z} (hz : z ∈ patch) : ContDiffAt ℝ ∞ (E.g c) z :=
  (E.smooth hc.const 0 z hz).comp z
    (contDiffAt_const.prodMk contDiffAt_id)

def Expansion.Fits (E : Expansion) (k : ℕ) (c : Charge) (g : V 4 → Mat 4 4) : Prop :=
  ∀ (r : Hy ℝ), Near atTop r → ∀ z₀ ∈ patch, ∀ z : Hy (V 4), Near (𝓝 z₀) z →
    JetAt .base k (r ^ (-1.875 : ℝ))
      (Coord.pullback (zoom r) g - sky (-1) - r⁻¹ • E.g c) z

lemma Expansion.Fits.congr {E : Expansion} {k : ℕ} {c : Charge} {g h : V 4 → Mat 4 4}
    (hg : E.Fits k c g)
    (he : ∀ (r : Hy ℝ), Near atTop r → ∀ z₀ ∈ patch, ∀ z : Hy (V 4), Near (𝓝 z₀) z →
      Ev (h =ᶠ[𝓝 (zoom r z)] g)) :
    E.Fits k c h := by
  intro r hr z₀ hz₀ z hz
  apply (hg r hr z₀ hz₀ z hz).congr
  filter_upwards [hz.ev (isOpen_patch.mem_nhds hz₀), he r hr z₀ hz₀ z hz] with i hx hi
  filter_upwards [(contDiffAt_zoom (k := 1) r (lt_two hx)).continuousAt.eventually hi] with y hy
  simp only [Pi.sub_apply, Coord.pullback, hy]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ADM
