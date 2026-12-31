module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Phys.FastPhaseBootstrapConditions
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.WeakMomentTests
import OAI.Analysis.Analytic.BanachSpace.Holo.HolomorphicFamilies

/-!
# Starting the fast caps; consequences of the weak caps

Between the weak caps (`Limit`) and the strong, we'll need a velocity
bootstrap. Here are the **first** estimates, not yet relying on a
weak-moment result. The moment target (`Match`) and its initial
field input (`Mirror`) are also here for use in `Comparison`.

## Direct consequences

Physical bounds read directly off frames; crude-high interpolation
on tails. Note we don't have a global bound of the same quality for
the *curl* of all the tangent potentials—only the active one.
-/

open OAI.Analysis.Analytic.BanachSpace OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric
open scoped ContDiff FastVector FastVorticity

namespace VorticityPreparation.LayerGeneration.Phys.Fast.Limit
open VortexLayer LP

variable {d : Rigging} {k : ℕ} {x : Exposure d k} {t : ℝ} (h : Limit x t)
include h

/-- Away from the packet, tail interpolation, including for the gauged variation. -/
lemma tail_w {i y} (hy : flame d i t y ≤ 0.928) (δ) :
    JetBoundAt 1 1 1 (x.vor i δ t) y (d.p.bond 8900)⁻¹ := by
  have jet : JetBoundOn (2 * 2) 1 d.p.V⁻¹ (x.m i δ t)
    (closedBall y d.p.V⁻¹) (d.p.tierBudget 266000) :=
    fun z _ => ((h.mHigh i δ).down 4 |>.atX h.now z).shrink (by payfund [])
  have low := jet.interp_half (by payfund [])
    (fun z hz => (h.current.tail i z (h.thermal i hy hz)).1 δ)
  have a := low.scale (show 1 ≤ d.p.V by payfund [])
  rw [mul_inv_cancel₀ (by payfund [])] at a
  rw [← h.curl_m i δ]
  apply (a.curl (k := 1) one_pos).weaken
  norm_num [pdCost]
  payfund [interpCost_one_le, interpCost_pos 1]

attribute [local trop_rule] norm_transp norm_cross_le

/-- Active prices extend to the entire chart. -/
lemma pairing {y z} (hz : Label d t y z) :
    Pairing x t y (col d t z) (col d t z).inverse (2 * factor d) := by
  by_cases hy : 0.08 ≤ d.ufire t y
  · exact h.current.active hy hz
  have hc : flame d .A t y ≤ 0.08 := le_of_not_ge hy
  intro δ
  constructor
  · payfund [h.norm_col hz.1, h.prices, (h.current.tail .A y (hc.trans (by norm_num))).1 δ]
  · payfund [h.norm_inv hz.1, h.prices, (h.tail_w (hc.trans (by norm_num)) δ).norm_le]

lemma active (y δ) :
    ‖x.m .A δ t y‖ ≤ rate d t * (2 * factor d * M d) ∧
      ‖x.vor .A δ t y‖ ≤ span d t * (2 * factor d * N d) := by
  by_cases hy : flame d .A t y ≤ 0.928
  · constructor
    · payfund [(h.current.tail .A y (hy.trans (by norm_num))).1 δ, h.prices]
    · payfund [(h.tail_w hy δ).norm_le, h.prices]
  obtain ⟨z, hz⟩ := h.torch.label _ h.now (show 0 < flame d .A t y by linarith only [hy])
  obtain ⟨m, v⟩ := h.pairing hz δ
  constructor
  · rw [← h.cancel_m hz.1 (x.m ..)]
    pay [m, h.norm_inv hz.1]
  · rw [← h.cancel_v hz.1 (x.vor ..)]
    pay [v, h.norm_col hz.1]

lemma active_m (δ y) :
    ‖x.m .A δ t y‖ ≤ d.p.E ^ (-27 : ℝ) / d.p.V :=
  (h.active y δ).1.trans (by payfund [h.prices])

lemma active_w (δ y) :
    ‖x.vor .A δ t y‖ ≤ d.p.E ^ (-29 : ℝ) :=
  (h.active y δ).2.trans (by payfund [h.prices])

lemma global_m (i δ y) :
    ‖x.m i δ t y‖ ≤ d.p.Ts ^ 210 / d.p.V := by
  cases i
  · payfund [h.active_m δ y]
  · payfund [(h.current.spec y).1 δ, h.deck]
  · payfund [(h.current.pilot y).1 δ]

lemma global_w (i y) :
    ‖x.vor i false t y‖ ≤ d.p.E ^ (-29 : ℝ) := by
  cases i
  · exact h.active_w _ y
  · payfund [(h.current.spec y).2, h.deck]
  · payfund [(h.current.pilot y).2]

lemma sonar [SonarLaw d.p ℝ] {i δ A} (ha : ∀ y, ‖x.m i δ t y‖ ≤ A)
    (lo : (d.p.tierBudget 299000)⁻¹ ≤ A) {r} (hr : r ∈ Ioc 0 d.L) :
    SonarAt d.p d.L (x.vor i δ t) A r := by
  refine SonarLaw.read (m := x.m i δ t) ⟨⟨?_, ?_⟩,
    ((h.mHigh i δ).down 2).slice h.now, h.curl_m i δ, ?_, ha, lo⟩ _ hr
  · payfund [h.length_lower]
  · payfund [h.lengthShort]
  · exact (((h.wHigh i δ).down 1).bc h.now).trans (by payfund [])

private lemma wedge_bound (δ) {z} (hz : z ∈ d.U.dom) {v : R3} (hv : ‖v‖ ≤ 1) :
    ‖cross (x.vor .A δ t (d.U.F t z)) (col d t z v)‖ ≤ d.p.E ^ (-27 : ℝ) / d.p.V := by
  rw [← h.cancel_m hz (cross ..), h.wedge hz]
  rw [← mul_apply_eq_comp (col d t z).inverse (col d t z),
    mat_inverse_mul (h.det_ne hz), one_apply_eq_self]
  payfund [hv, h.prices, h.norm_inv hz, (h.pairing (Chart.labelAt_self _ _ hz) δ).2]

-- Propagate `wedge_bound` at a chart point to all the box, allowing
-- the direction to vary with the columns (pairwise Lipschitz law).
private lemma steer (δ) {z} (hz : z ∈ d.U.dom) {v : R3} (hv : ‖v‖ ≤ 1) :
    Steer (d.U.F t z) (col d t z v) (x.vor .A δ t) d.L d.p.geo 0
      (d.p.E ^ (-27 : ℝ) / d.p.V) := by
  refine ⟨fun y a => ∃ z ∈ d.U.dom, y = d.U.F t z ∧ a = col d t z v, ⟨_, hz, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ _ _ _ ⟨_, hw, rfl, rfl⟩ ⟨_, hu, rfl, rfl⟩
    rw [dist_eq_norm, ← sub_apply, zero_add]
    pay [h.across hw hu, hv]
  · payfund [h.norm_col hz, h.prices, hv]
  · intro y hy
    by_cases ha : 0 < d.ufire t y
    · obtain ⟨w, hw, rfl⟩ := h.active_at hy ha
      right
      refine ⟨?_, _, ⟨_, hw, rfl, rfl⟩, ?_⟩
      · payfund [h.chartU.near t h.row _ hw, h.length_lower]
      · simpa using h.wedge_bound δ hw hv
    · left
      payfund [(h.tail_w (i := .A) ((not_lt.mp ha).trans (by norm_num)) δ).norm_le]

/-- Directional BS estimate in active chart. -/
lemma active_bs [SonarLaw d.p ℝ] (δ) {z} (hz : z ∈ d.U.dom) {r}
    (hr : r ∈ Ioc 0 d.L) :
    let f := biotSavart r (x.vor .A δ t)
    ‖f (d.U.F t z)‖ ≤ d.p.E ^ (-26 : ℝ) / d.p.V ∧
      ‖fderiv ℝ f (d.U.F t z) * col d t z‖ ≤ d.p.E ^ (-26 : ℝ) / d.p.V := by
  have snd := h.sonar (h.active_m δ) (by payfund []) hr
  refine ⟨(snd.sup _).trans (by payfund []),
    ContinuousLinearMap.opNorm_le_of_unit_norm (by pay []) (fun v hv => ?_)⟩
  exact (snd.steer (h.chartU.fits.mem_box_F h.row hz)
    (by payfund []) le_rfl (by pay [])
    (h.active_w δ) (h.steer δ hz hv.le)).trans (by payfund [])

end VorticityPreparation.LayerGeneration.Phys.Fast.Limit

/-!
## Global velocity bounds

Before pricing fast directions of the velocity, we need
good absolute bounds at spectator locations to control the weak
transport. These follow just from the caps.
-/

namespace VorticityPreparation.LayerGeneration.Phys

variable {d : Rigging} {k : ℕ}

/-- Velocity contribution from outside the family, above background. -/
def Exposure.env (x : Exposure d k) (δ) (t : ℝ) :=
  x.v δ t - biotSavart d.L (x.total.vortex δ t)

namespace Fast

open VortexLayer LP

/-- Biot–Savart radii including the full box size. -/
abbrev Ranges (d : Rigging) := Ioc 0 d.L

variable {x : Exposure d k} {t r : ℝ}

lemma Zone.range (h : Zone d t) : d.L ∈ Ranges d :=
  ⟨h.length_pos, le_rfl⟩

namespace View
variable (h : View x t)
include h

lemma air (δ) : SpatiallyPeriodic 1 d.L (x.v δ t) := by
  cases δ
  · exact (((h.drift.v.down 1).slice h.now).sub
      ((h.cx_H _).of_le (by simp) |>.slice t h.now))
  · exact (h.drift.v'.down 1).slice h.now

lemma env (δ y) :
    JetBoundAt 1 1 1 (x.env δ t) y (d.p.T ^ (-0.92 : ℝ) / d.p.V) := by
  cases δ
  · exact (h.supply.err t h.now y trivial).weaken (by rw [fee_cold h.fast.2]; payfund [])
  · exact (h.supply.tangent t h.now y trivial).weaken (by rw [fee_cold h.fast.2]; payfund [])

variable [KernelTheory]

lemma bs_sum (δ) (hr : 0 < r) :
    biotSavart r (x.total.vortex δ t) = biotSavart r (x.vor .A δ t) +
      biotSavart r (x.vor .S δ t) + biotSavart r (x.vor .P δ t) := by
  have c i := ((h.wHigh i δ).slice h.now).smooth.continuous
  rw [h.sum _ _ h.now, biotSavart_add ((c _).add (c _))
    (c _) (.inl hr), biotSavart_add (c _) (c _) (.inl hr)]

lemma v_sum (δ) : x.v δ t =
    biotSavart d.L (x.vor .A δ t) + biotSavart d.L (x.vor .S δ t) +
      biotSavart d.L (x.vor .P δ t) + x.env δ t := by
  rw [Exposure.env, ← h.bs_sum _ h.length_pos, add_sub_cancel]

lemma derivative (δ y) :
    fderiv ℝ (x.v δ t) y =
      fderiv ℝ (biotSavart d.L (x.vor .A δ t)) y +
      fderiv ℝ (biotSavart d.L (x.vor .S δ t)) y +
      fderiv ℝ (biotSavart d.L (x.vor .P δ t)) y +
      fderiv ℝ (x.env δ t) y := by
  have c i := ((((h.wHigh i δ).slice h.now).biotSavart h.length_pos).smooth.differentiable
    (by norm_num) y).hasFDerivAt
  rw [h.v_sum]
  exact ((((c _).add (c _)).add (c _)).add
    ((h.env δ y).smooth.differentiableAt (by simp)).hasFDerivAt).fderiv

end View

namespace Limit

variable [SonarLaw d.p ℝ] [KernelTheory] (h : Limit x t)
include h

omit [KernelTheory] in
private lemma read (i δ) :
    SonarAt d.p d.L (x.vor i δ t) (d.p.Ts ^ 210 / d.p.V) d.L :=
  h.sonar (h.global_m i δ) (by payfund []) h.range

lemma overlay (δ y) : ‖x.v δ t y‖ ≤ d.p.Ts ^ 220 / d.p.V := by
  rw [h.v_sum]; simp only [Pi.add_apply]
  payfund [(h.read .A δ).sup y, (h.read .S δ).sup y, (h.read .P δ).sup y, (h.env δ y).norm_le]

lemma strain (y) : ‖fderiv ℝ (x.v false t) y‖ ≤ d.p.E ^ (-28 : ℝ) := by
  have g i := (h.read i false).grad (by payfund []) (h.global_w i) y
  rw [h.derivative]
  payfund [g .A, g .S, g .P, (h.env false y).fderiv_le one_pos le_rfl]

private lemma parked_at {z} (hz : z ∈ d.spec.dom) :
    ‖fderiv ℝ (x.v false t) (d.spec.F t z)‖ ≤ d.p.V ^ (-0.30 : ℝ) := by
  have b (i) (y) (hy : y ∈ closedBall (d.spec.F t z) (radius d)) :
      ‖x.vor i false t y‖ ≤ d.p.V ^ (-0.32 : ℝ) := by
    cases i
    · payfund [(h.current.tail .A y ((h.away hz hy).trans (by norm_num))).2]
    · payfund [(h.current.spec y).2, h.deck]
    · payfund [(h.current.pilot y).2]
  have g i := (h.read i false).far (by constructor <;> payfund []) (b i)
  rw [h.derivative]
  payfund [g .A, g .S, g .P, (h.env false (d.spec.F t z)).fderiv_le one_pos le_rfl]

/-- Stronger residual strain estimate on the spectator. -/
lemma parked {y} (hy : 0 < d.sfire t y) :
    ‖fderiv ℝ (x.v false t) y‖ ≤ d.p.V ^ (-0.30 : ℝ) := by
  obtain ⟨z, hz, j, rfl⟩ := h.spect.label _ h.now hy
  rw [(h.air false).per.fderiv.perShift]
  exact h.parked_at hz

end Limit
end Fast

/-! ## The moment target -/

variable {t : ℝ} {x : Exposure d k}

namespace Exposure

/-- Against the nominal model. The variation compares against zero. -/
def ideal (x : Exposure d k) : Bool → VF ℝ
  | false => x.w.r.m
  | true => 0

lemma ideal_reg (x : Exposure d k) (δ) :
    CxPer ∞ d.L (x.ideal δ) (Icc start d.g) := by
  cases δ
  · exact x.w.license.ripple.ideal.reg
  · exact CxPer.zero

end Exposure

namespace Fast

/-- Cost allowed in a moment test. -/
def weight (d : Rigging) := d.p.E ^ 500

attribute [trop_rule] weight.eq_1

/-- Weak agreement of spectator impulse with nominal.
A key intermediate target for velocity estimates. -/
def Match (x : Exposure d k) (t : ℝ) : Prop :=
  ∀ δ, Quiet d.L (x.m .S δ t - x.ideal δ t) (weight d)
    (d.p.Ts ^ (-0.0001 : ℝ) / d.p.V)

lemma View.time (h : View x t) : t ∈ Icc start d.g := ⟨h.shelf.1, h.fast.2⟩

end Fast
end VorticityPreparation.LayerGeneration.Phys

/-!
## Mirroring at release

Derivative pay and quadratic remainder by disk bounds. Applied both
to the caps and to the moment calculation at release.
-/

open Filter Topology

namespace VorticityPreparation.LayerGeneration.Phys.Fast

open Tour Chamber

/-- Complex extension on `halo`. -/
structure Mirror (d : Rigging) (f : ℝ → R3) (g : ℂ → C3) : Prop where
  hol : DifferentiableOn ℂ g (halo d.p)
  trace : ∀ u : ℝ, |u| ≤ 1 → g u = ofRealVec ℂ (f u)

namespace Mirror

variable {d : Rigging} {f : ℝ → R3} {g : ℂ → C3}

lemma value (h : Mirror d f g) {u} (hu : |u| ≤ 0.87) : ‖f u‖ = ‖g u‖ := by
  rw [h.trace u (hu.trans (by norm_num))]; simp

variable {u : ℝ} (h : Mirror d f g) (hu : |u| ≤ 0.87)
include h hu

lemma tangent : ofRealVec ℂ (deriv f u) = deriv g u := by
  have slope := (h.hol.differentiableAt (Taper.isOpen_disk.mem_nhds
    (halo_spread hu (mem_ball_self (by pay []))))).hasDerivAt
  have c : HasDerivAt (fun w => ofRealVec ℂ (f w)) (deriv g u) u := by
    have g' : HasDerivAt (fun w : ℝ => g w) (deriv g u) u := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using!
        slope.scomp u (Complex.ofRealCLM.hasDerivAt (x := u))
    exact g'.congr_of_eventuallyEq
      ((continuousAt_id.abs.eventually (gt_mem_nhds (hu.trans_lt (by norm_num)))).mono
        fun w hw => (h.trace w hw.le).symm)
  have e : DifferentiableAt ℝ f u := by
    simpa [Function.comp_def] using (reVec ℂ).differentiableAt.comp u c.differentiableAt
  exact ((ofRealVec ℂ).hasFDerivAt.comp_hasDerivAt u e.hasDerivAt).unique c

lemma bound {M} (b : ∀ z ∈ halo d.p, ‖g z‖ ≤ M) :
    max ‖f u‖ ‖deriv f u‖ ≤ d.p.D ^ (-1e-4 : ℝ) * M := by
  have x := mem_ball_self (x := (u : ℂ)) (show 0 < d.p.D ^ (1e-5 : ℝ) by pay [])
  have w := halo_spread (d := d) hu
  have a := Holo.norm_dslope_le (by pay []) (h.hol.mono w) (fun _ hz => b _ (w hz)) x
  rw [dslope_same, ← h.tangent hu, norm_ofRealVec] at a
  rw [h.value hu]
  payfund [a, b _ (w x)]

lemma remainder {M r : ℝ} (b : ∀ z ∈ halo d.p, ‖g z‖ ≤ M)
    (hr : 0 < r) (rr : r < d.p.D ^ (1e-5 : ℝ)) :
    ‖r⁻¹ • (f (u + r) - f u) - deriv f u‖ ≤ d.p.D ^ (-1e-4 : ℝ) * M * r := by
  have w := halo_spread (d := d) hu
  have z : ((u + r : ℝ) : ℂ) ∈ ball (u : ℂ) (d.p.D ^ (1e-5 : ℝ)) := by
    simpa [mem_ball, dist_eq_norm, hr, abs_of_pos] using rr
  have ne : ((u + r : ℝ) : ℂ) ≠ ↑u := by simpa using hr.ne'
  have a := Holo.dist_dslope_le (hr.trans rr) (h.hol.mono w) (fun _ hz => b _ (w hz)) z
  rw [dist_eq_norm, dist_eq_norm, dslope_same, dslope_of_ne _ ne, slope_def_module,
    h.trace (u + r) (by simpa only [Complex.norm_real] using! Taper.bounded (w z)),
    h.trace u (hu.trans (by norm_num)), ← h.tangent hu, Complex.ofReal_add,
    add_sub_cancel_left, ← Complex.ofReal_inv,
    Complex.norm_real, Complex.coe_smul, ← map_sub, ← map_smul, ← map_sub, norm_ofRealVec] at a
  payfund [a, b _ (w z), hr]

end Mirror

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]
variable {d : Rigging} {k : ℕ}

/-- A complex packet field at release (impulse/curl switch `σ`). -/
def window (w : Tour d k) (i : Tag) (σ : Bool) (y) (z : ℂ) :=
  ((w.post z).stack.get i).field σ release y

/-- Real cut. -/
def shore (w : Tour d k) (i : Tag) (σ : Bool) (y) (u : ℝ) :=
  ((w.sea u).get i).field σ release y

lemma secure {w : Tour d k} (h : w.Released) (i σ y) :
    Mirror d (shore w i σ y) (window w i σ y) := by
  constructor
  · exact h.seedHP σ i y
  · intro u hu
    have g := h.chord hu
    have e : ((w.sea u).get i).field σ release =
        ((w.post u).stack.get i).field σ release := by
      cases σ
      · exact (g.moored le_rfl i).1
      · exact (g.moored le_rfl i).2
    rw [shore, e]
    exact congrFun (g.cast_field i σ) y

/-- Real and derivative caps from complex bounds at release.
The gauge starts at zero. -/
lemma View.launch {x : Exposure d k} {t} (h : View x t)
    {i y A B} (g : ∀ z : ℂ, x.w.Harbor z →
      ((x.w.post z).stack.get i).Box release y A B)
    (δ : Bool) :
    ‖x.m i δ release y‖ ≤ d.p.D ^ (-1e-4 : ℝ) * A ∧
    ‖x.vor i δ release y‖ ≤ d.p.D ^ (-1e-4 : ℝ) * B := by
  have m := max_le_iff.mp ((secure h.released i false y).bound h.small
    (fun z hz => (g z (h.released.disk hz)).1))
  have v := max_le_iff.mp ((secure h.released i true y).bound h.small
    (fun z hz => (g z (h.released.disk hz)).2))
  cases δ
  · exact ⟨m.1, v.1⟩
  rw [x.g_start]
  rcases x with ⟨w, u, _ | _⟩
  · change ‖(0 : R3)‖ ≤ _ ∧ ‖(0 : R3)‖ ≤ _
    rw [norm_zero]
    exact ⟨(norm_nonneg _).trans m.1, (norm_nonneg _).trans v.1⟩
  · exact ⟨m.2, v.2⟩

end VorticityPreparation.LayerGeneration.Phys.Fast

/-!
## Launching the caps

Dams at release for all three emitters suffice for the strong caps,
with slack to feed the local frame laws. This includes tangent
vorticity on the active.
-/

namespace VorticityPreparation.LayerGeneration.Phys.Fast

open LP VortexLayer Bleaching Chamber Tour
open scoped Mint

variable {d : Rigging} {k : ℕ} {t : ℝ} {x : Exposure d k}

-- Initial costs, stricter than the strong caps: active loss,
-- tail, and spectator and pilot pairs.
def capital (d : Rigging) := d.p.D ^ (-0.09 : ℝ)
def tail (d : Rigging) := (d.p.bond 13500)⁻¹
def sM (d : Rigging) := d.p.Ts ^ 140 / d.p.V / d.W release ^ 2
def sW (d : Rigging) := d.p.Ts ^ 140 / d.p.V ^ (0.33 : ℝ) / d.W release ^ 2
def pM (d : Rigging) := d.p.V ^ (-1.33 : ℝ)
def pW (d : Rigging) := d.p.V ^ (-0.66 : ℝ)

attribute [trop_rule] capital.eq_1 tail.eq_1 sM.eq_1 sW.eq_1 pM.eq_1 pW.eq_1

/-- Caps with margins at release; used to start the frame estimates. -/
structure Purse (x : Exposure d k) : Prop where
  savings (y) : Wave x .S release y (sM d) (sW d)
  pilot (y) : Wave x .P release y (pM d) (pW d)
  cold {i y} : flame d i release y ≤ 0.98 → Wave x i release y (tail d) (tail d)
  cash {y z} : Label d release y z →
    Pairing x release y (col d release z) (col d release z).inverse (capital d)

lemma Wave.up {i y a b c e} (h : Wave x i t y a b) (ha : a ≤ c) (hb : b ≤ e) :
    Wave x i t y c e :=
  ⟨fun δ => (h.1 δ).trans ha, h.2.trans hb⟩

lemma Purse.strong (p : Purse x) (h : Zone d release) : Strong x release where
  spec y := (p.savings y).up (by payfund [h.deck]) (by payfund [h.deck])
  pilot y := (p.pilot y).up (by payfund []) (by payfund [])
  tail i y hy := (p.cold (hy.trans (by norm_num))).up (by payfund []) (by payfund [])
  active _ hz δ := ⟨(p.cash hz δ).1.trans (by payfund [h.prices]),
    (p.cash hz δ).2.trans (by payfund [h.prices])⟩

namespace View
variable (h : View x t)
include h

lemma opening : Zone d release := h.zone.sub h.left

lemma cold_disk {u : ℂ} (g : x.w.Harbor u)
    {i y} (ym : y ∈ perBox d.L) (hy : flame d i release y ≤ 0.98) :
    ((x.w.post u).stack.get i).Box release y (d.p.bond 14000)⁻¹ (d.p.bond 14000)⁻¹ := by
  cases i with
  | A =>
    apply g.off_body ym
    rintro ⟨z, hz, rfl⟩
    change 0.995 ≤ d.n.U.hot z at hz
    have hc : z ∈ d.U.dom := h.chartU.hot z ((by norm_num : (0 : ℝ) < 0.995).trans_le hz)
    have e : flame d .A release (d.U.F release z) = _ :=
      h.torch.push release h.left (Chart.labelAt_self _ _ hc)
    rw [e] at hy
    linarith only [hy, hz]
  | S =>
    exact ((g.storage ⟨before, le_rfl⟩).tail y (hy.trans (by norm_num))).relax
      (by payfund []) (by payfund [])
  | P =>
    refine (g.off_pilot ym ?_).relax (by payfund []) (by payfund [])
    intro near
    obtain ⟨z, hz, rfl⟩ := h.safe.parked near
    change d.pilotBase.hot z = 1 at hz
    have hc : z ∈ d.pilot.dom := h.chartPilot.hot z (hz.symm ▸ zero_lt_one)
    have e : flame d .P release (d.pilot.F release z) = _ :=
      h.pilot.push release h.left (Chart.labelAt_self _ _ hc)
    rw [e, hz] at hy
    norm_num at hy

variable [KernelTheory] [Chamber.ViscousTheory] [Chamber.HolTheory]

private lemma on_launch {i y A B} (g : ∀ z : ℂ, x.w.Harbor z →
      ((x.w.post z).stack.get i).Box release y A B) :
    Wave x i release y (d.p.D ^ (-1e-4 : ℝ) * A) (d.p.D ^ (-1e-4 : ℝ) * B) :=
  ⟨fun _ => (h.launch g _).1, (h.launch g _).2⟩

lemma purse : Purse x where
  savings y :=
    (h.on_launch (i := .S) (fun _ g => (g.storage ⟨before, le_rfl⟩).box y)).up
      (by payfund [h.opening.docks]) (by payfund [h.opening.docks])
  pilot y := (h.on_launch (i := .P) (fun _ g => (g.dock y).2)).up
    (by payfund [h.pitch]) (by payfund [h.pitch])
  cold {i y} hy := by
    obtain ⟨j, hj⟩ := exists_shift_mem_perBox h.length_pos y
    have p : IsPer d.L (flame d i release) := (h.mask i).reg.per _ h.left
    rw [← p.perShift y j] at hy
    have a := h.on_launch (fun _ g => h.cold_disk g hj hy)
    constructor
    · intro δ; rw [← ((h.mHigh i δ).slice h.left).per.perShift y j]
      exact (a.1 δ).trans (by payfund [])
    · rw [← ((h.wHigh i false).slice h.left).per.perShift y j]
      exact a.2.trans (by payfund [])
  cash {y z} hz δ := by
    have e := h.launch (i := .A) (fun _ g => (g.dock y).1) δ
    have u := h.opening
    have r := h.timing.release_depth
    constructor
    · payfund [e.1, norm_transp (col d release z), u.norm_col hz.1, u.prices, r.1, r.2]
    · payfund [e.2, u.norm_inv hz.1, u.prices, r.1, r.2]

end View
end VorticityPreparation.LayerGeneration.Phys.Fast

end

end OAI.MathematicalPhysics.NavierStokes
