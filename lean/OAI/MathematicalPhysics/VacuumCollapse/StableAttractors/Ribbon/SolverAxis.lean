module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverSite
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Ixt

/-!
# Axis identities

At the axis the phase differential solves the null Hamilton equations
exactly. This will let us intertwine ray transport in tube coordinates
with the `ER` ray transports (for gauge, constraint, TT).
We prove exact instantaneous transfer, including vanishing of
gauge forcing of TT and autonomous conformal TT transport.

For one axis point
with exact `Axis` hypotheses, the Hamilton ODE is given by `velocity` and
`ham`; the transfers for the three channels by `constraint`, `tt_row`
and `gauge`. We then lift to tube plots: `Inner.axis`, `circular`, `focus`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

section
open ER ER.Raw
open Filter Topology

namespace Tube
open scoped Est

/-- Exact hypotheses near a point of the axis, at single parameters. -/
structure Axis (s : Span) (g : Tube) (z : ℝ × ℝ) : Prop extends Regular s g (axisPt z) where
  center_ev : ∀ᶠ w in 𝓝 z, CenterOK s g w
  align_ev : ∀ᶠ w in 𝓝 z, Test.PhaseAligned (g.A s) w
  A30 : g.A s (axisPt z) 3 0 ≠ 0
  frm : CAt 1 g.frm (axisPt z)

/-- Differential of label u in master coordinates; momentum when on axis. -/
def mom (g : Tube) (x : X 4) := g.jacBack x 0

/-- Hamilton speed factor per unit axial time. -/
def sigma (g : Tube) (s : Span) (x : X 4) :=
  s.d (x 3) / g.A s x 3 0

/-- Nonzero frame component of axial frequency. -/
def momE (g : Tube) (x : X 4) := (g.frm x).tp.mv (g.mom x) 0

namespace Axis
open scoped PD TensRing

/-! ## The axial ray -/

lemma path (z : ℝ × ℝ) :
    HasDerivAt (fun t => axisPt (z.1, t)) (Pi.single 3 1) z.2 :=
  hasDerivAt_ixt_t z.1 0 z.2

variable {s : Span} {g : Tube} {z : ℝ × ℝ}

private lemma eikonal {f : X 4 → ℝ} (hd : DifferentiableAt ℝ f (axisPt z))
    (hc : ∀ᶠ w in 𝓝 z, f (axisPt w) = 0)
    (ht : ∀ i, pd (tx i) f (axisPt z) = 0) (i : Fin 4) :
    pd i f (axisPt z) = 0 := by
  cases i using fourRows
  · have h : HasDerivAt (fun u => f (axisPt (u, z.2))) (pd 0 f (axisPt z)) z.1 :=
      hd.hasFDerivAt.comp_hasDerivAt (f := fun u => axisPt (u, z.2)) _ (hasDerivAt_ixt_u z.1 0 z.2)
    exact h.unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
      ((continuousAt_id.prodMk_nhds continuousAt_const).eventually hc))
  · exact ht 0
  · exact ht 1
  · have h : HasDerivAt (fun t => f (axisPt (z.1, t))) (pd 3 f (axisPt z)) z.2 :=
      hd.hasFDerivAt.comp_hasDerivAt _ (path z)
    exact h.unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
      ((continuousAt_const.prodMk_nhds continuousAt_id).eventually hc))

private lemma djFrame_row (g : Tube) (s : Span) (x : X 4) :
    g.djFrame s x 0 = s.d (x 3) • (g.frm x).tp.mv (g.mom x) := by
  rw [djFrame_eq, dj, Pi.smul_apply, Mat.mv_smul]
  rfl

lemma momE_eq (g : Tube) (s : Span) (x : X 4) :
    g.momE x = g.djFrame s x 0 0 / s.d (x 3) := by
  rw [djFrame_row, Pi.smul_apply, smul_eq_mul, momE, Span.d,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

lemma mom_frame_of_center (hc : CenterOK s g z) :
    (g.frm (axisPt z)).tp.mv (g.mom (axisPt z)) =
    Pi.single 0 (g.momE (axisPt z)) := by
  have h (i : Fin 4) (hi : g.djFrame s (axisPt z) 0 i = 0) :
      (g.frm (axisPt z)).tp.mv (g.mom (axisPt z)) i = 0 := by
    rw [djFrame_row, Pi.smul_apply, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left (Real.exp_pos _).ne'
  funext i; cases i using fourRows
  · rfl
  · exact h _ (hc.screen 0)
  · exact h _ (hc.screen 1)
  · exact h _ hc.null

/-- Frequency as a closed 1-form p. Differentiate the Hamiltonian evaluated
there: the term with dp is the convective derivative along ray velocity. -/
private lemma pd_energy {p : VecF} {u : TenF} {y : X 4}
    (hp : CAt 1 p y) (hu : CAt 1 u y)
    (hs : ∀ i j, pd i p y j = pd j p y i) (i : Fin 4) :
    pd i (fun w => Raw.quad (u w) (p w)) y = Raw.quad (pd i u y) (p y) +
      2 * fderiv ℝ p y (mv (u y) (p y)) i := by
  rw [fderiv_eq_sum, Finset.sum_apply]
  change _ = _ + 2 * ∑ j, mv (u y) (p y) j * pd j p y i
  unfold Raw.quad Raw.bil unpack
  pdiff
  unfold mv
  simp only [as_unpack]
  tens_ring [hs, unpack_swap (u y)]

/-- Remaining term (inverse metric derivative). -/
private lemma pd_metric {g : TenF} {y : X 4}
    (hg : CAt 1 g y) (hd : Mat.det (unpack (g y)) ≠ 0) (i) (p : X 4) :
    Raw.quad (pd i (fun w => invTen (g w)) y) p =
      -2 * freqDrift (invTen (g y)) (grad4 g y) p i := by
  rw [pd_chain i ((invTen_cAt hd).diff le_top) hg.diff1, fderiv_invTen hd]
  simp only [Raw.quad, freqDrift, bil, grad4, half, mv, unpack, Pi.neg_apply, raiseBoth_pair]
  simp only [as_unpack]
  tens_ring [unpack_swap (invTen (g y))]

private def ambientP (g : Tube) (y : X 4) : X 4 :=
  fun i => pd i g.back y 0

private def energy (g : Tube) := fun y =>
  Raw.quad (invTen (g.base.G y)) (ambientP g y)

section
variable (h : Axis s g z)

local notation "x" => axisPt z
local notation "y" => g.emb x
local notation "ξ" => g.mom x

include h

lemma align : Test.PhaseAligned (g.A s) z := h.align_ev.self_of_nhds

lemma mom_frame : (g.frm x).tp.mv ξ = Pi.single 0 (g.momE x) :=
  mom_frame_of_center h.center_ev.self_of_nhds

lemma momE_ne : g.momE x ≠ 0 := by
  rw [momE_eq g s]
  exact div_ne_zero h.point.e_transv (Real.exp_pos _).ne'

lemma mom_ne : ξ ≠ 0 := by
  intro he
  exact h.momE_ne (by rw [momE, he, Mat.mv_zero]; rfl)

lemma mom_null : Raw.quad (g.inv x) ξ = 0 :=
  (mul_eq_zero.mp h.align.1).resolve_left (Real.exp_pos _).ne'

lemma A_col (i : Fin 4) :
    g.A s x i 0 = if i = 3 then g.A s x 3 0 else 0 := by
  cases i using fourRows
  · exact h.align.1
  · exact h.align.2.2 0
  · exact h.align.2.2 1
  · rfl

private lemma back : CAt 2 g.back y := h.back₃.lower (by decide)
private lemma metric₁ : CAt 1 g.base.G y := h.metric.lower (by decide)

private lemma jac_mm : (jac g.emb x).mm (g.jacBack x) = Mat.one 4 := by
  have hd : DifferentiableAt ℝ g.emb (g.back y) := by rw [h.point.back]; exact h.emb.diff1
  have e := jac_comp hd (h.back.diff (by decide))
  have hr : g.emb ∘ g.back =ᶠ[𝓝 y] id := h.right
  rw [h.point.back, jac_congr hr, jac_id] at e
  exact e.symm

/-- Position along axis follows Hamilton velocity with this momentum;
easy to see in tube coordinates where it amounts to alignment of A. -/
lemma velocity :
    HasDerivAt (fun t => g.emb (axisPt (z.1, t)))
      (g.sigma s x • mv (g.inv x) ξ) z.2 := by
  have e : (g.jacBack x).mv (g.sigma s x • mv (g.inv x) ξ) = Pi.single 3 1 := by
    rw [Mat.mv_smul]
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    have b : (g.jacBack x).mv (mv (g.inv x) ξ) i = bil (g.inv x) (g.jacBack x i) ξ :=
      Raw.dot_mv _ _ _
    rw [b, sigma, div_mul_eq_mul_div]
    change g.A s x i 0 / _ = _
    rw [h.A_col]
    by_cases hi : i = 3
    · simp [hi, h.A30]
    · simp [hi]
  have he := h.emb.diff1.hasFDerivAt.comp_hasDerivAt _ (path z)
  rw [← e, ← jac_mv, ← Mat.mm_mv, h.jac_mm, Mat.one_mv] at he
  exact he

private lemma ambientP_reg : CAt 1 (ambientP g) y := by
  have := h.back
  unfold ambientP; est

private lemma ambientP_symm (i j) :
    pd i (ambientP g) y j = pd j (ambientP g) y i := by
  have := h.back
  unfold ambientP
  pdiff
  rw [pd_comm i j h.back]

private lemma inverse : CAt 1 (fun w => invTen (g.base.G w)) y :=
  ((invTen_cAt h.point.metric).lower le_top).chain h.metric₁

/-- The phase gradient is null to first order. Work first in the tube with
the d-scaled norm, then with the norm itself, then in ambient coordinates. -/
private lemma stationary (i) : pd i (energy g) y = 0 := by
  have hb : energy g y = 0 := h.mom_null
  have hd : CAt 1 (energy g) y := by
    have := h.inverse
    have := h.ambientP_reg
    unfold energy Raw.quad Raw.bil unpack
    est
  have he : DifferentiableAt ℝ (fun w => s.dep w) x := by
    unfold Span.dep Span.d
    fun_prop
  have hc : DifferentiableAt ℝ (fun w => energy g (g.emb w)) x :=
    hd.diff1.comp _ h.emb.diff1
  have he0 (j) : pd j (fun w => energy g (g.emb w)) x = 0 := by
    have ha : pd j (fun w => s.dep w * energy g (g.emb w)) x = 0 :=
      eikonal (he.mul hc) (h.align_ev.mono fun _ hw => hw.1) h.align.2.1 j
    rw [pd_mul j he hc, hb, mul_zero, zero_add] at ha
    exact (mul_eq_zero.mp ha).resolve_left (s.dep_ne x)
  have hh : (fun v => energy g (g.emb (g.back v))) =ᶠ[𝓝 y] energy g :=
    h.right.mono fun _ e => congrArg _ e
  have hz := h.toRegular.pd_back hc i
  rw [pd_congr i hh] at hz
  simpa [he0, s.dep_ne] using hz

private lemma drift :
    fderiv ℝ (ambientP g) y (mv (g.inv x) ξ) = freqDrift (g.inv x) (g.dh x) ξ := by
  funext i
  have hs := h.stationary i
  unfold energy at hs
  rw [pd_energy h.ambientP_reg h.inverse h.ambientP_symm i,
    pd_metric h.metric₁ h.point.metric] at hs
  change -2 * freqDrift (g.inv x) (g.dh x) ξ i +
    2 * fderiv ℝ (ambientP g) y (mv (g.inv x) ξ) i = 0 at hs
  linarith only [hs]

/-- In particular momentum along the axis follows the Hamilton drift,
by the closedness and eikonal stationarity above. -/
lemma ham :
    HamAt Set.univ z.2
      (fun t => g.host (axisPt (z.1, t))) (fun t => g.mom (axisPt (z.1, t)))
      (g.dh x) (g.sigma s x) where
  det := h.point.metric
  ne := h.mom_ne
  null := h.mom_null
  metric := by
    have he := h.metric₁.diff1.hasFDerivAt.comp_hasDerivAt _ h.velocity
    rw [map_smul, fderiv_eq_sum] at he
    exact he.hasDerivWithinAt
  freq := by
    have he := h.ambientP_reg.diff1.hasFDerivAt.comp_hasDerivAt _ h.velocity
    rw [map_smul, h.drift] at he
    rw [zero_smul, add_zero]
    exact he.hasDerivWithinAt

end

end Axis

/-! ## Comparing transports -/

section
variable (g : Tube) (s : Span) (x : X 4) (i : Fin 4)

lemma metricLead_D (z : ℝ × ℝ) (v : Ten ℝ) :
    (g.metricLead s).D z v =
    (2 * g.A s (axisPt z) 3 0)⁻¹ • g.bm s (axisPt z) 0 v := by
  simp only [metricLead, Lin.lead, smul_apply, coe_asCLM (bm_linear ..)]

lemma linC_D (z : ℝ × ℝ) (v : X 4) :
    (g.linC s).lead.D z v =
    (2 * g.A s (axisPt z) 3 0)⁻¹ • g.bc s (axisPt z) 0 v := by
  simp only [linC, Lin.lead, smul_apply, coe_asCLM (bc_linear ..)]

lemma ttLead_D (z : ℝ × ℝ) (c : ℂ) :
    (g.ttLead s).D z c = tt ((g.metricLead s).D z (onlyTT c)) := by
  simp only [ttLead, Lead.block, ContinuousLinearMap.comp_apply, tt_asCLM, onlyTT_asCLM]

lemma gaugeLead_D (z : ℝ × ℝ) (v : X 4) :
    (g.gaugeLead s).D z v = gauge ((g.metricLead s).D z (onlyGauge v)) := by
  simp only [gaugeLead, Lead.block, ContinuousLinearMap.comp_apply, gauge_asCLM, onlyGauge_asCLM]

lemma A_symm (j : Fin 4) : g.A s x i j = g.A s x j i := by
  rw [← A'_zero, g.A'_symm]

end

/-- The same normalization arithmetic for metric and constraint.
`v` displacement; `f` first-order term at frequency `ξ`;
`W` correction from moving frame; `q` traced connection against frequency. -/
private lemma normalize
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : a ≠ 0) (b q d : ℝ) (v f W : F) :
    -((2 * a)⁻¹ • (b • v + ((2 : ℝ) • (a • W) + d • f))) +
      ((b - d * q) / (2 * a)) • v + W =
    (d / a) • ((-half : ℝ) • (f + q • v)) := by
  unfold half; match_scalars <;> field_simp <;> ring

namespace Axis

variable {s : Span} {g : Tube} {z : ℝ × ℝ} (h : Axis s g z)
local notation "x" => axisPt z
local notation "y" => g.emb x
local notation "σ" => g.sigma s x
local notation "ξ" => g.mom x
local notation "G" => g.host x
local notation "U" => g.inv x
local notation "α" => g.base.a y
local notation "cz" => g.base.frozen.C g.base.G y
local notation "φ" => g.focus s z
local notation "a₀" => g.A s x 3 0

private lemma focus_eq :
    φ = (g.wb s x 0 - s.d (x 3) * (trConn U α cz ⬝ᵥ ξ)) / (2 * a₀) := by
  simp only [focus, dj, Pi.smul_apply]
  rw [dotProduct_comm (trConn U α cz), smul_dotProduct, smul_eq_mul]
  rfl

private lemma rank_dj {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) :
    (fun k => g.dj s x 0 k • v) = s.d (x 3) • fun k => ξ k • v :=
  funext fun _ => mul_smul ..

include h

/-- The constraint paraxial generator (scalar focusing removed)
is the Ray `cDrift` with our parametrization. -/
lemma constraint (v : X 4) :
    -((g.linC s).lead.D z v) + φ • v = σ • cDrift G U α cz ξ v := by
  rw [linC_D, bc, rank_dj, (cFirst_linear ..).map_smul, focus_eq, sigma, cDrift]
  simpa only [smul_zero, zero_add, add_zero] using
    (normalize h.A30 (g.wb s x 0) (trConn U α cz ⬝ᵥ ξ) (s.d (x 3)) v
      (cFirst G U α cz (fun k => ξ k • v)) 0)

/-- Similarly for the metric wave; note the moving frame term. -/
lemma put_drift (v : Ten ℝ) :
    g.put x (-((g.metricLead s).D z v) + φ • v) + pd 3 g.put x v =
    σ • eDrift G U (g.dh x) α ξ (g.put x v) := by
  have hs : (∑ j, g.A s x 0 j • pd j g.put x v) = a₀ • pd 3 g.put x v := by
    rw [Finset.sum_eq_single 3]
    · rw [A_symm _ _ _ 0 3]
    · intro j _ hj
      rw [A_symm, h.A_col, ite_eq_right hj, zero_smul]
    · simp
  rw [metricLead_D, bm, hs, rank_dj, (eFirst_linear ..).map_smul, focus_eq,
    map_add, map_neg, map_smul, map_add, map_smul, h.point.put_inFrame, map_smul]
  exact normalize h.A30 _ _ _ _ _ _

/-- Thus putting a tensor into ambient coordinates transfers an
instantaneous solution of one transport ODE to the other. -/
lemma push_drift {v : ℝ → Ten ℝ}
    (hv : HasDerivAt v (-((g.metricLead s).D z (v z.2)) + φ • v z.2) z.2) :
    HasDerivAt (fun t => g.put (axisPt (z.1, t)) (v t))
      (σ • eDrift G U (g.dh x) α ξ (g.put x (v z.2))) z.2 := by
  have hp : HasDerivAt (fun t => g.put (axisPt (z.1, t))) (pd 3 g.put x) z.2 :=
    (h.put.diff (by decide)).hasFDerivAt.comp_hasDerivAt _ (path z)
  rw [← h.put_drift, add_comm]
  exact hp.clm_apply hv

lemma path_point : ∀ᶠ t in 𝓝 z.2, PointOK s g (axisPt (z.1, t)) :=
  (path z).continuousAt.eventually h.point_ev

lemma path_center : ∀ᶠ t in 𝓝 z.2, CenterOK s g (z.1, t) :=
  (continuousAt_const.prodMk_nhds continuousAt_id).eventually h.center_ev

omit h

private lemma instant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (D : E → E) (v : E) :
    ∃ f : ℝ → E, f t = v ∧ HasDerivAt f (D (f t)) t := by
  refine ⟨fun z => v + (z - t) • D v, by simp, ?_⟩
  simpa using ((hasDerivAt_id' t).sub_const t).smul_const (D v) |>.const_add v

/-- Invert the instantaneous change of ODEs, using a comparison path
with the same 1-jet. -/
private lemma pull_ode {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {t : ℝ} (d : E → E) (e : F → F)
    (push : ℝ → E → F) (pull : ℝ → F → E)
    (hL : ∀ᶠ r in 𝓝 t, ∀ v, pull r (push r v) = v)
    (hR : ∀ w, push t (pull t w) = w)
    (hd : ∀ w, DifferentiableAt ℝ (Function.uncurry pull) (t, w))
    (hm : ∀ {f}, HasDerivAt f (d (f t)) t →
      HasDerivAt (fun r => push r (f r)) (e (push t (f t))) t)
    {f} (hf : HasDerivAt f (e (f t)) t) :
    HasDerivAt (fun r => pull r (f r)) (d (pull t (f t))) t := by
  obtain ⟨v, h0, hv⟩ := instant t d (pull t (f t))
  have ht : push t (v t) = f t := by rw [h0, hR]
  have move {w : ℝ → F} (hw : HasDerivAt w (e (w t)) t) :
      HasDerivAt (fun r => pull r (w r))
        (fderiv ℝ (Function.uncurry pull) (t, w t) (1, e (w t))) t :=
    (hd (w t)).hasFDerivAt.comp_hasDerivAt (f := fun r => (r, w r)) t
      ((hasDerivAt_id' t).prodMk hw)
  have he : v =ᶠ[𝓝 t] (fun r => pull r (push r (v r))) := hL.mono fun _ hw => (hw _).symm
  have hu := hv.unique ((move (hm hv)).congr_of_eventuallyEq he)
  rw [ht, h0] at hu
  rw [hu]
  exact move hf

lemma cat_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞}
    {p : E} {f : E → Mat 4} {a : E → Ten ℝ} (hf : CAt k f p) (ha : CAt k a p) :
    CAt k (fun w => inFrame (f w) (a w)) p := by
  rw [CAt.pi_iff]
  intro ij; induction ij using Sym2.inductionOn with
  | _ i j =>
    simp only [as_unpack, unpack_inFrame]
    unfold Mat.pull Mat.mm Mat.tp unpack
    est

private lemma path_c (z : ℝ × ℝ) :
    CAt 1 (fun t => axisPt (z.1, t)) z.2 :=
  (contDiff_axisPt.comp (contDiff_const.prodMk contDiff_id)).contDiffAt

include h

private lemma frm_path : CAt 1 (fun t => g.frm (axisPt (z.1, t))) z.2 :=
  h.frm.chain (f := fun t => axisPt (z.1, t)) (path_c z)

/-- Reverse transfer by reading the tensor in the frame. -/
lemma pull_drift {v : ℝ → Ten ℝ}
    (hv : HasDerivAt v (σ • eDrift G U (g.dh x) α ξ (v z.2)) z.2) :
    let w := fun t => inFrame (g.frm (axisPt (z.1, t))) (v t)
    HasDerivAt w (-((g.metricLead s).D z (w z.2)) + φ • w z.2) z.2 := by
  refine pull_ode (fun b => -((g.metricLead s).D z b) + φ • b)
    (fun b => σ • eDrift G U (g.dh x) α ξ b)
    (fun t => g.put (axisPt (z.1, t))) (fun t => inFrame (g.frm (axisPt (z.1, t))))
    ?_ h.point.put_inFrame ?_ (fun hv => h.push_drift hv) hv
  · exact h.path_point.mono fun _ hp => hp.inFrame_put
  · intro w
    exact (cat_frame (h.frm_path.comp (f := Prod.fst) (z.2, w) contDiffAt_fst) contDiffAt_snd).diff1

/-! ### TT channel

In the Lorenz subspace, after removing spin and scalar focusing the
screen readout has zero derivative (including for pure gauge inputs).
Thus in the TT row there is complex-linear homogeneous transport,
with no forcing by gauge.
-/

private lemma symC_put (v : Ten ℝ) (hv : defect v = 0) :
    symC U ξ (g.put x v) = 0 := by
  have he := (symC_inFrame h.point.frame_det U ξ (g.put x v)).symm
  rw [h.point.inFrame_inv, h.mom_frame, h.point.inFrame_put,
    symC_axis, hv, smul_zero] at he
  have hd : (g.frm x).tp.det ≠ 0 := by rw [Mat.det_tp]; exact h.point.frame_det
  rw [← Mat.inv_mv_mv hd (symC U ξ (g.put x v)), he, Mat.mv_zero]

private lemma screen_path : ∀ᶠ t in 𝓝 z.2,
    Screen (g.host (axisPt (z.1, t))) (g.mom (axisPt (z.1, t)))
      (screenOf (g.frm (axisPt (z.1, t)))) := by
  filter_upwards [h.path_point, h.path_center] with t hp hc
  refine screen_of_nullFrame hp.inFrame_host (fun i => ?_)
  rw [mom_frame_of_center hc]
  fin_cases i <;> rfl

/-- Spin of parallel transport in our moving frame. -/
def rotation (g : Tube) (s : Span) (z : ℝ × ℝ) : ℝ :=
  let a := axisPt z
  spin (g.host a) (g.inv a) (g.dh a) (g.sigma s a • g.mom a)
    (screenOf (g.frm a)) (deriv (fun t => screenOf (g.frm (axisPt (z.1, t)))) z.2)

private lemma tt_drift {v : ℝ → Ten ℝ}
    (hv : HasDerivAt v (σ • eDrift G U (g.dh x) α ξ (v z.2)) z.2)
    (hc : symC U ξ (v z.2) = 0) :
    let f := fun t => tt (inFrame (g.frm (axisPt (z.1, t))) (v t))
    HasDerivAt f ((2 * rotation g s z) • (Complex.I * f z.2)) z.2 := by
  have he : CAt 1 (fun t => screenOf (g.frm (axisPt (z.1, t)))) z.2 := by
    have := h.frm_path
    unfold screenOf Mat.tp; est
  have hr := h.ham.readTT_deriv (μ := 0) (a := α) (h := v)
    (by rw [zero_smul, add_zero]; exact hv.hasDerivWithinAt)
    hc he.diff1.hasDerivAt.hasDerivWithinAt (by rw [nhdsWithin_univ]; exact h.screen_path)
    (Set.mem_univ _)
  rw [hasDerivWithinAt_univ, zero_smul, add_zero] at hr
  have hq := planeComplex.hasFDerivAt.comp_hasDerivAt _ hr
  simp only [Function.comp_def, plane_ttDrift, readTT_screenOf] at hq
  exact hq

/-- No gauge → TT forcing; conformal TT drift. Follows by realizing
the input tensor by an instantaneous solution, then computing
the TT derivative two ways via `pull_drift` and the spin-2 law. -/
lemma tt_row (w : Ten ℝ) (hc : defect w = 0) :
    tt ((g.metricLead s).D z w) =
      φ • tt w - (2 * rotation g s z) • (Complex.I * tt w) := by
  obtain ⟨v, hv0, hv⟩ := instant z.2 (fun b => σ • eDrift G U (g.dh x) α ξ b) (g.put x w)
  have hd := (asCLM tt).hasFDerivAt.comp_hasDerivAt _ (h.pull_drift hv)
  rw [map_add, map_neg, map_smul, tt_asCLM] at hd
  have he := hd.unique (h.tt_drift hv (by rw [hv0]; exact h.symC_put w hc))
  simp only [hv0, h.point.inFrame_put] at he
  rw [← he]; abel

lemma tt_transport (c : ℂ) :
    (g.ttLead s).D z c =
      φ • c - (2 * rotation g s z) • (Complex.I * c) := by
  rw [ttLead_D, h.tt_row _ (defect_onlyTT _), tt_onlyTT]

lemma circular (c : ℂ) : (g.ttLead s).D z c = (g.ttLead s).D z 1 * c := by
  rw [h.tt_transport, h.tt_transport 1, sub_mul, smul_mul_assoc, one_mul, mul_one, smul_mul_assoc]

/-! ### Gauge channel

Gauge components alone correspond to pure gauge tensors when the
frequency points along `n`. The gauge block of transport therefore
agrees with the transport of gauge vectors up to scalar focusing and
the time-dependent identification below.
-/

/-- Gauge components of a pure-gauge metric tensor at the given momentum:
the symbol of coordinate gauge applied to the given (ambient) vector. -/
def injectGauge (g : Tube) (a : X 4) (v : X 4) : X 4 :=
  g.momE a • gaugeMix ((g.frm a).inv.mv v)

def extractGauge (g : Tube) (a : X 4) (w : X 4) : X 4 :=
  (g.frm a).mv (gaugeUnmix ((g.momE a)⁻¹ • w))

omit h in
private lemma pure_gauge {s : Span} {g : Tube} {z : ℝ × ℝ}
    (hp : PointOK s g (axisPt z)) (hc : CenterOK s g z) (v : X 4) :
    inFrame (g.frm (axisPt z)) (symJ (g.host (axisPt z)) (g.mom (axisPt z)) v) =
      onlyGauge (injectGauge g (axisPt z) v) := by
  rw [← symJ_inFrame hp.frame_det, hp.inFrame_host, mom_frame_of_center hc, symJ_axis]
  rfl

lemma gauge_inv (v : X 4) : injectGauge g x (extractGauge g x v) = v := by
  rw [injectGauge, extractGauge, Mat.inv_mv_mv h.point.frame_det, gaugeMix_right,
    smul_inv_smul₀ h.momE_ne]

/-- Thus the gauge projection of `pull_drift` transfers
to transport of vectors by the symJ intertwining identity. -/
private lemma gauge_push {v : ℝ → X 4}
    (hv : HasDerivAt v (σ • xDrift U α cz ξ (v z.2)) z.2) :
    HasDerivAt (fun t => injectGauge g (axisPt (z.1, t)) (v t))
      (-((g.gaugeLead s).D z (injectGauge g x (v z.2))) +
        φ • injectGauge g x (v z.2)) z.2 := by
  have hr := h.ham.symJ_deriv (μ := 0) (a := α) (v := v)
    (by rw [zero_smul, add_zero]; exact hv.hasDerivWithinAt)
  rw [hasDerivWithinAt_univ, add_zero, zero_smul, add_zero] at hr
  have hd := (asCLM gauge).hasFDerivAt.comp_hasDerivAt _ (h.pull_drift hr)
  simp only [Function.comp_def] at hd
  rw [map_add, map_neg, map_smul, gauge_asCLM, pure_gauge h.point h.center_ev.self_of_nhds,
    gauge_onlyGauge, ← gaugeLead_D] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h.path_point, h.path_center] with t hp hc
  rw [pure_gauge hp hc, gauge_onlyGauge]

private lemma momE_path : CAt 1 (fun t => g.momE (axisPt (z.1, t))) z.2 := by
  have hc : CAt 1 (fun t => g.mom (axisPt (z.1, t))) z.2 :=
    h.ambientP_reg.chain (f := fun t => g.emb (axisPt (z.1, t)))
      (h.emb.chain (f := fun t => axisPt (z.1, t)) (path_c z))
  have := h.frm_path
  unfold momE Mat.mv Mat.tp
  est

/-- The same, inverted: extract vectors from the gauge channel. -/
lemma gauge {w : ℝ → X 4}
    (hw : HasDerivAt w (-((g.gaugeLead s).D z (w z.2)) + φ • w z.2) z.2) :
    HasDerivAt (fun t => extractGauge g (axisPt (z.1, t)) (w t))
      (σ • xDrift U α cz ξ (extractGauge g x (w z.2))) z.2 := by
  refine pull_ode (fun v => σ • xDrift U α cz ξ v)
    (fun v => -((g.gaugeLead s).D z v) + φ • v)
    (fun t => injectGauge g (axisPt (z.1, t))) (fun t => extractGauge g (axisPt (z.1, t)))
    ?_ h.gauge_inv ?_ (fun hv => h.gauge_push hv) hw
  · filter_upwards [h.path_point, h.momE_path.continuousAt.eventually_ne h.momE_ne]
      with t hp hn v
    rw [extractGauge, injectGauge, inv_smul_smul₀ hn, gaugeMix_left, Mat.mv_inv_mv hp.frame_det]
  · intro v
    have hf : CAt 1 (fun p : ℝ × X 4 => g.frm (axisPt (z.1, p.1))) (z.2, v) :=
      h.frm_path.comp (f := Prod.fst) (z.2, v) contDiffAt_fst
    have hu := (h.momE_path.inv h.momE_ne).comp (z.2, v) contDiffAt_fst
    change CAt 1 (fun p : ℝ × X 4 => (g.momE (axisPt (z.1, p.1)))⁻¹) (z.2, v) at hu
    apply CAt.diff1
    unfold Function.uncurry extractGauge Mat.mv
    est

end Axis
end Tube
end

namespace Inner
open scoped Dominance

open ER Filter Topology

variable {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
  {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {z : ℋ (ℝ × ℝ)}

/-! ## Axial identities -/

/-- Obtain the exact identities as germs at each axis point. -/
lemma axis (hg : T.Geo p g) (hz : T.In (axisPt z)) :
    Ev (∀ᶠ w in 𝓝 (p, z), Tube.Axis T.s (g w.1) w.2) := by
  have S : Bare T p g (axisPt z) := ⟨hg, hz⟩
  have lift {Q : ℋ (P × X 4 → Prop)} (h : Ev (∀ᶠ v in 𝓝 (p, axisPt z), Q v)) :
      Ev (∀ᶠ w in 𝓝 (p, z), Q (w.1, axisPt w.2)) := by
    evt [h] with h
    exact ((continuous_fst.prodMk (axisPt_continuous.comp continuous_snd)).tendsto _).eventually h
  let L := baseScene T p (axisPt z)
  have ha : Ev ((g p).A T.s (axisPt z) 3 0 ≠ 0) := by
    dominance only [hg.principal.lower z hz]
  have he : Ev (∀ᶠ v in 𝓝 (p, axisPt z), (g v.1).A T.s v.2 3 0 ≠ 0) := by
    evt [ha, (S.Aij L 3 0).uc.continuous] with ha hc
    exact hc.eventually_ne ha
  evt [Bare.again (hg.center z hz), Bare.again (hg.principal.aligned z hz),
       lift he, lift S.regular_base, lift (fiberCat (S.frm L).uc 1)] with hc ha he hr hf
  filter_upwards [hc, ha, he, hr, hf] with w hc ha he hr hf
  exact ⟨hr, hc, ha, he, hf⟩

lemma circular (hg : T.Geo p g) :
    T.Circular p (fun q => (g q).ttLead T.s) := by
  intro z hz
  evt [axis hg hz] with h
  exact h.mono fun _ h => h.circular

lemma focus (hg : T.Geo p g) (hz : T.In (axisPt z)) :
    Ev (∀ᶠ w in 𝓝 (p, z),
      (((g w.1).ttLead T.s).D w.2 1).re = (g w.1).focus T.s w.2) := by
  evt [axis hg hz] with h
  filter_upwards [h] with w hw
  rw [hw.tt_transport]
  simp

end Inner

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
