module

public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Rigging
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.ResonantWave.NegativeOrderAndOffSourceEstimates
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.Fourier.RectangularTorus.Integral
import OAI.Analysis.Calculus.JetBounds.Inverse


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Fourier.RectangularTorus OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.ResonantWave

open Set Filter VortexLayer
open scoped ContDiff FastVector Real Topology

open Metric _root_.MeasureTheory

/-!
## Calibration in the common hold chart

Transfer the resonant profile to a divergence-free candidate velocity
(in units A). Physical-gradient identity up to a tiny jet defect.
Key: all the way through the projection estimate use resonant units τ,
not label units: the latter would lose high prices in small-angle errors.

Neither the spectator nor the data chart need contain the velocity
profile support, hence the role of w.c. The spectator chart holds
the impulse; `pull_m` transfers the pullback identity to F.
-/

section
variable (d : Rigging) (w : Resonance)

def seedC (x) := w.J (w.read x) (Profile.W d (w.read x))
def seedΦ (x) := w.τ • Profile.φ d (w.read x)

/-- Calibrating velocity, normalized. -/
def C := w.c.push d.L 0 (seedC d w)

def Φ := w.c.push d.L 0 (seedΦ d w)

def error (t) := C d w - (grad (Φ d w) + (A d)⁻¹ • m d w t)

def box := {x | ‖hor (w.read x)‖ ≤ Resonance.N d}
end

namespace Setup
variable {d : Rigging} {w : Resonance} (s : Setup d w)
variable {t : ℝ} {x y : R3}
include s

lemma fits : ChartFits w.c univ d.L := s.hw.placement.fits

lemma dom_open : IsOpen w.dom := s.fits.dom_open.preimage w.label.continuous

lemma small (hx : x ∈ w.dom) : ‖w.F x‖ ≤ d.L / 10 := s.fits.small _ trivial _ hx

lemma smooth (hx : x ∈ w.dom) : ContDiffAt ℝ ∞ w.F x :=
  (s.fits.smooth.smooth ⟨mem_univ 0, hx⟩).comp _ w.label.contDiff.contDiffAt

lemma deriv (x) : fderiv ℝ w.F x = w.τ • w.J x :=
  (smul_inv_smul₀ s.τ_pos.ne' _).symm

lemma inv (hx : x ∈ w.dom) : (w.J x).IsInvertible :=
  mat_isInvertible.mpr ((s.hw.frame.det _ hx).trans_ne one_ne_zero)

lemma derivative_det (hx : x ∈ w.dom) : (fderiv ℝ w.F x).det = w.τ ^ 3 := by
  rw [s.deriv, mat_det_smul, s.hw.frame.det _ hx, mul_one]

lemma J_read (hx : x ∈ w.c.dom) : w.J (w.read x) =
    w.τ⁻¹ • (fderiv ℝ (w.c.F 0) x).comp w.label := by
  unfold Resonance.J Resonance.F
  rw [fderiv_fun_comp (w.read x) (s.fits.diff trivial (by rwa [s.label_read]))
    w.label.differentiableAt, s.label_read, ContinuousLinearMap.fderiv]

lemma descC : w.c.Descends (seedC d w) := by
  intro x y hx hy h
  have hh := s.periodic (f := Profile.W d) (fun z => (Profile.periods d z).2.2.2)
  rw [seedC, seedC, s.J_read hx, s.J_read hy,
    (s.fits.descends_F trivial).fderiv s.fits.dom_open hx hy h, h.eq hh]

lemma descΦ : w.c.Descends (seedΦ d w) :=
  ((s.periodic (f := Profile.φ d) (fun z => (Profile.periods d z).2.2.1)).post _).descends

lemma interior : w.c.Interior (box d w) where
  closed := isClosed_le (hor.continuous.comp w.read.continuous).norm continuous_const
  periodic := by intro x; simp [box, read_ez]
  subset := by
    intro x (hx : ‖hor (w.read x)‖ ≤ _)
    have h := s.hw.placement.box (w.read x)
      ((PiLp.norm_apply_le (hor (w.read x)) 0).trans hx)
      ((PiLp.norm_apply_le (hor (w.read x)) 1).trans hx)
    rwa [← s.label_read x]

omit s in
lemma suppC : w.c.Supported (box d w) (seedC d w) := by
  intro x _ hx; rw [seedC, (Profile.outer d (not_le.mp hx)).2, map_zero]

omit s in
lemma suppΦ : w.c.Supported (box d w) (seedΦ d w) := by
  intro x _ hx; rw [seedΦ, (Profile.outer d (not_le.mp hx)).1, smul_zero]

lemma C_reg : ContDiff ℝ ∞ (C d w) := by
  refine (s.fits.cx_push s.interior le_rfl (f := fun _ => seedC d w)
    (cxOn_space ?_) (fun _ _ => s.descC) (fun _ _ => suppC)).contDiff trivial
  rintro _ x ⟨-, hx⟩
  have hx' : w.read x ∈ w.dom := by simpa [Resonance.dom, s.label_read]
  have hj : ContDiffAt ℝ ∞ w.J (w.read x) :=
    contDiffAt_const.fun_smul ((s.smooth hx').fderiv_right (by simp))
  exact (hj.clm_apply (Profile.smooth_W d).contDiffAt).comp _ w.read.contDiff.contDiffAt

lemma Φ_reg : ContDiff ℝ ∞ (Φ d w) :=
  have h : ContDiff ℝ ∞ (seedΦ d w) :=
    contDiff_const.fun_smul ((Profile.smooth_φ d).comp w.read.contDiff)
  (s.fits.cx_push s.interior le_rfl (cxOn_space fun _ _ _ => h.contDiffAt)
    (fun _ _ => s.descΦ) (fun _ _ => suppΦ)).contDiff trivial

lemma C_per : IsPer d.L (C d w) := s.fits.per_push trivial s.descC

lemma Φ_per : IsPer d.L (Φ d w) := s.fits.per_push trivial s.descΦ

lemma C_F (hx : x ∈ w.dom) : C d w (w.F x) = w.J x (Profile.W d x) := by
  rw [C, Resonance.F, s.fits.push_F trivial s.descC hx, seedC, s.read_label]

lemma Φ_F (hx : x ∈ w.dom) : Φ d w (w.F x) = w.τ • Profile.φ d x := by
  rw [Φ, Resonance.F, s.fits.push_F trivial s.descΦ hx, seedΦ, s.read_label]

lemma inside_point (h : ∃ z, w.c.LabelAt d.L 0 y z) :
    ∃ x ∈ w.dom, ∃ k, y = w.F x + perShift d.L k := by
  obtain ⟨z, hz, k, rfl⟩ := h
  exact ⟨w.read z, by simpa [Resonance.dom, s.label_read], k,
    by rw [Resonance.F, s.label_read]⟩

lemma C_outside (h : ¬ ∃ z, w.c.LabelAt d.L 0 y z) : C d w =ᶠ[𝓝 y] 0 :=
  s.fits.push_outside_space s.interior suppC trivial (by rintro ⟨z, -, hz⟩; exact h ⟨z, hz⟩)

/-! ### Exact incompressibility -/

lemma div_C_F (hx : x ∈ w.dom) : coordDivergence (C d w) (w.F x) = 0 := by
  have h : pullTwo w.F (C d w) =ᶠ[𝓝 x] (w.τ⁻¹ * w.τ ^ 3) • Profile.W d := by
    filter_upwards [s.dom_open.eventually_mem hx] with z hz
    rw [pullTwo, jacobian_eq_fderiv, ofRealMat_real, s.C_F hz, Resonance.J, smul_apply,
      map_smul, ← mul_apply_eq_comp (adjug _), adjug_mul_self, smul_apply, one_apply_eq_self,
      smul_smul, s.derivative_det hz, Pi.smul_apply]
  have e := coordDivergence_pullTwo ((s.smooth hx).of_le (by decide))
    (s.C_reg.differentiable (by simp) _)
  rw [coordDivergence_op.congr h, coordDivergence_op.const_smul_pi,
    Pi.smul_apply, Profile.div_W, smul_zero,
    jacobian_eq_fderiv, s.derivative_det hx] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ s.τ_pos.ne')

lemma div_C : coordDivergence (C d w) = 0 := by
  funext y
  by_cases h : ∃ z, w.c.LabelAt d.L 0 y z
  · obtain ⟨x, hx, k, rfl⟩ := s.inside_point h
    rw [s.C_per.coordDivergence.perShift]; exact s.div_C_F hx
  · rw [coordDivergence_op.congr (s.C_outside h), coordDivergence_op.zero]

/-! ### Covectors in the common frame -/

lemma grad_Φ (hx : x ∈ w.dom) :
    transp (w.J x) (grad (Φ d w) (w.F x)) = grad (Profile.φ d) x := by
  have h : (fun z => Φ d w (w.F z)) =ᶠ[𝓝 x] w.τ • Profile.φ d :=
    (s.dom_open.eventually_mem hx).mono (fun _ hz => s.Φ_F hz)
  have e := grad_comp (s.Φ_reg.differentiable (by simp) _)
    ((s.smooth hx).differentiableAt (by simp))
  rw [ofRealMat_real, jacobian_eq_fderiv, s.deriv, transp_smul, smul_apply, grad_op.congr h,
    grad_op.const_smul_pi, Pi.smul_apply] at e
  exact smul_right_injective _ s.τ_pos.ne' e.symm

lemma common (ht : t ∈ w.hold) (hx : d.spec.LabelAt d.L t y x) :
    w.c.LabelAt d.L 0 y x := by
  obtain ⟨hx, k, rfl⟩ := hx
  exact ⟨s.hw.placement.spec hx, k, by rw [s.hw.placement.same t ht hx]⟩

lemma pull_m_label (ht : t ∈ w.hold) (hx : x ∈ w.c.dom) :
    transp (fderiv ℝ (w.c.F 0) x) (m d w t (w.c.F 0 x)) = source d w x • ez := by
  have b := s.print_spec (s.fast (s.hold ht))
  by_cases h : x ∈ d.spec.dom
  · have he : d.spec.F t =ᶠ[𝓝 x] w.c.F 0 :=
      (b.fits.dom_open.eventually_mem h).mono (fun _ hz => s.hw.placement.same t ht hz)
    rw [← he.self_of_nhds, ← he.fderiv_eq]
    exact b.pull h
  · have he : m d w t (w.c.F 0 x) = 0 := by
      by_contra hn
      obtain ⟨z, hz, _⟩ := s.label (s.fast (s.hold ht)) hn
      have hr := s.fits.rel_of_labelAt trivial (Chart.labelAt_self _ _ hx) (s.common ht hz)
      have hp := b.fits.dom_periodic
      rw [← s.hw.placement.same_period] at hp
      exact h ((hr.mem_iff hp).mpr hz.1)
    have h0 : source d w x = 0 :=
      by_contra (fun hn => h (b.interior.subset (b.support hn)))
    rw [he, map_zero, h0, zero_smul]

omit s in
lemma label_transp_ez : transp w.label ez = w.a₂⁻¹ • ez := by
  ext i
  change mentry (transp _) i 2 = _
  rw [mentry_transp]
  simp [mentry, Resonance.label, diag_2, ez, eq_comm]

lemma pull_m (ht : t ∈ w.hold) (hx : x ∈ w.dom) :
    transp (w.J x) ((A d)⁻¹ • m d w t (w.F x)) = Profile.f d x • ez := by
  have je := s.J_read hx
  rw [s.read_label] at je
  rw [Resonance.F, map_smul, je, transp_smul, transp_comp, smul_apply,
    ContinuousLinearMap.comp_apply, s.pull_m_label ht hx, map_smul, label_transp_ez,
    source, s.read_label, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [s.A_pos.ne', s.τ_pos.ne', s.inv_units.2.2]

/-! ### Defect -/

lemma error_F (ht : t ∈ w.hold) (hx : x ∈ w.dom) :
    error d w t (w.F x) =
      (w.J x - transp (w.J x).inverse) (Profile.W d x) +
      transp (w.J x).inverse
        (Profile.W d x - (grad (Profile.φ d) x + Profile.f d x • ez)) := by
  rw [error, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, s.C_F hx, sub_apply,
    map_sub, ← s.grad_Φ hx, ← s.pull_m ht hx, ← map_add, ← ContinuousLinearMap.comp_apply,
    ← transp_comp, show _ = (1 : Mat 3 3) from (s.inv hx).self_comp_inverse,
    transp_one, one_apply_eq_self]
  abel

lemma error_per (ht : t ∈ w.hold) : IsPer d.L (error d w t) :=
  s.C_per.sub (s.Φ_per.grad.add ((s.print_spec (s.fast (s.hold ht))).per.comp ((A d)⁻¹ • ·)))

lemma error_outside (ht : t ∈ w.hold) (h : ¬ ∃ z, w.c.LabelAt d.L 0 y z) :
    error d w t =ᶠ[𝓝 y] 0 := by
  have hm : m d w t =ᶠ[𝓝 y] 0 :=
    (s.print_spec (s.fast (s.hold ht))).outside (by rintro ⟨x, -, hx⟩; exact h ⟨x, s.common ht hx⟩)
  have hp : Φ d w =ᶠ[𝓝 y] 0 :=
    s.fits.push_outside_space s.interior suppΦ trivial (by rintro ⟨x, -, hx⟩; exact h ⟨x, hx⟩)
  filter_upwards [s.C_outside h, hm, hp.eventually_nhds] with z hc hm hp
  simp [error, hc, hm, grad_op.congr hp, grad_op.zero]

lemma error_resonant (ht : t ∈ w.hold) (hx : x ∈ w.dom) :
    JetBoundAt 2 2 1 (error d w t ∘ w.F) x (d.p.tierBudget 8000)⁻¹ := by
  have h := (s.hw.frame.inv _ hx).map_of_le_one (transpCLM ℝ) norm_transpCLM_le
  have k := ((s.hw.frame.close _ hx).clm_apply (Profile.W_jet d x)).add
    (h.clm_apply (Profile.defect_jet d x))
  exact (k.weaken (by payfund [])).congr
    ((s.dom_open.eventually_mem hx).mono (fun _ hz => s.error_F ht hz))

/-- Unwrap the resonant price via inverse chart at scale τ. -/
lemma error_zoom (ht : t ∈ w.hold) (hx : x ∈ w.dom) :
    JetBoundAt 2 2 1 (fun z => error d w t (w.F x + w.τ • z)) 0 (d.p.tierBudget 7000)⁻¹ := by
  let f z := w.τ⁻¹ • (w.F z - w.F x)
  have he : fderiv ℝ f =ᶠ[𝓝 x] w.J := by
    filter_upwards [s.dom_open.eventually_mem hx] with z hz
    exact (((s.smooth hz).differentiableAt (by simp)).hasFDerivAt.sub_const _
      |>.const_smul w.τ⁻¹).fderiv
  have h0 : f x = 0 := by simp [f]
  have hj : JetBoundAt 2 2 1 f x (d.p.tierBudget 100) := by
    have h := ((s.hw.frame.jet _ hx).congr he).order (show 1 ≤ _ by decide)
    simpa [h0] using h.of_fderiv (((s.smooth hx).sub contDiffAt_const).const_smul _
      |>.of_le (by decide))
  rw [← h0]
  refine (hj.left_of_comp (by decide) ?_ ?_ (by payfund []) (A := (d.p.tierBudget 8000)⁻¹) ?_).weaken
    (by norm_num; payfund [])
  · rw [he.self_of_nhds]; exact s.inv hx
  · rw [he.self_of_nhds]; exact (s.hw.frame.inv _ hx).norm_le
  · simpa [Function.comp_def, f, smul_inv_smul₀ s.τ_pos.ne'] using s.error_resonant ht hx

lemma error_global (ht : t ∈ w.hold) :
    JetBoundOn 2 2 w.τ (error d w t) univ (d.p.tierBudget 7000)⁻¹ := by
  intro y _
  by_cases h : ∃ z, w.c.LabelAt d.L 0 y z
  · obtain ⟨x, hx, k, hy⟩ := s.inside_point h
    let L : Mat 3 3 := w.τ⁻¹ • 1
    have hn : ‖L‖ * w.τ ≤ 1 := by
      rw [norm_smul, norm_one, mul_one, norm_inv, Real.norm_of_nonneg s.τ_pos.le,
        inv_mul_cancel₀ s.τ_pos.ne']
    have h := s.error_zoom ht hx
    rw [← neg_add_cancel (L y)] at h
    refine (h.pull _ hn).congr (.of_forall fun z => ?_)
    symm
    beta_reduce
    rw [← (s.error_per ht).perShift _ k, ← map_neg, ← map_add, smul_apply, one_apply_eq_self,
      smul_inv_smul₀ s.τ_pos.ne', hy]
    congr 1; abel
  · exact (JetBoundAt.zero.congr (s.error_outside ht h)).weaken (by payfund [])

end Setup

/-!
## Leray projection

The normalized velocity agrees through one derivative with the
candidate, to tiny cost in **resonant** units. `exact_C`: projection
with our truncated kernel is exact on C in the chart (zero in the collar).
`projection`: bounds on the projection of the defect, with a kernel split
at scale τ. Near field costs no log (curl costs 1/τ, BS gains τ);
tail costs one logarithm.
-/

def residual (d : Rigging) (w : Resonance) (t) := biotSavart d.L (curl (error d w t))

/-- Velocity in calibration units. -/
def flux (d : Rigging) (w : Resonance) (t) (x) :=
  (w.J x).inverse ((A d)⁻¹ • (ripple d w).u d t (w.F x))

namespace Setup
variable {d : Rigging} {w : Resonance} (s : Setup d w)
variable {t : ℝ} {x y : R3}
include s

variable [KernelTheory]

lemma exact_C (hx : x ∈ w.dom) :
    biotSavart d.L (curl (C d w)) (w.F x) = C d w (w.F x) := by
  have c := s.C_reg.of_le (show 1 ≤ _ by decide)
  have pos := s.fits.pos
  rw [biotSavart_curl c (.inl pos), curl_biotSavart_pos c s.div_C pos, Pi.sub_apply, sub_eq_self]
  apply collar_zero (by linarith only [s.small hx, pos])
  intro y hy hy'
  refine (s.C_outside ?_).self_of_nhds
  rintro ⟨z, hz⟩
  have hb : y ∈ perBox d.L := ball_subset_perBox _ (by simpa)
  obtain ⟨hz', rfl⟩ := (s.fits.labelAt_of_mem trivial hb).mp hz
  linarith only [hy, pos, s.fits.small 0 trivial z hz']

lemma flux_eq (ht : t ∈ w.hold) (hx : x ∈ w.dom) :
    Profile.W d x - flux d w t x = (w.J x).inverse (residual d w t (w.F x)) := by
  have hm := s.m_reg.contDiff (s.fast (s.hold ht))
  have hs : ContDiff ℝ ∞ ((A d)⁻¹ • m d w t) := hm.const_smul (A d)⁻¹
  have g := contDiff_grad s.Φ_reg (k := ∞) (by simp)
  have pair : ContDiff ℝ ∞ (grad (Φ d w) + (A d)⁻¹ • m d w t) := g.add hs
  have e : ContDiff ℝ ∞ (error d w t) := s.C_reg.sub pair
  have z : curl (grad (Φ d w)) = 0 :=
    funext fun _ => curl_grad (s.Φ_reg.contDiffAt.of_le (by decide))
  rw [residual, eq_comm, (s.inv hx).inverse_apply_eq, map_sub, flux, (s.inv hx).self_apply_inverse,
    ← s.C_F hx, ← s.exact_C hx]
  have c : C d w = error d w t + (grad (Φ d w) + (A d)⁻¹ • m d w t) := by simp [error]
  rw [c, biotSavart_curl_add e pair (.inl s.fits.pos), biotSavart_curl_add g hs (.inl s.fits.pos),
    z, biotSavart_zero, zero_add, curl_op.const_smul_pi, biotSavart_smul, Pi.add_apply]
  exact (add_sub_cancel_right ..).symm

variable [SmallChange d.p]

lemma projection (ht : t ∈ w.hold) (y) :
    JetBoundAt 1 2 (d.p.tierBudget 100 * w.τ) (residual d w t) y (d.p.tierBudget 6000)⁻¹ := by
  have h := s.error_global ht
  have g := h.curl (k := 1) s.τ_pos
  have lt : w.τ ≤ d.L := by payfund [s.scale, s.hd.q, s.hd.length_lower]
  have n := JetBoundOn.biotSavart g s.τ_pos y trivial
  have p := TailBS.jetNorm (x := y) s.τ_pos lt (h.contDiff.of_le (by decide))
    (fun z _ => (h z trivial).norm_le) 1
  have j := p.add (n.shrink (div_le_self s.τ_pos.le TailBS.one_le))
  simp only [Pi.sub_apply, sub_add_cancel] at j
  have one : 1 ≤ d.p.tierBudget 101 := by payfund []
  refine ((j.scale one).shrink ?_).weaken ?_
  · payfund [s.τ_pos, SmallChange.tail (p := d.p), TailBS.one_le]
  · have l := s.log_le (by payfund [s.scale, s.hd.q]) lt
    norm_num [pdCost]
    payfund [l, SmallChange.tail (p := d.p), TailBS.one_le, SmallChange.near (p := d.p),
      s.τ_pos, newtonC_pos, shellC_pos (d := 3)]

lemma flux_close (ht : t ∈ w.hold) (hx : x ∈ w.dom) :
    JetBoundAt 1 2 1 (fun z => Profile.W d z - flux d w t z) x (d.p.tierBudget 5000)⁻¹ := by
  have j := s.projection ht (w.F x)
  have h : JetBoundAt 1 2 1 (residual d w t ∘ w.F) x (d.p.tierBudget 6000)⁻¹ := by
    refine j.comp' ((s.smooth hx).of_le (by decide)) ?_
    apply (jetSeminorm_le_fderiv (k := 0)).trans
    rw [jetNorm_zero_order, s.deriv, norm_smul, max_eq_right zero_le_one,
      Real.norm_of_nonneg s.τ_pos.le]
    payfund [(s.hw.frame.jet _ hx).norm_le, s.τ_pos]
  exact ((((s.hw.frame.inv _ hx).order (by decide)).clm_apply h).weaken (by payfund [])).congr
    ((s.dom_open.eventually_mem hx).mono fun _ hz => s.flux_eq ht hz)

end Setup

/-!
## Reading the area sign

Transfer from the common chart to data labels via the wire.
Correct for the tiny winding slope; calibrate both v and vp.
Then integrate in time and take the determinant.
-/

section
variable (d : Rigging) (w : Resonance)

/-- Horizontal units to normalize data-label velocity components. -/
def gain (i : Fin 2) := (A d)⁻¹ * w.τ * ![w.b₀, w.b₁] i

/-- Advance along a longitude at resonant speed. -/
def slide (x : R3) (z) := x + (z / (w.speed * d.Q)) • ez

@[simp] lemma slide_zero (x) : slide d w x 0 = x := by simp [slide]

lemma slide_deriv (x) : HasDerivAt (slide d w x) ((w.speed * d.Q)⁻¹ • ez) 0 := by
  simpa only [one_div] using!
    (((hasDerivAt_id' (0 : ℝ)).div_const (w.speed * d.Q)).smul_const ez).const_add x

end

namespace Setup
variable {d : Rigging} {w : Resonance} (s : Setup d w)
variable {t : ℝ} {x y : R3}
include s

lemma rates : (d.p.tierBudget 98200)⁻¹ ≤ w.speed ∧ w.speed ≤ d.p.tierBudget 98200 := by
  constructor <;> payfund [s.hw.units.speed.1, s.hw.units.speed.2]

lemma gains (i) : 0 < gain d w i ∧ gain d w i ≤ d.p.tierBudget 98300 / d.p.r := by
  have h : Within (d.p.tierBudget 98200) (![w.b₀, w.b₁] i) (d.q / d.Sc) := by
    fin_cases i
    · exact s.hw.units.b₀
    · exact s.hw.units.b₁
  unfold gain
  constructor <;> payfund [h.1, h.2, s.hd.pitch, s.hd.q, s.scale]

lemma wire_in (hx : x ∈ d.U.dom) : w.wire x ∈ w.dom :=
  have h := s.hw.wire.core _ hx
  s.hw.placement.box _ (h.1.trans (by payfund [])) (h.2.trans (by payfund []))

/-- Change of vector coordinates, written for speed in horizontal labels. -/
lemma velocity (ht : t ∈ w.hold) (hx : x ∈ d.U.dom) (i : Fin 2) :
    gain d w i * v d w t x i =
      flux d w t (w.wire x) i.castSucc - w.g x i * flux d w t (w.wire x) 2 := by
  have hw := s.wire_in hx
  have hc := s.hd.chartU.fits
  let u := (ripple d w).u d t
  let z := d.U.ax t ((d.U.L t x).inverse (u (d.U.F t x)))
  have he : d.U.F t =ᶠ[𝓝 x] w.F ∘ w.wire :=
    (hc.dom_open.eventually_mem hx).mono fun _ hy => s.hw.wire.place t ht hy
  have eq : fderiv ℝ (d.U.F t) x z = u (d.U.F t x) :=
    (hc.inv_L (s.data (s.hold ht)) hx).self_apply_inverse _
  rw [he.self_of_nhds, Function.comp_apply, he.fderiv_eq, fderiv_comp _
    ((s.smooth hw).differentiableAt (by simp)) (s.hw.wire.smooth.differentiable (by simp) _),
    s.deriv, ContinuousLinearMap.comp_apply, smul_apply] at eq
  have eq' : flux d w t (w.wire x) =
      ((A d)⁻¹ * w.τ) • fderiv ℝ w.wire x z := by
    rw [flux, (s.inv hw).inverse_apply_eq, map_smul, mul_smul, eq]
  rw [eq', s.hw.wire.jac x hx]
  change gain d w i * hor z i = _
  fin_cases i <;> simp [gain] <;> ring

lemma slope (hx : x ∈ d.U.dom) : ‖w.g x‖ ≤ (d.p.tierBudget 9000)⁻¹ := by
  simpa using (s.hw.wire.slope x hx).norm_le

lemma tangent (hx : x ∈ d.U.dom) :
    HasDerivAt (w.wire ∘ slide d w x) (put (w.g x) 1) 0 := by
  have q : (w.speed * d.Q) ≠ 0 := by payfund [s.rates, s.hd.pitch, s.hd.q]
  refine ((s.hw.wire.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    (slide_deriv d w x)).congr_deriv ?_
  rw [slide_zero, map_smul, s.hw.wire.jac x hx]
  have hz : (!₂[0, 0, 0] : R3) = 0 := by ext i; fin_cases i <;> rfl
  simp only [ez_0, ez_1, ez_2, mul_zero, hz, zero_add, mul_one, inv_smul_smul₀ q]

lemma follow {f : R3 → R3} {P : ℝ} (hx : x ∈ d.U.dom)
    (j : JetBoundAt 1 2 1 f (w.wire x) P) :
    JetBoundAt 1 2 1 (f ∘ (w.wire ∘ slide d w x)) 0 (2 * P) := by
  have ji : JetBoundAt 1 2 2 f ((w.wire ∘ slide d w x) 0) (2 * P) := by
    simpa using j.scale (show (1 : ℝ) ≤ 2 by norm_num)
  have h : ContDiffAt ℝ (1 : ℕ) (w.wire ∘ slide d w x) 0 :=
    ((s.hw.wire.smooth.of_le (by decide)).comp (by unfold slide; fun_prop)).contDiffAt
  refine ji.comp' h ?_
  apply (jetSeminorm_le_fderiv (k := 0)).trans
  rw [jetNorm_zero_order, ← norm_deriv_eq_norm_fderiv, (s.tangent hx).deriv]
  simpa using (norm_put_le (w.g x) 1).trans (by payfund [s.slope hx])

section
variable [KernelTheory] [SmallChange d.p]

/-- Follow a data longitude, compare v to profile velocity through one derivative. -/
lemma longitude (ht : t ∈ w.hold) (hx : x ∈ d.U.dom) (i : Fin 2) :
    JetBoundAt 1 2 1 (fun z =>
      Profile.W d (w.wire (slide d w x z)) i.castSucc - gain d w i * v d w t (slide d w x z) i)
      0 (d.p.tierBudget 4000)⁻¹ := by
  have e := s.flux_close ht (s.wire_in hx)
  have f : JetBoundAt 1 2 1 (flux d w t) (w.wire x) (d.p.tierBudget 101) := by
    have h := ((Profile.W_jet d (w.wire x)).order (by decide)).sub e
    simp only [sub_sub_cancel] at h
    exact h.weaken (by payfund [])
  have g : JetBoundAt 1 2 1 (w.g ∘ slide d w x) 0 (d.p.tierBudget 9000)⁻¹ := s.hw.wire.slope x hx
  refine ((((s.follow hx e).coord i.castSucc).add
    ((g.coord i).mul ((s.follow hx f).coord 2))).weaken (by payfund [])).congr ?_
  filter_upwards [(slide_deriv d w x).continuousAt.eventually
    (s.hd.chartU.fits.dom_open.eventually_mem (by rwa [slide_zero]))] with z hz
  simp [s.velocity ht hz]; abel

lemma v_close (ht : t ∈ w.hold) (hx : x ∈ d.U.dom) (i : Fin 2) :
    |Profile.W d (w.wire x) i.castSucc - gain d w i * v d w t x i| ≤ (d.p.tierBudget 3000)⁻¹ := by
  refine le_trans ?_ (show (d.p.tierBudget 4000)⁻¹ ≤ _ by payfund [])
  simpa using (s.longitude ht hx i).norm_le

lemma slide_v (ht : t ∈ w.hold) (hx : x ∈ d.U.dom) (i : Fin 2) :
    HasDerivAt (fun z => gain d w i * v d w t (slide d w x z) i)
      ((gain d w i / w.speed) * vp d w t x i) 0 := by
  have h : DifferentiableAt ℝ (v d w t) (slide d w x 0) :=
    s.guided.reg.diff (by simp) ⟨s.hold ht, by simpa⟩
  have f := h.hasFDerivAt.comp_hasDerivAt _ (slide_deriv d w x)
  rw [slide_zero, map_smul, mul_inv, mul_smul] at f
  change HasDerivAt _ (w.speed⁻¹ • vp d w t x) _ at f
  have g := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt _ f
  rw [div_eq_mul_inv, mul_assoc]
  exact g.const_mul _

lemma vp_close (ht : t ∈ w.hold) (hx : x ∈ d.U.dom) (i : Fin 2) :
    |partialDeriv 2 (Profile.W d) (w.wire x) i.castSucc - (gain d w i / w.speed) * vp d w t x i| ≤
      (d.p.tierBudget 3000)⁻¹ := by
  let M := fderiv ℝ (Profile.W d) (w.wire x)
  have h : HasDerivAt (fun z => Profile.W d (w.wire (slide d w x z)) i.castSucc)
      (M (put (w.g x) 1) i.castSucc) 0 := by
    have f := ((Profile.smooth_W d).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
      (s.tangent hx)
    rw [Function.comp_apply, slide_zero] at f
    exact (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).hasFDerivAt.comp_hasDerivAt _ f
  have j := (s.longitude ht hx i).fderiv_le zero_lt_one le_rfl
  rw [← norm_deriv_eq_norm_fderiv, (h.fun_sub (s.slide_v ht hx i)).deriv] at j
  -- The tangent has unit vertical component; the small slope controls the remainder.
  apply (norm_sub_le_norm_sub_add_norm_sub _ (M (put (w.g x) 1) i.castSucc) _).trans
  have e := (PiLp.norm_apply_le _ i.castSucc).trans (M.le_opNorm (put (w.g x) 0))
  have em : ‖M‖ ≤ _ := (Profile.W_jet d _).fderiv_le zero_lt_one (by decide)
  rw [norm_put_zero] at e
  refine (add_le_add (show _ ≤ ‖M‖ * ‖w.g x‖ from ?_) j).trans (by payfund [em, s.slope hx])
  have hv : put (w.g x) 0 = put (w.g x) 1 - ez := by
    apply eq_sub_of_add_eq
    symm
    simpa using (put_add_right (w.g x) 0 1)
  rw [hv, map_sub] at e
  rw [norm_sub_rev]
  exact e

end

/-! ### Time integral capture -/

omit s in
lemma expand {g : ℝ → ℝ} {S T : Set ℝ} {c P Q : ℝ}
    (h : ‖c - ∫ t in S, g t‖ ≤ P) (hS : MeasurableSet S) (hT : volume T < ⊤)
    (hg : IntegrableOn g T) (hsub : S ⊆ T) (hb : ∀ t ∈ T \ S, ‖g t‖ ≤ Q) :
    ‖c - ∫ t in T, g t‖ ≤ P + Q * volume.real (T \ S) := by
  apply (norm_sub_le_norm_sub_add_norm_sub ..).trans
  refine add_le_add h ?_
  rw [norm_sub_rev, ← setIntegral_sdiff hS hg hsub]
  exact norm_setIntegral_le_of_norm_le_const ((measure_mono sdiff_subset).trans_lt hT) hb

/-- A normalized velocity component nearly constant on the hold:
expand twice to see it dominates the full integral. -/
lemma capture {f : ℝ → R3 → R2} (hf : Guided d f) (hx : x ∈ d.U.dom)
    (i : Fin 2) {c k : ℝ} (hk : 0 < k ∧ k ≤ d.p.tierBudget 98400 / d.p.r)
    (hm : ∀ t ∈ w.hold, |c - k * f t x i| ≤ (d.p.tierBudget 3000)⁻¹) :
    ‖0.01 * c - k * (∫ t in release..d.g, f t x) i‖ ≤ (d.p.tierBudget 2000)⁻¹ := by
  let L := k • (EuclideanSpace.proj i : R2 →L[ℝ] ℝ)
  let g t := L (f t x)
  have hi : IntegrableOn (fun t => f t x) (Fast d) :=
    (hf.reg.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht, hx⟩)).integrableOn_Icc
  rw [intervalIntegral.integral_of_le s.hd.rg, ← integral_Icc_eq_integral_Ioc]
  change ‖_ - L _‖ ≤ _
  rw [← L.integral_comp_comm hi]
  have hg : IntegrableOn g (Fast d) := L.integrable_comp hi
  have dur : volume.real w.hold = 0.01 := by
    rw [Resonance.hold, Real.volume_real_Icc, s.hw.times.duration]; norm_num
  have hh : ‖0.01 * c - ∫ t in w.hold, g t‖ ≤ (d.p.tierBudget 3000)⁻¹ * 0.01 := by
    have hv : volume w.hold < ⊤ := measure_Icc_lt_top
    have eq : ∫ _ : ℝ in w.hold, c = 0.01 * c := by rw [setIntegral_const, dur]; rfl
    have ci : IntegrableOn (fun _ => c) w.hold volume := integrableOn_const hv.ne
    rw [← eq, ← integral_sub ci.integrable (hg.mono_set s.hold).integrable]
    exact dur ▸ norm_setIntegral_le_of_norm_le_const hv hm
  have cost {t K b} (h : Band d t K b) :
      ‖g t‖ ≤ (d.p.tierBudget 98400 / d.p.r) * (K ^ 70 * d.p.r / b) := by
    change ‖k * f t x i‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hk.1.le]
    payfund [hk, (PiLp.norm_apply_le _ i).trans (hf.bound h hx)]
  have forward := expand (T := d.joint) hh measurableSet_Icc measure_Icc_lt_top
    (hg.mono_set s.joint) s.hold_joint (fun _ ht => cost (s.both ht.1))
  refine (expand (T := Fast d) forward measurableSet_Icc measure_Icc_lt_top hg s.joint
    (fun _ ht => cost (s.solo ht.1 ht.2))).trans ?_
  have jv : volume.real (d.joint \ w.hold) ≤ 2 * (d.p.tierBudget 98900)⁻¹ := by
    rw [measureReal_sdiff s.hold_joint measurableSet_Icc measure_Icc_lt_top.ne, dur, Rigging.joint,
      Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr s.hd.timing.timeline.2.1)]
    linarith only [s.hw.times.duration, s.hw.times.left.2, s.hw.times.right.2]
  have fv : volume.real (Fast d \ d.joint) ≤ 1 := by
    apply (measureReal_mono sdiff_subset measure_Icc_lt_top.ne).trans
    rw [Real.volume_real_Icc, release]
    exact max_le (by linarith only [s.hd.gf.trans s.hd.plan.timeline.2.2.2]) zero_le_one
  payfund [jv, fv, measureReal_nonneg (s := d.joint \ w.hold) (μ := volume),
    measureReal_nonneg (s := Fast d \ d.joint) (μ := volume), s.hd.q]

variable [KernelTheory] [SmallChange d.p]

lemma capture_mul (hx : x ∈ d.U.dom) (i j : Fin 2) :
    |(0.01 * Profile.W d (w.wire x) i.castSucc) *
      (0.01 * partialDeriv 2 (Profile.W d) (w.wire x) j.castSucc) -
      (gain d w i * (ripple d w).B d d.g x i) *
      ((gain d w j / w.speed) * (ripple d w).Bp d d.g x j)| ≤ 0.000001 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    ((0.01 * _) * ((gain d w j / w.speed) * (ripple d w).Bp d d.g x j)) _).trans
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul (_ - _)]
  have a := s.capture s.guided hx i
    (by constructor <;> payfund [s.gains i])
    (fun _ ht => s.v_close ht hx i)
  have b := s.capture s.guided' hx j
    (by constructor <;> payfund [s.gains j, s.rates])
    (fun _ ht => s.vp_close ht hx j)
  have p := Profile.W_jet d (w.wire x)
  have a' := (PiLp.norm_apply_le _ i.castSucc).trans p.norm_le
  have b' := (PiLp.norm_apply_le _ j.castSucc).trans
    ((norm_partialDeriv_le 2).trans (p.fderiv_le zero_lt_one (by decide)))
  have h := (norm_le_norm_add_norm_sub ..).trans (add_le_add le_rfl b)
  rw [norm_mul 0.01, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.01)] at h ⊢
  unfold Ripple.B Ripple.Bp
  payfund [a, b, a', b', h]

lemma good : (ripple d w).GoodArea d where
  v := s.guided.toWeaves
  vp := s.guided'.toWeaves
  area x hx := by
    obtain ⟨h0, h1⟩ := s.hw.wire.core x hx
    have a := (abs_le.mp (s.capture_mul hx 0 1)).2
    have b := (abs_le.mp (s.capture_mul hx 1 0)).1
    rw [show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl] at a b
    have h : 0.000024 ≤ gain d w 0 * gain d w 1 / w.speed * (ripple d w).area d x := by
      unfold Ripple.area
      linear_combination a / 2 + b / 2 + 0.00005 * Profile.ellipse d h0 h1
    refine le_of_mul_le_mul_left (le_trans ?_ h) ?_ <;> payfund [s.gains 0, s.gains 1, s.rates]

end Setup

end VorticityPreparation.LayerGeneration.ResonantWave

namespace VorticityPreparation.LayerGeneration

open ResonantWave

public theorem screenRipple [KernelTheory] :
    ∀ᶠ p in funded, ∀ d : Rigging, d.p = p → d.OK →
      ∀ w : Resonance, w.OK d → ∃ r : Ripple, r.OK d := by
  filter_upwards [eventually_small] with p hp d he hd w hw
  subst p
  have s : Setup d w := ⟨hd, hw⟩
  exact ⟨ripple d w, s.ideal, s.samples, s.good⟩

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
