module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStressBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Seam.Clock
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Bright.IntegratingPhaseError
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Snow
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Symbols

/-!
# Quiet calibration

Paper II A6.9 into A14. `Calibrated`: estimate on the inner bank,
phase and lifted data for each actual (connected) load.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Seam
open Analysis.AsymptoticField LayerCharging MovingLoop Slot Set
open scoped FastPack

section
variable [Scale] [Params] [FarApart] [Layout]

def lead (b : Block) (M : Echo) : Echo :=
  if b < .reserve then M else 0

abbrev fleck : ℝ := scalePowerNorm (-0.84)

/-- Allowance on the phase error (in old units). -/
def lag (V : 𝓡) : ℝ :=
  max (scalePowerNorm (-0.84) / max 1 ‖V‖) (‖t0‖ * scalePowerNorm (-0.84))

variable [MovingLoop] [Wind] [Floe] [Choir]

def linePhase (b : Block) (i : Strip) (x : PlainPt) :=
  iceArc h₀ x.1.1.2 + lab b i x.2 * (1 - x.1.1.1)

def drift (b : Block) (i : Strip) (h : Plain) (x : PlainPt) :=
  (dial b i).phase h x - linePhase b i x

abbrev box (b : Block) (i : Strip) (x : PlainPt) :=
  plainCap false (dial b i).qRate x

/-- Phase control on angular lanes. -/
structure Latch (b : Block) (i : Strip) (h : Plain) : Prop where
  reg : RegularOn (drift b i h) plain.dom
  jet {x} : x ∈ plain.dom → Quiet x.1.1.1 → x.2 ∈ (dial b i).ang →
    JetBound (box b i x) (drift b i h) x (lag (lab b i x.2))

/-- Normalized frozen arclength factor relative to slot reference. -/
def ratio (x : 𝓡) := iceL h₀ x / iceC h₀

/-- Uniform budget in quiet. -/
structure Carries (b : Block) (i : Strip) (f : Echo) (R : ℝ) : Prop where
  clear : ClearEcho false (dial b i) f
  at_quiet {p} : p ∈ plain.dom → Quiet p.1.1.1 → (dial b i).At f p R

/-- Tiny corrections in velocity and mass. -/
abbrev Tiny (b : Block) (i : Strip) (f : Echo) := Carries b i f (scalePowerNorm (-9000))

def error (b : Block) (i : Strip) (u : Plain) (x : PlainPt) : 𝓒 :=
  ratio x.1.1.2 * u x - lab b i x.2

/-- Estimates for velocity `v` and density `D` in the late quiet regime.
`M`: programmed excess on blocks before reserve (including fast stripes), zero elsewhere. -/
structure Loads (b : Block) (i : Strip) (M v D : Echo) : Prop where
  speed : ∃ u : Plain,
    Tiny b i (v - call u) ∧
      ∀ x ∈ plain.dom, Quiet x.1.1.1 →
        JetBound (box b i x) (error b i u) x fleck
  width : ∃ w : Plain,
    Tiny b i (D - call w * M) ∧
      ∀ x ∈ plain.dom, Quiet x.1.1.1 →
        JetBound (box b i x) (fun z => w z - 1) x fleck

variable [Protocol] [Pedal] [Meter] [Engine]

class Calibrated : Prop where
  line {l} : Connected l → ∀ {x}, Quiet x.1 →
    JetBound (horizCap false x)
      (fun p => SingleStress.rise l .inner p - (h₀ p.2 : 𝓒)) x (scalePowerNorm (-1.85))
  lane {l} : Connected l → ∀ b i,
    let d := (perform l).reel b i
    Latch b i d.note.phase ∧ Loads b i (lead b (l.2 b i)) d.v d.note.D

end

/-! ## Getting these budgets with jets by interpolation -/

variable [Scale] [MovingLoop] [Params] [Wind] [Floe] [EmissionCurve] [Iced]

private lemma regular_ratio : Regular ratio :=
  Iced.frozen.regular_iceL.div (.const _) fun _ _ => Iced.frozen.iceC_pos.ne'

lemma norm_ratio (x) : ‖ratio x‖ = 1 := by
  rw [ratio, norm_div, Iced.frozen.norm_iceL, Iced.frozen.norm_iceC, div_one]

lemma ratio_jet_sub (x) :
    JetBound (xcap (ChargingGeometry.calm, x)) (fun z => ratio z - 1) x fleck := by
  have h := (Iced.frozen.jet_iceL x).sub ((JetBound.const _).mono Iced.frozen.iceC_close)
  simp only [sub_sub_sub_cancel_right, max_self] at h
  have neC := Iced.frozen.iceC_pos.ne'
  simpa [sub_div, Iced.frozen.norm_iceC, neC, ratio] using h.div (.const _) neC le_rfl

private lemma ratio_jet (x) : JetBound (xcap (ChargingGeometry.calm, x)) ratio x 1 :=
  ((Iced.frozen.jet_iceL_self x).div (.const _) Iced.frozen.iceC_pos.ne' le_rfl).mono
    (by rw [Iced.frozen.norm_iceC, div_one])

variable [FarApart] [Room] [Choir]
variable {x : PlainPt} {b : Block} {i : Strip} (ht : Quiet x.1.1.1)

-- Cost lemmas collected in common wiring context.
include ht

omit [Floe] [EmissionCurve] [Iced] in
private lemma box_id (b i) : PositiveOrderJetBound (box b i x) id x (box b i x) :=
  PositiveOrderJetBound.id (plainCap_horiz (dial b i).one_le_qRate
    (skin_cap_sub ⟨ht.mem, trivial⟩ skin.zero_mem_cap)) Subset.rfl

omit [Floe] [EmissionCurve] [Iced] in
lemma box_z (b i) :
    PositiveOrderJetBound (box b i x) (fun y => y.1.1.2) x (xcap (ChargingGeometry.calm, x.1.1.2)) :=
  (box_id ht b i).fst.fst.snd.mono (by
    rw [xcap, ← ht.still.rest.g]
    exact Subset.rfl)

lemma ratio_box (b i) :
    JetBound (box b i x) (fun y => ratio y.1.1.2) x 1 :=
  (ratio_jet x.1.1.2).comp (f := fun y : PlainPt => y.1.1.2) (box_z ht b i)

omit [Floe] [EmissionCurve] [Iced] in
private lemma clock_box (b i) :
    JetBound (box b i x) (fun y => 1 - y.1.1.1) x ‖t0‖ := by
  have j := (box_id ht b i).fst.fst.fst
  change PositiveOrderJetBound _ _ _ {t | ‖t‖ ≤ (tempo false x.1.1.1)⁻¹} at j
  rw [ht.tempo] at j
  exact ((j.toOffset (norm_nonneg _)).const_sub 1).cjet ht.norm

variable [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]
  (hx : x ∈ plain.dom)
include hx

omit [Floe] [EmissionCurve] [Iced] in
private lemma lab_box (b i) :
    JetBound (box b i x) (fun y => lab b i y.2) x ‖lab b i x.2‖ :=
  (SkylineLaw.lab_cjet b i hx.2).comp ((box_id ht b i).snd.mono
    fun _ h => le_trans h (inv_le_one_of_one_le₀ (dial b i).one_le_qRate))

omit ht [Wind] [Floe] [EmissionCurve] [Iced] [Room] in
private lemma lab_near {y} (hy : y ∈ plain.dom)
    (hn : plainNear false (dial b i).qRate x y) :
    ‖lab b i y.2‖ = ‖lab b i x.2‖ :=
  SkylineLaw.lab_norm_eq b i hy.2 hx.2
    (hn.2.trans_le (inv_le_one_of_one_le₀ (dial b i).one_le_qRate))

variable {h : Plain} (ch : Clear false (dial b i).qRate h)
omit hx ht [Room] [Choir] in
private lemma reg_error : RegularOn (error b i h) plain.dom :=
  (((regular_ratio.after (.snd (.fst (.fst .id)))).ofReal).mul h.reg).sub
    ((SkylineLaw.lab_regular b i).after (.snd .id)).ofReal

include ch in
private lemma speed_box (A)
    (bounds : ∀ y ∈ plain.dom, Quiet y.1.1.1 → ‖error b i h y‖ ≤ A) :
    JetBound (box b i x) (error b i h) x A := by
  have o := (dial b i).one_le_qRate
  refine interp_plain reg_error o hx ht (B := max (1 * ‖h‖) ‖lab b i x.2‖) ?_
  intro y hy qn hn
  rw [← lab_near hx hy hn]
  exact ⟨((ratio_box qn b i).ofReal.mul (ch.norm_jet o hy)).sub
    (lab_box qn hy b i).ofReal, bounds y hy qn⟩

include ch in
private lemma drift_cost :
    CJetOffset (box b i x) (drift b i h) x
      (max (max 1 ‖h‖) (max 1 (‖lab b i x.2‖ * ‖t0‖))) := by
  have z := box_z ht b i
  have ja : CJetOffset (box b i x) (fun y => iceArc h₀ y.1.1.2) x 1 :=
    CJetOffset.comp (Iced.frozen.jet_iceArc _) z
  have jz := (z.toOffset (inv_nonneg.mpr (norm_nonneg _))).mono
    (inv_le_one_of_one_le₀ (one_le_g _))
  have per := (jz.const_mul (dial b i).period).mono
    (show _ ≤ 1 by rw [(dial b i).norm_period, mul_one])
  have jh := ch.norm_jet (dial b i).one_le_qRate hx
  exact (per.add jh.cre.toOffset).sub
    (ja.add ((lab_box ht hx b i).mul (clock_box ht b i)).toOffset)

variable [Choir.Law]
omit hx ht [Wind] [Floe] [EmissionCurve] [Iced] [FarApart] [Room] in
private lemma ang_thick {q q'} (ha : q ∈ (dial b i).ang) (hn : ‖q' - q‖ < 1) :
    Skyline.gate b i q' ≠ 0 := by
  rw [Choir.Law.ang] at ha
  rw [Ne, (SkylineLaw.gate_mask b i).zero_iff hn, SkylineLaw.gate_of_ang ha]
  exact one_ne_zero

omit hx ht [Room] [Choir.Law] in
private lemma reg_drift : RegularOn (drift b i h) plain.dom :=
  (((RegularOn.const _).mul (.snd (.fst (.fst .id)))).add h.reg.cre).sub
    ((Iced.frozen.regular_iceArc.after (.snd (.fst (.fst .id)))).add
      (((SkylineLaw.lab_regular b i).after (.snd .id)).mul
        ((RegularOn.const _).sub (.fst (.fst (.fst .id))))))

include ch
omit hx ht

private lemma latch
    (bounds : ∀ y ∈ plain.dom, Quiet y.1.1.1 → Skyline.gate b i y.2 ≠ 0 →
      ‖drift b i h y‖ ≤ lag (lab b i y.2)) : Latch b i h where
  reg := reg_drift
  jet {x} hx ht ha := by
    have o := (dial b i).one_le_qRate
    refine interp_plain reg_drift o hx ht
      (B := max (max (max 1 ‖h‖) (max 1 (‖lab b i x.2‖ * ‖t0‖))) (lag (lab b i x.2))) ?_
    intro y hy qn hn
    unfold lag
    rw [← lab_near hx hy hn]
    have c := bounds y hy qn (ang_thick ha (hn.2.trans_le (inv_le_one_of_one_le₀ o)))
    exact ⟨((drift_cost qn hy ch).mono (le_max_left ..)).cjet (le_max_of_le_right c), c⟩

end HarmonicTransfer.Seam

end

/-!
## Calibrating for the flight

Freeze the inner bank of a plain charging solve at a fixed quiet time;
compute its metric and match to the calibration of that solve.
By the single-strand argument, high velocities are then well calibrated. By amplification,
transfer the estimates to all loads connected to bass, always with
the same frozen bank.

Thus we don't have to analyze directly how the phase depends on the
whole charging history at oscillatory loads.
-/

noncomputable section

namespace HarmonicTransfer.Seam

open Analysis.AsymptoticField LayerCharging MovingLoop Slot Set
open scoped FastPack FastCol

/-!
## Quiet velocity calibration on one strand

Paper II A6.9. Horizontal estimates at a fixed time and fixed passive
and transverse labels. Applied to a slow baseline **before** sampling
any lifted data. Given nominal velocity V (possibly large), we improve
the control of the velocity from a relative to an absolute error bound,
after reparametrizing the meridian.

Mechanism: the momentum equation, with the time derivative small,
controls oscillation of a quadratic flux. Oscillation and a precisely
calibrated circulation give the estimate. A parallel argument applied
to the continuity equation gives the finer accuracy needed on the
derivative of the phase.
-/

section
open Bright

variable [Scale]

/-- Momentum `u`, velocity `v`, flux `H`. Target speed `V`, frozen ratio `r`,
squared calibration `C`. The link between flux and velocity:
after subtracting the target flux, approximately a difference of squares. -/
private lemma quadratic {V u v H A b i r C : 𝓒}
    (vel : v = A * u + b) (flux : H = A * u ^ 2 / 2 + b * u + i)
    (hr : ‖r - 1‖ ≤ fleck)
    (ha : ‖A‖ = 1) (hb : ‖b‖ ≤ fleck) (hi : ‖i‖ ≤ fleck)
    (tape : ‖A * (r ^ 2 * C) - 1‖ * max 1 ‖V‖ ≤ fleck)
    (rough : ‖v - V‖ ≤ fleck * max 1 ‖V‖) :
    let sharp := ‖r * v - V‖ ≤ fleck
    let low := ‖H - C * V ^ 2 / 2‖ ≤ fleck * max 1 ‖V‖
    (‖V‖ ≤ 1 → sharp) ∧ (u = r * (C * V) → low) ∧ (low → sharp) := by
  have rr : ‖r * v - V‖ ≤ fleck * max 1 ‖V‖ := by
    rw [← sub_add_sub_cancel _ v V, ← sub_one_mul]
    trop [hr, rough]
  have small (hv : ‖V‖ ≤ 1) : ‖r * v - V‖ ≤ fleck := by
    rwa [max_eq_left hv, mul_one] at rr
  have link :
      ‖2 * A * r ^ 2 * (H - C * V ^ 2 / 2) - (r * v - V) * (r * v + V)‖ ≤ fleck * max 1 ‖V‖ := by
    rw [show _ - _ = r ^ 2 * (2 * A * i - b ^ 2) - V ^ 2 * (A * (r ^ 2 * C) - 1) by
      rw [vel, flux]
      ring]
    trop [ha, hi, hb, hr, tape]
  refine ⟨small, fun exactU => ?_, fun low => ?_⟩
  · have s : ‖r * v - V‖ ≤ fleck := by
      rw [show r * v - V = (A * (r ^ 2 * C) - 1) * V + r * b by rw [vel, exactU]; ring]
      trop [hb, hr, tape]
    trop [s, link, ha, hr]
  · obtain hv | hv := le_or_gt ‖V‖ 1
    · exact small hv
    have : ‖r * v + V - 2 * V‖ < ‖V‖ := by rw [two_mul, add_sub_add_right_eq_sub]; trop [hv, rr]
    trop [this, hv, link, low, ha, hr]

variable [Params] [FarApart]

private lemma flux (h : Co Plain) (u : Plain) (z) :
    h.flux u z = (1 + h.a z) * (u z) ^ 2 / 2 + h.b z * u z + h.i z := by
  change (1 / 2 : 𝓡) • ((1 + h.a z) * (u ^ 2) z) + _ + _ = _
  rw [TrigonometricField.pow_apply, Algebra.smul_def, map_div₀, RingHom.map_one, map_ofNat,
    div_mul_eq_mul_div, one_mul]
  rfl

variable [MovingLoop] [Wind]

section
variable [Room]

/-- Small departure from a constant flow gives an
oscillation estimate on the flux, by the equation and the
slow time rate. -/
private lemma osc {u H : Plain} (hu : Silk true u) (pH : Per H)
    {x} (hx : x ∈ plain.dom) (ht : Still (Frame.t x))
    {A : ℝ} (V : 𝓒)
    (h : ∀ z s, setT (setZ x z) s ∈ plain.dom → Still s → ‖u (setT (setZ x z) s) - V‖ ≤ A)
    (eqn : ∀ z, PiT u (setZ x z) + stride H (setZ x z) = 0) (w : 𝓡) :
    ‖H x - H (setZ x w)‖ ≤ A := by
  refine calm_swing (setZ_regular H hx) (setZ_per pH)
    ((norm_nonneg _).trans (h _ _ hx ht)) ?_ (Frame.z x) w
  intro z
  have m := setZ_mem hx z
  have e := (hu.sub (.const V)).dt_bound m (A := A)
  simp only [tempo, ite_true, inv_one, mul_one, Frame.setT_prod, Frame.setT_base,
    TrigonometricField.dt, map_sub, TrigonometricField.pd_const, sub_zero] at e
  have b := e fun s hs hn => h z s (setT_mem m hs) (ht.of_near hn)
  specialize eqn z
  have q : MovingLoop.m (point (setZ x z)) = 0 := pause_m ht.pause z
  simp only [PiT_apply, TrigonometricField.add_apply,
    TrigonometricField.mul_apply, strain_apply m, q, RingHom.map_zero,
    zero_mul, add_zero] at eqn
  have d : dirDerivWithin univ 1 (fun z => H (setZ x z)) z = TrigonometricField.dz H (setZ x z) := by
    rw [dirDerivWithin_univ]; exact (setZ_deriv H hx z).deriv
  rw [d, dz_stride _ m, norm_smul, ← ht.rest.g, eq_neg_of_add_eq_zero_right eqn, norm_neg,
    mul_comm]
  exact mul_le_mul_of_nonneg_right b (norm_nonneg _)

end

variable [Floe] [EmissionCurve] [Iced]

section
omit [FarApart]

private lemma ratio_close x : ‖(ratio x : 𝓒) - 1‖ ≤ fleck := by
  rw [← RingHom.map_one (algebraMap 𝓡 𝓒), ← RingHom.map_sub, norm_algebraMap']
  exact (ratio_jet_sub x).norm

private lemma square x :
    (ratio x : 𝓒) ^ 2 * ((iceC h₀ ^ 2 : 𝓡) : 𝓒) = (iceL h₀ x : 𝓒) ^ 2 := by
  rw [ratio, ← RingHom.map_pow, ← RingHom.map_pow, ← RingHom.map_mul, ← mul_pow, div_mul_cancel₀]
  exact Iced.frozen.iceC_pos.ne'

private lemma slope (z) : HasDerivAt (iceArc h₀) (g (ChargingGeometry.calm, z) * ratio z) z := by
  rw [ratio, ← mul_div_assoc, mul_comm, ← Iced.frozen.dirDerivWithin_iceArc, dirDerivWithin_univ]
  exact (Iced.frozen.regular_iceArc.regAt Filter.univ_mem).diff.hasDerivAt

end

variable [Room]

/-- Equal endpoint values of two primitives; Rolle gives a meeting of densities. -/
private lemma hit {f : Plain} {x} (hx : x ∈ plain.dom) (ht : Still (Frame.t x))
    (real : star f = f) {W : 𝓡}
    (mass : intervalIntegral 0 1 (fun z => g (Frame.t x, z) • f (setZ x z)) =
      cOfReal (W * len ChargingGeometry.calm)) :
    ∃ z, f (setZ x z) = ratio z * (W : 𝓒) := by
  simp_rw [ht.rest.g] at mass
  have h := (regular_g.after ((RegularOn.const ChargingGeometry.calm).prod .id)).ni.smul
    (setZ_regular f hx).ni
  have beam := (ni_intervalIntegral_right h 0).cre.sub (Iced.frozen.regular_iceArc.ni.mul (.const W))
  obtain ⟨z, _, hz⟩ := (beam.mono (subset_univ _)).mvt_Ioo zero_lt_one fun z _ =>
    (cre.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_intervalIntegral h 0 z)).sub
      ((slope z).mul_const W)
  have e := Iced.frozen.iceArc_add 0
  rw [Iced.frozen.iceArc_zero, zero_add, zero_add] at e
  simp only [mass, cOfReal_apply, cre_ofReal,
    intervalIntegral_same, cre.map_zero, Iced.frozen.iceArc_zero,
    zero_mul, sub_zero, mul_one, cre.map_smul, smul_eq_mul, e, mul_comm W _, sub_self, mul_assoc,
    ← mul_sub] at hz
  have e := sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left (g_pos _).ne')
  exact ⟨z, by rw [← TrigonometricField.ofReal_cre_apply real (setZ x z), e, RingHom.map_mul]⟩

variable [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]

private def Taped (b : Block) (i : Strip) (a : Plain) : Prop :=
  ∀ x ∈ plain.dom, Quiet (Frame.t x) →
    ‖(1 + a x) * (iceL h₀ (Frame.z x) : 𝓒) ^ 2 - 1‖ * max 1 ‖lab b i x.2‖ ≤ fleck

variable {r : ℝ}
variable {b : Block} {i : Strip} {h : Co Plain} {z : Blank}
  (s : Blank.Result true r b i (iceC h₀) h z) (tape : Taped b i h.a)

include s tape

private lemma velocity {x} (hx : x ∈ plain.dom) (ht : Quiet (Frame.t x)) :
    ‖ratio (Frame.z x) * h.vel z.ub x - lab b i x.2‖ ≤ fleck := by
  let V := lab b i x.2
  have y := setZ_mem hx
  obtain ⟨a, b', i'⟩ := norm_co _ s.fed.norm
  have pin w := quadratic (A := 1 + h.a (setZ x w)) (v := h.vel z.ub (setZ x w))
    (V := V) (C := ↑(iceC h₀ ^ 2))
    rfl (flux h z.ub (setZ x w)) (ratio_close w)
    (by trop [((TrigonometricField.norm_apply_le h.a (setZ x w)).trans a)])
    ((TrigonometricField.norm_apply_le ..).trans b') ((TrigonometricField.norm_apply_le ..).trans i')
    (by rw [square, norm_algebraMap']; exact tape _ (y w) ht)
    (by rw [norm_algebraMap']; exact vel_quiet s (y w) ht.still.ge)
  obtain hl | hs := le_or_gt ‖(V : 𝓒)‖ 1
  · exact (pin (Frame.z x)).1 hl
  -- Large speed: momentum hits the target state somewhere, giving good flux there.
  obtain ⟨w, hit⟩ := hit hx ht.still s.ub_clear.real
    (s.ub_mass ht.mem hx.1.2 hx.2 (.inr ht.still.ge)
      (hs.trans_eq (norm_algebraMap' ..)))
  rw [RingHom.map_mul] at hit
  apply (pin (Frame.z x)).2.2
  -- Thus enough that flux has small oscillation; use equation and relative error.
  refine um_trans ?_ ((pin w).2.1 hit)
  have o := s.fed.rate_one
  obtain ⟨ha, hb, hi⟩ := s.fed.clear
  have cl : Clear true r (h.flux z.ub) :=
    (((((Clear.one o).add ha).mul (s.ub_clear.pow o 2)).smul _).add (hb.mul s.ub_clear)).add hi
  refine osc s.ub_clear.toSilk cl.period hx ht.still V ?_
    (fun z => s.residual_zero (y z) (.inr (.inr ht.still.ge))) w
  intro ξ t m still
  have j := s.ub_close m (.inr still.ge)
  rw [ChargingGeometry.Ray.P_still _ (p := point (setT (setZ x ξ) t))
    (Bright.still m.1.1.1 still.ge)] at j
  rw [norm_algebraMap']
  exact j

private lemma current {x} (hx : x ∈ plain.dom) (ht : Quiet (Frame.t x)) :
    ‖h.vel z.ub x * z.k x - lab b i x.2‖ ≤ fleck := by
  -- Density hits target somewhere; there invoke velocity estimate.
  obtain ⟨w, e⟩ := hit hx ht.still s.k_clear.real (W := 1) (by
    rw [one_mul]; exact s.k_mass ht.mem hx.1.2 hx.2 (.inr ht.still.ge))
  refine um_trans (osc s.k_clear.toSilk ((vel_clear s).mul s.k_clear).period hx ht.still 1
    (fun _ _ m q => k_quiet s m q.ge)
    (fun z => s.k_continuity (setZ_mem hx z) (.inr ht.still.ge)) w) ?_
  rw [TrigonometricField.mul_apply, e, RingHom.map_one, mul_one, mul_comm]
  have j := velocity s tape (setZ_mem hx w) ht
  rw [show Frame.z (setZ x w) = w from rfl, show (setZ x w).2 = x.2 from rfl] at j
  exact j

private lemma density {x} (hx : x ∈ plain.dom) (ht : Quiet (Frame.t x)) :
    ‖z.k x - ratio (Frame.z x)‖ ≤ fleck / max 1 ‖lab b i x.2‖ := by
  have v := velocity s tape hx ht
  have p := um_trans (current s tape hx ht) (um_symm v)
  -- Thus density error stays small even multiplied by speed.
  rw [mul_comm (h.vel z.ub x), ← sub_mul] at p
  have d := um_trans (k_quiet s hx ht.still.ge) (um_symm (ratio_close (Frame.z x)))
  trop [p, d, v, norm_ratio (Frame.z x)]

private lemma drift_bound [Choir] [Choir.Law] {p} (sync : Sync b i p (h.vel z.ub) z.k)
    {x} (hx : x ∈ plain.dom) (ht : Quiet (Frame.t x))
    (hg : Skyline.gate b i x.2 ≠ 0) : ‖drift b i p x‖ ≤ lag (lab b i x.2) := by
  have mem := Bright.setZ_mem (Bright.setT_mem hx quiet_epoch.mem)
  rw [drift, Dial.phase, linePhase, Bright.drift_real]
  refine (norm_cre_le _).trans ?_
  refine Bright.two_leg_winding sync.clear.period hx Iced.frozen.regular_iceArc
    ?_ Iced.frozen.iceArc_zero _ ?_
    (ρ := fun ξ => ratio ξ) (K := fun ξ => z.k (Bright.setZ (Bright.setT x epoch) ξ))
    (B := scalePowerNorm (-0.84))
    ?_ ?_ (fun ξ => density s tape (mem ξ) quiet_epoch) ?_ ?_ (le_max_left ..) ?_
  · rw [Choir.Law.period]
    exact Iced.frozen.iceArc_add
  · exact div_nonneg (Real.exp_nonneg _) (zero_le_one.trans (le_max_left ..))
  · intro ξ
    rw [dirDerivWithin_univ, fderiv_apply_one_eq_deriv,
      (slope ξ).deriv, cOfReal_apply, RingHom.map_mul]
  · exact fun ξ => (Bright.winding_dz_iff (mem ξ)).mpr (sync.slope (mem ξ) hg)
  · intro u hu
    have hw := quiet_epoch.of_segment ht hu
    rw [sync.dt (Bright.setT_mem hx hw.mem) hg, add_comm, ← sub_eq_add_neg, ← neg_sub, norm_neg]
    exact current s tape (Bright.setT_mem hx hw.mem) hw
  · rw [← sync.mark hx.1.2 hg]
    change _ = cOfReal (_ * (0 : 𝓡) + cre _)
    rw [mul_zero, zero_add, cOfReal_apply, TrigonometricField.ofReal_cre_apply sync.clear.real]
    rfl
  · rw [ht.norm_eq]
    exact le_max_right ..

end

/-! ## Calibration wrappers -/
-- Groups share wiring context.

section

variable [Scale]

-- Move from the tape at quiet time to its frozen value L.
private lemma approx {a tape L : 𝓒}
    (ha : ‖(1 + a) * tape ^ 2 - 1‖ ≤ thin)
    (ht : ‖tape - L‖ ≤ scalePowerNorm (-1.85))
    (hL : ‖L‖ = 1) : ‖(1 + a) * L ^ 2 - 1‖ ≤ scalePowerNorm (-1.85) := by
  have h : ‖1 + a‖ ≤ 1 := by trop [ha, ht, hL]
  apply um_trans (y := (1 + a) * tape ^ 2)
  · rw [norm_sub_rev, ← mul_sub, sq_sub_sq]
    trop [h, ht, hL]
  · exact ha.trans (by trop [])

variable [Params] [FarApart]

private lemma tape_avg (d : Dial) (t : Skin) (a : Echo) {x} (hx : x ∈ plain.dom) :
    d.avg ((1 + a) * sing t ^ 2 - 1) x =
      (1 + d.avg a x) * (t (point x)) ^ 2 - 1 := by
  rw [d.avg.map_sub, ← call_one, d.avg_call, sq]
  rw [show sing t = call (fromSkin t) from rfl, ← call_mul, d.avg_mul_call, d.avg.map_add,
    d.avg_call,
    TrigonometricField.sub_apply, TrigonometricField.mul_apply,
      TrigonometricField.mul_apply, fromSkin_apply _ hx, sq]
  rfl

variable [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw]

private lemma lab_max (b i) {q} (hq : q ∈ qBand.dom) :
    max 1 ‖lab b i q‖ ≤ scalePowerNorm 1.001 :=
  max_le (by trop []) ((SkylineLaw.lab_norm_le b i hq).trans (by trop []))

end

/-! ## The actual bank

Area coordinate yi, height line (the story's rise on the inner rim).
-/

section
wvariable MeterLaw EngineLaw EngineSpec Room SingleStress.EulerLaw

private abbrev line (l : Load) := SingleStress.rise l .inner

section
variable {slow red : Bool} {l : Load} (v : Valid slow red l)

include v

omit [Cavity.Reference] [SingleStress.EulerLaw] in
private lemma line_clean : Clean slow (line l) :=
  Clean.radius.mul ((perform_lit v).anchor.inner.index symbol_hHat)

omit [MeterLaw] [Cavity.Reference] [SingleStress.EulerLaw] in
private lemma into_area {p} (hp : p ∈ skin.dom) :
    (p, cre ((perform l).yi p)) ∈ areaTube :=
  (perform_lit v).anchor.inner.areaTube hp

omit [MeterLaw] [EngineLaw] [Play] [Riff] [EngineSpec] [Room] in
private lemma line_apply {p} (hp : p ∈ skin.dom) :
    line l p = (height (p, cre ((perform l).yi p)) : 𝓒) := by
  exact (SingleStress.EulerLaw.exact v).rise_at .inner hp

omit [MeterLaw] in
private lemma line_le {p} (hp : p ∈ skin.dom) : ‖line l p‖ ≤ scalePowerNorm (-0.85) * ‖r p‖ := by
  rw [line_apply v hp, norm_algebraMap']
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr (Room.r_pos p).ne'),
    height_size (into_area v hp), mul_comm (scalePowerNorm _), ← mul_assoc, ← sq]
  exact (norm_cre_le _).trans ((perform_lit v).anchor.yi_le _ hp)

omit [MeterLaw] in
private lemma line_norm : ‖line l‖ ≤ scalePowerNorm (-0.85) :=
  TrigonometricField.norm_le fun _ hp => (line_le v hp).trans
    (mul_le_of_le_one_right (Real.exp_nonneg _) (Room.r_upper _))

end

wvariable PedalLaw

private abbrev H := perform bass

omit [Meter] [MeterLaw] [Wind] [Play] [Riff] [EngineSpec]
  [Room] [Cavity.Reference] [SingleStress.EulerLaw] in
private lemma lit : Lit true false bass (bank bass) H := perform_lit bass_valid

private def lock (x : 𝓡) := cre (line bass (epoch, x))

omit [MovingLoop] [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw]
  [Wind] [Choir] [Play] [Riff] [EngineSpec] [Room] [Cavity.Reference]
  [SingleStress.EulerLaw] [Pedal] [Capacity] [Score] [PedalLaw] in
private lemma mem (x) : (epoch, x) ∈ skin.dom := ⟨quiet_epoch.mem, trivial⟩

omit [Cavity.Reference] [SingleStress.EulerLaw] in
private lemma line_lock (x) : line bass (epoch, x) = (lock x : 𝓒) :=
  (TrigonometricField.ofReal_cre_apply (line_clean bass_valid).real _).symm

private lemma freeze : Freeze lock where
  reg := ((line bass).reg.comp ((RegularOn.const _).prod .id) (fun x _ => mem x)).cre
  periodic x := by
    have q := (line_clean bass_valid).period (epoch, x)
    rw [Frame.ez_base, Prod.mk_add_mk, add_zero] at q
    exact congrArg cre q
  jet x := by
    have hn := quiet_epoch.still
    have j : JetBound (horizCap true (epoch, x)) (line bass) (epoch, x)
        (scalePowerNorm (-0.84) * ‖r (ChargingGeometry.calm, x)‖) := by
      refine (line_clean bass_valid).jet_skin (mem x)
        (fun p hp hnear => (line_le bass_valid hp).trans ?_)
      rw [hnear.norm_r (mem x), hn.r]
      exact mul_le_mul_of_nonneg_right (by trop []) (norm_nonneg _)
    refine (j.right ?_).cre
    intro v hv
    exact ⟨norm_zero.trans_le (by simp [tempo]), by rw [hn.rest.g]; exact hv⟩

omit [MeterLaw] [EngineLaw] [Play] [Riff] [EngineSpec] in
private lemma icePos_eq :
    icePos lock = fun x => chartY ((epoch, x), cre (H.yi (epoch, x))) := by
  funext x
  have hn := quiet_epoch.still.rest
  dsimp only [icePos, chartY, chart, lock]
  rw [hn.Y, hn.nu, line_apply bass_valid (mem x), cre_ofReal]

omit [FarApart] [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Choir] [Play] [Riff]
  [EngineSpec] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score] [PedalLaw] in
private lemma aim_off (p) (y z) : offY (aim p y z) = (p, y) :=
  Prod.ext rfl (mul_div_cancel₀ _ (pow_ne_zero _ (Room.r_pos p).ne'))

omit [FarApart] [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Choir] [Play] [Riff]
  [EngineSpec] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score] [PedalLaw] in
private lemma speed_lHat (p : SkinPt) (y v : 𝓡) :
    g p • lHat (aim p y ((g p)⁻¹ * v)) = dirDerivWithin univ ((0, 1), v) chartY (p, y) := by
  rw [lHat, aim_off]
  dsimp only [aim, vert, dirDerivWithin]
  rw [mul_div_cancel₀ _ (pow_ne_zero _ (Room.r_pos _).ne'), smul_add, smul_smul, smul_smul]
  rw [← mul_assoc, mul_inv_cancel₀ (g_pos _).ne', one_smul, one_mul, ← map_smul, ← map_add]
  simp

omit [MeterLaw] in
private lemma icePos_derivative (x) :
    dirDerivWithin univ 1 (icePos lock) x = g (epoch, x) •
      lHat (aim (epoch, x) (cre (H.yi (epoch, x))) (cre (stride H.yi (epoch, x)))) := by
  have hc :=
    (reg_chartY.regAt (areaTube_open.mem_nhds (into_area bass_valid (mem x)))).diff.hasFDerivAt
  have hp := (hasDerivAt_const x epoch).prodMk (hasDerivAt_id' x)
  have hy := cre.hasFDerivAt.comp_hasDerivAt x (TrigonometricField.along H.yi hp (mem x))
  have dp := hc.comp_hasDerivAt_of_eq x (hp.prodMk hy) rfl
  rw [icePos_eq, dirDerivWithin_univ, stride_val _ (mem x), map_smul, smul_eq_mul,
    show point (epoch, x) = (epoch, x) from rfl, speed_lHat, dirDerivWithin_univ]
  exact dp.deriv

private lemma tape_lock (x) : H.tape (epoch, x) = (iceL lock x : 𝓒) := by
  rw [lit.anchor.tape_eq, TrigonometricField.add_apply,
    TrigonometricField.mul_apply, TrigonometricField.pow_apply, radius_apply (mem x),
    lit.anchor.inner.index_apply symbol_tHat (epoch, x) (mem x)]
  rw [iceL, Freeze.velSq, Freeze.vel, icePos_derivative,
    ← quiet_epoch.still.rest.g x, inv_smul_smul₀ (g_pos _).ne']
  rw [cOfReal_apply, ← RingHom.map_pow, ← RingHom.map_mul]
  have one : (1 : Skin) (epoch, x) = ((1 : 𝓡) : 𝓒) := (RingHom.map_one _).symm
  rw [one, ← RingHom.map_add, tHat]
  exact congrArg _ ((congrArg (1 + ·)
    (mul_div_cancel₀ _ (pow_ne_zero _ (Room.r_pos _).ne'))).trans (add_sub_cancel ..))

private lemma cal_lock : H.cal = iceC lock := by
  rw [iceC, eq_div_iff (len_pos _).ne', mul_comm, ← lit.anchor.cal]
  apply congrArg (intervalIntegral 0 1)
  funext x
  rw [tape_lock, cre_ofReal, mul_comm]

omit [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Choir] [Play] [Riff]
  [EngineSpec] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score] [PedalLaw] in
private lemma gain {f : Skin} (hf : Clean true f) (hb : ‖f‖ ≤ scalePowerNorm (-0.85))
    {t} (hq : Quiet t) (x) :
    ‖f (t, x) - f (epoch, x)‖ ≤ scalePowerNorm (-1.85) :=
  (skin_slow_diff hf.toSilk quiet_epoch hq x).trans (by trop [hb])

wvariable Iced
variable (fix : h₀ = lock)

include fix in
private lemma stable_line {l} (hl : Connected l)
    {x} (hq : Quiet x.1) :
    JetBound (horizCap false x) (fun p => line l p - (h₀ p.2 : 𝓒)) x (scalePowerNorm (-1.85)) := by
  have d := hl.sub_bass (f := line)
    (fun p hp hm => by
      have dy : Disc (fun z => (perform (p z)).yi) := (perform_disc hp hm).offer.fst.fst
      have ds : Disc (fun z => stride (perform (p z)).yi) := by fun_prop
      exact (Disc.const _).mul (index_disc symbol_hHat dy ds
        (fun z hz => (perform_lit (hm z hz)).anchor.inner)))
    (fun _ h => line_norm h)
  refine interp_horiz ((line l).reg.sub ((Iced.freeze.reg.after (.snd .id)).ofReal.mono
    (subset_univ _))) hq (B := max ‖line l‖ (scalePowerNorm (-0.84))) ?_
  intro y hy _
  refine ⟨((line_clean hl.valid).norm_jet_skin ⟨hy.mem, trivial⟩).sub ?_, ?_⟩
  · refine ((Iced.freeze.jet y.2).comp_snd ?_).ofReal.mono
      (mul_le_of_le_one_right (Real.exp_nonneg _) (Room.r_upper _))
    intro v hv
    rw [xcap, ← hy.still.rest.g]; exact hv.2
  · rw [fix, ← line_lock]
    exact um_trans
      ((TrigonometricField.norm_apply_le (line l - line bass) y).trans (d.trans (by trop [])))
      (gain (line_clean bass_valid) (line_norm bass_valid) hy y.2)

/-! ## Lanes -/

wvariable Finale Choir.Law SkylineLaw ProtocolLaw

private abbrev pace (b : Block) (i : Strip) (d : Reel) : Plain :=
  (avgCo b i d.co).vel d.note.ub

section

variable {b : Block} {i : Strip} {M : Echo} (m : Profile false false b i M)
  {c : 𝓡} {d : Reel} (s : Report false b i M c d.co d.note)

omit [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Wind] [Choir] [Play] [Riff]
  [EngineSpec] [Room] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score]
  [PedalLaw] [Floe] [EmissionCurve] [Iced] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [Choir.Law] [SkylineLaw] [ProtocolLaw] in
private lemma wt {x : PlainPt} (ht : Quiet x.1.1.1) : weight (point x) = 1 :=
  ite_eq_right ((show ChargingGeometry.join <
    2 / 3 by norm_num [ChargingGeometry.join]).trans_le ht.still.ge).not_ge
include s

omit [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Play] [Riff] [EngineSpec]
  [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score] [PedalLaw]
  [Floe] [EmissionCurve] [Iced] [Finale] [Choir.Law] [SkylineLaw] [ProtocolLaw] in
private lemma web_close {x} (hx : x ∈ plain.dom) (ht : Quiet x.1.1.1) :
    JetBound (box b i x) (fun z => ((c ^ 2) • d.note.k : Plain) z - 1) x
      (scalePowerNorm (-0.84)) := by
  have o := (dial b i).one_le_qRate
  have ck := (s.blank.k_clear.smul (c ^ 2)).sub (.one o)
  exact ck.jet o hx (fun y hy hn =>
    Bright.width_quiet s.blank hy (quiet_plain ht hn).still.ge)

include m in
omit [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Play] [EngineSpec]
  [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score] [PedalLaw]
  [Floe] [EmissionCurve] [Iced] [Finale] [Choir.Law] [SkylineLaw] [ProtocolLaw] in
private lemma remainder (price : Price false false b i d.note) :
    Tiny b i (d.note.D - call ((c ^ 2) • d.note.k) * lead b M) := by
  unfold lead
  split
  · refine ⟨price.D.toClearEcho.sub (((price.k.smul _).call).mul m.clear), ?_⟩
    intro x hx _
    rw [call.map_smul_of_tower, smul_mul_assoc, ← sub_add_sub_cancel d.note.D
      (call d.note.low + (c ^ 2) • (call d.note.k * M)) _, add_sub_cancel_right]
    exact ((s.rem hx).mono (by trop [])).add (.call hx <|
      (TrigonometricField.norm_apply_le ..).trans (s.blank.low_bound.trans (by trop [])))
  next h =>
    rw [mul_zero, sub_zero]
    refine ⟨price.D.toClearEcho, ?_⟩
    intro x hx ht
    obtain ⟨v, hv, _, t⟩ := price.tail h _ hx.2
    refine ((t x hx rfl).D.at_small (by rw [LayerCharging.gain, ite_eq_right h])).mono ?_
    rw [wt ht, purse, ite_eq_right (by decide)]
    trop [hv]

omit [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Play] [EngineSpec]
  [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score] [PedalLaw]
  [Floe] [EmissionCurve] [Iced] [Finale] [Choir.Law] [SkylineLaw] [ProtocolLaw] in
private lemma jitter (price : Price false false b i d.note) (draft : Draft false (dial b i) d.co) :
    Tiny b i (d.v - call (pace b i d)) where
  clear :=
    ((((ClearEcho.one.add draft.voice.1.toClearEcho).mul price.u.toClearEcho).add
      draft.voice.2.1.toClearEcho).sub (Bright.vel_clear s.blank).call)
  at_quiet hx _ := (s.vel_err hx).mono (by trop [])

end

omit [MovingLoop] [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Wind] [Play]
  [Riff] [EngineSpec] [Room] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity] [Score]
  [PedalLaw] [Floe] [EmissionCurve] [Iced] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [Choir.Law] [SkylineLaw] [ProtocolLaw] in
private lemma pace_disc (b i) {d : 𝓡 → Reel} (dd : Reel.Disc d) :
    Disc (fun z => pace b i (d z)) := by
  exact (((Disc.const 1).add (dd.co.fst.cmap (dial b i).avg)).mul dd.note.ub).add
    (dd.co.snd.fst.cmap (dial b i).avg)

omit [Meter] [MeterLaw] [Engine] [Protocol] [BankJump] [EngineLaw] [Wind] [Play] [Riff]
  [EngineSpec] [Room] [Cavity.Reference] [SingleStress.EulerLaw] [Pedal] [Capacity]
  [Score] [PedalLaw] [Floe] [EmissionCurve] [Iced] [Finale] [Choir.Law] [ProtocolLaw] in
private lemma pace_bound {s b i M c} {d : Reel} (h : Report s b i M c d.co d.note) :
    ‖pace b i d‖ ≤ scalePowerNorm 1.001 :=
  TrigonometricField.norm_le fun _ hx => (Bright.vel_le h.blank hx).trans (lab_max b i hx.2)

variable {l : Load} (hl : Connected l) (b : Block) (i : Strip)

include fix in
omit [Mallet] [ChargingGeometry.Ray] [Finale] [Choir.Law] [ProtocolLaw] in
private lemma taped : Taped b i (avgCo b i (H.reel b i).co).a := by
  intro x hx ht
  have avg := ((lit.work b i).costs x hx).tape.avg
  rw [tape_avg _ _ _ hx, wt ht, one_mul] at avg
  have htape : ‖H.tape (point x) - (iceL h₀ (Frame.z x) : 𝓒)‖ ≤ scalePowerNorm (-1.85) := by
    rw [fix, ← tape_lock]
    simpa using gain (lit.anchor.tape.sub .one) lit.anchor.tape_sub ht (Frame.z x)
  exact (mul_le_mul
    (approx avg htape
      ((norm_algebraMap' 𝓒 _).trans (Iced.frozen.norm_iceL _)))
    (lab_max b i hx.2) (zero_le_one.trans (le_max_left ..)) (Real.exp_nonneg _)).trans (by trop [])

include fix hl in
private lemma stable_lane :
    let d := (perform l).reel b i
    Latch b i d.note.phase ∧ Loads b i (lead b (l.2 b i)) d.v d.note.D := by
  intro d
  let d₀ := H.reel b i
  have h := perform_lit hl.valid
  have m := hl.valid.ready.profile b i
  have w := h.work b i
  have s := h.report b i
  have k := lit.report b i
  have blank := k.blank
  have cal : H.cal = iceC h₀ := by rw [fix, cal_lock]
  rw [cal] at blank
  have tape := taped fix b i
  constructor
  · apply latch s.sync.clear
    intro y hy qt hg
    refine um_transfer (drift_bound blank tape k.sync hy qt hg) (s := scalePowerNorm (-3997)) ?_ ?_
    · rw [drift, drift, sub_sub_sub_cancel_right, Dial.phase, Dial.phase, add_sub_add_left_eq_sub,
        ← map_sub]
      refine (norm_cre_le _).trans ?_
      have h := hl.phase_sub_bass b i
      exact (TrigonometricField.norm_apply_le ((d).note.phase - (d₀).note.phase) y).trans h
    exact le_max_of_le_right (by trop [])
  · refine ⟨⟨_, jitter s w.price w.ticket.draft, fun _ hx ht => ?_⟩,
      ⟨_, remainder m s w.price, fun _ => web_close s⟩⟩
    apply speed_box ht hx (Bright.vel_clear s.blank)
    intro y hy qt
    refine um_transfer (velocity blank tape hy qt) (s := scalePowerNorm (-3997)) ?_ (by trop [])
    change ‖error b i (pace b i d) y - error b i (pace b i d₀) y‖ ≤ _
    unfold error
    rw [sub_sub_sub_cancel_right, ← mul_sub, norm_mul, norm_algebraMap', norm_ratio, one_mul]
    have h := hl.sub_bass (f := fun l => pace b i ((perform l).reel b i))
      (fun _ hp hm => pace_disc b i ((perform_disc hp hm).reel b i))
      (fun _ h => pace_bound ((perform_lit h).report b i))
    exact (TrigonometricField.norm_apply_le (pace b i d - pace b i d₀) y).trans (h.trans (by trop []))

end

public theorem calibrate :
    WStep (EngineLaw EngineSpec Finale PedalLaw ProtocolLaw Choir.Law SkylineLaw MeterLaw
      SingleStress.EulerLaw Room) (Floe EmissionCurve Iced EmissionCurve.Props : Calibrated) := by
  filter_upwards with p
  intros
  let ic : Floe := ⟨lock⟩
  let rl : EmissionCurve := MovingLoop.rail h₀
  have hd := freeze.frozen
  have ice : Iced := ⟨freeze, hd, rfl⟩
  exact ⟨ic, rl, ice, hd.props, ⟨stable_line rfl, stable_lane rfl⟩⟩

end HarmonicTransfer.Seam

end

end OAI.MathematicalPhysics.NavierStokes
