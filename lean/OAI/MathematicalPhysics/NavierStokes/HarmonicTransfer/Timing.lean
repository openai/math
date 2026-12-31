module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ground
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Ramp
public import OAI.Analysis.AsymptoticField.TwoSidedCutoffs
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.ElemJet
import OAI.Analysis.AsymptoticField.FourierTransform.Multiplier

/-!
# The ignition, notch and cap-wind timing

The compensation for the rectified signal uses a scalar gap.
For cap designs this gap is twice the outer speed times the modulation,
plus a constant pedestal. We write the plate timing directly in terms
of these, in slow time.

Tracking both an envelope factor and its loss with *relative* costs
keeps the axial lower speeds robust under a very large plate speed. It
gives sufficient upper control of temporal derivatives, too.
-/

open OAI.Analysis.AsymptoticField.FourierTransform OAI.Analysis.AsymptoticField.Tropical
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

section
variable [Cap.Modulation]

def cap {n} (C : Cap.Crown n) (p : BX) :=
  C.velocity p.1 p.2

def averaged {n} (C : Cap.Crown n) (p : BX) :=
  (Cap.Modulation.f p.1) • Cap.vel C.shape.F C.shape.spin p.2

/-- Axial speed of the cap beyond width W. -/
def wind (s : 𝓡) := Cap.Modulation.f s * (2 * Cap.outer)

/-- Squared charge factor. -/
def power (s : 𝓡) := (Time.alphaStep (emissionTimescale * s)) ^ 2

/-- Plate startup. -/
def ramp (s : 𝓡) := Time.step (-(8 * emissionTimescale)) (emissionTimescale * s)

/-- How the cap and plate fields fit into transit. A cap (including
its averages and stream data); an unmodulated plate mode with
prescribed drift; and a small pedestal speed (either sign). -/
structure Design where
  n : ℕ
  late : 100000 ≤ n
  crown : Cap.Crown n
  slip : Cap.PlateSlip
  v : AsymptoticVector3 → CV
  match_slip : slip.Match v
  plate_jet : ∀ x ∈ bore, JetBound {h | ‖h‖ ≤ ‖kd‖⁻¹} v x (‖Ad‖ * ‖kd‖ ^ 5)
  pedestal : 𝓡
  norm_pedestal : ‖pedestal‖ ≤ ‖J‖

/-- Translation velocity in the bore during startup.
`b` is the pedestal. Subtract the fully ramped stream according
to charge power; so at both ends this is exact (background and zero,
respectively), simplifying collection. -/
def slide (b s : 𝓡) : 𝓡 :=
  let n := 1 - (wind s + b) / (2 * emissionTimescale * U)
  emissionTimescale * U * (1 - (ramp s * n) ^ 2) - power s * (emissionTimescale * U * (1 - n ^ 2))

namespace Design

variable (d : Design)

abbrev m := 2 * d.n

def gap (s : 𝓡) := wind s + d.pedestal

def notch (s : 𝓡) := 1 - d.gap s / (2 * emissionTimescale * U)

def shade (p : BX) := ramp p.1 * d.notch p.1 * ccut L (p.2 2)

/-- Speed offset from plate and compensation, including axial background. -/
def bias (p : BX) := (emissionTimescale * U) * (1 - d.shade p ^ 2) - power p.1 * d.gap p.1

/-- Model low field. -/
def back (p : BX) := power p.1 • cap d.crown p + d.bias p • asymptoticUnitVec 2

/-- Model plate mode in slow time. -/
def film (p : BX) := (emissionTimescale * d.shade p) • d.v p.2

end Design
end

/-! ## Ramp and charge factor -/

abbrev disk (r : ℝ) : Set 𝓡 := {v | ‖v‖ ≤ r}
abbrev slot := disk (je (-100))

section
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

/-- An envelope between zero and one with jet costs relative to value or loss. -/
structure Latch (P : Set Z) (f : Z → 𝓡) (x : Z) : Prop where
  nonneg : 0 ≤ f x
  le_one : f x ≤ 1
  rel : JetBound P f x ‖f x‖
  loss : JetBound P (fun y => 1 - f y) x ‖1 - f x‖

namespace Latch

variable {P : Set Z} {f g : Z → 𝓡} {x : Z}

theorem norm (hf : Latch P f x) : ‖f x‖ ≤ 1 := by simpa using norm_mono hf.nonneg hf.le_one

theorem jet (hf : Latch P f x) : JetBound P f x 1 := hf.rel.mono hf.norm

theorem mul (hf : Latch P f x) (hg : Latch P g x) :
    Latch P (fun z => f z * g z) x := by
  refine ⟨mul_nonneg hf.nonneg hg.nonneg,
    (mul_le_of_le_one_right hf.nonneg hg.le_one).trans hf.le_one,
    hf.rel.rel_mul hg.rel, ?_⟩
  -- Split loss into two nonnegative terms.
  have e (y) : 1 - f y * g y = (1 - f y) + f y * (1 - g y) := by ring
  simp only [e]
  exact hf.loss.rel_add (hf.rel.rel_mul hg.loss)
    (sub_nonneg.mpr hf.le_one) (mul_nonneg hf.nonneg (sub_nonneg.mpr hg.le_one))

theorem square (hf : Latch P f x) : Latch P (fun z => f z ^ 2) x := by
  simpa only [sq] using hf.mul hf

theorem bind [ModelVectorSpace Z Z₀] {g : 𝓡 → 𝓡} {Q}
    (hg : Latch Q g (f x)) (hf : PositiveOrderJetBound P f x Q) :
    Latch P (fun z => g (f z)) x :=
  ⟨hg.nonneg, hg.le_one, hg.rel.comp hf, hg.loss.comp hf⟩

end Latch
end

variable {s : 𝓡} {p : BX}

private theorem step_latch (s) : Latch (disk 1) cstep s := by
  refine ⟨cstep_nonneg _, cstep_le_one _, cjet_cstep_rel s, ?_⟩
  simp only [← cstep_one_sub]
  simpa [sub_eq_add_neg] using (cjet_cstep_rel _).comp_affine_one (x := s) (P := disk 1)
    1 (-1) (by intro v; simp [disk])

private theorem cut_latch (s) : Latch (disk ‖L‖) (ccut L) s := by
  rcases lt_or_ge ‖L‖ ‖s‖ with hs | hs
  · have h := (short_ccut (cpowN_pos _)).eventually_zero hs
    have he : ccut L s = 0 := h.self_of_nhds
    constructor
    · simp [he]
    · simp [he]
    · exact (JetBound.zero (norm_nonneg _)).congr h
    · rw [he, sub_zero]
      refine (JetBound.const _).congr ?_
      filter_upwards [h] with y hy using by simp [hy]
  · change Latch _ (fun y => cstep (2 * (1 - (y / L) ^ 2))) _
    refine Latch.bind (f := fun y => 2 * (1 - (y / L) ^ 2)) (step_latch _) ?_
    refine (JetBound.map ?_)
    jets [JetBound.id (P := disk ‖L‖) hs (fun _ h => h)]
    · exact (cpowN_pos _).ne'
    · exact le_rfl
    · trop

private theorem timed_latch (a d : 𝓡) (hd : ‖d⁻¹ * emissionTimescale‖ ≤ je 100) (s) :
    Latch slot (fun t => cramp a d (emissionTimescale * t)) s := by
  unfold cramp
  have e (t : 𝓡) : (emissionTimescale * t - a) / d = d⁻¹ * emissionTimescale * t + d⁻¹ * -a := by
    rw [div_eq_inv_mul, sub_eq_add_neg, mul_add, ← mul_assoc]
  simp only [e]
  refine Latch.bind (step_latch _) (PositiveOrderJetBound.scalar_affine _ _ (by simp [disk]) ?_)
  intro w hw
  simp only [slot, disk, mem_ofPred_eq] at hw ⊢
  trop [hw, hd]

theorem ramp_latch (s) : Latch slot ramp s := by
  unfold ramp Time.step
  exact timed_latch _ _ (by trop) s

theorem power_latch (s) : Latch slot power s := by
  unfold power Time.alphaStep
  exact (timed_latch _ _ (by trop) s).square

theorem ramp_regular : Regular ramp :=
  (Time.regular_step _).after (by fun_prop)

theorem power_regular : Regular power := by
  unfold power
  exact (Time.regular_alphaStep.after (by fun_prop)).pow _

private theorem frozen_zero {f : 𝓡 → 𝓡} (hf : Regular f)
    (hj : ∀ s, JetBound slot f s ‖f s‖)
    (h : f s = 0) : ∀ᶠ t in 𝓝 s, f t = 0 := by
  filter_upwards [Metric.ball_mem_nhds s (Real.exp_pos (-100 * Ex.g))] with t ht
  rw [Metric.mem_ball, dist_eq_norm] at ht
  simpa [h] using hf.norm_eq_of_cjet hj ht

private theorem frozen_one {f : 𝓡 → 𝓡} (hf : Regular f)
    (hj : ∀ s, Latch slot f s)
    (h : f s = 1) : ∀ᶠ t in 𝓝 s, f t = 1 := by
  have he := frozen_zero ((RegularOn.const 1).sub hf)
    (fun t => (hj t).loss) (sub_eq_zero.mpr h.symm)
  exact he.mono fun _ ht => (sub_eq_zero.mp ht).symm

theorem emissionTimescale_pos : 0 < emissionTimescale := cpowN_pos _

theorem power_early (hp : p.1 ≤ launch) :
    ∀ᶠ q in 𝓝 p, power q.1 = 0 := by
  have hh := mul_le_mul_of_nonneg_left hp emissionTimescale_pos.le
  rw [launch, mul_sub, mul_neg_one, ← div_eq_mul_inv] at hh
  exact continuous_fst.continuousAt.eventually
    (frozen_zero power_regular (fun t => (power_latch t).rel)
      (by rw [power, Time.alphaStep_zero hh]; simp))

theorem power_post (hp : -1 ≤ p.1) :
    ∀ᶠ q in 𝓝 p, power q.1 = 1 := by
  have hh := mul_le_mul_of_nonneg_left hp emissionTimescale_pos.le
  rw [mul_neg_one] at hh
  exact continuous_fst.continuousAt.eventually
    (frozen_one power_regular power_latch (by rw [power, Time.alphaStep_one hh, one_pow]))

theorem ramp_post (hp : -1 ≤ p.1) :
    ∀ᶠ q in 𝓝 p, ramp q.1 = 1 := by
  have hh := mul_le_mul_of_nonneg_left hp emissionTimescale_pos.le
  have hh' : -(8 * emissionTimescale) ≤ emissionTimescale *
    p.1 := by linarith only [hh, emissionTimescale_pos]
  exact continuous_fst.continuousAt.eventually
    (frozen_one ramp_regular ramp_latch (Time.step_one hh'))

theorem center_cut (hp : ‖p.2 2‖ < ‖L‖) :
    ∀ᶠ q in 𝓝 p, ccut L (q.2 2) = 1 := by
  have h : IsOpen {p : BX | ‖p.2 2‖ < ‖L‖} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [h.mem_nhds hp]
  exact fun _ hq => ccut_eq_one_of_lt (cpowN_pos _) hq

/-! ## Modulation -/

variable [Cap.Modulation]

abbrev modulate := Cap.Modulation.f

/-- Temporal window used for the second averaging. -/
abbrev tent := disk (je (-0.015))

@[scoped trop_rule]
theorem modulate_bounds (s : 𝓡) :
    Trop.Trigger (‖modulate s‖)
      (je (-0.005) ≤ ‖modulate s‖ ∧ ‖modulate s‖ ≤ 1) :=
  ⟨Cap.Modulation.lower s, (Cap.Modulation.jet s).norm⟩

theorem modulate_jet (s) : JetBound tent modulate s ‖modulate s‖ := by
  exact ((Cap.Modulation.jet s).map.narrow (Real.exp_pos _) (by trop) (by trop)).cjet le_rfl

def ribbon (s) := csqrt (modulate s)

theorem ribbon_sq (s) : ribbon s ^ 2 = modulate s := sq_csqrt (Cap.Modulation.pos s).le

theorem ribbon_jet (s) : JetBound tent ribbon s 1 :=
  ((modulate_jet s).csqrt (Cap.Modulation.pos s) le_rfl).mono
    (by trop [norm_csqrt (Cap.Modulation.pos s).le])

theorem ribbon_regular : Regular ribbon :=
  RegularOn.csqrt Cap.Modulation.reg fun s _ => Cap.Modulation.pos s

theorem wind_regular : Regular wind := Cap.Modulation.reg.mul (.const _)

theorem wind_pos (s) : 0 < wind s :=
  mul_pos (Cap.Modulation.pos s) (mul_pos zero_lt_two (cpowN_pos _))

@[scoped trop_rule]
theorem wind_bounds (s) :
    Trop.Trigger (‖wind s‖)
      (je 1.005 ≤ ‖wind s‖ ∧ ‖wind s‖ ≤ je 1.01) := by
  unfold wind
  constructor <;> trop

theorem wind_jet (s) : JetBound slot wind s ‖wind s‖ :=
  ((modulate_jet s).mono_ball (by trop)).rel_mul (JetBound.const _)

omit [Cap.Modulation] in
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.box_time
    {E : Type} {E₀ : ℕ → Type}
    [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {f : 𝓡 → E} {p : BX} {M}
    (hf : JetBound slot f p.1 M) (r : ℝ) :
    JetBound (box r) (fun q => f q.1) p M :=
  hf.comp (pane_t (Real.exp_pos _).le)

omit [Cap.Modulation] in
theorem power_jet (p : BX) (r) : JetBound (box r) (fun q => power q.1) p 1 :=
  Asymptotic.CJet.box_time (power_latch p.1).jet _

/-! ## Notch design -/

namespace Design

variable (d : Design)

/-- Price of one spatial derivative of the envelope. -/
abbrev widthRate : ℝ := ‖L‖⁻¹

omit [Cap.Modulation] in
@[scoped trop_rule]
theorem pedestal_bound : ‖d.pedestal‖ ≤ ‖J‖ := d.norm_pedestal

@[scoped trop_rule]
theorem gap_norm (s) : ‖d.gap s‖ = ‖wind s‖ := by unfold gap; trop

theorem gap_pos (s) : 0 < d.gap s :=
  neg_lt_iff_pos_add.mp (PhysicalExtension.lt_of_norm_lt (wind_pos _).le (by trop))

theorem gap_regular : Regular d.gap := wind_regular.add (.const _)

theorem gap_jet (s) : JetBound slot d.gap s ‖d.gap s‖ :=
  ((wind_jet s).add (.const _)).mono (by trop)

omit [Cap.Modulation] in
theorem TU_pos : 0 < emissionTimescale * U := mul_pos emissionTimescale_pos (cpowN_pos _)

omit [Cap.Modulation] in
theorem denom_pos : 0 < 2 * emissionTimescale * U := mul_pos
    (mul_pos zero_lt_two emissionTimescale_pos) (cpowN_pos _)

@[scoped trop_rule]
theorem notch_norm (s) : ‖d.notch s‖ = 1 := by unfold notch; trop

theorem notch_regular : Regular d.notch := by
  unfold notch
  simp only [div_eq_mul_inv]
  exact (RegularOn.const 1).sub (d.gap_regular.mul (.const _))

theorem notch_latch (s) : Latch slot d.notch s := by
  have hj : JetBound slot (fun t => d.gap t / (2 * emissionTimescale * U)) s ‖d.gap s /
    (2 * emissionTimescale * U)‖ :=
    ((d.gap_jet s).div (JetBound.const _) denom_pos.ne' le_rfl).mono (by trop)
  have he (t) : 1 - d.notch t = d.gap t / (2 * emissionTimescale * U) := sub_sub_cancel ..
  refine ⟨?_, sub_le_self _ (div_pos (d.gap_pos _) denom_pos).le, ?_, ?_⟩
  · exact sub_nonneg.mpr (PhysicalExtension.lt_of_norm_lt zero_le_one (by trop)).le
  · exact ((JetBound.const 1).sub hj).mono (by trop)
  · simp only [he]
    exact hj

theorem shade_latch (p) : Latch (box widthRate) d.shade p := by
  have ht := pane_t (p := p) (τ := je (-100)) (r := widthRate) (Real.exp_pos _).le
  have hx := pane_coord (p := p) (τ := je (-100)) (r := widthRate) (by trop) 2
  have hi : widthRate⁻¹ = ‖L‖ := inv_inv _
  rw [hi] at hx
  exact (((ramp_latch _).mul (d.notch_latch _)).bind ht).mul
    ((cut_latch _).bind (f := fun q : BX => q.2 2) hx)

theorem shade_le (p) : d.shade p ≤ d.notch p.1 := by
  have ha := ramp_latch p.1
  have hb := cut_latch (p.2 2)
  have hn := (d.notch_latch p.1).nonneg
  exact (mul_le_of_le_one_right (mul_nonneg ha.nonneg hn) hb.le_one).trans
    (mul_le_of_le_one_left hn ha.le_one)

/-- Uncorrected axial translation term, protected by the notch. -/
def headway (p) := (emissionTimescale * U) * (1 - d.shade p ^ 2)

theorem headway_jet (p) : JetBound (box widthRate) d.headway p ‖d.headway p‖ :=
  (JetBound.const _).rel_mul (d.shade_latch p).square.loss

theorem headway_nonneg (p) : 0 ≤ d.headway p :=
  mul_nonneg TU_pos.le (sub_nonneg.mpr (d.shade_latch p).square.le_one)

@[scoped trop_rule]
theorem shade_bound (p) : ‖d.shade p‖ ≤ 1 := (d.shade_latch p).norm

@[scoped trop_rule]
theorem headway_bounds (p) :
    Trop.Trigger (‖d.headway p‖) (je 1.005 ≤ ‖d.headway p‖ ∧ ‖d.headway p‖ ≤ ‖Bd‖) := by
  have ha := d.shade_latch p
  have hh : d.shade p ^ 2 ≤ d.notch p.1 := by
    rw [sq]
    exact (mul_le_of_le_one_right ha.nonneg ha.le_one).trans (d.shade_le p)
  have h := norm_mono (sub_nonneg.mpr (d.notch_latch p.1).le_one) (sub_le_sub le_rfl hh)
  rw [notch, sub_sub_cancel] at h
  unfold headway
  constructor <;> trop [h]

theorem headway_low {p} (h : ‖d.headway p‖ < ‖Bd‖) : ‖d.shade p‖ = 1 := by
  unfold headway at h
  trop [h]

theorem bias_jet (p) : JetBound (box widthRate) d.bias p ‖Bd‖ :=
  ((d.headway_jet p).sub
    ((power_jet p _).mul (Asymptotic.CJet.box_time (d.gap_jet p.1) _))).mono (by trop)

/-! ## Center and collection speed -/

/-- Cost of moving from the notch-protected speed to the chosen gap. -/
def miss (s : 𝓡) := emissionTimescale * U * (1 - d.notch s ^ 2) - d.gap s

theorem miss_jet (s) : JetBound slot d.miss s hush := by
  let b := emissionTimescale * U
  have e (g : 𝓡) : b * (1 - (1 - g / (2 * b)) ^ 2) - g =
      -b * (g / (2 * b)) ^ 2 := by
    have hb : b ≠ 0 := TU_pos.ne'
    field_simp
    ring
  have h : d.miss = fun t => -b * (d.gap t / (2 * b)) ^ 2 := by
    funext t
    rw [miss, notch, mul_assoc 2]
    exact e _
  rw [h]
  jets [d.gap_jet s]
  · exact mul_ne_zero two_ne_zero TU_pos.ne'
  · exact le_rfl
  · trop

theorem slide_def (s) :
    slide d.pedestal s = emissionTimescale * U * (1 - (ramp s * d.notch s) ^ 2)
      - power s * (emissionTimescale * U * (1 - d.notch s ^ 2)) := rfl

theorem slide_regular : Regular (slide d.pedestal) :=
  ((RegularOn.const _).mul ((RegularOn.const 1).sub ((ramp_regular.mul d.notch_regular).pow _))).sub
    (power_regular.mul ((RegularOn.const _).mul ((RegularOn.const 1).sub (d.notch_regular.pow _))))

theorem slide_size (s) : ‖slide d.pedestal s‖ ≤ ‖Bd‖ := by
  rw [slide_def]
  trop [(ramp_latch s).norm, (power_latch s).norm]

theorem slide_before (ht : emissionTimescale * s ≤ Time.start) :
    slide d.pedestal s = emissionTimescale * U := by
  have h := early_start.mono ht
  have lead {a r} (ha : ¬Early a) (hr : r ≤ emissionTimescale) : emissionTimescale * s ≤ a - r :=
    le_of_not_gt fun hh => ha (h.shift_le ((sub_le_comm.mp hh.le).trans hr))
  have h₈ : ¬Early (-(8 * emissionTimescale)) := by simpa using Time.not_early_neg_nat 8
  rw [slide_def, ramp, power,
      Time.step_zero (lead h₈ (div_le_self emissionTimescale_pos.le (by norm_num))),
      Time.alphaStep_zero (lead Time.not_early₁ (col_lt emissionTimescale_pos.le (by trop)).le)]
  simp

theorem slide_zero (ht : -1 ≤ p.1) :
    ∀ᶠ q in 𝓝 p, slide d.pedestal q.1 = 0 := by
  filter_upwards [power_post ht, ramp_post ht] with q hq hr
  rw [slide_def, hr, hq, one_mul, one_mul, sub_self]

theorem bias_center (hp : ‖p.2 2‖ < ‖L‖) :
    d.bias =ᶠ[𝓝 p] (fun q => slide d.pedestal q.1 + power q.1 * d.miss q.1) := by
  filter_upwards [center_cut hp] with q hq
  rw [bias, shade, hq, mul_one, slide_def, miss, mul_sub (power _), sub_add_sub_cancel]

theorem bias_post (ht : -1 ≤ p.1) (hp : ‖p.2 2‖ < ‖L‖) :
    JetBound (box 1) d.bias p hush := by
  refine (Asymptotic.CJet.box_time (d.miss_jet _) 1).congr ?_
  filter_upwards [d.bias_center hp, d.slide_zero ht, power_post ht] with q hb hz hp
  rw [hb, hz, hp, one_mul, zero_add]

theorem headway_post (ht : -1 ≤ p.1) (hp : ‖p.2 2‖ < ‖L‖) :
    ‖d.headway p‖ ≤ je 1.01 := by
  have h : ‖d.headway p - power p.1 * d.gap p.1‖ ≤ hush := (d.bias_post ht hp).norm
  trop [h, (power_latch p.1).norm]

theorem shade_post_loss (ht : -1 ≤ p.1) (hp : ‖p.2 2‖ < ‖L‖) :
    JetBound (box widthRate) (fun q => 1 - d.shade q ^ 2) p hush := by
  have h := d.headway_post ht hp
  unfold headway at h
  exact (d.shade_latch p).square.loss.mono (by trop [h])

end Design

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
