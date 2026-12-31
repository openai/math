module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportDesign
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GratingSpectrumBeam
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SpeedMomentLocalization
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Derivative
import OAI.Analysis.AsymptoticField.JetScale
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Packets
import OAI.Analysis.AsymptoticField.TaylorChangeOfVariables


open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.GratingSpectrum

open Analysis.AsymptoticField Set Filter Topology Compact
open scoped FastNormed FastCol FastPack

variable [Scale] {w : Width} {b : Skt} {i : Label}

section

open Method

variable {c : Cost} {g : Qpkt} {x : Coord} {y : (𝓡 × 𝓡) × 𝓡}

/-! ## Taking moments -/

theorem core_moment (hb : GrateShape w b) (hg : CompactSym w g)
    (hy : y ∈ ySlab.dom) (hi : b i ≠ 0) (hn : intQ g i y ≠ 0) :
    ‖Frame.z y‖ < radius i :=
  core_sub (hb.k_or_d hi) (hg.intQ.core i y hy hn)

/-- Where the frozen moment is exact, pointwise comparison only in the
core suffices, because complete moments vanish outside it. -/
theorem moment (hb : GrateShape w b)
    {f : Qpkt} (hf : CompactSym w f) (he : intQ f = liftY b) (hg : CompactSym w g)
    (hg0 : ∀ i, b i = 0 → g i = 0)
    (hc : Packet.WOver b tWeight univ c)
    (ha : ∀ i x, x ∈ qSlab.dom → ‖Frame.z x‖ < radius i →
      ‖g i x - f i x‖ ≤ (tWeight x).eval i * (gain.eval i * (‖B‖ * c.eval i))) :
    Packet.WOver (intQ g - liftY b) tWeight univ (gain.had (‖B‖ • c)) := by
  intro y hy _ i
  rw [Cost.eval_had, Cost.eval_smul]
  by_cases hn : (intQ g - liftY b) i y = 0
  · rw [hn, norm_zero]
    exact mul_nonneg (Wt.nonneg_eval ..)
      (mul_nonneg gain_nonneg (mul_nonneg (norm_nonneg _) (input_cost hc i)))
  have hi : b i ≠ 0 := by
    intro h
    apply hn
    rw [Pack.sub_apply, TrigonometricField.sub_apply, liftY_apply _ _ hy, intQ_coeff, hg0 _ h, h]
    simp
  rw [← he, ← map_sub] at hn ⊢
  have hz := core_moment hb (hg.sub hf) hy hi hn
  rw [intQ_coeff]
  apply qBand.point_integ _ hy
  exact fun q h => ha i (y, q) ⟨hy, h⟩ hz

/-! ## The comparison with frozen pulses -/

theorem radius_rise : radius i < ‖Time.rise‖ := by
  unfold radius; split <;> tfast

theorem prism_lip (hb : GrateShape w b) (hc : Packet.WOver b tWeight univ c)
    {q a t : 𝓡} (hq : q ∈ qBand.dom) (ha : ‖a - t‖ < ‖Time.rise‖) :
    ‖prism i (b i) (a, q) - prism i (b i) (t, q)‖ ≤
      ‖a - t‖ * tr w i * ((rampWeight t).eval i * (‖B‖ * c.eval i)) := by
  let f := prism i (b i)
  have h : NearlyInternalOn (fun s => f (s, q)) (uIcc t a) :=
    f.reg.ni.comp (NearlyInternalOn.id.prod (.const q)) (fun s _ => qmem s hq)
  rw [mul_assoc, mul_comm (tr w i), ← div_inv_eq_mul _ (tr w i)]
  refine h.norm_sub_le' (f' := fun s => TrigonometricField.pd (1, 0) f (s, q)) ?_ ?_
  · exact fun s _ => (f.along ((hasDerivAt_id' s).prodMk (hasDerivAt_const s q))
      (qmem s hq)).hasDerivWithinAt
  · intro s hs
    rw [TrigonometricField.pd_apply _ _ (qmem s hq), ← rampWeight_eq ((col_step hs).trans_lt ha)]
    have j := prism_size hb (thin hb) (by tfast) le_rfl hc i s hq
    exact (j.dirDerivWithin_left_one (inv_pos.mpr tr_pos)
      (fun _ hv => ⟨hv, norm_zero.trans_le (by tfast)⟩)).norm

theorem compare (hb : GrateShape w b) (hc : Packet.WOver b tWeight univ c)
    (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ < radius i) :
    ‖send live i (b i) x - send frozen i (b i) x‖ ≤
      (tWeight x).eval i * (gain.eval i * (‖B‖ * c.eval i)) := by
  rw [mul_left_comm]
  have hp := mul_nonneg (Wt.nonneg_eval (tWeight x) i)
    (mul_nonneg (norm_nonneg B) (input_cost hc i))
  by_cases hi : b i = 0
  · rw [hi, map_zero, map_zero, sub_self, norm_zero]
    exact mul_nonneg gain_nonneg hp
  rw [send_live _ _ hx, send_frozen _ _ hx hz, ← mul_sub, norm_mul, norm_wave, one_mul]
  have ha : ‖age live x - Frame.t x‖ < radius i := by
    simpa [age, norm_div, norm_of_mem_qBand hx.2]
  apply (prism_lip hb hc hx.2 (ha.trans radius_rise)).trans
  rw [mul_comm _ (tr w i)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left ha.le tr_pos.le).trans (radius_mul (hb.k_or_d hi))) hp

/-! ## Startup estimates -/

theorem startup (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ ≤ ‖emissionTimescale‖)
    (hd : Detuning w i x.2) :
    (rampWeight (age live x)).eval i ≤ (pWeight x).eval i :=
  ramp_early_charge hz (norm_of_mem_qBand hx.2) (hd.le.trans (by cases w <;> tfast))

theorem send_size (hb : GrateShape w b) (hc : Packet.WOver b tWeight univ c)
    (hx : x ∈ qSlab.dom) :
    ‖send live i (b i) x‖ ≤ (pWeight x).eval i * (‖B‖ * c.eval i) := by
  have hp := mul_nonneg (norm_nonneg B) (input_cost hc i)
  by_cases hn : send live i (b i) x = 0
  · rw [hn, norm_zero]; exact mul_nonneg (Wt.nonneg_eval ..) hp
  have h := send_nonzero hx hn
  apply (norm_send_apply _ _ _ hx).trans
  apply (prism_size hb (thin hb) (by tfast) le_rfl hc i (age live x) hx.2).norm.trans
  exact mul_le_mul_of_nonneg_right (startup hx h.1 (prism_pitch hb hx.2 h.2).1) hp

theorem send_early (hs : Packet.Silent b)
    (hx : x ∈ qSlab.dom) (he : Early (Frame.t x)) (hn : send live i (b i) x ≠ 0) :
    ‖Frame.z x‖ = ‖emissionTimescale‖ := by
  have h := send_nonzero hx hn
  apply h.1.antisymm
  by_contra! hz
  refine h.2 (prism_early hs (he.shift_small ?_) hx.2)
  simpa only [breadth, age, sub_sub_cancel_left, norm_neg, norm_div, norm_of_mem_qBand hx.2,
    div_one] using hz

/-! ## Putting the packets together -/

def program (m : Method) : Skt →L[𝓒] Qpkt :=
  let h i f := (norm_send m i f).trans (prism_crude i f)
  Pack.diag (fun i => (send m i).mkContinuous _ (h i))
    (mul_nonneg (norm_nonneg K) (norm_nonneg emissionTimescale)) h

theorem diag (m b i) : program m b i = send m i (b i) := rfl

theorem zero (m b i) (h : b i = 0) : program m b i = 0 := by
  rw [diag, h, map_zero]

theorem real (m b) : program m (star b) = star (program m b) := by
  apply Pack.ext; intro i
  rw [diag, Pack.star_apply, Pack.star_apply, diag, ← star_send, neg_neg]

theorem detune (hb : GrateShape w b) (m i x) (hx : x ∈ qSlab.dom)
    (hn : program m b i x ≠ 0) : Detuning w i x.2 :=
  (prism_pitch hb hx.2 (send_nonzero hx hn).2).1

theorem width (m b i x) (hx : x ∈ qSlab.dom) (hn : program m b i x ≠ 0) :
    ‖Frame.z x‖ ≤ breadth m i :=
  (send_nonzero hx hn).1

theorem sym (hb : GrateShape w b) (m) : CompactSym w (program m b) :=
  send_symbol hb m

@[implicit_reducible]
def compiler : GratingSpectrum where
  spectra := Pack.diag prism (mul_nonneg (norm_nonneg _) (norm_nonneg _)) prism_crude
  feed := program live
  frost := program frozen

attribute [local instance] compiler

theorem spectral (b i) : spectra b i = prism i (b i) := rfl

theorem launch : LaunchLaw where
  bounds {w b} hb := by
    constructor <;> simp only [spectral]
    · exact prism_norm hb
    · exact fun hw _ _ _ => prism_window hb hw
    · intro hs c hc i a q hq
      exact (prism_size hb (thinner hb hs) (by tfast) (by tfast) hc i a hq).mono_set
        (fun _ hv => ⟨le_trans hv.1 (inv_anti₀ tr_pos tr_le), hv.2⟩)
    · exact fun _ _ hz _ _ => (prism_detune hb (by tfast) hz :)
    · exact fun _ _ _ hq hn => (prism_pitch hb hq hn).1
  zero b i hi := by rw [spectral, hi, map_zero]
  star b := by
    apply Pack.ext; intro i
    rw [spectral, Pack.star_apply, Pack.star_apply, spectral, ← prism_star, neg_neg]
  feed_eq b i _ hx := by
    rw [spectral]
    exact send_live i (b i) hx

theorem restore_core (hb : GrateShape w b) (hy : y ∈ ySlab.dom)
    (hi : b i ≠ 0) (hz : ‖Frame.z y‖ < radius i) :
    intQ (program frozen b) i y = b i y.1 := by
  let t := Frame.t y
  let z := Frame.z y
  let d := wave (Label.ω i * t)
  have ht := Panel.t_dom hy
  apply mul_left_cancel₀ (show d ≠ 0 from wave_ne_zero _)
  refine Eq.trans ?_ (prism_restore hb hi ht z)
  rw [intQ_coeff, diag, ← smul_eq_mul, ← TrigonometricField.smul_apply, ← map_smul,
    Band.total_apply _ _ hy]
  apply intervalIntegral_congr
  intro q hq
  have hx : (y, q) ∈ qSlab.dom := ⟨hy, qBand.uIcc_dom hq⟩
  change d * send frozen i (b i) (y, q) =
    wave (Label.ω i / q * z) * prism i (b i) (t, q)
  unfold d
  have e : Label.ω i * t + -Label.ω i * age live (y, q) = Label.ω i / q * z := by
    change _ + _ * (t - z / q) = _
    ring
  rw [send_frozen _ _ hx hz, ← mul_assoc, ← wave_add, e]
  rfl

theorem restore (hb : GrateShape w b) :
    intQ (program frozen b) = liftY b := by
  apply Pack.ext; intro i
  apply TrigonometricField.ext; intro y hy
  rw [liftY_apply _ _ hy]
  by_cases hi : b i = 0
  · rw [intQ_coeff, zero _ _ _ hi, map_zero, hi]
    rfl
  by_cases hn : b i y.1 = 0
  · by_cases h : intQ (program frozen b) i y = 0
    · rw [hn, h]
    · exact restore_core hb hy hi (core_moment hb (sym hb _) hy hi h)
  · exact restore_core hb hy hi (radius_contains hb hy.1.1 hn)

theorem compilation (hb : GrateShape w b) : Compilation w b where
  inject := {
    compact := sym hb _
    norm := fun i => (norm_send ..).trans (prism_norm hb i)
    detune := detune hb _
    width := width live b
    early := fun hs _ _ => send_early hs
    size := by
      intro c hc x hx _ i
      rw [Cost.eval_smul]
      exact send_size hb hc hx
    approx := fun hc _ _ => compare hb hc
    moment := fun hc => moment hb (sym hb _) (restore hb)
      (sym hb _) (zero live b) hc (fun _ _ => compare hb hc)
  }
  frost_compact := sym hb _
  frost_local i _ hx _ hm :=
    (norm_send_apply frozen i (b i) hx).trans (prism_local hb (Panel.t_dom hx) hx.2 hm)
  frost_detune := detune hb frozen
  frost_width := width frozen b
  frost_moment := restore hb

theorem law : GrateGood where
  compile := compilation
  feed_zero := zero live
  frost_zero := zero frozen
  feed_star := real live
  frost_star := real frozen
  feed_free b i _ hx := send_free i (b i) hx
  feed_rate b i := rate_y i (b i)
  feed_y b i _ _ _ _ hx hx' :=
    (send_live i (b i) hx).trans (send_live i (b i) hx').symm

end

/-! ## Adapting to background material coordinates -/

namespace Shift

variable [AxisymmetricTransport] [BedEst]

abbrev D₀ : Qpkt := AxisymmetricTransport.del .core .rc

variable {x : Coord}

def δ (x : Coord) := cre (D₀ 0 x)

theorem single : Packet.Single D₀ := (BedEst.base_del .core .rc).single

theorem δ_eq (x) : (δ x : 𝓒) = D₀ 0 x := single.cre_eq x

theorem norm_δ (x) : ‖δ x‖ ≤ ‖P‖⁻¹ := by
  rw [← norm_algebraMap' 𝓒, δ_eq]
  exact (Packet.norm_at_le ..).trans (BedEst.norm_del ..)

def move (x : Coord) : Coord :=
  (((Frame.t x, Frame.z x + δ x), x.1.2), x.2)

omit [BedEst] in
theorem move_dom (hx : x ∈ qSlab.dom) : move x ∈ qSlab.dom :=
  ⟨⟨⟨Panel.t_dom hx, trivial⟩, hx.1.2⟩, hx.2⟩

omit [BedEst] in
theorem move_eq (x : Coord) : move x = x + δ x • Frame.ez := by
  have hm : move x = Frame.setZ x (Frame.z x + δ x) := by
    rw [Frame.setZ_prod, Frame.setZ_prod, Frame.setZ_base]; rfl
  rw [hm, Frame.setZ, add_sub_cancel_left]

theorem small (x) : ‖δ x‖ < ‖K‖⁻¹ := (norm_δ x).trans_lt (by tfast)

/-! ## Taylor expansion of the tiny shift preserves compact symbols -/

abbrev ax (_ : Unit) : Qpkt →L[𝓒] Qpkt := Packet.dz
abbrev jump (_ : Unit) : Qpkt := D₀

def adv : Qpkt →L[𝓒] Qpkt := TaylorSubstitution.pull ax jump

theorem tiny_jump : TaylorSubstitution.Small ax jump (‖P‖⁻¹ * ‖K‖) where
  nonneg := by positivity
  lt := by tfast
  bound _ := mul_le_mul (BedEst.norm_del _ _)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun f => Packet.dz_bound f))
    (norm_nonneg _) (by positivity)
  norm_nat _ := norm_natCast_col (Nat.succ_ne_zero _)

theorem coeff (x n g i) :
    TaylorSubstitution.coeff ax jump n g i x =
      D₀ 0 x ^ n * ((n.factorial : 𝓒)⁻¹ * TrigonometricField.pdn Frame.ez n (g i) x) := by
  induction n generalizing g with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, inv_one]
    rfl
  | succ n ih =>
    simp only [TaylorSubstitution.coeff_succ, Fintype.sum_unique, jump, ax, Pack.smul_apply,
      single.sole.mul_apply, TrigonometricField.smul_apply, smul_eq_mul, TrigonometricField.mul_apply,
      ih, TrigonometricField.pdn_succ, Packet.dz, Packet.pd_apply,
      pow_succ', Nat.factorial_succ, Nat.cast_mul, mul_inv]
    ac_rfl

theorem adv_apply (g i) (hx : x ∈ qSlab.dom) : adv g i x = g i (move x) := by
  rw [move_eq]
  have h := (TrigonometricField.evL x).hasSum ((Pack.proj 𝓒 i).hasSum (tiny_jump.sum_apply g))
  refine h.unique (((g i).hasSum_step hx (fun s hs => Panel.ez_cap hs.le) (small x)).congr_fun ?_)
  intro n
  rw [δ_eq]
  exact coeff x n g i

theorem adv_star (g) : star (adv g) = adv (star g) :=
  tiny_jump.star_pull (fun _ => Packet.pd_star _) (fun _ => single.real) g

theorem compactD : CompactSym w D₀ :=
  ((BedEst.base_del _ _).macro w).compact (BedEst.base_del _ _).q

theorem compact_adv {g} (hg : CompactSym w g) : CompactSym w (adv g) := by
  have h (n) : CompactSym w (TaylorSubstitution.coeff ax jump n g) := by
    induction n generalizing g with
    | zero => exact hg
    | succ n ih =>
      rw [TaylorSubstitution.coeff_succ, Fintype.sum_unique]
      exact (compactD.mul (ih hg.dz)).smul _
  exact CompactSym.closed.mem_of_tendsto (tiny_jump.sum_apply g)
    (Eventually.of_forall fun _ => CompactSym.sum fun n _ => h n)

/-! ## Helpers for the stability bound -/

open HarmonicTransfer.Frame in
theorem line_diff {f : TrigonometricField qSlab} (hx : x ∈ qSlab.dom)
    {M} (h : ∀ s : 𝓡, ‖s‖ < ‖K‖⁻¹ → ‖f (x + s • ez)‖ ≤ M) :
    ‖f (move x) - f x‖ ≤ ‖K‖ * ‖δ x‖ * M := by
  have hi : NearlyInternalOn (fun s => f (x + s • ez)) (uIcc 0 (δ x)) :=
    f.reg.ni.comp ((NearlyInternalOn.const x).add (NearlyInternalOn.id.smul (.const ez)))
      (fun s _ => Panel.step_ez_mem hx s)
  have hd (s) := f.along (dc_affine x ez s) (Panel.step_ez_mem hx s)
  have hb (s) (hs : s ∈ uIcc 0 (δ x)) : ‖TrigonometricField.pd ez f (x + s • ez)‖ ≤ ‖K‖ * M := by
    refine TrigonometricField.pd_point (Panel.step_ez_mem hx s)
      (cpowN_pos _).ne' (Panel.ez_cap (norm_inv _).le) ?_
    intro t ht _
    rw [add_assoc, ← add_smul]
    exact h _ (by trop [ht, dc_norm_step hs, small x])
  rw [move_eq, mul_comm ‖K‖, mul_assoc]
  simpa only [zero_smul, add_zero, sub_zero] using
    hi.norm_sub_le' (fun s _ => (hd s).hasDerivWithinAt) hb

theorem jac_tiny (x) :
    ‖Packet.dz D₀ 0 x‖ ≤ ‖K‖ * ‖P‖⁻¹ :=
  (Packet.norm_at_le ..).trans ((Packet.dz_bound D₀).trans
    (mul_le_mul_of_nonneg_left (BedEst.norm_del ..) (norm_nonneg _)))

omit [AxisymmetricTransport] [BedEst] in
theorem line_weight (hx : x ∈ qSlab.dom) {s : 𝓡} (hs : ‖s‖ < ‖K‖⁻¹) :
    pWeight (x + s • Frame.ez) = pWeight x := by
  refine (pWeight_eq (w := .narrow) (Panel.t_dom hx) ?_ (.of_small ?_)).symm
  · rw [map_add, map_smul, Frame.t_ez, smul_zero, add_zero, sub_self, norm_zero]
    tfast
  · rw [map_add, map_smul, Frame.z_ez, add_sub_cancel_left, smul_eq_mul, mul_one]
    exact hs.le.trans (by tfast)

theorem jac_one (x) : ‖1 + Packet.dz D₀ 0 x‖ ≤ 1 :=
  um_add norm_one.le ((jac_tiny x).trans (by tfast))

/-! ## The adjusted injection -/

variable [GratingSpectrum]

@[implicit_reducible]
def adapter : Birth where
  born := (ContinuousLinearMap.mul 𝓒 _ (1 + Packet.dz D₀)).comp (adv.comp feed)

attribute [local instance] adapter

theorem born_apply (b i) (hx : x ∈ qSlab.dom) :
    born b i x = (1 + Packet.dz D₀ 0 x) * feed b i (move x) := by
  change ((1 + Packet.dz D₀) * adv (feed b)) i x = _
  rw [(Packet.Single.one.add single.dz).sole.mul_apply, Pack.add_apply,
    TrigonometricField.mul_apply, TrigonometricField.add_apply, adv_apply _ _ hx]
  classical
  rw [Pack.one_apply, ite_eq_left rfl, TrigonometricField.one_apply]

theorem born_ne (hx : x ∈ qSlab.dom) (h : born b i x ≠ 0) :
    feed b i (move x) ≠ 0 := fun hn => h (by rw [born_apply _ _ hx, hn, mul_zero])

theorem born_norm_le (b i) (hx : x ∈ qSlab.dom) :
    ‖born b i x‖ ≤ ‖feed b i (move x)‖ := by
  rw [born_apply _ _ hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (jac_one x)

theorem born_formula [LaunchLaw] (b i x) (hx : x ∈ qSlab.dom) :
    let a := Frame.t x - (Frame.z x + cre (D₀ 0 x)) / x.2
    born b i x = (1 + Packet.dz D₀ 0 x) *
      (wave (-Label.ω i * a) * spectra b i (a, x.2)) := by
  dsimp only
  rw [born_apply _ _ hx, LaunchLaw.feed_eq _ _ _ (move_dom hx)]
  rfl

variable [GrateGood]

theorem zero (b : Skt) (i) (hi : b i = 0) : born b i = 0 := by
  apply TrigonometricField.ext
  intro x hx
  rw [born_apply _ _ hx, GrateGood.feed_zero _ _ hi,
    TrigonometricField.zero_apply, TrigonometricField.zero_apply, mul_zero]

theorem real (b) : born (star b) = star (born b) := by
  change (1 + Packet.dz D₀) * adv (feed (star b)) = star ((1 + Packet.dz D₀) * adv (feed b))
  rw [star_mul', star_add, star_one, single.dz.real, adv_star, GrateGood.feed_star]

variable {c : Cost}

/-- The startup weight is preserved by the displacement, and even by a K-scale
axial shift such as we use for interpolation in the stability bound. -/
theorem stability (hb : GrateShape w b) (hc : Packet.WOver b tWeight univ c)
    (hx : x ∈ qSlab.dom) (i) :
    let M := (pWeight x).eval i * (‖B‖ * c.eval i)
    ‖born b i x‖ ≤ M ∧ ‖born b i x - feed b i x‖ ≤ ‖K‖ * ‖P‖⁻¹ * M := by
  intro M
  have h (s : 𝓡) (hs : ‖s‖ < ‖K‖⁻¹) : ‖feed b i (x + s • Frame.ez)‖ ≤ M := by
    have h' := (GrateGood.compile hb).inject.size hc _ (Panel.step_ez_mem hx s) trivial i
    rwa [Cost.eval_smul, line_weight hx hs] at h'
  have h1 : ‖feed b i (move x)‖ ≤ M := by
    rw [move_eq]
    exact h _ (small x)
  refine ⟨(born_norm_le _ _ hx).trans h1, ?_⟩
  rw [born_apply _ _ hx, add_mul, one_mul, add_sub_right_comm]
  apply um_add
  · have hδ := mul_le_mul_of_nonneg_left (norm_δ x) (norm_nonneg K)
    exact (line_diff hx h).trans (mul_le_mul_of_nonneg_right hδ ((norm_nonneg _).trans h1))
  · rw [norm_mul]
    exact mul_le_mul (jac_tiny x) h1 (norm_nonneg _) (by tfast)

theorem close (hb : GrateShape w b) (hc : Packet.WOver b tWeight univ c) :
    Packet.WOver (born b - feed b) pWeight univ (Real.exp (-0.99 * Ex.P) • c) := by
  intro x hx _ i
  rw [Cost.eval_smul]
  apply (stability hb hc hx i).2.trans
  rw [mul_left_comm, ← mul_assoc _ _ (c.eval i)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by tfast) (input_cost hc i)) (Wt.nonneg_eval ..)

theorem approx (hb : GrateShape w b) (hc : Packet.WOver b tWeight univ c)
    (i x) (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ < radius i) :
    ‖born b i x - frost b i x‖ ≤
      (tWeight x).eval i * (gain.eval i * (‖B‖ * c.eval i)) := by
  have hm := mul_nonneg (norm_nonneg B) (input_cost hc i)
  refine um_trans ?_ ((GrateGood.compile hb).inject.approx hc i x hx hz)
  by_cases hi : b i = 0
  · rw [zero _ _ hi, GrateGood.feed_zero _ _ hi, sub_self, norm_zero]
    exact mul_nonneg (Wt.nonneg_eval ..) (mul_nonneg gain_nonneg hm)
  apply (stability hb hc hx i).2.trans
  obtain ⟨hw, hg⟩ : (pWeight x).eval i = (tWeight x).eval i ∧
      ‖K‖ * ‖P‖⁻¹ ≤ gain.eval i := by
    rcases hb.k_or_d hi with k | d
    · rw [radius_k k] at hz
      rw [pWeight_small (hz.le.trans (by tfast)), Cost.eval_k _ k]
      exact ⟨rfl, by tfast⟩
    · have hh := Label.charge_eq_zero d.not_isK
      rw [Wt.neutral _ hh, Wt.neutral _ hh, Cost.eval_d _ d]
      exact ⟨rfl, by tfast⟩
  rw [hw, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hm) (Wt.nonneg_eval ..)

theorem width (hb : GrateShape w b)
    (i x) (hx : x ∈ qSlab.dom) (hn : born b i x ≠ 0) : ‖Frame.z x‖ ≤ ‖emissionTimescale‖ := by
  have h : ‖Frame.z x + δ x‖ ≤ ‖emissionTimescale‖ :=
    (GrateGood.compile hb).inject.width i _ (move_dom hx) (born_ne hx hn)
  trop [h, norm_δ x]

theorem compact (hb : GrateShape w b) : CompactSym w (born b) :=
  (CompactSym.one.add compactD.dz).mul (compact_adv (GrateGood.compile hb).inject.compact)

theorem inject (hb : GrateShape w b) :
    GrateInjection w b (born b) where
  compact := compact hb
  norm i := TrigonometricField.norm_le fun _ hx => (born_norm_le _ _ hx).trans
    (((feed b i).norm_apply_le _).trans ((GrateGood.compile hb).inject.norm i))
  detune i _ hx hn :=
    (GrateGood.compile hb).inject.detune i (move _) (move_dom hx) (born_ne hx hn)
  width := width hb
  early hs i x hx he hn := by
    have h : ‖Frame.z x + δ x‖ = ‖emissionTimescale‖ :=
      (GrateGood.compile hb).inject.early hs i _ (move_dom hx) he (born_ne hx hn)
    trop [h, norm_δ x]
  size hc _ hx _ i := by
    rw [Cost.eval_smul]
    exact (stability hb hc hx i).1
  approx := approx hb
  moment hc := moment hb (GrateGood.compile hb).frost_compact
    (GrateGood.compile hb).frost_moment (compact hb) (zero b) hc (approx hb hc)

/-! ## The material equation -/

variable [Challenge] [Layout] [LayoutBounds] [KPop] [DPop] [PadPop] [BedProfile]

omit [GratingSpectrum] [GrateGood] [BedEst] in
theorem shift_local (hx : x ∈ qSlab.dom) (hz : ‖Frame.z x‖ < ‖L0‖) :
    AxisymmetricTransport.shift .core .rc 0 x =
      (((AxisymmetricTransport.origin - Frame.t x) * x.2 : 𝓡) : 𝓒) + D₀ 0 x := by
  have hv : AxisymmetricTransport.rest .core .rc (Frame.z x) x.2 = x.2 := by
    rw [AxisymmetricTransport.rest, LayoutBounds.compact (by rfl), taper_eq_one hz, one_mul,
      add_sub_cancel, ite_self]
  rw [BedProfile.shift_apply _ _ hx, BedProfile.v0_apply _ _ hx, hv, map_mul]

theorem birth_law [LaunchLaw] : BirthLaw where
  born_eq := born_formula
  zero := zero
  star := real
  inject := inject
  close := close
  cont {w b} hb := by
    -- Locally ride in an advected coordinate (or trivial).
    apply continuity (BedEst.base_u _ _).single (BedEst.shift_eq _ _) AxisymmetricTransport.origin b
      (fun _ hx => hx.2)
    intro i x hx
    rcases lt_or_ge ‖emissionTimescale‖ ‖Frame.z x‖ with hz | hz
    · left
      filter_upwards [qSlab.isOpen.mem_nhds hx,
        (isOpen_lt continuous_const Frame.z.continuous.norm).mem_nhds hz] with y hy hz'
      exact by_contra fun hn => (width hb _ _ hy hn).not_gt hz'
    · right
      have h : ∀ᶠ y in 𝓝 x, AxisymmetricTransport.shift .core .rc 0 y =
          (((AxisymmetricTransport.origin - Frame.t y) * y.2 : 𝓡) : 𝓒) + D₀ 0 y := by
        filter_upwards [qSlab.isOpen.mem_nhds hx,
          (isOpen_lt Frame.z.continuous.norm continuous_const).mem_nhds
          (hz.trans_lt (show ‖emissionTimescale‖ < ‖L0‖ by tfast))] with y hy hz'
        exact shift_local hy hz'
      filter_upwards [qSlab.isOpen.mem_nhds hx, eventually_eventually_nhds.mpr h] with y hy h'
      exact (born_formula b i y hy).trans (ride_eq hy hy.2 h' b i).symm

end Shift

end HarmonicTransfer.GratingSpectrum

/-! ## Construction steps -/

public section

namespace HarmonicTransfer

theorem buildGrate :
    WStep () (GratingSpectrum LaunchLaw : GrateGood) := by
  filter_upwards with p
  intros
  exact ⟨GratingSpectrum.compiler, GratingSpectrum.launch, GratingSpectrum.law⟩

theorem buildBirth :
    WStep (BedEst BedProfile LayoutBounds LaunchLaw GrateGood)
      (Birth : BirthLaw) := by
  filter_upwards with p
  intros
  exact ⟨GratingSpectrum.Shift.adapter, GratingSpectrum.Shift.birth_law⟩

end HarmonicTransfer

end

end

end OAI.MathematicalPhysics.NavierStokes
