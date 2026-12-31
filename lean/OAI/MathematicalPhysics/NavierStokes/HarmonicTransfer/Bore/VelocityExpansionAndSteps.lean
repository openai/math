module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Timing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cap.Engraved
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Sound.SingleModeVelocityEstimates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.PlateFacts
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Shelter


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set

variable [Scale]

variable [Capacity]

@[expose] public
def quiet (q : Cap.Goal) : Set 𝓡 :=
  {s | ∀ l, ‖emissionTimescale * cre (q l (emissionTimescale * s))‖ ≤ je (-0.7)}

variable [Backdrop] [ExRad] [Platform]

/-- The leading rectified velocity, and the plate mode to leading order,
expressed in slow time. -/
structure Features (back : Flow) (film : Mode) : Prop where
  background : ∀ p ∈ region, back p =
    combR (Vel (Packet.gz Rectification.pattern)) (emissionTimescale * p.1, p.2) +
      (emissionTimescale * U - 2 * cre
        (Rectification.keel (emissionTimescale * p.1, p.2 2))) • asymptoticUnitVec 2
  plate : ∀ p ∈ region,
    let carrier := (-(2 * kd) * Rectification.strength) • Rectification.tone Label.plate 1
    film p =
      (emissionTimescale * cre (Rectification.depth (emissionTimescale * p.1, p.2 2))) •
      wave (freq Label.plate * p.1) • strand (Vel carrier) Label.plate (emissionTimescale * p.1, p.2)

end HarmonicTransfer.Bore

namespace HarmonicTransfer.Bore.Sound
open Analysis.AsymptoticField Set Filter PhysicalExtension
open scoped Topology FastPack FastCol

variable [Scale]

/-! ## Low waves: direct estimates and the axial correction -/

section

open Rectification

variable {p : BX} {i : Label} {δ M : ℝ} {g : Skt} {f : Env}

theorem Window.start {y} (hy : Window p spanT y) (ht : p.1 ≤ launch) :
    Time.alpha y.1 = 0 := by
  have h : emissionTimescale * p.1 ≤ -emissionTimescale - Time.rise :=
    (mul_le_mul_of_nonneg_left ht (cpowN_pos _).le).trans_eq (by
      rw [launch, mul_sub, mul_neg_one, Time.rise, div_eq_mul_inv])
  have hs : ‖y.1 - emissionTimescale * p.1‖ < ‖Time.rise‖ := by trop [hy.clock]
  have he : Time.alphaStep y.1 = 0 := norm_eq_zero.mp (by
    rw [Time.alphaStep_norm_eq hs, Time.alphaStep_zero h, norm_zero])
  rw [Time.alpha_apply hy.mem.1, he, map_zero]

theorem Window.inner {y C} (hy : Window p δ y) (hc : 1 ≤ C) (hz : ‖p.2 2‖ ≤ C) :
    ‖y.2‖ ≤ C := by
  rw [← sub_add_cancel y.2 (p.2 2)]
  trop [hy.axial, hc, hz]

theorem Window.outer {y} (hy : Window p δ y) (hz : 1 < ‖p.2 2‖) :
    ‖y.2‖ = ‖p.2 2‖ := by
  rw [← sub_add_cancel y.2 (p.2 2)]
  trop [hy.axial, hz]

theorem voice_zero (hg : Packet.Macro .narrow g) : Voice (g 0) :=
  HarmonicTransfer.demod_zero (g 0) ▸ voice_macro hg 0

theorem voice_dc (hf : Packet.Macro .narrow (dc f)) : Voice f := by
  simpa only [dc_apply] using voice_zero hf

abbrev lowAxes (δ : ℝ) := axes δ 1 1

theorem grid_low (hi : Label.low i) : grid δ i = lowAxes δ := by
  have : skin (Label.k i) = 1 := by trop [low_k hi]
  rw [grid, this]

theorem in_low (ht : ‖p.1‖ ≤ δ) (hx : ‖p.2‖ ≤ 1) : p ∈ lowAxes δ :=
  let h j := (norm_le_pi_norm _ j).trans hx
  ⟨ht, h _, h _, h _⟩

theorem box_low : box 1 ⊆ lowAxes spanT :=
  fun _ h => in_low h.1 (h.2.trans_eq inv_one)

theorem space_low : space 1 ⊆ lowAxes 0 :=
  fun _ h => in_low (by simp [h.1]) (h.2.trans_eq inv_one)

theorem dx_of_vertical
    {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
    [NormedSpace 𝓡 E] [ModelVectorSpace E E₀]
    {F : BX → E} (hf : RegularAt F p) (hδ : Span δ) (c : 𝓡 → E)
    (h : JetBound (lowAxes δ) (fun q => F q - c q.1) p M) (j) :
    JetBound (lowAxes δ) (dx j F) p M := by
  have hu : (0, asymptoticUnitVec j) ∈ lowAxes δ :=
    in_low (by simpa using hδ.nonneg) (norm_asymptoticUnitVec _).le
  refine (h.cd hu).congr ?_
  filter_upwards [hf.eventually, h.1.eventually] with ⟨t, x⟩ hq hq'
  have hc := (hq.sub hq').dirDerivWithin_right (asymptoticUnitVec j)
  rw [hq.cdr.dirDerivWithin_sub hq'.cdr] at hc
  simpa [dx, dirDerivWithin_const, sub_eq_zero] using hc.symm

def wake (f : Env) (p : BX) := -2 * cre (lift f p)

theorem wake_jet (hf : Voice f) (hp : p ∈ region) (hδ : Span δ) (hm : Small p δ f M) :
    JetBound (lowAxes δ) (wake f) p M :=
  ((JetBound.const (-2)).mul (hf.jet hp hδ hm 1).cre).mono (by simp)

theorem lift_pin (hp : p ∈ region) (f : Env) (z) :
    lift (pin f z) p = f (emissionTimescale * p.1, z) :=
  pin_apply (y := (emissionTimescale * p.1, p.2 2)) f z ⟨hp.1, trivial⟩

theorem grad_wake (hf : Voice f) (hp : p ∈ region) (hδ : Span δ)
    (hm : Small p δ (TrigonometricField.dz f) M) (j) :
    JetBound (lowAxes δ) (dx j (wake f)) p M := by
  refine dx_of_vertical (wake_jet hf hp hδ (small le_rfl)).1 hδ
    (fun s => -2 * cre (f (emissionTimescale * s, p.2 2))) ?_ j
  refine (wake_jet (hf.sub (hf.of_pin _)) hp hδ (residue_small hm)).congr ?_
  filter_upwards [op_region.eventually_mem hp] with q hq
  rw [← lift_pin hq, wake, ← mul_sub, ← map_sub]
  rfl

theorem flank (hf : Tail f) : Flank (wake f) := by
  have v := voice_dc hf.macro
  have room : whisper ≤ hush := by trop
  refine ⟨fun hp => (wake_jet v hp.1 span (small hf.size)).mono_set box_low,
    fun hp j => (grad_wake v hp.1 span (small (hf.dz.trans room)) j).mono_set box_low, ?_, ?_⟩
  · exact fun hp hz => (wake_jet v hp.1 span fun _ hy =>
      (hf.center _ hy.mem (hy.inner (by trop) (hz.trans (by trop)))).trans room).mono_set box_low
  · refine fun hp ht => (wake_jet v hp.1 span fun _ hy => ?_).mono_set box_low
    rw [hf.asleep _ hy.mem (hy.start ht)]
    trop

section

variable [ExRad] [Platform]

theorem stem_sub (g k : Skt) (i p) : stem (g - k) i p = stem g i p - stem k i p := by
  unfold stem strand
  rw [ContinuousLinearMap.map_sub]
  rfl

def base (g : Skt) := raw (g.part Label.low)

def mixR (g : Skt) (p : BX) := re (mix g p)

theorem mixR_sub (g k : Skt) (p) : mixR (g - k) p = mixR g p - mixR k p := by
  rw [mixR, mix_sub, map_sub]; rfl

variable [Operator] [Aligned]

theorem stem_congr {k : Skt} (h : g i = k i) : stem g i = stem k i := by
  rw [stem_note, stem_note, h]

theorem stem_vanish (h : g i = 0) : stem g i = fun _ => 0 := by
  rw [stem_congr (k := 0) h]
  funext q
  unfold stem strand
  rw [ContinuousLinearMap.map_zero]
  rfl

theorem only_zero (hp : p ∈ region) (hg : ∀ j ≠ 0, stem g j p = 0) :
    mix g p = note 0 (g 0) p := by
  rw [← (mix_chorus g hp).sum.tsum_eq, tsum_eq_single 0 hg, stem_note, HarmonicTransfer.demod_zero]

theorem mix_dc (hp : p ∈ region) (f : Env) : mix (dc f) p = note 0 f p := by
  rw [only_zero hp (fun _ h => congrFun (stem_vanish (dc_of_ne _ h)) p), dc_apply]

end

theorem low_demod {v : Mode} (hi : Label.low i)
    (h : JetBound (grid δ i) (demod (freq i) (Label.k i) v) p M) :
    JetBound (lowAxes δ) v p M := by
  rw [grid_low hi, freq, hi.ω_eq, mul_zero] at h
  rw [← demod_zero v]
  exact shift_jet h (fun _ hq => by trop [low_k hi, hq.2.2.2])

theorem re_dc (z : 𝓒) : re (z • ![0, 0, -2]) = (-2 * cre z) • asymptoticUnitVec 2 := by
  funext j
  change cre (z * _) = _
  fin_cases j <;> simp [asymptoticUnitVec]
  rw [mul_comm z, show (2 : 𝓒) = 1 + 1 by rw [one_add_one_eq_two], add_mul, one_mul]
  simp [two_mul]

section

variable [ExRad] [Platform] [Operator] [Aligned] [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem low_mix (hg : Packet.Macro .narrow g) (hp : p ∈ region) (hδ : Span δ)
    (hl : IsLow g) (hm : ∀ i, Small p δ (g i) M) :
    JetBound (lowAxes δ) (mixR g) p M := by
  refine Asymptotic.CJet.b_re ((mix_chorus g hp).jet fun i => ?_)
  by_cases hi : Label.low i
  · exact low_demod hi (clear hg hp hδ (hm i)).jet
  · have h0 := hm i _ (window_center hp hδ (y := p.2 2) (by simp))
    rw [stem_vanish (hl i hi)]
    exact JetBound.zero ((norm_nonneg _).trans h0)

theorem error_dc (hf : Voice f) (hp : p ∈ region) (hδ : Span δ)
    (hm : Small p δ (TrigonometricField.dz f) M) :
    JetBound (lowAxes δ) (fun q => mixR (dc f) q - wake f q • asymptoticUnitVec 2) p M := by
  have hi : Label.low 0 := rfl
  refine (Asymptotic.CJet.b_re (low_demod hi (hf.residual hp hδ hm 0))).congr ?_
  filter_upwards [op_region.eventually_mem hp] with q hq
  change _ = re (_ - _)
  rw [map_sub, note_dc_unit hq, re_dc, mixR, mix_dc hq]
  rfl

end

/-! ### Assembly of low terms -/

section

variable [Capacity] [Backdrop] {q : Cap.Goal} {back : Flow} {film : Mode}

/-- Everything low except for the explicit pattern, keel and tail. -/
def rest (g : Skt) (f : Env) : Skt :=
  emissionTimescale • g.part Label.low - Packet.gz pattern - dc keel - dc f

theorem rest_eq (g : Skt) (f : Env) (c : Skt) :
    rest g f = lowRemainder g f c + c := by
  simp only [rest, lowRemainder, ← sub_sub]
  rw [sub_right_comm _ c, sub_add_cancel]

theorem rest_low : IsLow (rest g f) :=
  ((((on_band Label.low g).smul emissionTimescale).sub pattern_low.gz).sub (low_dc _)).sub (low_dc _)

theorem rest_macro (hg : Spectral q g) (hf : Tail f) :
    Packet.Macro .narrow (rest g f) :=
  ((((hg.macro.part _).smul _).sub pattern_macro.gz).sub keel_rates.dc).sub hf.macro

variable [ExRad] [Platform]

theorem leftover_eq (hf : Features back film) (hp : p ∈ region) (g : Skt) (f : Env) :
    leftover back (wake f) (base g) p =
      mixR (rest g f) p + (mixR (dc keel) p - wake keel p • asymptoticUnitVec 2)
        + (mixR (dc f) p - wake f p • asymptoticUnitVec 2) := by
  have hb : back p = mixR (Packet.gz pattern) p +
    ((emissionTimescale * U) • asymptoticUnitVec 2 + wake keel p • asymptoticUnitVec 2) := by
    rw [hf.background _ hp, ← add_smul, wake, neg_mul, ← sub_eq_add_neg]
    rfl
  have alg (a b c d e u w : AsymptoticVector3) :
      a + b - (c + (b + u)) - w = a - c - d - e + (d - u) + (e - w) := by abel
  rw [leftover, base, raw_eq, hb, rest, mixR_sub, mixR_sub, mixR_sub]
  exact alg _ _ _ _ _ _ _

variable [Operator] [Aligned] [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem leftover_jet (hg : Spectral q g) (hb : Features back film)
    (hf : Tail f) (hp : p ∈ region) (hδ : Span δ) (hM : whisper ≤ M)
    (hm : ∀ i, Small p δ (rest g f i) M) :
    JetBound (lowAxes δ) (leftover back (wake f) (base g)) p M := by
  have h := low_mix (rest_macro hg hf) hp hδ rest_low hm
  have h₁ := error_dc (voice_dc keel_rates.dc) hp hδ (small (keel_dz.trans hM))
  have h₂ := error_dc (voice_dc hf.macro) hp hδ (small (hf.dz.trans hM))
  exact (((h.add h₁).add h₂).mono (by simp)).congr
    ((op_region.eventually_mem hp).mono fun _ hp' => leftover_eq hb hp' _ _)

theorem flanks (hg : Spectral q g) (hb : Features back film) :
    ∃ u, Flank u ∧ Leftovers (quiet q) (leftover back u (base g)) := by
  obtain ⟨f, c, hf, hc, hr⟩ := hg.low
  have via {p} (hp : p ∈ near) {δ M} (hδ : Span δ) (hM : whisper ≤ M)
      (hm : ∀ i, Small p δ (c i) M) :
      JetBound (lowAxes δ) (leftover back (wake f) (base g)) p M := by
    refine leftover_jet hg hb hf hp.1 hδ hM fun i y hy => ?_
    rw [rest_eq g f c, Pack.add_apply, TrigonometricField.add_apply]
    trop [hr i y hy.mem (hy.inner (by trop) hp.2), hM, hm i y hy]
  refine ⟨_, flank hf, ?_, ?_, ?_, ?_⟩
  · exact fun hp => (via hp span (by trop) fun i =>
      small ((c.norm_apply_le i).trans hc.size)).mono_set box_low
  · refine fun hp hz => (via hp span (by trop) fun i y hy => ?_).mono_set box_low
    rw [hc.short i y hy.mem (by rw [hy.outer (by trop [hz])]; exact hz)]
    trop
  · refine fun hp ht => (via hp span (by trop) fun i y hy => ?_).mono_set box_low
    rw [hc.asleep i y hy.mem (hy.start ht)]
    trop
  · refine fun hp ht => (via hp fixedTime (by trop) fun i y hy => ?_).mono_set space_low
    exact hc.pointwise y.1 hy.mem.1 _ le_rfl (by rw [hy.fixedTime]; exact ht) i y.2

end

/-! ### The far field -/

theorem Clear.black {P ω k v} (h : Clear P ω k v p 0) : v p = 0 := by
  simpa [demod, norm_smul] using h.jet.norm

theorem far_dz [Capacity] [Backdrop] {q : Cap.Goal} (hg : Spectral q g)
    (hz : Real.exp 0.16 < ‖p.2 2‖) :
    Small p δ (TrigonometricField.dz (g 0)) (Real.exp (-1.01)) := by
  intro y hy
  have hy' : Real.exp 0.16 ≤ ‖y.2‖ := by rw [hy.outer (by trop [hz])]; exact hz.le
  have hr z (hn : ZNear .narrow y.2 z) :
      ‖g 0 (Frame.setZ y z)‖ ≤ Real.exp (-1.01) / zRate .narrow y.2 := by
    rw [← hn.rate, Frame.setZ_base]
    have h : Real.exp 0.16 ≤ ‖z‖ := by rw [hn.norm (by rw [Width.zMax]; trop [hy'])]; exact hy'
    exact hg.far _ _ ⟨hy.mem.1, trivial⟩ h
  have h := (hg.macro.z 0).dz_sub hy.mem hr
  simp only [map_zero, mul_zero, zero_smul, sub_zero, Frame.z_base] at h
  exact h.trans_eq (by rw [mul_div_cancel₀ _ (zRate_pos _ _).ne'])

variable [ExRad] [Platform] [Operator] [Aligned] [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem far_mix (hg : Packet.Macro .narrow g) (hp : p ∈ region)
    (hz : Real.exp 0.16 < ‖p.2 2‖) : mix g p = note 0 (g 0) p := by
  refine only_zero hp fun i hi => (clear hg hp span fun y hy => ?_).black
  have h : ‖B‖ < ‖y.2‖ := by rw [hy.outer (by trop [hz])]; trop [hz]
  rw [hg.core.outer hi hy.mem h, norm_zero]

theorem far [Capacity] [Backdrop] {q : Cap.Goal} (hg : Spectral q g) (hp : p ∈ region)
    (hz : Real.exp 0.16 < ‖p.2 2‖) (j) :
    ‖dx j (raw g) p‖ ≤ Real.exp (-0.001) := by
  have hi : Label.low 0 := rfl
  have v := voice_zero hg.macro
  have h := Asymptotic.CJet.b_re (low_demod hi
    ((v.sub (v.of_pin _)).clear hp span (residue_small (far_dz hg hz)) 0).jet)
  let c (s : 𝓡) := emissionTimescale • re (g 0 (emissionTimescale * s, p.2 2) • ![0, 0, -2]) +
    (emissionTimescale * U) • asymptoticUnitVec 2
  have hr := (reg_raw g).regAt (op_region.mem_nhds hp)
  refine (dx_of_vertical hr span c
    (((JetBound.const emissionTimescale).smul h).congr ?_) j).norm.trans (by trop)
  have ho : IsOpen {r : BX | Real.exp 0.16 < ‖r.2 2‖} :=
    isOpen_lt continuous_const (spatial 2).continuous.norm
  filter_upwards [op_region.eventually_mem hp, ho.eventually_mem hz] with r hr' hz'
  change emissionTimescale • re (mix g r) + _ - c r.1 = emissionTimescale • re (note _ _ r)
  rw [note_sub, note_pin hr', note_dc_unit hr', lift_pin hr', far_mix hg.macro hr' hz',
    map_sub, smul_sub]
  exact add_sub_add_right_eq_sub ..

end

/-! ## High K and plate waves -/

section

open Rectification

variable {p : BX} {i : Label} {M : ℝ} {g : Skt}

theorem part_norm {φ : Label → Prop} (hi : φ i) (hb : ‖g.part φ‖ ≤ M) : ‖g i‖ ≤ M := by
  rw [← Pack.part_pos φ g hi]
  exact ((g.part φ).norm_apply_le _).trans hb

theorem scaled_norm (y) : ‖(emissionTimescale • g) i y‖ = ‖emissionTimescale‖ * ‖g i y‖ := by
  rw [Pack.smul_apply, TrigonometricField.smul_apply, norm_smul]

/-! ### K waves -/

theorem skinK (hi : Label.isK i) : skin (Label.k i) = ‖K‖⁻¹ := by trop [hi.norm_k]

theorem shiftK (hi : Label.isK i) {v : Mode}
    (h : JetBound (grid spanT i) (demod (freq i) (Label.k i) v) p M) :
    JetBound kbox (demod (freq i) (kShift i) v) p M := by
  have hd : ‖Label.k i - kShift i‖ ≤ 1 := by
    change ‖kShift i + fixed (Label.h i) - _‖ ≤ _
    rw [add_sub_cancel_left]; exact norm_fixed_le _
  rw [grid, skinK hi] at h
  exact shift_jet h (fun _ hq => by trop [hd, hq.2.2.2])

section

variable [Capacity] [Backdrop] {q : Cap.Goal}

theorem smallK (hg : Spectral q g) (hi : Label.isK i)
    (hd : ‖area p.2 - 1 / 2‖ ≤ ‖K‖⁻¹) :
    Small p spanT ((emissionTimescale • g) i) (‖emissionTimescale * A‖ * kGain p.2) := by
  intro y hy
  rw [scaled_norm, kGain]
  split
  · split
    · trop [((g i).norm_apply_le y).trans (part_norm hi hg.k)]
    · rename_i hz
      have he := hy.outer (by trop [lt_of_not_ge hz])
      trop [hg.k_far i hi y hy.mem (he.symm ▸ lt_of_not_ge hz)]
  · rename_i hw
    have hz : Real.exp (0.75 * Ex.b) < ‖p.2 2‖ := lt_of_not_ge fun h => hw ⟨hd, h⟩
    have h : ‖B‖ / ‖K‖ < ‖y.2‖ := by trop [hz, hy.outer (by trop [hz])]
    rw [hg.macro.core.short hi hy.mem h]
    simp

end

section

variable [ExRad] [Platform] [Operator] [Aligned]

theorem dx_stem (g : Skt) (i) (hp : p ∈ region) (a b) :
    dx a (stem g i) p b =
      TrigonometricField.evL (dial p) (TrigonometricField.pd (0, asymptoticUnitVec a)
        (bulkSpeed (Label.m i) b ((Packet.relax g) i))) := by
  obtain ⟨t, x⟩ := p
  have hr := (mix_chorus g hp).each i
  have hp' : (emissionTimescale * t, x) ∈ (board timeTile).dom := hp
  have hs := (chorus (Vel g) hp').each i
  have e : dx a (stem g i) (t, x) = dx a (strand (Vel g) i) (emissionTimescale * t, x) :=
    (hr.dirDerivWithin_right (asymptoticUnitVec a)).symm.trans (hs.dirDerivWithin_right _)
  rw [e, dx, ← hs.cdr.dirDerivWithin_apply, strand_eq]
  exact (TrigonometricField.pd_apply _ _ hp').symm

variable [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem stem_div (g : Skt) (i) (hp : p ∈ region) :
    ∑ j, dx j (stem g i) p j = 0 := by
  simp only [dx_stem g i hp, ← map_sum, speed_div, ContinuousLinearMap.map_zero]

theorem stem_symm (g : Skt) (i) (hp : p ∈ region) (a b) :
    dx a (stem g i) p b = dx b (stem g i) p a := by
  rw [dx_stem g i hp, dx_stem g i hp, speed_symm]

variable [Capacity] [Backdrop] {q : Cap.Goal}

theorem clearK (hg : Spectral q g) (hi : Label.isK i) (hp : p ∈ region) :
    Clear (grid spanT i) (freq i) (Label.k i)
      (stem (emissionTimescale • g) i) p (‖emissionTimescale * A‖ * kGain p.2) := by
  have hm := hg.macro.smul emissionTimescale
  rcases le_or_gt ‖area p.2 - 1 / 2‖ (skin (Label.k i)) with hd | hd
  · rw [skinK hi] at hd
    exact clear hm hp span (smallK hg hi hd)
  · refine (screen hm hp span (by trop [hi.norm_k]) hd).mono ?_
    refine mul_nonneg (norm_nonneg _) ?_
    unfold kGain
    split_ifs <;> trop

theorem highK (hg : Spectral q g) (hi : Label.isK i) : KBand i (stem (emissionTimescale • g) i) :=
  ⟨fun hp => shiftK hi (clearK hg hi hp.1).jet,
   fun hp => shiftK hi ((clearK hg hi hp.1).angle ((mix_chorus _ hp.1).each i)),
   fun hp => stem_div _ _ hp.1, fun hp => stem_symm _ _ hp.1⟩

end

/-! ### Plate -/

section

theorem shiftD (hi : Label.isD i) {v : Mode}
    (h : JetBound (grid spanT i) (demod (freq i) (Label.k i) v) p M) :
    JetBound (box dRate) (demod (freq i) 0 v) p M := by
  have hs : dRate⁻¹ ≤ skin (Label.k i) := by unfold dRate; trop [hi.norm_k]
  have hb {w} (hw : w ∈ box dRate) j : ‖w.2 j‖ ≤ skin (Label.k i) :=
    ((norm_le_pi_norm _ j).trans hw.2).trans hs
  exact shift_jet (h.mono_set fun _ hw => ⟨hw.1, hb hw _, hb hw _, (hb hw _).trans (by trop)⟩)
    (fun _ hw => by trop [hb hw 2])

theorem mirror_jet {v : Mode} {P} (h : JetBound P v p M) :
    JetBound P (fun q => star (v q)) p M :=
  JetBound.pi h.nonneg fun j => (h.apply j).star

theorem mirror_scale (hg : star g = g) : star (emissionTimescale • g) = emissionTimescale • g := by
  rw [star_smul, hg]
  rfl

section

variable [ExRad] [Platform] [Operator] [Aligned]

theorem tone_note (i) (f : Env) : stem (tone i f) i = note i f := by
  rw [stem_note, tone_self, demod_neg']

variable [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem mirror (hg : star g = g) (i p) : stem g (-i) p = star (stem g i p) := by
  funext j
  have he : Vel g = star (Vel g) := by rw [← vel_star, hg]
  change (Vel g j (-i)) (dial p) = _
  rw [he, Pi.star_apply, Pack.star_apply, neg_neg, TrigonometricField.star_apply]
  rfl

theorem mirror_demod (hg : star g = g) (i p) :
    demod (freq (-i)) 0 (stem g (-i)) p = star (demod (freq i) 0 (stem g i) p) := by
  rw [demod, mirror hg, demod, star_smul, star_wave, freq, freq, map_neg Label.ω]
  simp

end

open Label (plate)

omit [Scale] in
theorem split_plate : plate ≠ -plate := fun h => by
  have := congrArg Label.j h
  norm_num at this

abbrev amp := -(2 * kd) * strength

variable [Capacity] [Backdrop]

theorem plate_coeff :
    plateHigh plate = (amp • tone plate Rectification.depth) plate := by
  have hz : (star (tone plate Rectification.depth)) plate = 0 := by
    rw [Pack.star_apply, tone_of_ne _ split_plate.symm, star_zero]
  rw [plateHigh, height, both, smul_smul, Pack.smul_apply, Pack.add_apply, hz, add_zero]
  rfl

theorem plate_rest (hi : i ≠ plate) (hi' : i ≠ -plate) : plateHigh i = 0 :=
  plateHigh_pair i (not_or.mpr ⟨hi, hi'⟩)

omit [Capacity] [Backdrop] in
theorem amp_cost : ‖emissionTimescale * amp‖ ≤ dPrice := by
  trop [norm_strength]

theorem voice_depth : Voice Rectification.depth :=
  ⟨depth_shape.rates.t, depth_shape.rate.relax (by trop) (by trop)⟩

theorem depth_small : Small p spanT (TrigonometricField.dz Rectification.depth) ‖L‖⁻¹ :=
  small ((depth_shape.rate.dz (by trop)).trans (by trop [depth_shape.size]))

theorem depth_smul (p : BX) (v : CV) :
    lift Rectification.depth p • v = cre (lift Rectification.depth p) • v := by
  have hr : star (lift Rectification.depth p) = lift Rectification.depth p := by
    rw [lift, slowEnv, ← TrigonometricField.star_apply, depth_shape.real]
  rw [← algebraMap_smul 𝓒 (cre _) v]
  exact congrArg (· • v) (ofReal_cre hr).symm

variable {q : Cap.Goal}

theorem errD (hg : Spectral q g) (hi : Label.isD i) :
    ‖(g - plateHigh) i‖ ≤ ‖Ad‖ * ‖kd‖ ^ 10 / ‖L‖ := by
  rw [Pack.sub_apply, ← Pack.part_pos _ g hi, ← Pack.sub_apply]
  exact (Pack.norm_apply_le ..).trans hg.d

theorem sizeD (hg : Spectral q g) (hi : Label.isD i) : ‖(emissionTimescale • g) i‖ ≤ dPrice := by
  have he := errD hg hi
  rw [Pack.sub_apply] at he
  rw [Pack.smul_apply, norm_smul, ← sub_add_cancel (g i) (plateHigh i)]
  trop [he, (plateHigh.norm_apply_le i).trans plateHigh_size]

variable [ExRad] [Platform] [Operator] [Aligned] {back : Flow} {film : Mode}

theorem film_eq (hf : Features back film) (hp : p ∈ region) :
    film p = (emissionTimescale * amp) • wave
      (freq plate * p.1) • lift Rectification.depth p • note plate 1 p := by
  have he := hf.plate p hp
  change film p = (emissionTimescale * cre (lift Rectification.depth p)) • wave _ • stem
    (amp • tone plate 1) plate p at he
  rw [he, depth_smul, stem_scale, tone_note,
      smul_comm (wave _) amp, smul_comm (wave _) (cre _), smul_smul, smul_smul, mul_right_comm]

theorem plate_err (hf : Features back film) (hp : p ∈ region) :
    demod (freq plate) 0 (stem (emissionTimescale • plateHigh) plate) p - film p =
      (emissionTimescale * amp) • demod (freq plate) 0 (rem plate Rectification.depth) p := by
  rw [demod, demod, zero_mul, sub_zero, stem_scale, stem_congr plate_coeff,
      stem_scale, tone_note, smul_smul, smul_comm (wave _)
        (emissionTimescale * amp), film_eq hf hp, rem,
      ← smul_sub, ← smul_sub]

abbrev plateCost := dPrice / ‖L‖

variable [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem plate_jet (hf : Features back film) (hp : p ∈ region) :
    JetBound (box dRate)
      (fun r => demod (freq plate) 0
        (stem (emissionTimescale • plateHigh) plate) r - film r) p plateCost := by
  have h := shiftD Label.isD_plate (voice_depth.residual hp span depth_small plate)
  exact (((JetBound.const (emissionTimescale * amp)).smul h).mono (by trop [amp_cost])).congr
    ((op_region.eventually_mem hp).mono fun _ hq => plate_err hf hq)

theorem exposure_jet (hf : Features back film) (hp : p ∈ region) (i) :
    JetBound (box dRate) (fun r => demod (freq i) 0
      (stem (emissionTimescale • plateHigh) i) r - exposure film i r)
      p plateCost := by
  have h := plate_jet hf hp
  rcases eq_or_ne i plate with rfl | hi
  · rw [exposure, ite_eq_left rfl]
    exact h
  rcases eq_or_ne i (-plate) with rfl | hi'
  · rw [exposure, ite_eq_right hi, ite_eq_left rfl]
    refine (mirror_jet h).congr (Eventually.of_forall fun _ => ?_)
    dsimp only
    rw [mirror_demod (mirror_scale plateHigh_good.real), star_sub]
  · rw [exposure, ite_eq_right hi, ite_eq_right hi']
    refine (JetBound.zero (by trop)).congr (Eventually.of_forall fun _ => ?_)
    dsimp only
    rw [demod, stem_scale, stem_vanish (plate_rest hi hi'), smul_zero, smul_zero,
      Pi.zero_apply, sub_zero]

theorem highD (hg : Spectral q g) (hf : Features back film) (hi : Label.isD i) :
    DBand film i (stem (emissionTimescale • g) i) := by
  constructor
  · exact fun hp => shiftD hi
      (clear (hg.macro.smul emissionTimescale) hp.1 span (small (sizeD hg hi))).jet
  intro p hp
  have hm := (hg.macro.sub plateHigh_good.macro).smul emissionTimescale
  have hs : ‖(emissionTimescale • (g - plateHigh)) i‖ ≤ plateCost := by
    rw [Pack.smul_apply, norm_smul]
    trop [errD hg hi]
  have he := shiftD hi (clear hm hp.1 span (small hs)).jet
  refine ((he.add (exposure_jet hf hp.1 i)).mono (max_self _).le).congr ?_
  filter_upwards with r
  unfold demod
  rw [smul_sub emissionTimescale, stem_sub, smul_sub, sub_add_sub_cancel]

end

/-! ### Truncation -/

def noise (g : Skt) (s : Finset Label) :=
  g - g.part Label.low - g.part (· ∈ s)

abbrev floorCost := Real.exp (-200)

structure Cut (g : Skt) (s : Finset Label) : Prop where
  high : ∀ i ∈ s, ¬Label.low i
  plate : Label.plate ∈ s
  mirror : ∀ i ∈ s, -i ∈ s
  small : ‖noise g s‖ ≤ floorCost

theorem cut (g : Skt) : ∃ s, Cut g s := by
  classical
  have hf : Set.Finite {i | ¬‖g i‖ < floorCost} :=
    g.tendsto.norm (Iio_mem_nhds (by simp; trop) : Iio floorCost ∈ _)
  let t := insert Label.plate hf.toFinset
  let s := (t ∪ t.image Neg.neg).filter (¬Label.low ·)
  have mem i : i ∈ s ↔ (i ∈ t ∨ -i ∈ t) ∧ ¬Label.low i := by
    simp [s, neg_eq_iff_eq_neg]
  refine ⟨s, fun _ hi => ((mem _).mp hi).2, (mem _).mpr ⟨.inl (by simp [t]),
    Label.isD_plate.not_low⟩, ?_, Pack.norm_le fun i => ?_⟩
  · intro i hi
    rw [mem, neg_neg, Label.low_neg, or_comm]
    exact (mem _).mp hi
  · rw [noise, Pack.sub_apply, Pack.sub_apply]
    by_cases hi : i ∈ s
    · rw [Pack.part_pos _ _ hi, Pack.part_neg _ _ ((mem _).mp hi).2, sub_zero, sub_self]
      trop
    rw [Pack.part_neg _ _ hi, sub_zero]
    by_cases hl : Label.low i
    · rw [Pack.part_pos _ _ hl, sub_self]
      trop
    rw [Pack.part_neg _ _ hl, sub_zero]
    refine le_of_lt (by_contra fun h => hi ((mem _).mpr ⟨.inl ?_, hl⟩))
    exact Finset.mem_insert_of_mem (hf.mem_toFinset.mpr h)

variable {s : Finset Label} [ExRad] [Platform] [Operator] [Aligned]

theorem mix_fin (g : Skt) (s : Finset Label) (hp : p ∈ region) :
    mix (emissionTimescale • g.part (· ∈ s)) p = ∑ i ∈ s, stem (emissionTimescale • g) i p := by
  let k := emissionTimescale • g.part (· ∈ s)
  have hd : mix k p = ∑ i ∈ s, stem k i p :=
    (mix_chorus k hp).sum.unique (hasSum_sum_of_ne_finset_zero fun _ h =>
      congrFun (stem_vanish (by unfold k; rw [Pack.smul_apply,
        Pack.part_neg _ _ h, smul_zero])) p)
  refine hd.trans (Finset.sum_congr rfl fun i hi => congrFun (stem_congr ?_) p)
  simp [k, hi]

theorem noise_eq (g : Skt) (s : Finset Label) (hp : p ∈ region) :
    raw g p - projection s (stem (emissionTimescale • g))
      (base g) p = mixR (emissionTimescale • noise g s) p := by
  rw [noise, smul_sub, smul_sub, mixR_sub, mixR_sub, projection, ← mix_fin _ _ hp,
      base, ← sub_sub, raw_eq, raw_eq, add_sub_add_right_eq_sub]
  rfl

variable [Meters] [Vacuum] [PhysicalExtension.Laws]

theorem projected (hs : Cut g s) (hp : p ∈ region) :
    JetBound (space ‖emissionTimescale‖)
      (fun r => raw g r - projection s (stem (emissionTimescale • g)) (base g) r)
      p (Real.exp (-100)) := by
  have sub : space ‖emissionTimescale‖ ⊆ depthBox :=
    fun _ h => ⟨h.1, h.2.trans (by unfold PhysicalExtension.depth; trop)⟩
  refine (((Asymptotic.CJet.b_re
    (mix_coarse (emissionTimescale • noise g s) hp)).mono_set sub).mono ?_).congr
    ((op_region.eventually_mem hp).mono fun _ h => noise_eq _ _ h)
  rw [norm_smul]
  trop [hs.small]

theorem sum_real (hs : Cut g s) (hg : star g = g) (p) :
    star (∑ i ∈ s, stem (emissionTimescale • g) i p) = ∑ i ∈ s, stem (emissionTimescale • g) i p := by
  rw [star_sum]
  exact Finset.sum_nbij' (fun i => -i) (fun i => -i) hs.mirror hs.mirror
    (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
    (fun _ _ => (mirror (mirror_scale hg) _ _).symm)

theorem interior (hg : Packet.Macro .narrow g) (hp : p ∈ region) (ha : area p.2 ≤ 1 / 4) :
    raw g p = base g p := by
  suffices h : mix g p = mix (g.part Label.low) p by
    simp only [base, raw_eq, mix_scale, h]
  rw [← (mix_chorus g hp).sum.tsum_eq, ← (mix_chorus (g.part Label.low) hp).sum.tsum_eq]
  refine tsum_congr fun i => ?_
  by_cases hi : Label.low i
  · rw [stem_congr (Pack.part_pos _ g hi)]
  have hk : 1 < ‖Label.k i‖ := Width.narrow.one_lt_norm_κ hi
  have hh : (1 : 𝓡) / 4 ≤ 1 / 2 - area p.2 := by linarith only [ha]
  have hd : skin (Label.k i) < ‖area p.2 - 1 / 2‖ := by
    rw [norm_sub_rev]
    trop [hk, norm_mono (by norm_num) hh]
  rw [stem_vanish (Pack.part_neg _ g hi)]
  exact (screen hg hp span hk hd).black

variable [Capacity] [Backdrop]

theorem scene {q : Cap.Goal} (hg : Spectral q g)
    {back : Flow} {film : Mode} (hf : Features back film) :
    Nonempty (Scene (quiet q) back film (raw g)) := by
  obtain ⟨s, hs⟩ := cut g
  have sub : near ⊆ region := fun _ h => h.1
  exact ⟨{
    reg := reg_raw g
    size := fun hp => (raw_coarse hg.size hp).norm
    far := far hg
    base := base g
    reg_base := (reg_raw _).mono sub
    flanks := flanks hg hf
    interior := fun hp => interior hg.macro hp.1
    modes := s
    plate := hs.plate
    neg_plate := hs.mirror _ hs.plate
    high := hs.high
    v := stem (emissionTimescale • g)
    reg_v := fun _ _ => (reg_stem _ _).mono sub
    real := fun _ => sum_real hs hg.real _
    k := fun _ _ => highK hg
    d := fun _ _ => highD hg hf
    projected := fun hp => projected hs hp.1
  }⟩

end

end HarmonicTransfer.Bore.Sound

namespace HarmonicTransfer.Bore

open Analysis.AsymptoticField

public theorem makePlatform :
    WStep (PhysicalExtension.Laws MetersLaw) (Platform : PlatformLaw) := by
  filter_upwards with p
  intros
  let := Sound.platform
  have : Sound.Aligned := Sound.platform_ok
  exact ⟨Sound.platform, Sound.platform_law⟩

end HarmonicTransfer.Bore

/-! ## Bore transit for the full construction -/

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

open scoped FastPack

section

wvariable FarApart Cap.Engraved Cap.PlateMatch

@[expose] public def translation := slide (2 * Rectification.basic)

private def plan : Design where
  n := Ex.cap
  late := by
    have : (100000 : ℝ) ≤ (Ex.cap : ℝ) := by
      unfold Ex.cap
      push_cast
      separate
    exact_mod_cast this
  crown := Cap.Ornament.crown
  slip := Cap.PlateMode.slip
  v := Cap.PlateMode.v
  match_slip := Cap.PlateMatch.slip
  plate_jet := Cap.PlateMatch.jet
  pedestal := 2 * Rectification.basic
  norm_pedestal := by rw [norm_mul, norm_ofNat_col, one_mul]; exact Rectification.norm_basic

private theorem gap_match {s} (hs : s ∈ slow) :
    Backdrop.gap (emissionTimescale * s) = (plan.gap s : 𝓒) := by
  have e : star (Backdrop.gap (emissionTimescale * s)) = Backdrop.gap (emissionTimescale * s) := by
    rw [← TrigonometricField.star_apply, Backdrop.gap_real]
  apply cext
  · rw [cre_ofReal, Cap.Engraved.gap s hs, Design.gap, wind]
    dsimp [plan]
    ring
  · rw [cim_ofReal]; exact star_eq_iff.mp e

private theorem shade_match {p : BX} (hp : p ∈ region) :
    Rectification.depth (emissionTimescale * p.1, p.2 2) = (plan.shade p : 𝓒) := by
  have ht : emissionTimescale * p.1 ∈ timeTile.dom := hp.1
  have h : (emissionTimescale * p.1, p.2 2) ∈ slab.dom := ⟨ht, trivial⟩
  rw [Rectification.depth, TrigonometricField.mul_apply,
    TrigonometricField.fst_apply _ h, Rectification.fraction,
    Rectification.plate_cut.apply h, TrigonometricField.mul_apply]
  dsimp only
  rw [Time.ramp_apply _ ht, TrigonometricField.sub_apply,
    TrigonometricField.one_apply, TrigonometricField.smul_apply,
    gap_match hp.1, Algebra.smul_def, Design.shade, Design.notch,
    div_eq_inv_mul, map_mul, map_mul, map_sub, map_one, map_mul]
  rfl

private theorem bias_match {p : BX} (hp : p ∈ region) :
    emissionTimescale * U - 2 * cre
      (Rectification.keel (emissionTimescale * p.1, p.2 2)) = plan.bias p := by
  have ht : emissionTimescale * p.1 ∈ timeTile.dom := hp.1
  have h : (emissionTimescale * p.1, p.2 2) ∈ slab.dom := ⟨ht, trivial⟩
  rw [Rectification.keel, TrigonometricField.add_apply, TrigonometricField.fst_apply _ h]
  dsimp only
  simp only [TrigonometricField.smul_apply,
    TrigonometricField.mul_apply, TrigonometricField.pow_apply]
  simp only [Algebra.smul_def]
  rw [Time.alpha_apply ht, gap_match hp.1, shade_match hp]
  simp only [← map_pow, ← map_mul, ← map_add, cre_ofReal]
  unfold Design.bias power
  ring

private theorem features : Features plan.back plan.film := by
  constructor
  · intro p hp
    rw [Cap.Engraved.realize _ hp.1 _ hp.2,
      Time.alpha_apply (show emissionTimescale * p.1 ∈ timeTile.dom from hp.1),
      cre_ofReal, bias_match hp]
    rfl
  · intro p hp
    change _ = _ • _ • strand (Vel Cap.plateCarrier) Label.plate (emissionTimescale * p.1, p.2)
    rw [shade_match hp, cre_ofReal,
      Cap.PlateMatch.realize (emissionTimescale * p.1) hp.1 _ hp.2, freq, Label.ω_plate]
    rw [smul_smul (wave _), ← wave_add,
      show emissionTimescale * (2 * kd) * p.1 + -(2 * kd) *
        (emissionTimescale * p.1) = 0 by ring, wave_zero, one_smul]
    rfl

end

wvariable Cap.Engraved Cap.PlateMatch PlatformLaw PhysicalExtension.Laws FarApart

/-- Rectified spectrum gives shelter in the bore. -/
public theorem transit
    {q : Cap.Goal} {g : Skt} (hg : Rectification.Spectral q g) :
    Sheltered (2 * Ex.cap) (raw g)
      (cap Cap.Ornament.crown) (averaged Cap.Ornament.crown)
      translation (quiet q) := by
  have : Sound.Aligned := Sound.aligned
  obtain ⟨c⟩ := Sound.scene hg features
  exact c.sheltered

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
