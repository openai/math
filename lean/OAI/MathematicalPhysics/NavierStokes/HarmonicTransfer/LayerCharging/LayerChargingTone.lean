module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Stride
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack
variable [Scale] [Params] [FarApart]

-- All our uses can assume full scale separation and geometric hypotheses.

section

section

omit [FarApart]

theorem freq_zero : freq 0 = 0 := by simp [freq]

theorem freq_add (i j) : freq (i + j) = freq i + freq j := by simp [freq, add_div]

theorem norm_freq (i) : ‖freq i‖ ≤ ‖K / Slot.rStar‖ := by
  rw [freq]
  trop [Label.norm_ω_le i]

theorem rate_cost : ‖Om / Slot.rStar‖ ≤ ‖K / Slot.rStar‖ := by trop []

theorem carrier_gap {i} (hi : ¬Label.low i) : ‖Om / Slot.rStar‖ < ‖freq i‖ := by
  rw [freq]
  trop [Label.le_norm_ω hi]

end

def ifreq (i : Label) : 𝓒 := cI * freq i

omit [FarApart] in
theorem norm_ifreq (i) : ‖ifreq i‖ = ‖freq i‖ := by simp [ifreq]

private def phase (i : Label) : EchoPt →L[𝓡] 𝓡 := -(freq i • ContinuousLinearMap.snd ..)

omit [FarApart] in
private theorem phase_low (i) {v : EchoPt} (hv : ‖v.2‖ ≤ ‖K / Slot.rStar‖⁻¹) :
    ‖phase i v‖ ≤ 1 := by
  change ‖-(freq i * v.2)‖ ≤ 1
  trop [hv, norm_freq i]

theorem drum_cap_alpha {v} (hv : v ∈ drum.cap) : ‖v.2‖ ≤ ‖K / Slot.rStar‖⁻¹ :=
  le_trans (show ‖v.2‖ ≤ scalePowerNorm (-10) from hv.2) (by trop [])

private theorem phase_ok (i) : drum.PhaseOK (phase i) :=
  fun _ hv => phase_low _ (drum_cap_alpha hv)

private theorem unspin_eq (i) : unspin i = TrigonometricField.plane (phase i) := by
  unfold unspin TrigonometricField.plane
  rfl

theorem unspin_apply (i) {p} (hp : p ∈ drum.dom) :
    unspin i p = wave (-(freq i * p.2)) := by
  rw [unspin_eq, TrigonometricField.plane_apply (phase_ok _) hp]
  rfl

theorem unspin_zero : unspin 0 = 1 :=
  TrigonometricField.ext (fun _ hp => by simp [unspin_apply _ hp, freq_zero])

theorem unspin_add (i j) : unspin (i + j) = unspin i * unspin j :=
  TrigonometricField.ext (fun _ hp => by
    rw [TrigonometricField.mul_apply, unspin_apply _ hp, unspin_apply _ hp, unspin_apply _ hp,
      freq_add, add_mul, neg_add, wave_add])

theorem norm_unspin_mul (i) (u : TrigonometricField drum) (p) :
    ‖(unspin i * u) p‖ = ‖u p‖ := by
  rw [unspin_eq, ← TrigonometricField.modulate_eq,
    TrigonometricField.norm_modulate_apply (phase_ok _)]

theorem pd_unspin_mul (i) (u : TrigonometricField drum) (v : EchoPt) :
    TrigonometricField.pd v (unspin i * u) = unspin i *
      (TrigonometricField.pd v u - (ifreq i * v.2) • u) := by
  have e : cI * phase i v = -(ifreq i * v.2) := by
    rw [show phase i v = -(freq i * v.2) by rfl, map_neg, map_mul, mul_neg, ← mul_assoc]
    rfl
  rw [unspin_eq, ← TrigonometricField.modulate_eq, ← TrigonometricField.modulate_eq,
    TrigonometricField.pd_modulate (phase_ok _), e, neg_smul, ← sub_eq_add_neg]

theorem unspin_mul_pd (i) (u : TrigonometricField drum) (v : EchoPt) :
    unspin i * TrigonometricField.pd v u =
    TrigonometricField.pd v (unspin i * u) + (ifreq i * v.2) • (unspin i * u) := by
  rw [pd_unspin_mul, mul_sub, mul_smul_comm, sub_add_cancel]

theorem unspin_jet (i) {p} (hp : p ∈ drum.dom) {S : Set EchoPt}
    (h : ∀ v ∈ S, ‖v.2‖ ≤ ‖K / Slot.rStar‖⁻¹) : JetBound S (unspin i) p 1 :=
  ((cjet_wave _).comp_linear (phase i) (fun v hv => phase_low _ (h v hv))).congr
    (Eventually.mono (drum.isOpen.mem_nhds hp) (fun _ hx => unspin_apply i hx))

theorem remove_unspin (i) {p} (hp : p ∈ drum.dom) {S : Set EchoPt}
    (h : ∀ v ∈ S, ‖v.2‖ ≤ ‖K / Slot.rStar‖⁻¹)
    {u} {A : ℝ} (hj : JetBound S (fun p => unspin i p * u p) p A) :
    JetBound S u p A := by
  have h := (unspin_jet (-i) hp h).mul hj
  rw [one_mul] at h
  refine h.congr (Eventually.of_forall (fun _ => ?_))
  dsimp only
  rw [← mul_assoc, ← TrigonometricField.mul_apply, ← unspin_add, neg_add_cancel, unspin_zero,
    TrigonometricField.one_apply, one_mul]

/-!
## Coefficient legality
-/

theorem cycle_mem (a : 𝓡) (p : EchoPt) : p + (0, a) ∈ drum.dom ↔ p ∈ drum.dom := by
  change (p.1 + 0 ∈ plain.dom ∧ True) ↔ _
  rw [add_zero]
  rfl

omit [Params] [FarApart] in
theorem move_alpha (p : EchoPt) (s : 𝓡) : p + s • alphaDir = (p.1, p.2 + s) := by
  apply Prod.ext <;> simp [alphaDir]

namespace Dial
variable (d : Dial)

section

omit [FarApart]

theorem qRate_pos : 0 < d.qRate := zero_lt_one.trans_le d.one_le_qRate

theorem rate_pos (q α) : 0 < d.rate q α := zero_lt_one.trans_le (d.one_le_rate q α)

theorem q_radius : qBand.radius ≤ d.qRate⁻¹ :=
  (le_inv_comm₀ qBand.radius_pos d.qRate_pos).mpr (d.qRate_le.trans Bc_le_inv_q)

end

theorem rate_radius (q α) : scalePowerNorm (-10) ≤ (d.rate q α)⁻¹ :=
  le_trans (by trop []) (inv_anti₀ (d.rate_pos q α) ((d.rate_le q α).trans rate_cost))

theorem qDir_ok : drum.RateOK qDir (fun _ => d.qRate) :=
  (q_ok d.one_le_qRate).left

theorem alpha_ok : drum.RateOK alphaDir (fun p => d.rate p.1.2 p.2) where
  pos _ _ := d.rate_pos ..
  step p hp := by
    obtain ⟨s, hs⟩ := exists_norm_col_eq (inv_pos.mpr (d.rate_pos p.1.2 p.2))
    refine ⟨_, hs, fun t ht => ?_⟩
    rw [move_alpha]
    refine ⟨⟨hp.1, trivial⟩, (d.rate_eq ?_ ?_).le⟩
    · simpa using (inv_pos.mpr d.qRate_pos).le
    · rw [add_sub_cancel_left, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_mono ht.1 ht.2).trans_eq norm_one)).trans_eq hs
  stable p _ w hw t ht := by
    refine (d.rate_eq ?_ ?_).le
    · rw [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
      exact le_trans (um_mul_left ht.le hw.1.2) d.q_radius
    · rw [Prod.snd_add, add_sub_cancel_left]
      exact le_trans (um_mul_left ht.le hw.2) (d.rate_radius ..)

end Dial

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] {slow : Bool} {d : Dial}

namespace Tone
variable {i j : Label} {u v : TrigonometricField drum}

theorem zero : Tone slow d i 0 :=
  ⟨.zero, .zero, fun _ => rfl, by rw [mul_zero]; exact .zero,
    fun _ h => (h rfl).elim⟩

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem mul (hu : Tone slow d i u) (hv : Tone slow d j v) :
    Tone slow d (i + j) (u * v) where
  toSilk := hu.toSilk.mul hv.toSilk
  q := hu.q.mul hv.q
  cyclic := hu.cyclic.mul hv.cyclic
  alpha := by rw [unspin_add, mul_mul_mul_comm]; exact hu.alpha.mul hv.alpha
  license hp h := by
    rw [TrigonometricField.mul_apply] at h
    exact add_mem (hu.license hp (left_ne_zero_of_mul h)) (hv.license hp (right_ne_zero_of_mul h))

theorem smul (hu : Tone slow d i u) (c : 𝓒) : Tone slow d i (c • u) where
  toSilk := hu.toSilk.smul c
  q := hu.q.smul c
  cyclic x := by rw [TrigonometricField.smul_apply, TrigonometricField.smul_apply, hu.cyclic x]
  alpha := by rw [mul_smul_comm]; exact hu.alpha.smul c
  license hp h := hu.license hp (fun he => h (by rw [TrigonometricField.smul_apply, he, smul_zero]))

theorem vanishes (hu : Tone slow d i u) {p} (hp : p ∈ drum.dom)
    (hi : i ∉ d.license p.1.2 p.2) : u p = 0 :=
  not_ne_iff.mp (fun h => hi (hu.license hp h))

theorem add (hu : Tone slow d i u) (hv : Tone slow d i v) :
    Tone slow d i (u + v) where
  toSilk := hu.toSilk.add hv.toSilk
  q := hu.q.add hv.q
  cyclic := hu.cyclic.add hv.cyclic
  alpha := by rw [mul_add]; exact hu.alpha.add hv.alpha
  license hp h := by
    by_contra hi
    exact h (by rw [TrigonometricField.add_apply, hu.vanishes hp hi, hv.vanishes hp hi, zero_add])

theorem neg (hu : Tone slow d i u) : Tone slow d i (-u) := by
  simpa using hu.smul (-1)

theorem sub (hu : Tone slow d i u) (hv : Tone slow d i v) : Tone slow d i (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem relax (hu : Tone slow d i u) : Tone false d i u :=
  ⟨hu.toSilk.relax, hu.q, hu.cyclic, hu.alpha, hu.license⟩

theorem vanishes_near (hu : Tone slow d i u) {p} (hp : p ∈ drum.dom)
    (hi : i ∉ d.license p.1.2 p.2) : u =ᶠ[𝓝 p] fun _ => 0 := by
  have h : IsClosed {p : EchoPt | i ∈ d.license p.1.2 p.2} :=
    (d.license_closed i).preimage (continuous_fst.snd.prodMk continuous_snd)
  filter_upwards [drum.isOpen.mem_nhds hp, h.isOpen_compl.mem_nhds hi] with p hp hi
  exact hu.vanishes hp hi

end

end Tone

theorem Tone.pd {i u} (hu : Tone slow d i u) (v : EchoPt) :
    Tone slow d i (TrigonometricField.pd v u) := by
  refine ⟨hu.toSilk.pd _, hu.q.pd d.qDir_ok _, periodic_pd (cycle_mem _) hu.cyclic _, ?_,
    fun hp h => ?_⟩
  · rw [unspin_mul_pd]
    exact (hu.alpha.pd d.alpha_ok _).add (hu.alpha.smul _)
  · by_contra hi
    exact h (TrigonometricField.pd_germ_zero hp (hu.vanishes_near hp hi) v)

theorem isClosed_tone (i) : IsClosed {u | Tone slow d i u} := by
  rw [isClosed_iff_frequently]
  simp only [mem_ofPred_eq]
  intro u h
  refine ⟨isClosed_iff_frequently.mp isClosed_silk u (h.mono fun _ hv => hv.toSilk),
    isClosed_iff_frequently.mp (TrigonometricField.isClosed_rate d.qDir_ok) u
      (h.mono fun _ hv => hv.q),
    isClosed_iff_frequently.mp (isClosed_periodic _) u (h.mono fun _ hv => hv.cyclic), ?_, ?_⟩
  · exact isClosed_iff_frequently.mp ((TrigonometricField.isClosed_rate d.alpha_ok).preimage
      (continuous_const.mul continuous_id)) u (h.mono fun _ hv => hv.alpha)
  · intro p hp hu
    by_contra hi
    exact hu (isClosed_iff_frequently.mp
      (isClosed_eq (TrigonometricField.continuous_apply p) continuous_const) u
      (h.mono fun _ hv => hv.vanishes hp hi))

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Tone.mul₀ {i a u} (ha : Tone slow d 0 a) (hu : Tone slow d i u) :
    Tone slow d i (a * u) := by
  simpa only [zero_add] using ha.mul hu

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Clear.fst {f} (hf : Clear slow d.qRate f) : Tone slow d 0 (TrigonometricField.fst f) where
  period := periodic_of_mem ez_mem_iff (fun p hp => by
    rw [TrigonometricField.fst_apply _ ((ez_mem_iff _).mpr hp), TrigonometricField.fst_apply _ hp]
    exact hf.period _)
  time := hf.time.fst
  space := hf.space.fst
  q := hf.q.fst
  cyclic := periodic_of_mem (cycle_mem _) (fun _ hp => by
    rw [TrigonometricField.fst_apply _ ((cycle_mem _ _).mpr hp),
      TrigonometricField.fst_apply _ hp, Prod.fst_add, add_zero])
  alpha := by
    rw [unspin_zero, one_mul]
    apply TrigonometricField.Rate.of_pd_eq_zero (fun _ _ => (d.rate_pos ..).le)
    exact TrigonometricField.pd_fst_eq_zero _ rfl
  license _ _ := zero_mem _

/-!
## Mixed jets at angle-envelope rates
-/

variable {A : ℝ}

namespace Dial

theorem cap_sub (d : Dial) {p} (hp : p ∈ drum.dom) :
    drum.cap ⊆ d.cap slow p :=
  fun _ hv => ⟨plain_cap_sub hp.1 d.one_le_qRate d.qRate_le hv.1,
    le_trans hv.2 (d.rate_radius ..)⟩

end Dial

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] in
theorem unspin_rate (i) {ρ} (h : ∀ p ∈ drum.dom, 0 ≤ ρ p) {v : EchoPt} (hv : v.2 = 0) :
    TrigonometricField.Rate v ρ (unspin i) := by
  rw [unspin_eq]
  exact ⟨1, fun p hp => TrigonometricField.rateAt_plane (phase_ok i) (by
    change ‖-(freq i * v.2)‖ ≤ _
    rw [hv, mul_zero, neg_zero, norm_zero]
    exact h p hp) _⟩

theorem unspin_silk (i) : Silk slow (unspin i) where
  period := periodic_of_mem ez_mem_iff (fun p hp => by
    rw [unspin_apply _ ((ez_mem_iff _).mpr hp), unspin_apply _ hp,
      Frame.ez_prod, Prod.snd_add, add_zero])
  time := unspin_rate i (fun p hp => (tempo_ok.pos p hp).le) rfl
  space := unspin_rate i (fun p hp => (space_ok.pos p hp).le) rfl

/-- Mixed jet bound from amplitude in an interior rate neighborhood.
See `Clear.jet` for plain counterpart. -/
theorem Tone.jet {i u} (hu : Tone slow d i u) {p} (hp : p ∈ drum.dom)
    (h : ∀ x ∈ plain.dom, plainNear slow d.qRate p.1 x → ∀ α,
      ‖α - p.2‖ < (d.rate p.1.2 p.2)⁻¹ → ‖u (x, α)‖ ≤ A) :
    JetBound (d.cap slow p) (unspin i * u : TrigonometricField drum) p A := by
  let f := unspin i * u
  have hs : Silk slow f := (unspin_silk i).mul hu.toSilk
  have hq : TrigonometricField.Rate qDir (fun _ => d.qRate) f :=
    (unspin_rate i (fun _ _ => d.qRate_pos.le) rfl).mul hu.q
  have j : SafeBox f ({x | plainNear slow d.qRate p.1 x} ×ˢ {α | ‖α - p.2‖ < (d.rate p.1.2 p.2)⁻¹})
      (d.cap slow p) := by
    refine safe_rate d.alpha_ok hu.alpha (fun _ h l => d.rate_eq h.2.le l.le) ?_
    intro vs α ha
    exact ((hs.pds vs).slice ha).safe_plain d.one_le_qRate
      ((hq.pds d.qDir_ok vs).slice ha) hp.1
  refine j.jet ?_ hp ⟨plainNear_self hp.1 d.one_le_qRate, by simp [d.rate_pos]⟩
  intro q k n
  rw [show f = unspin i * u from rfl, norm_unspin_mul]
  exact h _ k.1 n.1 _ n.2

theorem Tone.norm_jet {i u} (hu : Tone slow d i u) {p} (hp : p ∈ drum.dom) :
    JetBound (d.cap slow p) (unspin i * u : TrigonometricField drum) p ‖u‖ :=
  hu.jet hp (fun _ _ _ _ _ => TrigonometricField.norm_apply_le ..)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Dial.raw_jet {i} {u : TrigonometricField drum} {p} (hp : p ∈ drum.dom)
    (hj : JetBound (d.cap slow p) (unspin i * u : TrigonometricField drum) p A) :
    JetBound (plainCap slow d.qRate p.1 ×ˢ {v | ‖v‖ ≤ ‖K / Slot.rStar‖⁻¹}) u p A := by
  refine remove_unspin i hp (fun _ hv => hv.2) (hj.mono_set (fun _ hv => ?_))
  exact ⟨hv.1, le_trans hv.2 (inv_anti₀ (d.rate_pos ..) ((d.rate_le ..).trans rate_cost))⟩

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Tone.unspin_eq_of_bare {i u} (hu : Tone slow d i u) (hb : d.Bare) :
    unspin i * u = u := by
  by_cases h : i = 0
  · rw [h, unspin_zero, one_mul]
  exact TrigonometricField.ext (fun p hp => by
    rw [TrigonometricField.mul_apply, hu.vanishes hp (fun hi => h (hb.only hi)), mul_zero])

theorem Dial.alpha_cap {p} (hp : p ∈ drum.dom)
    {s : 𝓡} (hs : ‖s‖ ≤ (d.rate p.1.2 p.2)⁻¹) :
    s • alphaDir ∈ d.cap slow p := by
  rw [alphaDir, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact ⟨(d.cap_sub (slow := slow) hp drum.zero_mem_cap).1, hs⟩

theorem tone_of_jet {i} {u : TrigonometricField drum}
    (hp : Function.Periodic u Frame.ez)
    (hc : Function.Periodic u (0, d.period))
    (hl : ∀ p ∈ drum.dom, u p ≠ 0 → i ∈ d.license p.1.2 p.2)
    (hj : ∀ p ∈ drum.dom, JetBound (d.cap slow p) (unspin i * u : TrigonometricField drum) p A) :
    Tone slow d i u := by
  have hor (p) (hm : p ∈ drum.dom) (r) (v : PlainPt)
      (hr : 0 < r)
      (hv : ∀ s : 𝓡, ‖s‖ ≤ r⁻¹ → s • v ∈ plainCap slow d.qRate p.1) :
      TrigonometricField.RateAt (v, 0) r u p A := by
    refine TrigonometricField.rateAt_of_jet hm hr (Dial.raw_jet hm (hj p hm)) (fun s hs => ?_)
    rw [Prod.smul_mk, smul_zero]
    exact ⟨hv s hs, drum_cap_alpha (v := 0) drum.zero_mem_cap⟩
  refine ⟨⟨hp, ⟨A, fun p hm => ?_⟩, ⟨A, fun p hm => ?_⟩⟩, ⟨A, fun p hm => ?_⟩, hc,
    ⟨A, fun p hm => ?_⟩, fun hm => hl _ hm⟩
  · exact hor p hm _ _ (tempo_ok.pos p hm) (fun _ => plainCap_time hm.1 d.one_le_qRate)
  · exact hor p hm _ _ (space_ok.pos p hm) (fun _ => plainCap_space hm.1 d.one_le_qRate)
  · exact hor p hm _ _ d.qRate_pos (fun _ => plainCap_q hm.1)
  · exact TrigonometricField.rateAt_of_jet hm (d.rate_pos ..)
      (hj p hm) (fun _ hs => Dial.alpha_cap hm hs)

/-- Constructing a legal field from the demodulated jet bound. -/
theorem build_drum {i} {u : EchoPt → 𝓒} (hu : RegularOn u drum.dom)
    (hp : ∀ p ∈ drum.dom, u (p + Frame.ez) = u p)
    (hc : ∀ p ∈ drum.dom, u (p + (0, d.period)) = u p)
    (hl : ∀ p ∈ drum.dom, u p ≠ 0 → i ∈ d.license p.1.2 p.2)
    (hj : ∀ p ∈ drum.dom, JetBound (d.cap slow p) (fun x => unspin i x * u x) p A) :
    drum.Fits u ∧ Tone slow d i (TrigonometricField.build drum u) := by
  have hf : drum.Fits u :=
    ⟨hu, A, fun p hm => remove_unspin i hm (fun _ => drum_cap_alpha)
      ((hj p hm).mono_set (d.cap_sub hm))⟩
  refine ⟨hf, tone_of_jet (A := A) ?_ ?_ ?_ ?_⟩
  · refine periodic_of_mem ez_mem_iff (fun p hm => ?_)
    rw [TrigonometricField.build_apply hf ((ez_mem_iff _).mpr hm),
      TrigonometricField.build_apply hf hm, hp p hm]
  · refine periodic_of_mem (cycle_mem _) (fun p hm => ?_)
    rw [TrigonometricField.build_apply hf ((cycle_mem _ _).mpr hm),
      TrigonometricField.build_apply hf hm, hc p hm]
  · intro p hm
    rw [TrigonometricField.build_apply hf hm]
    exact hl p hm
  · intro p hm
    refine (hj p hm).congr (Eventually.mono (drum.isOpen.mem_nhds hm) (fun x hx => ?_))
    exact congrArg (unspin i x * ·) (TrigonometricField.build_apply hf hx)

end


theorem call_def (f : Plain) : call f = Pack.single 0 (TrigonometricField.fst f) := by
  rw [call, sealImpl_eq, ContinuousLinearMap.comp_apply, Pack.singleL_apply]

theorem echo_mem {x} (hx : x ∈ plain.dom) (α : 𝓡) : (x, α) ∈ drum.dom := ⟨hx, trivial⟩

theorem call_apply (f : Plain) {p} (hp : p ∈ drum.dom) :
    Packet.ev p (call f) = Pack.embed (f p.1) := by
  rw [call_def, Packet.ev_single, TrigonometricField.fst_apply _ hp, Pack.embed_eq]

theorem call_zero_apply (f : Plain) {x} (hx : x ∈ plain.dom) (α : 𝓡) :
    call f 0 (x, α) = f x := by
  rw [call_def, Pack.single_self, TrigonometricField.fst_apply _ (echo_mem hx _)]

theorem call_ne_zero (f : Plain) {i} (hi : i ≠ 0) : call f i = 0 := by
  rw [call_def, Pack.single_of_ne hi]

theorem call_one : call 1 = 1 := by
  rw [call_def, TrigonometricField.fst, TrigonometricField.pull_one, Pack.single_zero_one]

theorem call_mul (f g : Plain) : call (f * g) = call f * call g := by
  rw [call_def, call_def, call_def, Pack.single_mul_single,
    add_zero, TrigonometricField.fst, TrigonometricField.pull_mul]

theorem norm_call (f : Plain) : ‖call f‖ = ‖f‖ := by
  rw [call_def, Pack.norm_single, TrigonometricField.norm_fst]

theorem pd_call (v : EchoPt) (f : Plain) :
    Packet.pd v (call f) = call (TrigonometricField.pd v.1 f) := by
  rw [call_def, call_def, Packet.pd_single, TrigonometricField.pd_fst]

theorem dt_call (f : Plain) : Packet.dt (call f) = call (TrigonometricField.dt f) := pd_call ..

theorem dz_call (f : Plain) : Packet.dz (call f) = call (TrigonometricField.dz f) := pd_call ..

theorem pd_alphaDir_call (f : Plain) : Packet.pd alphaDir (call f) = 0 := by
  rw [pd_call, show alphaDir.1 = 0 by rfl, TrigonometricField.pd_zero_dir, map_zero]

theorem pd_qDir_call (f : Plain) : Packet.pd qDir (call f) = call (dqP f) := pd_call ..

section
variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room]

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem strideE_apply (f : Echo) (i) : strideE f i = stride (f i) := by
  rw [strideE, sealImpl_eq, Pack.map_apply]

theorem strideE_eq (f : Echo) : strideE f = call invG * Packet.dz f := by
  have h : TrigonometricField.fst invG = (invG : TrigonometricField drum) :=
    TrigonometricField.ext (fun p hp => by
    rw [TrigonometricField.fst_apply _ hp, invG_apply hp, invG_apply hp.1]
    rfl)
  apply Pack.ext
  intro i
  rw [strideE_apply, stride_apply, call_def, Pack.single_mul_apply, sub_zero, h]
  rfl

theorem strideE_call (f : Plain) : strideE (call f) = call (stride f) := by
  rw [strideE_eq, stride_apply, dz_call, call_mul]

theorem strideE_mul (f g : Echo) :
    strideE (f * g) = strideE f * g + f * strideE g := by
  rw [strideE_eq, strideE_eq, strideE_eq, Packet.dz, Packet.pd_mul,
    mul_add, ← mul_assoc, mul_left_comm (call invG) f]

end

variable {d : Dial} {f g : Echo} {x : PlainPt} {A B : ℝ}

namespace Dial.At

theorem nonneg (ha : d.At f x A) : 0 ≤ A := by
  have h := ha.bound 0 0
  rw [LWeight.zero, mul_one] at h
  exact (norm_nonneg _).trans h

theorem mono (ha : d.At f x A) (h : A ≤ B) : d.At f x B :=
  ⟨ha.mem, fun i α => (ha.bound i α).trans (mul_le_mul_of_nonneg_right h (LWeight.nonneg ..))⟩

theorem val (ha : d.At f x A) (i α) : ‖f i (x, α)‖ ≤ A :=
  (ha.bound i α).trans (mul_le_of_le_one_right ha.nonneg (LWeight.le ..))

theorem ev (ha : d.At f x A) (α) : ‖Packet.ev (x, α) f‖ ≤ A :=
  Pack.norm_le (fun i => ha.val i α)

theorem single_zero {u : TrigonometricField drum} (hx : x ∈ plain.dom)
    (h : ∀ α, ‖u (x, α)‖ ≤ A) : d.At (Pack.single 0 u) x A := by
  refine ⟨hx, fun i α => ?_⟩
  by_cases hi : i = 0
  · rw [hi, Pack.single_self, LWeight.zero, mul_one]; exact h α
  rw [Pack.single_of_ne hi, TrigonometricField.zero_apply, norm_zero]
  exact mul_nonneg ((norm_nonneg _).trans (h α)) (LWeight.nonneg ..)

theorem zero (hx : x ∈ plain.dom) : d.At 0 x 0 :=
  ⟨hx, fun _ _ => by rw [Pack.zero_apply, TrigonometricField.zero_apply, norm_zero, zero_mul]⟩

theorem one (hx : x ∈ plain.dom) : d.At 1 x 1 := by
  rw [← Pack.single_zero_one]
  exact single_zero hx (fun _ => by rw [TrigonometricField.one_apply, norm_one])

theorem neg (ha : d.At f x A) : d.At (-f) x A :=
  ⟨ha.mem, fun i α => by rw [Pack.neg_apply,
    TrigonometricField.neg_apply, norm_neg]; exact ha.bound i α⟩

theorem add (ha : d.At f x A) (hb : d.At g x A) : d.At (f + g) x A := by
  refine ⟨ha.mem, fun i α => ?_⟩
  rw [Pack.add_apply, TrigonometricField.add_apply]
  exact um_add (ha.bound i α) (hb.bound i α)

theorem sub (ha : d.At f x A) (hb : d.At g x A) : d.At (f - g) x A := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem add_max (ha : d.At f x A) (hb : d.At g x B) : d.At (f + g) x (max A B) :=
  (ha.mono (le_max_left ..)).add (hb.mono (le_max_right ..))

theorem sub_max (ha : d.At f x A) (hb : d.At g x B) : d.At (f - g) x (max A B) :=
  (ha.mono (le_max_left ..)).sub (hb.mono (le_max_right ..))

theorem mul (ha : d.At f x A) (hb : d.At g x B) : d.At (f * g) x (A * B) := by
  refine ⟨ha.mem, fun i α => Packet.norm_mul_at_le ?_⟩
  rintro j k rfl
  refine (norm_mul_le_of_le (ha.bound j α) (hb.bound k α)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (LWeight.mul ..) (mul_nonneg ha.nonneg hb.nonneg)

theorem pow (ha : d.At f x A) (n : ℕ) : d.At (f ^ n) x (A ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one ha.mem
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul ha

theorem smul (ha : d.At f x A) (r : 𝓡) : d.At (r • f) x (‖r‖ * A) := by
  refine ⟨ha.mem, fun i α => ?_⟩
  rw [Pack.smul_apply, TrigonometricField.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha.bound i α) (norm_nonneg _)

theorem call {f : Plain} (hx : x ∈ plain.dom) (h : ‖f x‖ ≤ A) :
    d.At (call f) x A := by
  rw [call_def]
  exact single_zero hx (fun α => by rw [TrigonometricField.fst_apply _ (echo_mem hx α)]; exact h)

end Dial.At

theorem Dial.isClosed_at (d : Dial) (x) (A) : IsClosed {f | d.At f x A} := by
  rw [isClosed_iff_frequently]
  simp only [mem_ofPred_eq]
  intro f hf
  obtain ⟨_, hg⟩ := hf.exists
  refine ⟨hg.mem, fun i α => ?_⟩
  have hc : Continuous fun f : Echo => ‖f i (x, α)‖ :=
    ((TrigonometricField.continuous_apply _).comp (Pack.continuous_apply _)).norm
  exact le_of_tendsto_of_frequently hc.continuousAt (hf.mono (fun _ h => h.bound i α))

theorem Dial.norm_le (d : Dial) (h : ∀ x ∈ plain.dom, d.At f x A) : ‖f‖ ≤ A :=
  Packet.norm_le (fun i p hp => (h _ hp.1).val i p.2)

/-! ## Algebra and closure -/

variable [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] {slow : Bool}

theorem Tone.single₀ {u} (hu : Tone slow d 0 u) (hr : star u = u) :
    ClearAux slow d (Pack.single 0 u) := by
  refine ⟨fun i => ?_, by rw [Pack.star_single, neg_zero, hr]⟩
  by_cases h : i = 0
  · rw [h, Pack.single_self]; exact hu
  rw [Pack.single_of_ne h]
  exact .zero

theorem Clear.call {f} (hf : Clear slow d.qRate f) : ClearEcho slow d (call f) := by
  constructor
  · rw [call_def]
    exact hf.fst.single₀ (by rw [TrigonometricField.fst, ← TrigonometricField.pull_star, hf.real])
  · intro x hx _ i α β
    by_cases h : i = 0
    · rw [h, call_zero_apply _ hx, call_zero_apply _ hx]
    rw [call_ne_zero _ h, TrigonometricField.zero_apply, TrigonometricField.zero_apply]

theorem ClearAux.zero : ClearAux slow d (0 : Echo) :=
  ⟨fun _ => .zero, star_zero _⟩

theorem ClearAux.one : ClearAux slow d (1 : Echo) := by
  rw [← call_one]
  exact (Clear.one d.one_le_qRate).call.toClearAux

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem ClearAux.neg (hf : ClearAux slow d f) : ClearAux slow d (-f) :=
  ⟨fun i => (hf.tone i).neg, by rw [star_neg, hf.real]⟩

theorem ClearAux.add (hf : ClearAux slow d f) (hg : ClearAux slow d g) :
    ClearAux slow d (f + g) :=
  ⟨fun i => (hf.tone i).add (hg.tone i), by rw [star_add, hf.real, hg.real]⟩

theorem ClearAux.sub (hf : ClearAux slow d f) (hg : ClearAux slow d g) :
    ClearAux slow d (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

end

theorem ClearAux.mul (hf : ClearAux slow d f) (hg : ClearAux slow d g) :
    ClearAux slow d (f * g) := by
  refine ⟨fun i => ?_, by rw [star_mul', hf.real, hg.real]⟩
  apply Pack.mul_apply_mem Tone.zero (fun _ _ => Tone.add) (isClosed_tone i)
  rintro j k rfl
  exact (hf.tone j).mul (hg.tone k)

theorem ClearAux.pow (hf : ClearAux slow d f) (n : ℕ) : ClearAux slow d (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ClearAux.smul (hf : ClearAux slow d f) (c : 𝓡) : ClearAux slow d (c • f) :=
  ⟨fun i => by simpa using (hf.tone i).smul c, by simp [hf.real]⟩

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ClearAux.relax (hf : ClearAux slow d f) : ClearAux false d f :=
  ⟨fun i => (hf.tone i).relax, hf.real⟩

theorem isClosed_clearAux : IsClosed {f : Echo | ClearAux slow d f} := by
  rw [isClosed_iff_frequently]
  simp only [mem_ofPred_eq]
  intro f h
  exact ⟨fun i => isClosed_iff_frequently.mp
      ((isClosed_tone i).preimage (Pack.continuous_apply i)) f (h.mono fun _ hg => hg.tone i),
    isClosed_iff_frequently.mp (isClosed_eq continuous_star continuous_id) f
      (h.mono fun _ hg => hg.real)⟩

theorem ClearAux.pd (hf : ClearAux slow d f) (v) : ClearAux slow d (Packet.pd v f) :=
  ⟨fun i => (hf.tone i).pd v, by rw [← Packet.pd_star, hf.real]⟩

theorem ClearAux.dt (hf : ClearAux slow d f) : ClearAux slow d (Packet.dt f) := hf.pd _

theorem ClearAux.dz (hf : ClearAux slow d f) : ClearAux slow d (Packet.dz f) := hf.pd _

theorem ClearAux.strideE (hf : ClearAux slow d f) : ClearAux slow d (strideE f) := by
  rw [strideE_eq]
  exact (Clear.invG d.one_le_qRate).call.toClearAux.mul hf.dz

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ClearEcho.flat_ev (hf : ClearEcho slow d f) (hx : x ∈ plain.dom)
    (ha : x.2 ∉ d.ang) (α β) : Packet.ev (x, α) f = Packet.ev (x, β) f :=
  Pack.ext (fun i => hf.flat hx ha i α β)

theorem ClearEcho.zero : ClearEcho slow d (0 : Echo) :=
  ⟨.zero, fun _ _ _ _ _ => rfl⟩

theorem ClearEcho.one : ClearEcho slow d (1 : Echo) := by
  rw [← call_one]; exact (Clear.one d.one_le_qRate).call

section

omit [MovingLoop.Wind] [MovingLoop.Room]

theorem ClearEcho.neg (hf : ClearEcho slow d f) : ClearEcho slow d (-f) :=
  ⟨hf.toClearAux.neg, fun hx ha i α β => congrArg Neg.neg (hf.flat hx ha i α β)⟩

theorem ClearEcho.add (hf : ClearEcho slow d f) (hg : ClearEcho slow d g) :
    ClearEcho slow d (f + g) :=
  ⟨hf.toClearAux.add hg.toClearAux, fun hx ha i α β =>
    congrArg₂ (· + ·) (hf.flat hx ha i α β) (hg.flat hx ha i α β)⟩

theorem ClearEcho.sub (hf : ClearEcho slow d f) (hg : ClearEcho slow d g) :
    ClearEcho slow d (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

end

theorem ClearEcho.mul (hf : ClearEcho slow d f) (hg : ClearEcho slow d g) :
    ClearEcho slow d (f * g) := by
  refine ⟨hf.toClearAux.mul hg.toClearAux, ?_⟩
  intro x hx ha i α β
  rw [← Packet.ev_apply, ← Packet.ev_apply (x, β), map_mul, map_mul,
    hf.flat_ev hx ha α β, hg.flat_ev hx ha α β]

theorem ClearEcho.pow (hf : ClearEcho slow d f) (n : ℕ) : ClearEcho slow d (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ClearEcho.smul (hf : ClearEcho slow d f) (c : 𝓡) : ClearEcho slow d (c • f) :=
  ⟨hf.toClearAux.smul c, fun hx ha i α β => congrArg (c • ·) (hf.flat hx ha i α β)⟩

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ClearEcho.relax (hf : ClearEcho slow d f) : ClearEcho false d f :=
  ⟨hf.toClearAux.relax, hf.flat⟩

theorem isClosed_clearEcho : IsClosed {f : Echo | ClearEcho slow d f} := by
  rw [isClosed_iff_frequently]
  simp only [mem_ofPred_eq]
  intro f h
  refine ⟨isClosed_iff_frequently.mp isClosed_clearAux f (h.mono fun _ hg => hg.toClearAux), ?_⟩
  intro x hx ha i α β
  have hc (a) : Continuous (fun g : Echo => g i (x, a)) :=
    (TrigonometricField.continuous_apply _).comp (Pack.continuous_apply _)
  exact isClosed_iff_frequently.mp (isClosed_eq (hc α) (hc β)) f
    (h.mono fun _ hg => hg.flat hx ha i α β)

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ClearEcho.pd_flat (hf : ClearEcho slow d f) (hx : x ∈ plain.dom)
    (ha : x.2 ∉ d.ang) (v : EchoPt) (i α) :
    TrigonometricField.pd v (f i) (x, α) = TrigonometricField.pd v.1
      (TrigonometricField.slice 0 (f i)) x := by
  have h : IsClosed {p : EchoPt | p.1.2 ∈ d.ang} := d.ang_closed.preimage continuous_fst.snd
  have he : (f i) =ᶠ[𝓝 (x, α)]
    (TrigonometricField.fst (TrigonometricField.slice 0 (f i)) : TrigonometricField drum) := by
    filter_upwards [drum.isOpen.mem_nhds (echo_mem hx α), h.isOpen_compl.mem_nhds ha]
      with p hp ha
    rw [TrigonometricField.fst_apply _ hp, TrigonometricField.slice_apply _
      (show 0 ∈ axisTile.dom from trivial) hp.1]
    exact hf.flat hp.1 ha i p.2 0
  have m := echo_mem hx α
  rw [TrigonometricField.pd_congr m m he, TrigonometricField.pd_fst,
    TrigonometricField.fst_apply _ (echo_mem hx α)]

theorem ClearEcho.pd (hf : ClearEcho slow d f) (v) : ClearEcho slow d (Packet.pd v f) :=
  ⟨hf.toClearAux.pd v, fun hx ha i α β =>
    (hf.pd_flat hx ha v i α).trans (hf.pd_flat hx ha v i β).symm⟩

theorem ClearEcho.dt (hf : ClearEcho slow d f) : ClearEcho slow d (Packet.dt f) := hf.pd _

theorem ClearEcho.dz (hf : ClearEcho slow d f) : ClearEcho slow d (Packet.dz f) := hf.pd _

theorem ClearEcho.strideE (hf : ClearEcho slow d f) : ClearEcho slow d (strideE f) := by
  rw [strideE_eq]
  exact (Clear.invG d.one_le_qRate).call.mul hf.dz

/-! ## Mixed and weighted estimates -/

theorem ClearAux.jet (hf : ClearAux slow d f) (i) {p} (hp : p ∈ drum.dom)
    (h : ∀ x ∈ plain.dom, plainNear slow d.qRate p.1 x → d.At f x A) :
    JetBound (d.cap slow p) (unspin i * f i : TrigonometricField drum) p
      (A * (d.weight p.2).w i) := by
  by_cases hi : i ∈ d.license p.1.2 p.2
  · refine (hf.tone i).jet hp (fun x hx hn α hα => ?_)
    exact ((h x hx hn).bound i α).trans
      (mul_le_mul_of_nonneg_left (d.weight_le hi hα) (h x hx hn).nonneg)
  have hA := (h _ hp.1 (plainNear_self hp.1 d.one_le_qRate)).nonneg
  refine ((JetBound.const (0 : 𝓒)).mono
    (norm_zero.trans_le (mul_nonneg hA (LWeight.nonneg ..)))).congr ?_
  filter_upwards [(hf.tone i).vanishes_near hp hi] with p e
  rw [TrigonometricField.mul_apply, e, mul_zero]

theorem ClearAux.strideE_at (hf : ClearAux slow d f) (hx : x ∈ plain.dom)
    (h : ∀ z, ‖z - Frame.z x‖ < ‖MovingLoop.g (point x)‖⁻¹ →
      d.At f (Frame.setZ x z) A) :
    d.At (LayerCharging.strideE f) x A := by
  refine ⟨hx, fun i α => ?_⟩
  rw [strideE_apply]
  refine (hf.tone i).toSilk.stride_bound (echo_mem hx α) (fun z hz => ?_)
  rw [Frame.setZ_prod]
  exact (h z hz).bound i α

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem ClearAux.q_at (hf : ClearAux slow d f) (hx : x ∈ plain.dom)
    (h : ∀ q ∈ qBand.dom, ‖q - x.2‖ < d.qRate⁻¹ → d.At f (x.1, q) A) :
    d.At (Packet.pd qDir f) x (A * d.qRate) := by
  refine ⟨hx, fun i α => ?_⟩
  rw [mul_right_comm]
  apply pd_promote d.qDir_ok (hf.tone i).q (echo_mem hx α)
  intro s hs hm
  rw [show (x, α) + s • qDir = ((x.1, x.2 + s), α) by cases x; simp [qDir]] at hm ⊢
  exact (h _ hm.1.2 (by simpa using hs)).bound i α

omit [MovingLoop.Wind] [MovingLoop.Room] in
theorem Tone.envelope_deriv {i u} (hu : Tone slow d i u) (hx : x ∈ plain.dom) (α)
    (h : ∀ β, ‖β - α‖ < (d.rate x.2 α)⁻¹ → ‖u (x, β)‖ ≤ A) :
    ‖TrigonometricField.pd alphaDir (unspin i * u) (x, α)‖ ≤ A * d.rate x.2 α := by
  apply pd_promote d.alpha_ok hu.alpha (echo_mem hx α)
  intro s hs _
  rw [norm_unspin_mul, move_alpha]
  exact h _ (by simpa using hs)

theorem Tone.envelope_deriv_weighted {i u} (hu : Tone slow d i u) (hx : x ∈ plain.dom)
    (hA : 0 ≤ A) (h : ∀ α, ‖u (x, α)‖ ≤ A * (d.weight α).w i) (α) :
    ‖TrigonometricField.pd alphaDir (unspin i * u) (x, α)‖ ≤ A * (d.weight α).w i * d.rate x.2 α := by
  by_cases hi : i ∈ d.license x.2 α
  · exact hu.envelope_deriv hx α (fun β hβ => (h β).trans
      (mul_le_mul_of_nonneg_left (d.weight_le hi hβ) hA))
  rw [pd_unspin_mul, norm_unspin_mul, TrigonometricField.sub_apply, TrigonometricField.smul_apply,
    hu.vanishes (echo_mem hx α) hi, (hu.pd _).vanishes (echo_mem hx α) hi, smul_zero,
    sub_zero, norm_zero]
  exact mul_nonneg (mul_nonneg hA (LWeight.nonneg ..)) (d.rate_pos ..).le

theorem ClearAux.alpha_at (hf : ClearAux slow d f) (ha : d.At f x A) :
    d.At (Packet.pd alphaDir f) x (A * scalePowerNorm 1.001) := by
  refine ⟨ha.mem, fun i α => ?_⟩
  have pay : ‖K / Slot.rStar‖ ≤ scalePowerNorm 1.001 := by trop []
  rw [mul_right_comm, Packet.pd_apply, ← norm_unspin_mul i,
    unspin_mul_pd, TrigonometricField.add_apply]
  refine um_add (((hf.tone i).envelope_deriv_weighted ha.mem ha.nonneg (ha.bound i) α).trans
    (mul_le_mul_of_nonneg_left ((d.rate_le ..).trans (rate_cost.trans pay))
      (mul_nonneg ha.nonneg (LWeight.nonneg ..)))) ?_
  rw [TrigonometricField.smul_apply, show alphaDir.2 = 1 by rfl, map_one, mul_one,
    norm_smul, norm_ifreq, norm_unspin_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left ((norm_freq i).trans pay) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (ha.bound i α) (Real.exp_pos _).le)

theorem ClearAux.alpha_at_bare (hf : ClearAux slow d f) (hb : d.Bare) (ha : d.At f x A) :
    d.At (Packet.pd alphaDir f) x A := by
  refine ⟨ha.mem, fun i α => ?_⟩
  have h := (hf.tone i).envelope_deriv_weighted ha.mem ha.nonneg (ha.bound i) α
  rwa [(hf.tone i).unspin_eq_of_bare hb, hb.rate_one, mul_one] at h

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
