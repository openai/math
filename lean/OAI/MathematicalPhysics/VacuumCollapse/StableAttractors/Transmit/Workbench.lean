module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Console
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitTrial
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Prep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Backing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitChosen
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitPreliminary
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitWireOn

/-!
# The trial wires

We now have ideal nominal programs, compact and regular when viewed
one slot at a time. We call this a live workbench. The same compactness
makes dial choices effective, controls Lipschitz constants,
and verifies capacity for packing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

open scoped EvRW

set_option autoImplicit false

derive_ev StableAttractors.Leg.Stable

@[expose] public section
noncomputable section

open scoped Dominance Tactic.Generic

open Ep Pack Program
open scoped Cache

/-- A live workbench: each active port has an ideal nominal program. -/
class Live [Epoch] : Prop extends TxBase where
  nominal_ideal {p : ℋ Port} : Active p → Program.Ideal (nominal p) p

theorem live : Usually Live := by
  generic e =>
    have := demand% txBase
    exact ⟨fun hp =>
      let h := (demand% tx_choice) _ hp.isWire
      restored hp.isWire h⟩

variable [Epoch]

theorem Active.ideal [Live] {p : ℋ Port} (h : Active p) :
    Program.Ideal (nominal p) p :=
  Live.nominal_ideal h

private theorem shape_edit (q : Program) (s : ℕ → Endpt)
    (f : {n : ℕ} → ℕ → Cell txJ n → Cell txJ n) :
    (q.edit s f).off = q.off ∧ (q.edit s f).size = q.size := ⟨rfl, rfl⟩

theorem trial_shape [Cur] (p : Port) (k : TxKnob) :
    (trial p k).off = (nominal p).off ∧ (txWire k p).n = (nominal p).size :=
  shape_edit _ _ _

/-! ## Capacity and slot views -/

theorem active_iff [TxBase] {p : ℋ Port} :
    Active p ↔ Ev (p ∈ outlets) := by
  constructor
  · exact fun h => h.isWire.mono fun t => (Setup.outlets_spec _).mpr t
  · exact fun h => TxBase.active (h.mono fun t => (Setup.outlets_spec _).mp t)

theorem enough [Live] : Ev Enough := by
  let f : ℋ (Port → ℕ) :=
    fun p => ∑ i ∈ Finset.range (nominal p).count, width ((nominal p).extent i)
  have bd : K.Bd 0 (∑ p ∈ outlets, (f p : ℝ)) :=
    TxBase.outlets_card.hsum_zero fun _ hp =>
      (active_iff.mpr hp).ideal.toSafe.total width
  evt [bd 1 zero_lt_one] with h
  rw [Real.rpow_one, ← Nat.cast_sum, Real.norm_natCast] at h
  exact enough_of_sum (Nat.cast_le.mp (h.trans (Nat.le_ceil _)))

/-- A channel on the workbench: nominal slot, seen in fixed dimensions. -/
structure Channel (p : ℋ Port) (i : ℋ ℕ) {n : ℕ}
    (c : ℋ (Cell txJ n)) (c₀ : Cell txJ n) : Prop extends View (nominal p) i c c₀ where
  active : Active p

variable {p : ℋ Port}

theorem Active.channel [Live] (h : Active p)
    {i : ℋ ℕ} (hi : Ev (i < (nominal p).count)) :
    ∃ n : ℕ, ∃ c : ℋ (Cell txJ n), ∃ c₀ : Cell txJ n,
      Channel p i c c₀ := by
  obtain ⟨n, c, c₀, hc⟩ := h.ideal.localize hi
  exact ⟨n, c, c₀, hc, h⟩

theorem Active.find [Live] (h : Active p)
    {j : ℋ ℕ} (hj : Ev (j < (nominal p).size)) :
    ∃ i : ℋ ℕ, ∃ n : ℕ, ∃ c : ℋ (Cell txJ n), ∃ c₀ : Cell txJ n,
      Channel p i c c₀ ∧ ∃ k : Fin n, Ev (j = (nominal p).off i + k) := by
  obtain ⟨i, n, c, c₀, hc, hk⟩ := h.ideal.toSafe.find hj
  exact ⟨i, n, c, c₀, ⟨hc, h⟩, hk⟩

variable {i : ℋ ℕ} {n : ℕ} {c : ℋ (Cell txJ n)} {c₀ : Cell txJ n}

/-- A knob norm peaks on a channel, or on a padding coordinate. -/
theorem peak [Live] (x : ℋ TxKnob) :
    (∃ p : ℋ Port, ∃ i : ℋ ℕ, ∃ n : ℕ, ∃ c : ℋ (Cell txJ n), ∃ c₀,
      Channel p i c c₀ ∧ Ev (‖x‖ ≤ ‖pull n p i x‖)) ∨
    ∃ j : ℋ Index, Ev (Spare j ∧ ‖x‖ ≤ ‖x j‖) := by
  let : ∀ [Cur], Nonempty Index := ⟨initial⟩
  rcases Ev.or_iff.mp (Ev.all (Pack.peak x)) with h|h
  · obtain ⟨p, hp⟩ := Ev.exists_iff.mp h
    obtain ⟨hp, t⟩ := Ev.and_iff.mp hp
    obtain ⟨i, hi⟩ := Ev.exists_iff.mp t
    obtain ⟨hi, h⟩ := Ev.and_iff.mp hi
    obtain ⟨n, c, c₀, v⟩ := (active_iff.mpr hp).channel hi
    refine .inl ⟨p, i, n, c, c₀, v, ?_⟩
    evt [v.here, h] with g h
    rwa [← g.extent]
  · exact .inr (Ev.exists_dep.mp h)

theorem scale_pos [Cur] : 0 < txScale :=
  Real.rpow_pos_of_pos H.pos _

theorem dr_pos : 0 < dr := Epoch.tiny_pos _

theorem scale_cv : Cv txScale 0 := by
  rw [cv_zero_iff]
  dominance [dr_pos]

/-! ## Effective dials -/

namespace Channel

variable [Live] (h : Channel p i c c₀)
include h

theorem ideal : Ev (c.Ideal stationI district maxSpan) :=
  (h.active.ideal.hits.and h.here).mono fun g => g.1 g.2

theorem works :
    ∃ m : ℕ, Ev (Dial.Spec c.dialMap c.ctrl txScale m c.dial) := by
  let x : 𝕊 (Controls txJ n) := (lay c c₀).ctrl
  let f : 𝕊 (Controls txJ n → Readout txJ n) :=
    (lay c c₀).readings stationMet
  have hf : Reg 1 f (tip x) := h.toView.tracks.readings
  have hx : Close x := Close.snd (z := lay c c₀) h.cv
  refine Dial.works hx
    (hf.clm (code n).toContinuousLinearMap) ?_ ?_ scale_cv (Ev.all scale_pos.le)
  · have der : HasFDerivAt (fun u => code n (tip f u))
        ((code n).toContinuousLinearMap.comp (c₀.slope flatI)) (tip x) :=
      (code n).hasFDerivAt.comp _ hf.cat.diff1.hasFDerivAt
    rw [show tip _ = (fun u => code n (tip f u)) from rfl, der.fderiv]
    exact (code n).surjective.comp h.limit.rank
  · evt [h.ideal] with g
    change code n (c.read stationI) = 0
    rw [g.hit, map_zero]

end Channel

theorem scaled_pull [Cur] (n : ℕ) (p : Port) (i : ℕ)
    {k : TxKnob} (hk : ‖k‖ ≤ 1) :
    ‖txScale • pull n p i k‖ ≤ txScale := by
  rw [norm_smul, Real.norm_of_nonneg scale_pos.le]
  exact mul_le_of_le_one_right scale_pos.le ((norm_pull_le _ _ _ _).trans hk)

variable {k l : ℋ TxKnob}

namespace Channel

variable [Live] (h : Channel p i c c₀)
include h

theorem read (hk : Ev (‖k‖ ≤ 1)) :
    Ev (code n ((c.tryAt p i k).read stationI) = txScale • pull n p i k) := by
  obtain ⟨_, hw⟩ := h.works
  evt [hw, hk]
  exact hw.solve (scaled_pull _ _ _ hk)

theorem zero : Ev (c.tryAt p i 0 = c) := by
  obtain ⟨_, hw⟩ := h.works
  evt [hw]
  rw [Cell.tryAt, map_zero, smul_zero, hw.center]
  rfl

theorem lip (hk : Ev (‖k‖ ≤ 1)) (hl : Ev (‖l‖ ≤ 1)) :
    ordinary.Dom (c.tryAt p i k - c.tryAt p i l) (txScale * ‖k-l‖) := by
  obtain ⟨m, hw⟩ := h.works
  refine ⟨m, ?_⟩
  evt [hw, hk, hl]
  have t := hw.lip (scaled_pull n p i hk) (scaled_pull n p i hl)
  rw [← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg scale_pos.le] at t
  rw [Prod.norm_def]
  refine max_le ?_ (t.trans ?_)
  · change ‖c.1 - c.1‖ ≤ _
    rw [sub_self, norm_zero]
    positivity
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left (norm_pull_le _ _ _ _) scale_pos.le).trans (le_abs_self _)

theorem near (hk : Ev (‖k‖ ≤ 1)) :
    ordinary.Dom (c.tryAt p i k - c) txScale := by
  apply ((h.lip hk (l := 0) (Ev.all (by simp))).trans _).congr
  · evt [h.zero] with hz
    rw [hz]
  · simp only [sub_zero]
    dominance only [hk]

theorem view (hk : Ev (‖k‖ ≤ 1)) :
    View (trial p k) i (c.tryAt p i k) c₀ where
  here := h.here.mono fun g => g.edit _ _
  cv := by simpa using ((h.near hk).cv_zero scale_cv).add h.cv
  limit := h.limit

omit [Live] in
theorem wire (j : Fin n) :
    Ev ((Ep.wire p).leg ((nominal p).off i + j) =
      (c.leg stationI j).shift (mark i)) :=
  h.here.mono fun g => g.wire j

omit [Live] in
theorem tx (k : ℋ TxKnob) (j : Fin n) :
    Ev ((txWire k p).leg ((nominal p).off i + j) =
      ((c.tryAt p i k).leg stationI j).shift (mark i)) := by
  evt [h.here] with g
  have b : (trial p k).At i (c.tryAt p i k) := g.edit _ _
  rw [← (trial_shape p k).1]
  exact b.wire j

end Channel

variable [Live]

theorem Active.trial_safe (h : Active p) (hk : Ev (‖k‖ ≤ 1)) :
    Safe (trial p k) p := by
  unfold trial
  apply h.ideal.toSafe.edit
  · evt [h.ideal.fits] with g
    exact g.edit _ _ rfl rfl fun _ _ _ hc =>
      ⟨(g.fits hc).left, (g.fits hc).right, rfl⟩
  · intro i n c c₀ hc
    exact ((Channel.mk hc h).view hk).cv

/-! ## Leg stability -/

theorem Channel.leg_stable (h : Channel p i c c₀) (j : Fin n)
    (hk : Ev (‖k‖ ≤ 1)) (hl : Ev (‖l‖ ≤ 1))
    {r : ℋ ℝ} (d : ordinary.Dom (txScale * ‖k-l‖) r) :
    Leg.Stable (((c.tryAt p i k).leg stationI j).shift (mark i))
      (((c.tryAt p i l).leg stationI j).shift (mark i)) r :=
  let reg := (h.limit.toGood.focus ambient).leg j
  let a := (h.view hk).cv
  let b := (h.view hl).cv
  let g := (h.lip hk hl).trans d
  ⟨Ev.all rfl, Ev.all rfl, Ev.all rfl,
   reg.z.stable a b g, reg.F.stable a b g, reg.turn.stable a b g,
   fun m => (reg.kick m).stable a b g⟩

variable {m : ℋ ℕ}

theorem Active.stable (hp : Active p) (hk : Ev (‖k‖ ≤ 1)) (hl : Ev (‖l‖ ≤ 1))
    (hm : Ev (m < (Ep.wire p).n)) :
    Leg.Stable ((txWire k p).leg m) ((txWire l p).leg m) (txScale * ‖k-l‖) := by
  obtain ⟨i, n, c, c₀, h, j, hj⟩ := hp.find hm
  evrw [hj, h.tx k j, h.tx l j]
  exact h.leg_stable j hk hl .refl

theorem Active.trim (hp : Active p) (hk : Ev (‖k‖ ≤ 1))
    (hm : Ev (m < (Ep.wire p).n))
    {r : ℋ ℝ} (hr : ordinary.Dom (txScale * ‖k‖) r) :
    Leg.Stable ((txWire k p).leg m) ((Ep.wire p).leg m) r := by
  obtain ⟨i, n, c, c₀, h, j, hj⟩ := hp.find hm
  have hz : Ev (‖(0:TxKnob)‖ ≤ 1) := Ev.all (by simp)
  have q := h.leg_stable j hk hz (r := r) (by simpa using hr)
  evrw [h.zero] at q
  evrw [hj, h.tx k j, h.wire j]
  exact q

theorem Active.txTrial (hp : Active p) (hk : Ev (‖k‖ ≤ 1)) :
    TxTrial k p where
  stride := (hp.trial_safe hk).stride
  n := Ev.all (trial_shape _ _).2
  near hm := hp.trim hk hm (by dominance only [hk])

theorem trials : TxTrials where
  nominal hp := (TxBase.active hp).ideal.draft
  trial hk hp := (TxBase.active hp).txTrial hk
  stable hk hl hp := (TxBase.active hp).stable hk hl

/-! ## Reading error conversion

A single reading takes samples (would-be readouts) in all slots.
We reduce the packaging estimates to estimates on the samples
in individual channels.
-/

namespace Report

variable {f g : ℋ Samples}

omit [Live] in
theorem spare [Cur] (k : TxKnob) (f : Samples) {j : Index} (h : Spare j) :
    report k f j = k j :=
  store_spare _ _ h

theorem unpack_scaled (h : Channel p i c c₀) (k : ℋ TxKnob) (f : ℋ Samples) :
    Ev (txScale • pull n p i (report k f) = code n (f p i (c.tryAt p i k))) := by
  evt [enough, active_iff.mp h.active, h.here] with e hp hc
  rw [report, pull_store e _ _ hp hc, smul_inv_smul₀ scale_pos.ne']

theorem error (hk : Ev (‖k‖ ≤ 1))
    (hf : ∀ {p : ℋ Port} {i : ℋ ℕ} {n : ℕ} {c : ℋ (Cell txJ n)} {c₀}, Channel p i c c₀ →
      K.g.Dom (f p i (c.tryAt p i k) - (c.tryAt p i k).read stationI) shutter) :
    K.g.Dom (txScale • (report k f - k)) shutter := by
  rcases peak (txScale • (report k f - k)) with ⟨p, i, n, c, c₀, h, peak⟩ | ⟨j, peak⟩
  · apply ((hf h).clm (code n).toContinuousLinearMap).mono_left
    evt [peak, unpack_scaled h k f, h.read hk] with peak u v
    apply peak.trans
    rw [map_smul, map_sub, smul_sub, u, ← v, map_sub]
    exact le_rfl
  · refine (Gauge.Dom.zero (E := ℝ)).mono_left ?_
    evt [peak]
    simpa [spare k f peak.1] using peak.2

omit [Live] in
theorem small (e : K.g.Dom (txScale • (report k f - k)) shutter) :
    Ev (‖k - report k f‖ ≤ 1) := by
  suffices Ev (‖report k f - k‖ ≤ 1) by
    evt [this]; rwa [norm_sub_rev]
  dominance only [e, dr_pos]

omit [Live] in
theorem trim (e : K.g.Dom (txScale • (report k f - k)) shutter)
    (h : K.Negl (report k f)) :
    K.g.Dom (txScale * ‖k‖) shutter := by
  dominance only [e, h]

theorem stable (d : K.Negl (k - l))
    (hfg : ∀ {p : ℋ Port} {i : ℋ ℕ} {n : ℕ} {c : ℋ (Cell txJ n)} {c₀}, Channel p i c c₀ →
      K.Negl (f p i (c.tryAt p i k) - g p i (c.tryAt p i l))) :
    K.Negl (report k f - report l g) := by
  rcases peak (report k f - report l g) with ⟨p, i, n, c, c₀, h, peak⟩ | ⟨j, peak⟩
  · have z : K.Negl (txScale • pull n p i (report k f - report l g)) := by
      apply ((hfg h).fixL (code n).toContinuousLinearMap).congr
      evt [unpack_scaled h k f, unpack_scaled h l g] with a b
      rw [map_sub, map_sub, smul_sub, a, b]
      rfl
    dominance only [peak, z]
  · refine fun r => (d r).mono_left ?_
    evt [peak]
    apply peak.2.trans
    rw [Pi.sub_apply, spare _ _ peak.1, spare _ _ peak.1]
    exact norm_le_pi_norm (k-l) j

theorem extract (h : Channel p i c c₀) (hf : K.Negl (report k f)) :
    K.Negl (f p i (c.tryAt p i k)) := by
  have y : K.Negl (pull n p i (report k f)) :=
    fun b => (hf b).mono_left (Ev.all (norm_pull_le _ _ _ _))
  have z : K.Negl (txScale • pull n p i (report k f)) := by dominance only [y]
  apply ((z.congr (unpack_scaled h k f)).fixL
    (code n).symm.toContinuousLinearMap).congr
  exact Ev.all ((code n).symm_apply_apply _)

end Report

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
