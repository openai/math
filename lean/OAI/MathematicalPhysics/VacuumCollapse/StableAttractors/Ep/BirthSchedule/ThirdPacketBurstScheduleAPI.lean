module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule.ThirdPacketBurstSchedule
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstDrawerAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTicketAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW

/-!
# Validating the birth schedule

See `Schedule`. Auxiliary results collected here:

* reindex by echo epoch and packet family,
* count of families,
* early frequency,
* payload (shape, budgets, width bound),
* bijection between ribbon births and lenses,
* synchronization with tickets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule

set_option autoImplicit false

noncomputable section
open scoped Dominance EvRW Price Tactic.Generic
open Packet Stitch Kit

public section
variable [Epoch] [Cur]

theorem mem_keys (i : ℕ) : i ∈ keys ↔ code.symm i ∈ rack := by
  simp [keys]

theorem id_inj {a b : Origin} {j k : ℤ} (h : idOf a j = idOf b k) :
    a = b ∧ j = k := by
  obtain rfl : a = b := code.injective (congrArg Prod.snd h)
  exact ⟨rfl, add_left_cancel (a := offset a) (congrArg Prod.fst h)⟩

theorem id_surj (i : Slot) : ∃ a j, i = idOf a j := by
  refine ⟨code.symm i.2, i.1 - offset (code.symm i.2), ?_⟩
  simp [idOf]

theorem id_mem (a : Origin) (j : ℤ) : (idOf a j).2 ∈ keys ↔ a ∈ rack := by
  simp [idOf, mem_keys]

theorem id_parcel (a : Origin) (j : ℤ) : (build (idOf a j)).parcel = parcel a := by
  simp [build, idOf]

theorem id_page (a : Origin) (j : ℤ) : page (idOf a j) = paper a := by
  simp [page, idOf]

theorem id_center (a : Origin) (j : ℤ) : (build (idOf a j)).center = mid a + mark j := by
  simp [build, idOf]

end

section
variable [Epoch] [Cur]

private theorem lens_t (a : Track) (j : ℤ) :
    (lens a j).t = (lens a 0).t + mark j := by
  simp [lens, Lens.t, Lens.leg, wireAt, Wire.shift, Leg.shift]

omit [Epoch] [Cur] in
private theorem lens_shift (a : Track) (j : ℤ) :
    (lens a 0).shift j = lens a j := by
  simp [lens, Lens.shift]

public theorem rack_left (n : ℕ) : Sum.inl n ∈ rack ↔ n ∈ drawer.keys := by
  simp [rack]

public theorem rack_right (a : Track) : Sum.inr a ∈ rack ↔ a ∈ trackSet := by
  simp [rack]

public theorem repeat_build (i : Slot) (j : ℤ) :
    build (i.1 + j, i.2) = (build i).shift (mark j) := by
  simp only [build, mark_sub, mark_add, earlyTime, Birth.shift, Birth.mk.injEq, true_and]
  price only

private theorem early_assign (i : Slot) (hr : 0 < rates.κ)
    (ht : 0 < (build i).parcel.tone) :
    (build i).L (build i).early / K.val ^ p ∈ Set.Icc 1 (Real.exp (rates.κ * Δ)) := by
  let a := code.symm i.2
  have ho : 0 ≤ target a - earlyTime (offset a) ∧ target a - earlyTime (offset a) ≤ Δ := by
    unfold earlyTime offset mark
    price only [Δ_pos]
  have he : (build i).L (build i).early / K.val ^ p =
      Real.exp (rates.κ * (target a - earlyTime (offset a))) := by
    unfold Birth.L Birth.d Wedge.depth
    rw [← Real.exp_log ht, Real.rpow_def_of_pos K.pos, ← Real.exp_sub, ← Real.exp_sub]
    apply congrArg Real.exp
    simp only [build, earlyTime, mark_sub, target, a]
    price +ideal only [hr]
  rw [he]
  constructor <;> price +logs only [ho, hr]

end

-- Subpower number of ribbon families: for each, find a representative within time Δ.

private theorem census_bound [Epoch] (hc : Census) :
    Ev (∀ a, a ∈ trackSet ↔ (lens a 0).Ok) ∧ K.Bd 0 (trackSet.card : ℋ ℝ) := by
  classical
  obtain ⟨s, cb, hs⟩ := hc.lens 0 Δ (by dominance only)
  have he : Ev ((∀ a, a ∈ trackSet ↔ (lens a 0).Ok) ∧ trackSet.card ≤ s.card) := by
    evt [hs]
    have h (a : Track) (ha : (lens a 0).Ok) : a ∈ s.image track := by
      let j := -⌊(lens a 0).t / Δ⌋
      refine Finset.mem_image.mpr ⟨lens a j, hs _ ha ?_, rfl⟩
      rw [lens_t]
      unfold j mark
      price only [Δ_pos]
    have e : ∀ a, a ∈ trackSet ↔ (lens a 0).Ok := by
      unfold trackSet
      exact Classical.epsilon_spec (p := fun s => ∀ a, a ∈ s ↔ (lens a 0).Ok)
        ⟨(s.image track).filter _, fun a =>
          Finset.mem_filter.trans (and_iff_right_of_imp (h a))⟩
    exact ⟨e, le_trans (Finset.card_le_card (s := trackSet) (t := s.image track)
      (fun a ha => h a ((e a).mp ha))) Finset.card_image_le⟩
  exact ⟨by evt [he]; exact he.1, cb.mono_left (by evt [he]; price only [he.2])⟩

/-- Joint good case for all verification. -/
public structure Ready [Epoch] : Prop where
  drawer_ok : Drawer.Sound drawer
  cut : Drawer.Split drawer (msgOn tuned) bin
  tracks : Ev (∀ a, a ∈ trackSet ↔ (lens a 0).Ok)
  count : K.Bd 0 (trackSet.card : ℋ ℝ)
  tickets (l : ℋ Lens) (hl : Ev l.Ok) :
    Ev (∀ j, ticket (l.shift j) = ticket l) ∧
    Shape (ticket l).parcel ∧ Put (ticket l).parcel (ticket l).letter freight
  red : 0 < rates.κ

public theorem ready : Usually Ready := by
  generic e =>
    have d := demand% drawer_sound
    obtain ⟨t, c⟩ := census_bound (demand% Kit.spacing).census
    refine ⟨d, ?_, t, c, fun l hl => ((demand% Ep.tickets) l hl).2, ?_⟩
    · exact Classical.epsilon_spec (d.message tuned (Ev.all tuned_norm))
    · rw [demand% rates_κ]
      exact κ_pos

/-- Profile budgets and spatial width for a parcel and letter. -/
public structure Payload [Epoch] (p : ℋ Parcel) (f : ℋ CMsg) : Prop where
  width : Ev (p.width ≤ drawer.width)
  shape : Shape p
  put : Put p f freight
  slow : Ev (p.ribbon = false) → Put p f 1

derive_ev Payload

variable [Epoch] (R : Ready)
include R

public theorem Ready.card : K.Bd 0 (keys.card : ℋ ℝ) := by
  simp only [keys, rack, Finset.card_map, Finset.card_disjSum, Nat.cast_add]
  exact R.drawer_ok.card.add R.count

public theorem Ready.slow (n : ℋ ℕ) (hn : Ev (n ∈ drawer.keys)) :
    Put (drawer.parcel n) (bin n) 1 := by
  refine ⟨R.cut.packed n hn, ?_⟩
  evt [hn, R.cut.label] with hn hl
  exact hl n hn

public theorem Ready.papers (i : ℋ Slot) (hi : Ev (i.2 ∈ keys)) :
    Payload (build i).parcel (page i) := by
  change Payload (parcel (code.symm i.2)) (paper (code.symm i.2))
  simp only [mem_keys, rack, Finset.mem_disjSum, Ev.or_iff, Ev.exists_iff, Ev.and_iff] at hi
  rcases hi with ⟨n, hn, h⟩ | ⟨a, ha, h⟩
  · evrw [← h]
    have w := R.slow n hn
    refine ⟨Ev.all le_rfl, R.drawer_ok.shape n hn, ⟨w.packed.mono ?_, w.caged⟩, fun _ => w⟩
    unfold freight
    dominance only [Epoch.big_pos 31_000_000]
  · evrw [← h]
    obtain ⟨-, t, w⟩ := R.tickets (lens a 0) (by evt [ha, R.tracks] with ha ht; exact (ht a).mp ha)
    refine ⟨R.drawer_ok.roomy, t, w, fun he => ?_⟩
    have : true = false := Ev.const_iff.mp he
    contradiction

public theorem Ready.proper (i : ℋ Slot) (hi : Ev (i.2 ∈ keys)) :
    Proper (build i) := by
  have s := (R.papers i hi).shape
  refine ⟨s, ?_⟩
  evt [s.pos] with hp
  exact early_assign i R.red hp

public theorem Ready.bij :
    Ev (Set.BijOn pin {l | l.Ok} {i | i.2 ∈ keys ∧ (build i).parcel.ribbon}) := by
  evt [R.tracks] with ht
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    change (pin l).2 ∈ keys ∧ (build (pin l)).parcel.ribbon
    rw [pin, id_mem, rack_right, ht, id_parcel]
    exact ⟨hl, rfl⟩
  · intro l _ m _ h
    obtain ⟨h1, h2⟩ := id_inj h
    obtain ⟨t, e⟩ := Prod.mk.inj (Sum.inr.inj h1)
    exact Lens.ext t e h2
  · intro i
    obtain ⟨a, j, rfl⟩ := id_surj i
    rintro ⟨hm, hr⟩
    rw [id_mem] at hm
    rw [id_parcel] at hr
    cases a with
    | inl n => change false = true at hr; contradiction
    | inr a => exact ⟨lens a j, (ht a).mp ((rack_right a).mp hm), rfl⟩

public theorem Ready.pin_ok : Ev (∀ l : Lens, l.Ok →
    (build (pin l)).center = l.t ∧ (build (pin l)).parcel = (ticket l).parcel ∧
      page (pin l) = (ticket l).letter) := by
  apply Ev.forall_iff.mpr
  intro l
  apply Ev.imp_iff.mpr
  intro hl
  evt [(R.tickets (lens (track l) 0) hl).1] with h
  have e := h l.epoch
  rw [lens_shift] at e
  rw [pin, id_center, id_parcel, id_page, show ticket l = _ from e]
  exact ⟨(lens_t (track l) l.epoch).symm, rfl, rfl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule
