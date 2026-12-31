module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.CircularReserveThroughTag
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.AngularPavingForEReserve

/-!
# Assigning the keys

Paper III §RO. Assign keys to the angular paving used by the E wicks,
before choosing amplitudes.

The E slots:
* marker 0
* strong: four
* weak: blank 2, and a band taking care of each tier of the scripts
  (circle 1 at tier 0, and four more)

Except at marker there are seats for every tag.
A band has a seat per slope per tag. We'll charge one such seat
for the reversal or signed pulse. Its key is determined by tag
and tier. For a tilted key (last tier only), we assign the
outermost slope seat, where the band's own cutoff will be zero.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

open Journey Pulse Material Geo NonlinearStack

inductive Role
  | mark
  | blank
  | band (n : Tier)
  | chop (i : Step)

def Role.slot : Role → ES
  | .mark => 0
  | .blank => 2
  | .band n => weak n
  | .chop i => E.strong i

open Role (mark blank band chop)

def role : ES → Role :=
  ![mark, band 0, blank, chop 0, band 1, chop 1, band 2, chop 2, band 3, chop 3, band 4]

@[simp] theorem slot_role : ∀ i, (role i).slot = i := by decide

@[simp] theorem role_slot (r : Role) : role r.slot = r := by
  cases r with
  | band n => fin_cases n <;> rfl
  | chop i => fin_cases i <;> rfl
  | _ => rfl

theorem sum_slots {M : Type} [AddCommGroup M] (f : Role → M) :
    ∑ i, f (role i) =
      f mark + f blank + ∑ n, f (band n) + ∑ i, f (chop i) := by
  simp only [ES, Tier, Step, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel!

namespace Role

theorem latch_mark : latch mark.slot := latch_zero

set_option backward.isDefEq.respectTransparency false in
theorem latch_chop (i) : latch (chop i).slot := by
  simp only [slot, latch, decide_eq_true_eq]
  exact .inr ⟨_, rfl⟩

theorem latch_blank : ¬ latch blank.slot := by decide
theorem latch_band : ∀ n, ¬ latch (band n).slot := by decide

theorem chop_ne : ∀ i, (chop i).slot ≠ 0 := by decide
theorem band_ne : ∀ n, (band n).slot ≠ 0 := by decide

def tier : Role → Tier
  | .mark | .blank => 0
  | .chop i => i.castSucc
  | .band n => n

def exit : Role → Tier
  | .chop i => i.succ
  | r => r.tier

theorem succession : ∀ i : Fin 10,
    (role i.succ).tier = (role i.castSucc).exit := by decide

end Role

/-- Reading a field of a record assigned on a discrete branch. -/
theorem switch [Scale] {X A : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X}
    {c : X → Prop} [DecidablePred c] {f g : X → A}
    (read : X → A → 𝓡) (h : NearlyInternalOn c D)
    (hf : NearlyInternalOn (fun i => read i (f i)) D)
      (hg : NearlyInternalOn (fun i => read i (g i)) D) :
    NearlyInternalOn (fun i => read i (if c i then f i else g i)) D := by
  simp_rw [apply_ite]
  exact h.ni_ite .mv (hf.mono fun _ h => h.1) (hg.mono fun _ h => h.1)

/-! ## Job ranges and slope costs -/

variable [Scale] [p : Params]

namespace Role

def lo : Role → 𝓡
  | .band n => -radius n
  | _ => 0

def hi : Role → 𝓡
  | .band n => radius n
  | _ => 0

def room (r : Role) := irange r.lo r.hi

theorem rooms (r : Role) : r.lo ∈ cInt ∧ r.hi ∈ cInt ∧ r.lo ≤ r.hi := by
  cases r with
  | band n => exact ⟨neg_mem (radius_int n), radius_int n, neg_le_self (radius_pos n).le⟩
  | _ => exact ⟨cInt.zero_mem, cInt.zero_mem, le_rfl⟩

theorem latch_room (r : Role) : latch r.slot → r.lo = 0 ∧ r.hi = 0 := by
  intro h
  cases r with
  | band _ => exact (latch_band _ h).elim
  | _ => exact ⟨rfl, rfl⟩

/-- Price for the indices in this slot. -/
def limit : Role → ℝ
  | .band n => value n ^ 7
  | _ => pr 329.5

section
variable [Separated p]

theorem floor (r : Role) : pr 329.5 ≤ r.limit := by
  cases r with
  | band n => unfold limit; trop [bounds n]
  | _ => exact le_rfl

theorem fee (r : Role) : r.limit < pr (E.row r.slot).da := by
  have low : pr 329.5 < pr (E.row r.slot).da := by trop [E.rungs r.slot]
  cases r with
  | band n =>
    change value n ^ 7 < pr (E.row (weak n)).da
    trop [bounds n, wage_room n]
  | _ => exact low

theorem narrow (r : Role) : latch r.slot → r.limit ≤ pr 330 := by
  intro h
  cases r with
  | band _ => exact (latch_band _ h).elim
  | _ => tfast

theorem cap (r : Role) : r.limit ≤ pr 398.15 := by
  cases r with
  | band n => unfold limit; trop [bounds n]
  | _ => tfast

theorem width (r : Role) : ‖r.hi + 1 - r.lo‖ ≤ r.limit := by
  cases r <;> simp only [lo, hi, limit]
  case band n => trop [span_bound n, bounds n]
  all_goals trop

end

/-- Signal key admissibility. Tilt only in the last slot,
and marker key has to have index 0. -/
structure Fits (r : Role) (w : Key) : Prop extends w.Good where
  integer : w.j ∈ cInt
  cost : ‖w.j‖ ≤ r.limit
  tilt_key : w.c = 0 ∨ r.slot = 10
  marker : r.slot = 0 → w.j = 0

variable [Separated p]

theorem Fits.fee {r : Role} {w} (h : Fits r w) : w.fee 1 ≤ r.limit := by
  unfold Key.fee Key.slope
  trop [r.floor, h.cost, grid_good.mesh]

theorem fits_keys (r : Role) {w : Key} (hw : w.Good) (hj : w.j ∈ grid.keys)
    (hc : w.c = 0 ∨ r.slot = 10)
    (h₀ : r.slot = 0 → w.j = 0) : Fits r w :=
  ⟨hw, hj.1, (norm_keys hj).trans r.floor, hc, h₀⟩

theorem fits_zero (r) : Fits r (plain 0) :=
  fits_keys r (Key.firm_keys grid_good.zero).toGood grid_good.zero (.inl rfl) fun _ => rfl

theorem fits_band {n b} (hb : b ∈ slopes n) : Fits (band n) (plain b) := by
  refine ⟨plain_good hb, hb.1, ?_, .inl rfl, fun h => (band_ne n h).elim⟩
  exact (norm_le_of_abs_le (abs_le.mpr hb.2)).trans (span_bound n)

end Role

/-! ## Spot key at a band -/

variable [Plan] {d : Tag} {b : 𝓡}

def Tag.spot (d : Tag) : Tier → Key :=
  Fin.lastCases d.ending (fun i => (d.stroke i).key)

namespace Tag

@[simp] theorem spot_cast (d : Tag) (i : Step) : d.spot i.castSucc = (d.stroke i).key := by
  rw [spot, Fin.lastCases_castSucc]

theorem spot_tilt (d : Tag) (n) : (d.spot n).c = 0 ∨ n = 4 := by
  induction n using Fin.lastCases with
  | last => exact .inr rfl
  | cast => rw [spot_cast]; exact .inl rfl

/-- Seat assigned the special intervention. -/
def attach (d : Tag) (n) :=
  if (d.spot n).c = 0 then (d.spot n).j else radius n

def pick (d : Tag) (n) (b : 𝓡) :=
  if b = d.attach n then d.spot n else plain b

end Tag

namespace Role

def key (d : Tag) (b : 𝓡) : Role → Key
  | .mark | .blank => plain 0
  | .chop i => (d.stroke i).key
  | .band n => d.pick n b

end Role

/-! ## Layout -/

def tag (c : Seat) : Tag := ⟨c.1, c.2.1⟩
abbrev job (c : Seat) := c.2.2

def song (i) (c : Seat) := (role i).key (tag c) (job c)

def layout : Layout where
  tags k := (book k).size
  lo i := (role i).lo
  hi i := (role i).hi
  mode i c := eAngles (E.mode i (song i c).j (song i c).c)

private theorem mode_elim (i) (P : (Seat → 𝓡) → Prop)
    (h0 : P (fun _ => 0)) (h1 : P (fun _ => 1))
    (hj : P (fun c => -(song i c).j)) (hc : P (fun c => (song i c).c)) (k) :
    P (fun c => layout.mode i c k) := by
  cases k with
  | inr => exact h0
  | inl k =>
    dsimp only [layout, eAngles, Sum.elim_inl, E.mode]
    split
    · cases k with
      | main => exact h1
      | key => exact hj
      | tilt => exact hc
    · exact h0

theorem room_mark (k) : layout.card 0 k = (if k then 0 else 1) := rfl

theorem card_pos {i} (hi : i ≠ 0) (k) : layout.card i k = (book k).size := ite_eq_right hi

variable {c : Seat} {i : ES}

theorem seat_job (hc : c ∈ layout.seats i) : job c ∈ (role i).room := hc.2

theorem width_role [Separated p] (r : Role) : ‖layout.width r.slot‖ ≤ r.limit := by
  simp only [Layout.width, layout, role_slot]
  exact r.width

variable [Farm] [Planned]

theorem card_le (i k) : layout.card i k ≤ (book k).size := by
  by_cases h : i = 0
  · rw [h, room_mark]
    have hk := Planned.valid k
    split
    · exact hk.pos.le
    · exact one_le_int hk.integer hk.pos
  exact (card_pos h _).le

theorem tag_here (hc : c ∈ layout.seats i) : (tag c).Here :=
  ⟨hc.1.1, hc.1.2.1, hc.1.2.2.trans (sub_le_sub_right (card_le i c.1) _)⟩

/-! ## Admissibility -/

namespace Tag.Here
variable (hd : d.Here)
include hd

theorem spot_keys (n) : (d.spot n).j ∈ grid.keys := by
  induction n using Fin.lastCases with
  | last => exact hd.atom.probe
  | cast i => rw [Tag.spot_cast]; exact hd.atom.keys i

variable [Separated p]

theorem attach (n) : d.attach n ∈ slopes n := by
  rw [Tag.attach]
  split
  · exact slope_keys n (hd.spot_keys n)
  exact ⟨radius_int n, neg_le_self (radius_pos n).le, le_rfl⟩

theorem fits_spot (n) : (Role.band n).Fits (d.spot n) := by
  refine Role.fits_keys _ ?_ (hd.spot_keys n)
    ((d.spot_tilt n).imp_right fun h => by rw [h]; rfl)
    fun h => (Role.band_ne n h).elim
  induction n using Fin.lastCases with
  | last => exact hd.ending
  | cast i => rw [Tag.spot_cast]; exact (hd.stroke i).toGood

end Tag.Here

variable [Separated p]

namespace Role

theorem fits (r : Role) (hd : d.Here) (hb : b ∈ r.room) : Fits r (r.key d b) := by
  cases r with
  | chop i =>
    exact fits_keys _ (hd.stroke i).toGood (hd.atom.keys i) (.inl rfl) fun h => (chop_ne i h).elim
  | band n =>
    rw [key, Tag.pick]
    split
    · exact hd.fits_spot n
    · exact fits_band hb
  | _ => exact fits_zero _

variable [SectorTheory] [Kit] [YardLaws]

theorem clear (r : Role) (hd : d.Here) (b) {x} (hx : x ∈ Journey.W) :
    OpenKey long (d.F r.tier long) x (r.key d b) := by
  cases r with
  | band n =>
    rw [tier, key, Tag.pick]
    split
    · rcases d.spot_tilt n with h | rfl
      · exact ⟨_, (hd.through hx n).1, .inl h⟩
      exact hd.end_clear hx
    exact ⟨_, (hd.through hx n).1, .inl rfl⟩
  | _ => exact ⟨_, (hd.through hx _).1, .inl rfl⟩

end Role

theorem fits_song (hc : c ∈ layout.seats i) :
    (role i).Fits (song i c) :=
  (role i).fits (tag_here hc) (seat_job hc)

/-! ## NI through the job choices -/

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X}

theorem Tags.spot (d : Tags D) (n) : KeyNI D (fun i => (d i).spot n) := by
  induction n using Fin.lastCases with
  | last => exact d.ending
  | cast i => simp only [Tag.spot_cast]; exact d.key i

theorem Tags.untilted (d : Tags D) (n) : NearlyInternalOn (fun i => ((d i).spot n).c = 0) D :=
  (d.spot n).tilt.int_eq (.const _)
    (fun i hi => ((d.here i hi).fits_spot n).tilt_int)
    fun _ _ => cInt.zero_mem

theorem Tags.attach (d : Tags D) (n) : NearlyInternalOn (fun i => (d i).attach n) D :=
  (d.untilted n).ni_ite .mv ((d.spot n).index.mono fun _ h => h.1) (.const _)

theorem Tags.attached (d : Tags D) {b n} (hn : NearlyInternalOn b D) (hm : MapsTo b D (slopes n)) :
    NearlyInternalOn (fun i => b i = (d i).attach n) D :=
  hn.int_eq (d.attach n) (fun _ h => (hm h).1) fun _ h => ((d.here _ h).attach n).1

theorem Tags.role_key (d : Tags D) (r : Role) {b}
    (hn : NearlyInternalOn b D) (hm : MapsTo b D r.room) :
    KeyNI D (fun i => r.key (d i) (b i)) := by
  cases r with
  | band n =>
    have a := d.attached hn hm
    refine ⟨switch (fun _ => Key.j) a (d.spot n).index hn,
      switch (fun _ => Key.c) a (d.spot n).tilt (.const 0), ?_⟩
    exact fun i hi => ((Role.band n).fits (d.here i hi) (hm hi)).toGood
  | chop i => exact d.key i
  | _ => exact KeyNI.const D (Key.firm_keys grid_good.zero).toGood

end

theorem song_patch (i k) :
    KeyNI (layout.patch i k) (fun p => song i (k, p)) := by
  let h : Tags (layout.patch i k) :=
    ⟨k, Prod.fst, NearlyInternalOn.id.fst, fun p hp => tag_here (c := (k, p)) hp⟩
  exact h.role_key _ NearlyInternalOn.id.snd (fun _ h => h.2)

/-! ## Layout valid -/

private theorem mode_norm (hc : c ∈ layout.seats i) :
    ‖layout.mode i c‖ ≤ (role i).limit := by
  have h := fits_song hc
  have h₁ : 1 ≤ (role i).limit := by trop [(role i).floor]
  have h₀ := zero_le_one.trans h₁
  rw [pi_norm_le_iff_of_nonneg h₀]
  exact mode_elim i (fun f => ‖f c‖ ≤ _) (norm_zero.trans_le h₀)
    (norm_one.trans_le h₁) ((norm_neg _).trans_le h.cost) (h.tilt_norm.trans h₁)

theorem layout_valid : layout.Valid where
  tags k := ⟨(Planned.valid k).integer, (Planned.valid k).pos,
    (Planned.valid k).size.trans (by tfast)⟩
  jobs i := (role i).rooms
  width i := (role i).width.trans (role i).cap
  latch {i} hi := (role i).latch_room (by rwa [slot_role])
  ni i k := NearlyInternalOn.pi (mode_elim i (fun f => NearlyInternalOn (fun p => f (k, p)) _)
    (.const _) (.const _) (song_patch i k).index.neg (song_patch i k).tilt)
  tick i c _ := by simp [layout, tick, eAngles, E.mode]
  integer i c hc :=
    mode_elim i (fun f => f c ∈ cInt) cInt.zero_mem cInt.one_mem
      (neg_mem (fits_song hc).integer) (fits_song hc).tilt_int
  slot i c _ := by
    rintro (k | k) h
    · exact ite_eq_right (show E.slot k ≠ i from fun e => h (congrArg embE e))
    rfl
  price i c hc := by
    have h := (role i).fee
    rw [slot_role] at h
    exact ⟨(mode_norm hc).trans_lt h, fun k => (mode_norm hc).trans
      ((role i).narrow (by rwa [slot_role]))⟩

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
