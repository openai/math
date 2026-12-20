module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Bias
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Ticket
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Pay

/-!
# Packing the panel

Turn each ticket into a slab of standard size by repetition.
Then stack slabs, with many copies of the swap ticket.
The entire trajectory from panel to bare wires has the same arrangement.
Prove the panel power gain property via decay.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Plan
open QBox Fare OAI.NumberTheory.HeckeWeil G T

variable (r : Plan)

/-- Padding factor D!. -/
def pad : Slots :=
  let : NeZero r.D.factorial := ⟨(Nat.factorial_pos _).ne'⟩
  Hall.fins r.D.factorial

def test : r.Label → Ticket r
  | none => r.star
  | some i => r.ask i

structure Fit (t : Ticket r) where
  add : Slots
  equiv : (add × t.K) ≃ (r.pad × r.E)

lemma can_fit (t : Ticket r) : Nonempty (r.Fit t) := by
  have hd : t.k ∣ Fintype.card (r.pad × r.E) := by
    rw [Fintype.card_prod, show Fintype.card r.pad = _ from Fintype.card_fin _]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial t.k_pos t.le) _
  obtain ⟨a,ha⟩ := hd
  have : NeZero a := ⟨fun h => Fintype.card_ne_zero
    (ha.trans (by rw [h, mul_zero]))⟩
  refine ⟨⟨Hall.fins a, Fintype.equivOfCardEq ?_⟩⟩
  rw [ha, Fintype.card_prod, t.card_K, mul_comm, show Fintype.card (Hall.fins a) = _
    from Fintype.card_fin _]

def fit : (i : r.Label) → r.Fit (r.test i)
  | none => ⟨r.pad, Equiv.refl _⟩
  | some _ => (r.can_fit _).some

abbrev extra (i : r.Label) := (r.fit i).add

/-- Standard rows for a bare band and auxiliary multiplicity. -/
abbrev rows (A : Slots) := A.prod (r.E.prod r.E)

def bare (A : Slots) : QBox (r.rows A) r.E := (band r.E r.E).repeatOn A

def turn (A : Slots) : r.rows A ≃ r.rows A :=
  (Equiv.refl _).prodCongr (.prodComm ..)

abbrev std := r.rows r.pad

def mapping (i : r.Label) : (r.extra i × (r.test i).row) ≃ r.std :=
  (Equiv.prodAssoc ..).symm.trans
    (((r.fit i).equiv.prodCongr (.refl _)).trans (.prodAssoc ..))

def bits (i : r.Label) : QBox r.std r.E :=
  ((r.test i).tail.repeatOn (r.extra i)).perm (r.mapping i)

/-- Individual slab, on its trajectory. -/
def slab (i : r.Label) (q : ℝ) : QBox r.std r.E :=
  trail (r.bare r.pad) (r.bits i) q

lemma bits_dull (i : r.Label) : (r.bits i).Dull :=
  (r.test i).dull.repeatOn (r.extra i)

lemma slab_iso (i : r.Label) (q : ℝ) :
    (((r.test i).T q).repeatOn (r.extra i)).Iso (r.slab i q) (r.mapping i) (.refl _) := by
  have h : ((band (r.test i).K r.E).repeatOn (r.extra i)).Iso
      (r.bare r.pad) (r.mapping i) (.refl _) :=
    (iso_twice (outer r.E)).trans
      (((Iso.refl _).repeatOn (r.fit i).equiv).trans (iso_twice _).symm)
  exact iso_repeat_trail h (r.test i).tail q

lemma slab_star (q : ℝ) :
    ((r.star.T q).repeatOn r.pad).Iso (r.slab none q) (.refl _) (.refl _) :=
  r.slab_iso none q

lemma slab_good (i : r.Label) (q : ℝ) : (r.slab i q).Good :=
  (((r.test i).good _).repeatOn _).iso (r.slab_iso i q)

lemma slab_range (i : r.Label) : (r.slab i 0).Range (-r.M) :=
  ((r.test i).range.repeatOn _).iso (r.slab_iso i _)

abbrev padding := r.sheets.prod r.pad
abbrev front := r.rows r.padding

def gather : (r.sheets × r.std) ≃ r.front := (Equiv.prodAssoc ..).symm

def bitsAll : QBox r.front r.E :=
  (QBox.stack r.sheets (fun p => r.bits p.1)).perm r.gather

def pack (q : ℝ) : QBox r.front r.E := trail (r.bare r.padding) r.bitsAll q

lemma pack_iso (q : ℝ) :
    (QBox.stack r.sheets (fun p => r.slab p.1 q)).Iso
      (r.pack q) r.gather (.refl _) := by
  have hh : (QBox.stack r.sheets (fun _ => r.bare r.pad)).Iso
      (r.bare r.padding) r.gather (.refl _) := iso_twice (band r.E r.E)
  unfold slab pack bitsAll
  exact iso_stack_trail hh (fun p => r.bits p.1) q

lemma bitsAll_dull : r.bitsAll.Dull :=
  dull_stack (v := fun p : r.sheets => r.bits p.1) (fun _ => r.bits_dull _)

lemma pack_good (q : ℝ) : (r.pack q).Good :=
  (good_stack (fun _ => r.slab_good _ q)).iso (r.pack_iso q)

/-- The actual contact specification. -/
def panel : Panel r.E where
  i := r.front
  P := r.pack 0
  good := r.pack_good 0
  S := r.turn r.padding
  invol _ := rfl

lemma pack_iso_turn :
    (QBox.stack r.sheets (fun p => (r.slab p.1 0).perm (r.turn r.pad))).Iso
      r.panel.Q r.gather (.refl _) := by
  rw [stack_perm_inside]
  exact (r.pack_iso 0).perm _ (r.turn _) (fun _ => rfl)

lemma w_slab [Law.VolRules] (f : Fare) (i : r.Label) (q : ℝ) :
    f.w (r.slab i q) = f.w ((r.test i).T q) := by
  rw [← f.w_iso (r.slab_iso i q), f.w_repeat ((r.test i).good q).full]

lemma bare_lit (A : Slots) : (r.bare A).Lit := (lit_band _ _).repeatOn A

lemma w_bare [Law.VolRules] (f : Fare) (A : Slots) : f.w (r.bare A) = 0 := by
  rw [bare, f.w_repeat (full_band _ _), w_band]

variable [Price.ScoreRules] [WidthAPI] [VolAPI] {f : Fare}

lemma w_pack (hf : f.h = r.h) (q : ℝ) :
    (r.L + r.N) * f.w (r.pack q) ≤ r.tally (fun i => f.w ((r.test i).T q)) + r.ρ := by
  simp_rw [← r.w_slab, ← f.w_iso (r.pack_iso q)]
  exact r.w_stack (fun i => (r.slab_good i q).full) hf

private lemma w_late (hf : f.h = r.h) (q : ℝ) :
    f.w (r.pack q) ≤ r.charge (-q) := by
  have := r.front.ne
  refine (f.w_mono (r.pack_good q).full ?_).trans
    ((f.w_add_units (r.bare_lit r.padding) (-q)).trans ?_)
  · rw [pack, trail]
    refine concat_mono le_rfl ((spreads_shift_units _ _ _).major fun c => ?_)
    exact (add_le_of_nonpos_left (r.bitsAll_dull c))
  · rw [r.w_bare, zero_add, charge, hf, card_E]

variable [StripAPI]

private lemma pack_decay (hf : f.h = r.h) : Decay (fun q => f.w (r.pack q)) := by
  intro q hq
  rw [show (10:ℝ)^(-8:ℤ) = 1e-8 by norm_num]
  rcases le_total r.M q with h|h
  · exact (mul_le_mul_of_nonneg_left (r.w_late hf q) (by positivity)).trans (r.late h)
  · refine r.tally_decay _ ?_ hq h ?_ (r.w_pack hf q)
    · intro i
      let t := r.test (some i)
      exact (t.bound hf q).crude t.k_pos t.le t.nn hq
    · exact (r.star.bound hf q).swap hq

lemma panel_gain [Prism.WireAPI] [Gen.GetsRules] (hf : f.h = r.h) : r.panel.Gain f := by
  have := r.padding.ne
  have he := f.power_pay (E := r.E) (R := r.padding) r.bitsAll
    (by rw [card_E, hf, h_sqrt])
    (by rw [hf]; exact r.h_small.trans (by norm_num))
    (r.pack_decay hf)
  unfold Panel.Gain Panel.Q
  dsimp only [panel]
  rw [pack, trail_zero]
  filter_upwards [he] with m hm J
  exact hm J

end OAI.NumberTheory.BSD.RADCOM.Sep.Plan
