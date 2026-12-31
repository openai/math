module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism.Soft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.RunnerRedoGlue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair

/-!
# Prism on the hard aperture

The label stays audible. Away from the retained slots we keep a
gap at the dressed label; the bigger discount-price gap (for some
inks, at slow offset) is inherited by sliding. In a slot, the
dressed profile is exactly the one for the retained problem, by
the calibration and sliding laws. In particular the forced solver
applies, the profile is admissible, and the slot equations and
secular decomposition make sense at literal beats.

`prismTheory` assembles the three parts: Geo (geography, estimates,
dressing), Soft (short and broad casts, trace and pinning, script)
and this file (slots and the hard cast).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc
open scoped ZoomCalc.Tablet ComplexConjugate FastAdd Matrix

namespace Prism

-- Common context retained across the internal lemmas

set_option linter.unusedSectionVars false

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book}

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [PlaneTheory]
  [BookTheory] [BarkTheory]

variable {π π' : Prism s b} {L : Lens} {m : Ink b.Wave} {i : Beat} {e : ℤˣ}
variable {f h : MF} {a : KC}

/-! ## Reading the slot -/

theorem View.lifts_slot (g : View s b) : Lifts (Function.uncurry (slot s b)) :=
  g.laws.lifts_slot.comp
    ((LiftsOn.id.fst.ink_word.post g.book.lifts_charge).add
      ((s.lifts_sound LiftsOn.id.snd).pair (LiftsOn.const _)))
    (fun _ _ => g.laws.charge_sound_mesh ..)

/-- Lift by cases in an optional argument. -/
theorem lifts_slot_cases {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T]
    (f : Option A × B → C) (no : Lifts (fun b => f (none, b)))
    (yes : Lifts (fun p : A × B => f (some p.1, p.2))) :
    Lifts f := by
  refine ⟨fun z => z.1.elim (no.model z.2) (fun x => yes.model (x, z.2)), ?_⟩
  rintro ⟨_|a, b⟩ _ z h
  · have e := reads_none_iff.mp h.fst
    exact (no.models (Set.mem_univ _) h.snd).congr (e.mono fun q => by dsimp only; rw [q]; rfl)
  obtain ⟨_, hx, e⟩ := reads_some_iff.mp h.fst
  exact (yes.models (Set.mem_univ _) (hx.pair h.snd)).congr
    (e.mono fun q => by dsimp only; rw [q]; rfl)

variable {u : b.Letter} {j : Beat}

theorem letter_twin (s : Stage) (u : b.Letter) :
    b.letterNote s (b.twin u) = (b.letterNote s u).opp := by
  have f : b.letterFreq (b.twin u) = - b.letterFreq u := by
    simp [Book.letterFreq, Book.twin]
  have g : b.letterVoice (b.twin u) = (b.letterVoice u).opp := by
    have g : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u.1 with h|h <;>
      simp [Book.letterVoice, Book.twin, h, g, Voice.opp_opp]
  rw [Book.letterNote, Book.letterNote, f, Frame.lab_neg, g]
  rfl

theorem View.hard_slot (g : View s b) (hit : slot s b m i = some (u, j)) :
    ¬SoftInk b m := by
  intro h
  have n : (freq s b m i).2 = 0 := by
    rw [freq, Prod.snd_add, h]; exact add_zero _
  have d : slot s b m i = none := g.laws.slot_axial n
  rw [hit] at d; contradiction

namespace View

variable (g : View s b)
include g

theorem pitch_side (a : b.Wave) :
    (b.side a = 1 ∧ 0 < b.pitch s a) ∨
    (b.side a = -1 ∧ b.pitch s a < 0) := by
  have d := abs_le.mp (g.book.location a)
  have t := mon_pos (-s.belt)
  change ((b.team a).side = 1 ∧ _) ∨ ((b.team a).side = -1 ∧ _)
  have signed (w : Team) : (w.side = 1 ∧ 0.05 < w.middle) ∨
      (w.side = -1 ∧ w.middle < -0.05) := by
    cases w <;> norm_num [Team.side, Team.middle]
  rcases signed (b.team a) with ⟨e, h⟩|⟨e, h⟩
  · exact Or.inl ⟨e, (div_pos_iff_of_pos_right t).mp (by linarith only [d.1, h])⟩
  · refine Or.inr ⟨e, ?_⟩
    rw [← zero_mul (mon _), ← div_lt_iff₀ t]
    linarith only [d.2, h]

omit g in
private theorem mismatch {a e : ℤˣ} {p h x : K}
    (opp : e ≠ a) (sg : (a = 1 ∧ 0 < p) ∨ (a = -1 ∧ p < 0))
    (kp : |h - p| < |h|) (kx : |x - h| < |h|)
    (far : 6 < |x|) (verge : -2 ≤ (e : ℤ)*x) :
    False := by
  have d : (0 < p ∧ 6 < x) ∨ (p < 0 ∧ x < -6) := by
    rcases le_total 0 h with hp|hp
    · rw [abs_of_nonneg hp] at kp kx
      have x0 : 0 ≤ x := by linarith only [(abs_lt.mp kx).1]
      rw [abs_of_nonneg x0] at far
      exact Or.inl ⟨by linarith only [(abs_lt.mp kp).2], far⟩
    rw [abs_of_nonpos hp] at kp kx
    have x0 : x ≤ 0 := by linarith only [(abs_lt.mp kx).2]
    rw [abs_of_nonpos x0] at far
    exact Or.inr ⟨by linarith only [(abs_lt.mp kp).1], by linarith only [far]⟩
  rcases sg with ⟨rfl, hp⟩|⟨rfl, hp⟩
  · have hm := (Int.units_eq_one_or e).resolve_left opp
    rw [hm] at verge; norm_num at verge
    rcases d with d|d <;> linarith only [d, hp, verge]
  have hm := (Int.units_eq_one_or e).resolve_right opp
  rw [hm] at verge; norm_num at verge
  rcases d with d|d <;> linarith only [d, hp, verge]

theorem opposite (hl : Live s b m i) (hit : slot s b m i = some (u, j))
    (hf : b.Cane s m (s.sound i) f) (opp : e ≠ b.side u.2) :
    Set.EqOn f 0 (Soft.verge s (e : ℤ)) := by
  have hm := g.hard_slot hit
  have low := g.hub_low hl hm
  have dp := (g.laws.slot_cue (g.card hl) hl.sector (g.full hl.tick) hit).2.2
  intro X hx
  ext r c : 1
  change f X r c = 0
  by_contra hn
  have q := g.bark.matrix.mp hf r c
  exact mismatch opp (g.pitch_side u.2)
    ((dp.high (by eprice [s.weight_pos])).abs_lt low)
    (((g.hard_near hl hm q hn).high (by eprice [s.weight_pos])).abs_lt low)
    (g.hard_support hl hm q hn).2 hx

theorem core_hard (hl : Live s b m i) (hm : ¬SoftInk b m)
    (hf : b.Cane s m (s.sound i) f) : Function.support f ⊆ Soft.core s := by
  intro X hx
  by_contra far
  apply hx
  ext r c : 1
  by_contra hn
  exact far (g.hard_support hl hm (g.bark.matrix.mp hf r c) hn).1

end View

/-! ## Pin formulas -/

variable [ModeTheory]

def pinAt (π : Prism s b) (u : b.Letter) : MF :=
  (s.keys π.G).pin (b.letterNote s u)

theorem pin_none (π : Prism s b) (no : slot s b m i = none) : π.pin m i = 0 := by
  simp only [pin, no]

theorem pin_some (π : Prism s b) (hit : slot s b m i = some (u, j)) :
    π.pin m i = s.frame.modulate (s.sound j) (π.pinAt u) := by
  simp only [pin, hit, pinAt]

namespace Valid

variable (v : π.Valid)
include v

theorem ensemble : Mode.Ensemble s := ModeTheory.ensemble v.stage
theorem board : Mode.Board s (s.keys π.G) := v.ensemble.keys v.pilot.timber

theorem playing (u : b.Letter) :
    Mode.Playing s (s.keys π.G) (b.letterNote s u) :=
  v.board.playing (v.view.laws.tuned_letterNote u)

omit v in
private theorem lifts_field {A R : Type} [Reps A R] {note : A → Note}
    (p : Note → MF)
    (l : LiftsOn (fun z : Note × K4 => p z.1 z.2) {z | s.Tuned z.1})
    (n : Lifts note)
    (t : ∀ a, s.Tuned (note a)) :
    Lifts (Function.uncurry (fun a => p (note a))) :=
  l.comp ((LiftsOn.id.fst.post n).pair LiftsOn.id.snd) (fun _ _ => t _)

theorem lifts_pinAt :
    Lifts (Function.uncurry π.pinAt) :=
  lifts_field _ v.board.liftable.pin v.view.laws.lifts_letterNote v.view.laws.tuned_letterNote

/-- The hypothesis for identifying the index field works with MF
equalities, avoiding pointwise reduction of operator formulas. -/
private theorem lifts_by_slot {p : b.Letter → MF} (P : Lifts (Function.uncurry p))
    (F : Ink b.Wave → Beat → MF)
    (no : ∀ m i, slot s b m i = none → F m i = 0)
    (yes : ∀ m i a j, slot s b m i = some (a, j) → F m i = s.frame.modulate (s.sound j) (p a)) :
    Lifts (fun z : Ink b.Wave × Beat × K4 => F z.1 z.2.1 z.2.2) := by
  let g : b.Letter × Beat → MF := fun q => s.frame.modulate (s.sound q.2) (p q.1)
  have hg : Soft.Rows g Set.univ :=
    rows_modulate s (s.lifts_sound LiftsOn.id.snd)
      ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post P)
  let bySlot : Option (b.Letter × Beat) → MF := fun o => o.elim 0 g
  have hs : Lifts (Function.uncurry bySlot) :=
    lifts_slot_cases _ (LiftsOn.const 0) (hg.mono (fun _ _ => ⟨trivial, trivial⟩))
  have e (m i) : bySlot (slot s b m i) = F m i := by
    cases d : slot s b m i with
    | none => exact (no m i d).symm
    | some q => exact (yes m i q.1 q.2 d).symm
  have sl : Lifts (fun z : Ink b.Wave × Beat × K4 => slot s b z.1 z.2.1) :=
    (LiftsOn.id.fst.pair LiftsOn.id.snd.fst).post v.view.lifts_slot
  exact ((sl.pair LiftsOn.id.snd.snd).post hs).congr fun _ _ => congrFun (e _ _) _

theorem lifts_pin : Lifts (fun z : Ink b.Wave × Beat × K4 => π.pin z.1 z.2.1 z.2.2) :=
  v.lifts_by_slot v.lifts_pinAt π.pin (fun _ _ => π.pin_none) (fun _ _ _ _ => π.pin_some)

theorem pin_ne : π.pin m i ≠ 0 ↔ slot s b m i ≠ none := by
  constructor
  · exact mt π.pin_none
  intro h
  obtain ⟨⟨a, j⟩, d⟩ := Option.ne_none_iff_exists'.mp h
  rw [π.pin_some d]
  intro hn
  have z := congrArg (s.frame.modulate (-s.sound j)) hn
  rw [Frame.modulate_zero, Frame.modulate_modulate, neg_add_cancel,
    Frame.zero_modulate] at z
  exact (v.playing a).pin_ne z

theorem price_pin (m i) : Price (-stock s) (π.pin m i) := by
  cases d : slot s b m i with
  | none => rw [π.pin_none d]; exact .zero
  | some q =>
    rw [π.pin_some (u := q.1) (j := q.2) d]
    exact s.frame.price_modulate _ ((v.playing q.1).pin_price.mono (by eprice [s.weight_pos]))

theorem lip_pin_precise (m i) (v' : π'.Valid) {p}
    (hc : Soft.ClosePilot π.G π'.G p) :
    Price (p - s.fy 10) (π.pin m i - π'.pin m i) := by
  cases d : slot s b m i with
  | none =>
    rw [π.pin_none d, π'.pin_none d, sub_self]
    exact .zero
  | some q =>
    obtain ⟨u, j⟩ := q
    rw [π.pin_some d, π'.pin_some d, ← Frame.modulate_sub]
    exact s.frame.price_modulate _ ((v.ensemble.lipschitz v.pilot.timber v'.pilot.timber hc.2
      (fun X _ => hc.1.apply X)).pin (v.view.laws.tuned_letterNote _))

theorem lip_pin (m i) (v' : π'.Valid) {z}
    (hc : Soft.ClosePilot π.G π'.G (z + overhead s)) :
    Price z (π.pin m i - π'.pin m i) :=
  (v.lip_pin_precise m i v' hc).mono (by eprice [s.weight_pos])

theorem pin_flip (m i) :
    π.pin m.flip (-i) = revF (π.pin m i) ∧ π.pin m.flip (-i) = bar (π.pin m i) := by
  cases d : slot s b m i with
  | none =>
    have d' : slot s b m.flip (-i) = none := by rw [v.view.slot_flip, d]; rfl
    rw [π.pin_none d', π.pin_none d, revF_zero, bar_zero]
    exact ⟨rfl, rfl⟩
  | some q =>
    obtain ⟨u, j⟩ := q
    have d' : slot s b m.flip (-i) = some (b.twin u, -j) := by
      rw [v.view.slot_flip, d]; rfl
    rw [π.pin_some d', π.pin_some d, Frame.revF_modulate, Frame.bar_modulate,
      pinAt, pinAt, letter_twin, s.sound_neg, (v.playing u).pin_opp, (v.playing u).rev_pin]
    exact ⟨rfl, rfl⟩

theorem pin_demod (hl : Live s b m i) :
    π.pin m (still i) = demod s i (π.pin m i) := by
  cases d : slot s b m i with
  | none =>
    have d' : slot s b m (still i) = none := by rw [v.view.slot_still hl, d]; rfl
    rw [π.pin_none d', π.pin_none d, demod, Frame.modulate_zero]
  | some q =>
    obtain ⟨u, j⟩ := q
    have d' : slot s b m (still i) = some (u, j + (still i - i)) := by
      rw [v.view.slot_still hl, d]; rfl
    rw [π.pin_some d', π.pin_some d, demod, Frame.modulate_modulate,
      s.sound_add, s.sound_sub, add_comm]

/-! ## Dressed pin and the hard band -/

private theorem shift_price (L) (hl : Live s b m i) :
    Price (s.fy 0.2) (π.damp L m i) :=
  (v.price_damp L hl).mono (by eprice [s.weight_pos])

theorem hard_band (L) (hl : Live s b m i) (hm : ¬SoftInk b m) :
    HardBand π L m i := by
  have ad := (v.view.audible hl hm (v.seed_offset L hl)).1
  have card := v.view.card hl
  have full := v.view.full hl.tick
  have pr := v.shift_price L hl
  constructor
  · rw [label_eq]; exact ad
  · intro no
    rw [label_eq]
    exact v.view.laws.gap card hl.sector full hm no pr
  · intro no slow strong
    have d : slot s b m 0 = none := by
      have t : slot s b m 0 = Option.map _ (slot s b m i) :=
        v.view.laws.slot_slow card hl.sector full .zero slow
      rw [t, no]; rfl
    rw [label_eq]
    exact v.view.laws.gap_slide card hl.sector hm
      (by eprice [s.weight_pos]) (strong hm d)
      (pr.add ((v.view.slow hl.tick slow).mono (by eprice [s.weight_pos])))
  · intro a j hit
    rw [add_comm (s.sound j)]
    obtain ⟨t, w, g⟩ := v.view.laws.slot_tuned hit pr
    refine ⟨w, g.symm, t, ?_⟩
    rw [π.pin_some hit, dress, Frame.modulate_modulate]
    exact ((v.playing a).pin_slide _).symm
  · intro f hf
    rw [label_eq]
    exact (v.cane_dress L hl hf).hard ad.low.ne_zero

theorem tine_hard (hl : Live s b m i) (hm : ¬SoftInk b m) (L)
    (hh : s.hard (π.label L m i) (π.dress L m i f)) (sym : SymF f) :
    Tine s b m i f := by
  have ad := (v.hard_band L hl hm).audible
  rw [label_eq] at hh ad
  have hf : b.Cane s m (s.sound i) f := by
    have d : b.Cane s m (π.offset L m i) (π.dress L m i f) :=
      ⟨Stage.lit_of_hard hh ad.low.ne_zero, fun _ => hl.sector⟩
    rw [← π.undress_dress L m i f]
    exact v.cane_undress hl d
  exact v.view.tine hl (v.view.seed hl.tick) hf sym
    (v.view.stored (le_refl _) ((v.view.core_hard hl hm hf).trans
      (Soft.core_subset_gap (by linarith only [Soft.w_pos s]))))

theorem tuned (hl : Live s b m i) (hm : ¬SoftInk b m) (L)
    (hs : slot s b m i ≠ none) :
    ∃ w : Voice, let l := π.label L m i
      w.Valid l ∧ s.Tuned (l.note w) ∧
        π.dress L m i (π.pin m i) = (s.keys π.G).pin (l.note w) := by
  obtain ⟨⟨_, _⟩, hit⟩ := Option.ne_none_iff_exists'.mp hs
  obtain ⟨d, f, t, h⟩ := (v.hard_band L hl hm).tuned hit
  exact ⟨_, d, f.symm ▸ t, h.trans (congrArg (s.keys π.G).pin f.symm)⟩

end Valid

/-! ## Characterizing the hard cast by cleanliness

Cleanliness at dressed pin and source fixes the answer outright.
Even in the case of guard bypass (zero source), this suffices.
We can then prove structural properties transporting cleanliness,
and do the quantitative existence part in the apertures separately.
-/

open Classical in
def ask (G : Rest) (Y f : MF) (a : KC) :=
  if f = 0 ∧ a = 0 then 0 else G.answer Y f a

def undressOut (π : Prism s b) (L : Lens) (m : Ink b.Wave) (i : Beat)
    (q : MF × KC) : MF × KC :=
  (π.undress L m i q.1, q.2)

/-- Dressed pin (the retained slot or zero). -/
abbrev flag (π : Prism s b) (L : Lens) (m : Ink b.Wave) (i : Beat) :=
  π.dress L m i (π.pin m i)

theorem cast_ask (π : Prism s b) (hm : ¬SoftInk b m) (L e i f a) :
    π.cast L e m i f a =
      π.undressOut L m i (ask π.pen (π.flag L m i) (π.dress L m i f) a) := by
  rw [cast, ite_eq_right hm]
  rfl

variable {t : KC}

theorem clean_ask {G : Rest} {l : Label} {Y : MF}
    (law : G.SlotLaw) (hc : G.Clean l Y f a h t) :
    ask G Y f a = (h, t) := by
  rw [ask]
  split
  · next z =>
      obtain ⟨rfl, rfl⟩ := z
      have d := law.answer_of_clean (law.clean_smul hc 0)
      rw [zero_smul, zero_mul, zero_smul, zero_mul] at d
      exact d.symm.trans (law.answer_of_clean hc)
  exact law.answer_of_clean hc

/-- Cleanliness for the literal output after dressing. -/
def Done (π : Prism s b) (L : Lens) (m : Ink b.Wave) (i : Beat)
    (f : MF) (a : KC) (h : MF) (t : KC) : Prop :=
  π.pen.Clean (π.label L m i) (π.flag L m i) (π.dress L m i f) a
    (π.dress L m i h) t

namespace Valid

variable [ProfileTheory]
variable (v : π.Valid)
include v

theorem slotLaw : π.pen.SlotLaw := v.valid_pen.field.toSlotLaw

theorem cast_clean (hm : ¬SoftInk b m) {l : Label}
    (hc : π.pen.Clean l (π.flag L m i) (π.dress L m i f) a (π.dress L m i h) t) :
    π.cast L e m i f a = (h, t) := by
  rw [π.cast_ask hm, clean_ask v.slotLaw hc]
  exact Prod.ext (π.undress_dress ..) rfl

theorem cast_done (hm : ¬SoftInk b m) (d : Done π L m i f a h t) :
    π.cast L e m i f a = (h, t) :=
  v.cast_clean hm d

theorem flag_ne (L) : π.flag L m i ≠ 0 ↔ slot s b m i ≠ none := by
  rw [flag, ← v.pin_ne]
  exact not_congr (by rw [← π.dress_zero L m i, (π.dress_inj ..).eq_iff, π.dress_zero])

theorem flag_goal (hf : Entry s b L m i f a) : π.flag L m i = 0 → a = 0 :=
  not_imp_not.mp (fun hn => (v.flag_ne L).mpr (hf.goal hn).2.2)

end Valid

/-! ## Availability of the pass

At the effective label we get passes both in `hard` (the sharp band)
and `Wide`. We will use the first for existence, and the second
for stability under changing the pilot.
-/

structure Clearance (s : Stage) (G : Rest) (l : Label) (Y : MF) (cost : ℝ) : Prop where
  audible : s.Audible l
  pass : G.Pass l Y (s.hard l) cost
  wide : G.Pass l Y (Wide s.bandR l) cost

theorem weaker {G : Rest} {l : Label} {Y : MF} {S : MF → Prop} {p q : ℝ}
    (pass : G.Pass l Y S p) (h : p ≤ q) : G.Pass l Y S q :=
  { pass with
    price := fun _ _ _ hf sym g f a => (pass.price hf sym g f a).mono (sub_le_sub_left h _) }

variable [ProfileTheory] [WF.HardTheory]

namespace Valid
variable (v : π.Valid)
include v

theorem hard_laws : WF.HardLaws s (s.keys π.G) :=
  WF.HardTheory.actual v.stage v.pilot.timber

private theorem clearance_gap {l : Label} {c g : ℝ} (ad : s.Audible l) (lo : 0 ≤ g)
    (hi : g ≤ s.fy 0.1) (gap : s.Gap l g) (cost : g + s.overhead ≤ c) :
    Clearance s π.pen l 0 c :=
  ⟨ad, weaker (v.hard_laws.vacant ad lo hi gap) cost,
    weaker (v.board.vacant ad lo hi gap).pass cost⟩

theorem clearance (hl : Live s b m i) (hm : ¬SoftInk b m) {τ}
    (pays : Pays s b L m i τ) :
    Clearance s π.pen (π.label L m i) (π.flag L m i) (τ/10000) := by
  have min := div_le_div_of_nonneg_right (pays_min pays) (show (0:ℝ) ≤ 10000 by norm_num)
  have band := v.hard_band L hl hm
  by_cases hs : slot s b m i ≠ none
  · obtain ⟨w, h, t, d⟩ := v.tuned hl hm L hs
    have cost : s.pinLoss ≤ τ/10000 := le_trans (by eprice [s.weight_pos]) min
    rw [flag, d]
    exact ⟨band.audible, weaker (v.hard_laws.pinned h t) cost,
      weaker (v.board.retained h t).pass cost⟩
  have z : π.flag L m i = 0 := not_ne_iff.mp ((v.flag_ne L).not.mpr hs)
  rw [z]
  have no := not_ne_iff.mp hs
  by_cases hi : rent s ≤ τ
  · have d := div_le_div_of_nonneg_right hi (show (0:ℝ) ≤ 10000 by norm_num)
    exact v.clearance_gap band.audible (by eprice [s.weight_pos]) (by eprice [s.weight_pos])
      (band.gap no) (le_trans (by eprice [s.weight_pos]) d)
  obtain big|⟨_, cheap⟩ := pays
  · exact (hi (le_trans (by eprice [s.weight_pos]) big)).elim
  have d := (cheap.resolve_left hi).2 hl
  exact v.clearance_gap band.audible (by eprice [s.weight_pos]) (by eprice [s.weight_pos])
    (band.discount_gap no d.1 d.2) (le_trans (by eprice [s.weight_pos]) min)

theorem cleared (hl : Live s b m i) (hm : ¬SoftInk b m) (L) :
    Clearance s π.pen (π.label L m i) (π.flag L m i) (overhead s / 10000) :=
  v.clearance hl hm (Or.inl le_rfl)

omit v in
theorem undress_light (π : Prism s b) {L m i f} (h : Light (π.dress L m i f)) :
    Light f := by
  rw [← π.undress_dress L m i f]
  exact h.modulate _ _

theorem light_pin (hl : Live s b m i) (hm : ¬SoftInk b m) :
    Light (π.pin m i) :=
  undress_light π (v.cleared hl hm ⟨True, 0, 0⟩).pass.slot_light

theorem tine_pin (hl : Live s b m i) :
    Tine s b m i (π.pin m i) := by
  by_cases no : slot s b m i = none
  · rw [π.pin_none no]
    exact .zero v.view.bark
  obtain ⟨⟨_, _⟩, hit⟩ := Option.ne_none_iff_exists'.mp no
  have hm := v.view.hard_slot hit
  exact v.tine_hard hl hm _ (v.cleared hl hm ⟨True, 0, 0⟩).pass.slot (v.light_pin hl hm).sym

theorem pinLaw : π.PinLaw where
  lifts_pin := v.lifts_pin
  pin_ne := v.pin_ne
  tine_pin := v.tine_pin
  verge_pin hl hit := fun opp => v.view.opposite hl hit (v.tine_pin hl).toCane opp
  price_pin := v.price_pin
  lip_pin m i := fun v' => v.lip_pin m i v'
  pin_rev m i := (v.pin_flip m i).1
  pin_conj m i := (v.pin_flip m i).2

/-! ## Solving in the hard band -/

theorem exists_done (hl : Live s b m i) (hm : ¬SoftInk b m)
    (hf : Entry s b L m i f a) :
    ∃ h t, Done π L m i f a h t ∧ Tine s b m i h := by
  have pass := (v.cleared hl hm L).pass
  have hard := (v.hard_band L hl hm).hard hf.toCane
  have sym := π.sym_dress L m i hf.sym
  have c := pass.solves hard sym (v.flag_goal hf)
  have map := pass.maps hard sym (v.flag_goal hf)
  generalize π.pen.answer (π.flag L m i) (π.dress L m i f) a = r at c map
  refine ⟨π.undress L m i r.1, r.2, ?_, v.tine_hard hl hm L ?_ ?_⟩
  · rw [Done, dress_undress]
    exact c
  · rw [dress_undress]
    exact map
  · exact π.sym_undress _ _ _ c.light.sym

theorem done_exit (hl : Live s b m i) (hm : ¬SoftInk b m)
    (w : L.Valid s) (e)
    (d : Done π L m i f a h t) (hh : Tine s b m i h) :
    π.ExitOut L e m i f a (h, t) := by
  have core := v.view.core_hard hl hm hh.toCane
  unfold Done at d
  change π.Exit _ _ _ _ _ _ h t
  refine ⟨hh, ⟨core.trans (Soft.core_subset_gap (rim_le w)), fun _ => core⟩,
    fun ht => ⟨hl, hm, (v.flag_ne L).mp (mt d.noSlot ht)⟩, fun g => (hm g).elim,
    fun _ => ⟨undress_light π d.light, ?_, ?_⟩,
    fun _ _ => d⟩
  · apply π.dress_inj L m i
    rw [keep_dress, dress_add, Ld, dress_undress, dress_smul]
    exact d.eqn
  · exact (Frame.listen_modulate ..).symm.trans d.obs

theorem done_price (hl : Live s b m i) (hm : ¬SoftInk b m)
    (hf : Entry s b L m i f a) (d : Done π L m i f a h t)
    {τ p} (pays : Pays s b L m i τ) (hp : Price p (f, a)) :
    Price (p - τ / 10000) (h, t) := by
  have g := (v.clearance hl hm pays).pass.price ((v.hard_band L hl hm).hard hf.toCane)
    (π.sym_dress L m i hf.sym) (v.flag_goal hf) (π.price_dress _ _ _ hp.fst) hp.snd
  rw [v.slotLaw.answer_of_clean d] at g
  rw [← π.undress_dress L m i h]
  exact (π.price_undress L m i g.fst).pair g.snd

/-! ## Stability

Untwist both problems to the same dressed label for the comparison.
Crucially the literal profile and second solution also belong to
the right literal aperture. So when we dress them at the first
shift they are again in its precise hard band. No overlap
construction is needed for these wide-band comparisons, and
neither source nor profile need differentiate a frequency cutoff.
-/

theorem done_lip (hl : Live s b m i) (hm : ¬SoftInk b m)
    (v' : π'.Valid) {p z} (hc : π.Close π' (z + overhead s))
    (hf : Entry s b L m i f a) (hp : Price p (f, a))
    (d : Done π L m i f a h t) {g c} (d' : Done π' L m i f a g c)
    (hg : Tine s b m i g) :
    Price (p + z) ((h, t) - (g, c)) := by
  have cl := v.cleared hl hm L
  have le : z + overhead s - s.fy 10 ≤ z + overhead s := by eprice [s.weight_pos]
  have st : Mode.Stability s π.pen π'.pen (z + overhead s - s.fy 10) :=
    v.ensemble.stability v.pilot.timber v'.pilot.timber (hc.1.2.mono le)
      (fun X _ => (hc.1.1.apply X).mono le)
  let δ := π'.damp L m i - π.damp L m i
  have twist (u) : s.frame.modulate δ (π.dress L m i u) = π'.dress L m i u := by
    rw [dress, Frame.modulate_modulate, show δ + π.damp L m i = _ from sub_add_cancel ..]
    rfl
  have wide {u} (hu : Tine s b m i u) : Wide s.bandR (π.label L m i) (π.dress L m i u) :=
    v.stage.fieldStage.wide cl.audible ((v.hard_band L hl hm).hard hu.toCane)
  have q := v'.done_price hl hm hf d' (Or.inl le_rfl) hp
  have price : Price (p+z)
      ((π.dress L m i g, c) - π.pen.answer (π.flag L m i) (π.dress L m i f) a) := by
    refine (st.modulated (l' := π'.label L m i) (Y' := π.dress L m i (π'.pin m i))
      (δ := δ) cl.audible cl.wide ?_ ((v'.light_pin hl hm).modulate ..)
      (wide (v'.tine_pin hl)) ?_ ((v.lip_damp L m i hc).sub_symm.mono le)
      (((v'.price_damp L hl).sub (v.price_damp L hl)).mono (by eprice [s.weight_pos]))
      (wide hf.toTine) (π.sym_dress _ _ _ hf.sym) (v.flag_goal hf) ?_ (wide hg)
      ((π.price_dress _ _ _ q.fst).pair q.snd)).mono ?_
    · intro hn
      have no := not_ne_iff.mp (fun h => (v.flag_ne L).mpr h hn)
      rw [π'.pin_none no, dress_zero]
    · rw [flag, ← dress_sub]
      exact π.price_dress _ _ _ (v.lip_pin_precise m i v' hc.1).sub_symm
    · rw [twist, twist, twist]
      exact Rest.Clean.toSolution d'
    · eprice [s.weight_pos]
  rw [v.slotLaw.answer_of_clean d, Prod.mk_sub_mk, ← dress_sub] at price
  apply Price.sub_symm
  rw [Prod.mk_sub_mk, ← π.undress_dress L m i (g - h)]
  exact (π.price_undress L m i price.fst).pair price.snd

/-! ## The hard branch -/

theorem hard_cell (w : L.Valid s)
    (hm : ¬SoftInk b m) (hl : Live s b m i) :
    Cell π L e m i := by
  constructor
  · intro _ _ hf
    obtain ⟨h, t, d, n⟩ := v.exists_done hl hm hf
    rw [v.cast_done hm d]
    exact v.done_exit hl hm w e d n
  · intro _ _ _ _ hf hg
    obtain ⟨h, t, d, _⟩ := v.exists_done hl hm hf
    obtain ⟨g, c, d', _⟩ := v.exists_done hl hm hg
    rw [v.cast_done hm d, v.cast_done hm d', Prod.mk_add_mk]
    exact v.cast_done hm (by rw [Done, dress_add, dress_add]; exact v.slotLaw.clean_add d d')
  · intro z _ _ hf
    obtain ⟨h, t, d, _⟩ := v.exists_done hl hm hf
    rw [v.cast_done hm d]
    change _ = (z • h, z * t)
    exact v.cast_done hm (by rw [Done, dress_smul, dress_smul]; exact v.slotLaw.clean_smul d z)
  · intro _ _ hf
    obtain ⟨h, t, d, _⟩ := v.exists_done hl hm hf
    rw [v.cast_done hm d]
    change _ = (revF h, t)
    apply v.cast_clean (l := -π.label L m i) (mt v.view.soft_flip.mp hm)
    rw [v.dress_rev, v.dress_rev, flag, (v.pin_flip m i).1, v.dress_rev]
    exact v.slotLaw.clean_rev (v.pilot.reversible.pen _) d
  · intro _ _ hf
    obtain ⟨h, t, d, _⟩ := v.exists_done hl hm hf
    rw [v.cast_done hm d]
    change _ = (bar h, conj t)
    apply v.cast_clean (l := -π.label L m i) (mt v.view.soft_flip.mp hm)
    rw [v.dress_bar, v.dress_bar, flag, (v.pin_flip m i).2, v.dress_bar]
    exact v.slotLaw.clean_bar d
  · intro _ _ hd hf
    obtain ⟨h, t, d, _⟩ := v.exists_done hl hm hf
    rw [v.cast_done hm d]
    change _ = (demod s i h, t)
    apply v.cast_clean (l := π.label L m i) hm
    rw [flag, v.pin_demod hl, v.dress_demod hd, v.dress_demod hd, v.dress_demod hd]
    exact d
  · intro _ _ _ _ pays hf hp
    obtain ⟨h, t, d, _⟩ := v.exists_done hl hm hf
    rw [v.cast_done hm d]
    exact v.done_price hl hm hf d pays hp
  · intro π' _ _ _ _ _ v' hc pays hf hp
    obtain ⟨h, t, d, _⟩ := v.exists_done hl hm hf
    obtain ⟨g, c, d', n⟩ := v'.exists_done hl hm hf
    rw [v.cast_done hm d, v'.cast_done hm d']
    exact (v.done_lip hl hm v' hc hf hp d d' n).mono (by linarith only [pays_nonneg pays])

/-! ### Liftability

For family liftability the restriction to working labels need
not itself be liftable. We use the guarded solver lemma.
-/

section
variable {A R : Type} [Reps A R] {U : Set A}

omit v in
private theorem rowsOut_iff (p : A → MF × KC) :
    RowsOut p U ↔
      LiftsOn (Function.uncurry (fun x => (p x).1)) (U ×ˢ Set.univ) ∧
      LiftsOn (fun x => (p x).2) U :=
  ⟨fun h => ⟨h.rows, h.sec⟩, fun h => ⟨h.1, h.2⟩⟩

private theorem rows_ask {l : A → Label} {Y f : A → MF} {a : A → KC}
    (ll : LiftsOn l U) (yl : Soft.Rows Y U) (fl : Soft.Rows f U) (al : LiftsOn a U)
    (V : Set A) (usable : ∀ x ∈ U, f x ≠ 0 ∨ a x ≠ 0 → x ∈ V)
    {c} (clear : ∀ x ∈ U ∩ V, Clearance s π.pen (l x) (Y x) c)
    (hard : ∀ x ∈ U ∩ V, s.hard (l x) (f x))
    (sym : ∀ x ∈ U ∩ V, SymF (f x))
    (goal : ∀ x ∈ U ∩ V, Y x = 0 → a x = 0) :
    RowsOut (fun x => ask π.pen (Y x) (f x) (a x)) U :=
  (rowsOut_iff _).mpr (v.slotLaw.liftsOn_answer_tame usable
    (fun x hx => v.stage.fieldStage.boxed (clear x hx).audible)
    (fun x hx => (clear x hx).pass) (ll.mono Set.inter_subset_left)
    (yl.rmono Set.inter_subset_left) fl al hard sym goal)

variable {m : A → Ink b.Wave} {i : A → Beat}

open ZoomCalc.LiftsOn in
theorem lifts_label (L) (hm : LiftsOn m U) (hi : LiftsOn i U) :
    LiftsOn (fun x => π.label L (m x) (i x)) U := by
  have h := ((hm.ink_word.post v.book.lifts_charge).add
    ((s.lifts_sound hi).pair (const (0 : K)))).add
      (((hm.pair hi).post (v.lifts_damp L)).pair (const 0))
  exact (((const _).mul (((const _).mul h.fst).add ((const _).mul h.snd))).pair
    ((const _).mul h.snd)).pair (((const _).mul h.fst).add ((const _).mul h.snd))

theorem rows_flag (L) (hm : LiftsOn m U) (hi : LiftsOn i U) :
    Soft.Rows (fun x => π.flag L (m x) (i x)) U := by
  have pr : LiftsOn (fun z => z.1) (U ×ˢ (Set.univ : Set K4)) := LiftsOn.id.fst
  exact v.rows_dress L hm hi
    (((hm.comp pr (fun _ h => h.1)).pair
      ((hi.comp pr (fun _ h => h.1)).pair LiftsOn.id.snd)).post v.lifts_pin)

private theorem rows_wrap (L) (hm : LiftsOn m U) (hi : LiftsOn i U)
    {p : A → MF × KC} (hp : RowsOut p U) :
    RowsOut (fun x => π.undressOut L (m x) (i x) (p x)) U :=
  ⟨v.rows_undress L hm hi hp.rows, hp.sec⟩

end

theorem hard_branch (w : L.Valid s) (e) :
    Branch π L e (fun m => ¬SoftInk b m) where
  zero hm i := by
    rw [π.cast_ask hm, dress_zero, ask, ite_eq_left (And.intro rfl rfl)]
    exact Prod.ext (π.undress_zero ..) rfl
  live hm hl := v.hard_cell w hm hl
  rows := by
    intro A R _ U m i f a lm li lf la hf hm
    refine (v.rows_wrap L lm li
      (v.rows_ask (v.lifts_label L lm li) (v.rows_flag L lm li)
        (v.rows_dress L lm li lf) la {x | Live s b (m x) (i x)} ?_
        (fun x h => v.cleared h.2 (hm x h.1) L)
        (fun x h => (v.hard_band L h.2 (hm x h.1)).hard (hf x h.1).toCane)
        (fun x h => π.sym_dress _ _ _ (hf x h.1).sym)
        (fun x h => v.flag_goal (hf x h.1)))).congr
      fun x h => (π.cast_ask (hm x h) ..).symm
    intro x hx d
    rcases d with d|d
    · exact (hf x hx).live (fun g => d (by rw [g, dress_zero]))
    exact ((hf x hx).goal d).1

/-! ## Assembly -/

variable [Soft.Brief] [Soft.Pins] [Soft.Edge] [Soft.Sew]

omit v in
private theorem combined (w : L.Valid s) : Combined s b L := fun v e =>
  merge_branch v.view.lifts_soft (v.soft_branch w e) (v.hard_branch w e)
    (fun _ _ => id) (fun _ _ => id)

theorem bandLaw : BandLaw π where
  hard_band L := v.hard_band L
  soft_label L := v.soft_label L
  pad_mid _ := v.pad_mid
  hard_mid := v.hard_mid
  warp_in L := fun hl _ => v.warp_in L hl
  plume_in := v.plume_in

theorem envelopeLaw : EnvelopeLaw π where
  tine_demod := v.view.tine_demod
  entry_demod := v.view.entry_demod
  pin_demod := v.pin_demod
  cast_demod := by
    intro L w hd e m i f a hf
    exact (v.cell (combined w) e m i).still hd hf
  mark_demod := v.mark_demod
  bind_demod hd := fun hf => v.bind_demod hd hf
  thread_still := thread_still
  needle_demod := π.needle_demod

theorem package : Laws π where
  toMapLaw := v.view.mapLaw
  toBaseLaw := v.baseLaw
  toDampLaw := v.dampLaw
  toPinLaw := v.pinLaw
  toBandLaw := v.bandLaw
  toBindLaw := v.bindLaw
  toMarkLaw := v.markLaw
  toNeedleLaw := v.needleLaw
  toEnvelopeLaw := v.envelopeLaw
  casting w := v.casting (combined w)

end Valid
end Prism

theorem prismTheory
    [Request] [Design] [Forecast]
    [ArcTheory] [ElemTheory] [IntegrationTheory] [PlaneTheory] [BookTheory] [BarkTheory]
    [ModeTheory] [ProfileTheory] [WF.HardTheory]
    [Soft.Brief] [Soft.Pins] [Soft.Edge] [Soft.Sew] :
    PrismTheory where
  mapLaw s b := Prism.View.mapLaw ⟨s, b⟩
  laws h := h.package

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Pod.prismTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod
