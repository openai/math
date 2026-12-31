module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetHarbor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Prism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldWindow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysPrimCounter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Cold
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Recognition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Primitive response interface

ADS jbelt. Results needed from the cold emission solve:

* Action coefficients on locks and probes (also including test
  insertions with the amplitude counterterms). Normalized to unit
  amplitudes, with note frequencies as in that solve; in particular
  one must compensate a slow frequency when playing a probe.
* The corresponding pair and bond coefficients. Also one frequency
  derivative and the Ward moment on a pair.
* A price estimate saving even for words longer than a probe.
  This is sensitive to every factor of the common scale: the wavefront
  method.

After preparatory material on the primitive returns (below),
we collect the required results (`PrimTheory`) and give supplementary
lemmas.

## Primitive returns in a catalog

Locks and probes have no slot or soft exit on a proper
nonempty subinteraction, other than singleton and complementary
slots. The combinatorial part is
proved using **the smaller side** of a complementary pair: a slot
would close it up at the cost of one letter. Thus one doesn't need
sharp parity information at nearly full length.

The same argument applies to quartic balanced terms on a bond,
allowing also purely balanced pairs to exit. In all cases the
complementary slot is present exactly at slow total beat.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped ZoomCalc.Tablet

namespace Ink
variable {A : Type} {m n : Ink A}

/-- The two orientations. -/
def duo (a : A) : Ink A := {(1, a), (-1, a)}

@[simp] theorem card_duo (a : A) : (duo a).card = 2 := rfl

@[simp] theorem mem_duo {a : A} {i : ℤˣ × A} : i ∈ duo a ↔ i.2 = a := by
  rcases i with ⟨u, j⟩
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp [duo]

@[simp] theorem word_duo (a : A) : (duo a).word = 0 := by
  simp [duo, Multiset.insert_eq_cons]

@[simp] theorem flip_duo (a : A) : (duo a).flip = duo a := by
  simp [duo, Multiset.insert_eq_cons]
  exact Multiset.pair_comm _ _

@[simp] theorem nodup_duo (a : A) : (duo a).Nodup := by
  simp [duo]

theorem singleton_word_ink (a : ℤˣ × A) : (word {a}).ink = {a} := by
  rw [word_singleton, Word.ink_single_unit]

theorem word_zero_cost (h : m.word = 0) (hm : m ≠ 0) : 2 ≤ m.card := by
  by_contra! hl
  have : 0 < m.card := Nat.pos_of_ne_zero (by simpa)
  rcases Multiset.card_eq_one.mp (show m.card = 1 by omega) with ⟨a, rfl⟩
  have := singleton_word_ink a
  rw [h, Word.ink_zero] at this
  simp at this

theorem ink_word_slack (h : m.word.ink ≠ m) : m.word.len + 2 ≤ m.card := by
  obtain ⟨x, e⟩ := exists_add_of_le m.ink_word_le
  have h₁ := congrArg Multiset.card e
  have h₂ := congrArg word e
  rw [Multiset.card_add] at h₁
  rw [word_add, Word.word_ink, left_eq_add] at h₂
  rw [h₁]
  refine Nat.add_le_add_left (word_zero_cost h₂ ?_) _
  rintro rfl
  exact h (by simpa using e.symm)

theorem ink_word_down (h : m.word.ink = m) (hn : n ≤ m) : n.word.ink = n := by
  obtain ⟨x, rfl⟩ := exists_add_of_le hn
  rw [ink_word_eq_iff, word_add, Multiset.card_add] at h
  rw [ink_word_eq_iff]
  have := n.len_word_le
  have := x.len_word_le
  have := Word.len_add_le n.word x.word
  omega

end Ink

namespace Word

theorem clean {A : Type} {w : Word A} (h : ∀ i, |w i| ≤ 1) :
    w.ink.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  rintro ⟨u, a⟩
  rw [count_ink]
  have := abs_le.mp (h a)
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp <;> omega

end Word

/-! ## Primitive inks -/

namespace Prim
open Pod
variable [Zoom] [Request] [Design] [Forecast]

private theorem size_cap (s : Stage) : s.shelves+1 < s.storeCap := by eprice []
private theorem shelf_room (s : Stage) : 4 ≤ s.shelves := by eprice []

/-- The inks used for primitive action computations. -/
structure Chord (s : Stage) (b : Book) (m : Ink b.Wave) : Prop where
  size : 2 ≤ m.card
  cap : m.card ≤ s.shelves
  loc : b.Local s m
  clean : m.Nodup
  clear : b.Clear m
  shape : m.word.ink = m ∨ m.word = 0 ∧ m.card ≤ 4
  close {n k : Ink b.Wave} : n ≤ m → 2 * n.card ≤ m.card →
    k.card ≤ 1 → b.Clear (n+k) → (n+k).word = 0

variable {s : Stage} {b : Book} {m n k : Ink b.Wave}
namespace Chord
variable (h : Chord s b m)
include h

theorem smaller (hn : n ≤ m) : n.card ≤ s.shelves :=
  (Multiset.card_le_card hn).trans h.cap

theorem fits (hn : n ≤ m) : n.card < s.storeCap :=
  lt_of_le_of_lt ((h.smaller hn).trans (Nat.le_succ _)) (size_cap _)

theorem sector (hn : n ≤ m) : b.Sector s n := (h.loc.mono hn).sector

/-- Charges on the minority side have no cancellation unless fully balanced. -/
theorem sealed (hn : n ≤ m) (hc : 2*n.card ≤ m.card) (hw : n.word ≠ 0) :
    n.word.ink = n := by
  rcases h.shape with g|⟨_, g⟩
  · exact Ink.ink_word_down g hn
  by_contra hh
  have := Ink.ink_word_slack hh
  have := Word.len_eq_zero.not.mpr hw
  omega

theorem complement {n' : Ink b.Wave} (e : m = n + n')
    (hn : n ≠ 0) (hn' : n' ≠ 0) :
    n.word = 0 ↔ n'.word = 0 := by
  subst m
  rcases h.shape with g|⟨g, _⟩
  · rw [← Word.ink_eq_zero, ← Word.ink_eq_zero (w := n'.word),
        Ink.ink_word_down g le_self_add, Ink.ink_word_down g le_add_self]
    exact iff_of_false hn hn'
  rw [Ink.word_add, add_eq_zero_iff_eq_neg] at g
  rw [g, neg_eq_zero]

variable (hb : b.Valid s)
include hb

theorem soft_war : SoftInk b m := by
  rw [SoftInk, hb.charge_of_clear h.clear]

private theorem minority (hn : n ≤ m) (hc : 2*n.card ≤ m.card) (hw : SoftInk b n) :
    n.word = 0 := by
  have cl := hb.clear (h.fits hn).le (h.loc.mono hn) hw
  simpa using h.close (k := 0) hn hc (by simp) (by simpa)

/-- Proper returns are balanced. -/
theorem balanced (hn : n < m) (hw : SoftInk b n) : n.word = 0 := by
  by_cases c : 2*n.card ≤ m.card
  · exact h.minority hb hn.le c hw
  obtain ⟨k, rfl⟩ := exists_add_of_le hn.le
  rw [Multiset.card_add] at c
  have hn0 : n ≠ 0 := by rintro rfl; simp at c
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  rw [h.complement rfl hn0 hk]
  apply h.minority hb le_add_self (by rw [Multiset.card_add]; omega)
  have := h.soft_war hb
  rwa [SoftInk, Ink.word_add, b.charge_add, Prod.snd_add, hw, zero_add] at this

omit h hb [Request] [Design] [Forecast] in
private theorem twin_word (a : b.Letter) :
    Ink.word {b.twin a} = -Ink.word {a} := by
  simpa only [Book.twin, Ink.flip_singleton] using Ink.word_flip {a}

omit h hb [Request] [Design] [Forecast] in
private theorem twin_freq (a : b.Letter) :
    b.letterFreq (b.twin a) = -b.letterFreq a := by
  rw [← b.charge_singleton, twin_word, b.charge_neg, b.charge_singleton]

variable (hs : s.Valid) [BookTheory]
include hs

theorem complement_slot {a : b.Letter}
    (e : m = n + {a}) (hc : (b.cue m).1 = 0) :
    b.slot s (b.charge n.word) = some (b.twin a, b.cue m) := by
  have ok := (hb.allows_cue m).mono (show _ ≤ s.fullWidth by eprice [s.weight_pos])
  rw [(hb.laws hs).slot_eq_some]
  refine ⟨hc, ok.1, ok.mem_beats le_rfl, ?_⟩
  rw [← hb.charge_of_clear h.clear, e, Ink.word_add, b.charge_add,
    b.charge_singleton, twin_freq, add_comm _ (b.letterFreq _), neg_add_cancel_left]

theorem only (hn : n ≤ m) {a : b.Letter} {i : Beat}
    (hit : b.slot s (b.charge n.word) = some (a, i)) :
    n = {a} ∨ (m = n + {b.twin a} ∧ (b.cue m).1 = 0) := by
  have ht := hb.laws hs
  have nz : (b.charge n.word).2 ≠ 0 := by
    intro e
    rw [ht.slot_axial e] at hit
    contradiction
  have nw : n.word ≠ 0 := by
    intro e
    exact nz (by rw [e, b.charge_zero]; rfl)
  obtain ⟨close, cue, near⟩ := ht.slot_cue (a := a) (j := i)
    (h.fits hn) (h.sector hn) s.allows_zero
    (by rw [s.sound_zero, show ((0, 0) : Freq) = 0 from rfl, add_zero]; exact hit)
  rw [zero_add] at cue
  by_cases c : 2*n.card ≤ m.card
  · left
    have z := h.close hn c (by simp) close
    rw [Ink.word_add, twin_word, add_neg_eq_zero] at z
    rw [← h.sealed hn c nw, z, Ink.singleton_word_ink]
  right
  obtain ⟨k, rfl⟩ := exists_add_of_le hn
  rw [Multiset.card_add] at c
  have hm := hb.charge_of_clear h.clear
  rw [Ink.word_add, b.charge_add] at hm
  have eq : (b.charge k.word).2 = -(b.charge n.word).2 :=
    add_eq_zero_iff_neg_eq.mp (congrArg Prod.snd hm) |>.symm
  have kw : k.word ≠ 0 := by
    intro z
    rw [z, b.charge_zero, Prod.snd_zero, eq_comm, neg_eq_zero] at eq
    exact nz eq
  have ck : 2*k.card ≤ (n+k).card := by rw [Multiset.card_add]; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (show n ≠ 0 from fun e => nw (e ▸ rfl))
  have pn : Price 0 (b.hub s n - b.pitch s x.2) :=
    hb.near (h.fits hn).le (h.loc.mono hn) nz x hx
  have hits := ht.slot_eq_some.mp hit
  have cl : b.Clear (k + {a}) := by
    apply hb.clear
    · have := h.fits (le_add_self : k ≤ n+k)
      simpa using this
    · refine (h.loc.mono le_add_self).add (.singleton _) ?_
      intro y hy z hz
      obtain rfl := Multiset.mem_singleton.mp hz
      exact (h.loc y (Multiset.mem_add.mpr (.inr hy)) x (Multiset.mem_add.mpr (.inl hx))).sub_trans
        (pn.sub_symm.sub_trans near)
    rw [Ink.word_add, b.charge_add, Prod.snd_add, eq, hits.2.2.2, Prod.snd_add, add_zero,
      b.charge_singleton, neg_add_cancel]
  have z := h.close le_add_self ck (by simp) cl
  rw [Ink.word_add, add_eq_zero_iff_eq_neg, ← twin_word] at z
  have e : k = {b.twin a} := by
    rw [← h.sealed le_add_self ck kw, z, Ink.singleton_word_ink]
  rw [e, ← cue]
  exact ⟨rfl, hits.1⟩

end Chord

/-! ## Finding chords -/

variable [BookTheory]

theorem lock_min (hb : b.Valid s) (hs : s.Valid) (l : b.Lock) :
    5 ≤ (b.lock l).len := by
  rcases hb.lock_team l with h|h
  · rw [(hb.laws hs).reserve_len h]
    eprice []
  rcases (hb.laws hs).tanner_len h with e|e <;> rw [e] <;> eprice []

theorem probe_min (hb : b.Valid s) (hs : s.Valid) (p : b.Probe) :
    5 ≤ (b.probe p).len := by
  exact le_trans (by eprice []) ((hb.laws hs).probe_len_bounds p).1.le

private theorem close_of_short (hb : b.Valid s) (hs : s.Valid)
    (cap : m.card ≤ s.storeCap) (cl : b.Clear m)
    (res : ∀ (l : b.Lock) (_ : b.lockTeam l = .reserve) u, ¬ b.dir l u ≤ m)
    (tan : b.amount m .tanNode < s.H) (probe : ∀ p u, ¬ b.path p u ≤ m) :
    m.word = 0 := by
  have h := hb.laws hs
  have z (l : b.Lock) : b.narrator m (.inl l) = 0 := by
    by_contra nz
    rcases hb.lock_team l with r|t
    · obtain ⟨u, hu⟩ := h.read_res cap nz r
      exact res l r u hu
    exact tan.not_ge (h.read_tan cap nz t)
  have e : b.narrator m = 0 := by
    ext (l|p)
    · exact z l
    by_contra nz
    obtain ⟨u, hu⟩ := h.intact_probe (p := p) cap nz (fun l _ => z l)
    exact probe p u hu
  rw [(b.clearVia_narrator cl).1, e, b.read_zero]

omit [BookTheory] [Request] [Design] [Forecast] [Zoom] in
private theorem ink_card {A : Type} (w : Word A) (u : ℤˣ) :
    (Word.ink ((u : ℤ) • w)).card = w.len := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp [Word.len]

omit [Request] [Design] [Forecast] [BookTheory] in
/-- A word that fits must touch the majority ink. -/
private theorem touch (w : Word b.Wave) (h : ¬ w.len ≤ 1) (u : ℤˣ)
    (hm : n ≤ m) (hk : k.card ≤ 1)
    (fit : Word.ink ((u : ℤ) • w) ≤ n + k) :
    ∃ a ∈ m, a.2 ∈ w.support := by
  classical
  by_contra! g
  let p (a : b.Letter) := a.2 ∈ w.support
  have z : n.countP p = 0 :=
    Multiset.countP_eq_zero.mpr (fun a ha => g a (Multiset.mem_of_le hm ha))
  have t := Multiset.countP_le_of_le p fit
  rw [Multiset.countP_add, z, zero_add, Multiset.countP_eq_card.mpr _, ink_card] at t
  · exact h (t.trans ((Multiset.countP_le_card ..).trans hk))
  rintro ⟨v, a⟩ ha
  have hw := Finsupp.mem_support_iff.mp (Word.mem_support_iff.mpr ⟨v, ha⟩)
  exact Finsupp.mem_support_iff.mpr (fun e => hw (by simp [e]))

omit [BookTheory] in
private theorem ink_cap (hm : m.card ≤ s.shelves) (nle : n ≤ m)
    (hk : k.card ≤ 1) : (n+k).card ≤ s.storeCap := by
  rw [Multiset.card_add]
  exact (Nat.add_le_add ((Multiset.card_le_card nle).trans hm) hk).trans (size_cap _).le

theorem chord_lock (hb : b.Valid s) (hs : s.Valid) (l : b.Lock) :
    Chord s b (b.lock l).ink := by
  have H := hb.laws hs
  have cap := (H.lock_len l).2.trans (show _ ≤ s.shelves by eprice [])
  refine ⟨(lock_min hb hs l).trans' (by decide), cap, hb.lock_local l,
    Word.clean (hb.lock_simple l), .lock l, Or.inl (by rw [Word.word_ink]), ?_⟩
  intro n k hn c hk cl
  change _ ≤ (b.lock l).len at c
  have cH : (b.lock l).len ≤ s.H + 1 := by
    rcases hb.lock_team l with r|t
    · rw [H.reserve_len r]
      eprice []
    rcases H.tanner_len t with e|e <;> omega
  have big : 5 ≤ s.H := by eprice []
  have short : (n+k).card < s.H := by rw [Multiset.card_add]; omega
  apply close_of_short hb hs (ink_cap cap hn hk) cl
  · intro l' hl' u fit
    have size := lock_min hb hs l'
    obtain ⟨a, ha, ha'⟩ := touch (b.lock l') (by omega) u hn hk fit
    obtain rfl := hb.res_uniq l' l a.2 hl' ha' (Word.mem_support_iff.mpr ⟨_, ha⟩)
    have f := Multiset.card_le_card fit
    rw [Book.dir, ink_card, Multiset.card_add] at f
    omega
  · exact lt_of_le_of_lt (Multiset.countP_le_card ..) short
  · intro p u fit
    have f := Multiset.card_le_card fit
    rw [Book.path, ink_card] at f
    exact short.not_ge ((le_trans (by eprice []) (H.probe_len_bounds p).1.le).trans f)

theorem chord_probe (hb : b.Valid s) (hs : s.Valid) (p : b.Probe) :
    Chord s b (b.probe p).ink := by
  have H := hb.laws hs
  have cap := (H.probe_len_bounds p).2.trans (show _ ≤ s.shelves by eprice [])
  refine ⟨(probe_min hb hs p).trans' (by decide), cap, hb.probe_local p,
    Word.clean (hb.probe_simple p), .probe p, Or.inl (by rw [Word.word_ink]), ?_⟩
  intro n k hn c hk cl
  change _ ≤ (b.probe p).len at c
  have weight {a : b.Letter} (ha : a ∈ (b.probe p).ink) : b.weight a.2 = .tanPort :=
    hb.probe_support p _ (Word.mem_support_iff.mpr ⟨_, ha⟩)
  apply close_of_short hb hs (ink_cap cap hn hk) cl
  · intro l hl u fit
    have size := lock_min hb hs l
    obtain ⟨a, ha, hal⟩ := touch (b.lock l) (by omega) u hn hk fit
    have := hb.lock_support l a.2 hal
    rw [Book.team, weight ha, hl] at this
    contradiction
  · rw [Book.amount, Multiset.countP_add, Multiset.countP_eq_zero.mpr _, zero_add]
    · exact lt_of_le_of_lt ((Multiset.countP_le_card ..).trans hk) (by eprice [])
    intro a ha
    rw [weight (Multiset.mem_of_le hn ha)]
    decide
  · intro q u fit
    have size := probe_min hb hs q
    obtain ⟨a, ha, haq⟩ := touch (b.probe q) (by omega) u hn hk fit
    obtain rfl := hb.probe_uniq q p a.2 haq (Word.mem_support_iff.mpr ⟨_, ha⟩)
    have f := Multiset.card_le_card fit
    rw [Book.path, ink_card, Multiset.card_add] at f
    omega

private theorem chord_balanced (hb : b.Valid s) (hs : s.Valid)
    (hn : m.Nodup) (hz : m.word = 0)
    (h₂ : 2 ≤ m.card) (h₄ : m.card ≤ 4) (hl : b.Local s m) : Chord s b m := by
  have cap := h₄.trans (shelf_room s)
  refine ⟨h₂, cap, hl, hn, .of_zero hz, .inr ⟨hz, h₄⟩, ?_⟩
  intro n k h c hk cl
  apply (hb.laws hs).no_clear (ink_cap cap h hk) cl
    ((Multiset.countP_le_card ..).trans (by rw [Multiset.card_add]; omega))

omit [BookTheory] in
private theorem duo_loc (i : b.Wave) : b.Local s (Ink.duo i) := by
  intro a ha c hc
  rw [Ink.mem_duo.mp ha, Ink.mem_duo.mp hc, sub_self]
  exact .zero

theorem chord_duo (hb : b.Valid s) (hs : s.Valid) (i : b.Wave) :
    Chord s b (Ink.duo i) := chord_balanced hb hs (by simp) (by simp) (by simp) (by simp)
  (duo_loc i)

theorem chord_bond (hb : b.Valid s) (hs : s.Valid) (i : b.Wave) :
    Chord s b (Ink.duo i + Ink.duo (b.bond i)) := by
  apply chord_balanced hb hs _ (by simp) (by simp) (by simp)
  · apply (duo_loc i).add (duo_loc _)
    intro a ha c hc
    rw [Ink.mem_duo.mp ha, Ink.mem_duo.mp hc]
    exact (hb.bond_pitch i).sub_symm
  rw [Multiset.nodup_add]
  simp [Multiset.disjoint_left, (hb.bond_ne i).symm]

/-! ## The keen tariff for nonbond pairs

For balanced quartic terms other than the bonds we may use a
better gap on all hard subinteractions. This doesn't require
all the waves to be near the same site; sector membership suffices.
-/

private theorem keen_of (hb : b.Valid s) (hs : s.Valid)
    (hz : m.word = 0) (c : m.card ≤ 4)
    (h : ∀ a ∈ m, ∀ d ∈ m, b.bond a.2 ≠ d.2) : Keen s b m := by
  have H := hb.laws hs
  intro n hn sector hard none
  have low : 0 < n.word.len := by
    rw [Nat.pos_iff_ne_zero, Ne, Word.len_eq_zero]
    intro e
    exact hard (by rw [SoftInk, e, b.charge_zero]; rfl)
  have small : n.word.len ≤ 2 := by
    obtain ⟨k, rfl⟩ := exists_add_of_le hn
    rw [Multiset.card_add] at c
    rw [Ink.word_add, add_eq_zero_iff_eq_neg] at hz
    have := n.len_word_le
    have := k.len_word_le
    have he : n.word.len = k.word.len := by rw [hz, Word.len_neg]
    omega
  have two : n.word.ink.card = 2 := by
    change n.word.len = _
    by_contra hh
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (show n.word.len = 1 by omega)
    have : n.word = Ink.word {a} := by rw [← ha, Word.word_ink]
    rw [slot, freq, s.sound_zero, show ((0, 0) : Freq) = 0 from rfl, add_zero,
      this, b.charge_singleton, H.slot_letter] at none
    contradiction
  have loc : b.Local s n.word.ink := by
    rcases sector with ⟨i, r, rfl, hi, hr⟩
    have cr := (Multiset.card_le_card (le_trans (le_add_self : r ≤ i + r) hn)).trans c
    have z := H.no_clear (cr.trans (by eprice [])) hr ((Multiset.countP_le_card ..).trans cr)
    rw [Ink.word_add, z, add_zero]
    exact hi.mono i.ink_word_le
  obtain ⟨a, d, he⟩ := Multiset.card_eq_two.mp two
  have ha : a ∈ n.word.ink := by rw [he]; simp
  have hd : d ∈ n.word.ink := by rw [he]; simp
  have le := n.ink_word_le.trans hn
  have ff : b.charge n.word = b.letterFreq a + b.letterFreq d := by
    rw [← Word.word_ink n.word, he, Multiset.insert_eq_cons, ← Multiset.singleton_add,
        Ink.word_add, b.charge_add, b.charge_singleton, b.charge_singleton]
  rw [SoftInk, ff] at hard
  rw [ff]
  apply hb.gap_pair a d _ (loc a ha d hd) hard
  exact .inl (h a (Multiset.mem_of_le le ha) d (Multiset.mem_of_le le hd))

theorem keen_duo (hb : b.Valid s) (hs : s.Valid) (i : b.Wave) :
    Keen s b (Ink.duo i) := by
  apply keen_of hb hs (by simp) (by simp)
  intro a ha d hd
  rw [Ink.mem_duo.mp ha, Ink.mem_duo.mp hd]
  exact hb.bond_ne i

theorem keen_quartet (hb : b.Valid s) (hs : s.Valid) {i j : b.Wave} (h : b.bond i ≠ j) :
    Keen s b (Ink.duo i + Ink.duo j) := by
  apply keen_of hb hs (by simp) (by simp)
  intro a ha d hd
  simp only [Multiset.mem_add, Ink.mem_duo] at ha hd
  rcases ha with h₁|h₁ <;> rcases hd with h₂|h₂ <;> rw [h₁, h₂]
  · exact hb.bond_ne i
  · exact h
  · exact fun e => h (by rw [← e, hb.bond_bond])
  · exact hb.bond_ne j

end Prim

/-! ## The primaries at actual frequencies -/

namespace Pod.Prism

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book} (π : Prism s b)

/-- Notes of a prism; the frequencies used by the steady primitive
measurement formulas. -/
def note (i : b.Wave) : Note :=
  s.frame.slide (π.rho i + π.delta i) (b.note s i)

/-- Frequency change by linearity on words. -/
def roll (m : Ink b.Wave) : K :=
  m.word.dot (π.rho + π.delta)

/-- Label after applying that frequency change. -/
def actual (m : Ink b.Wave) : Label :=
  s.frame.lab (b.charge m.word + (π.roll m, 0))

/-- Both orientations. -/
def played (a : b.Letter) : Note :=
  s.frame.slide (π.roll {a}) (b.letterNote s a)

/-- Slow-frequency correction requested on probes. -/
def NoSlow : Prop :=
  ∀ p, (b.probe p).dot π.delta = - (b.tone p).2.val * s.slow

theorem roll_add (m n : Ink b.Wave) : π.roll (m+n) = π.roll m + π.roll n := by
  rw [roll, Ink.word_add, Word.add_dot]; rfl

theorem roll_zero : π.roll 0 = 0 := Word.zero_dot _

theorem actual_add (m n : Ink b.Wave) : π.actual (m+n) = π.actual m + π.actual n := by
  unfold actual
  rw [Ink.word_add, b.charge_add, roll_add, ← s.frame.lab_add, add_add_add_comm]
  simp

theorem actual_zero : π.actual 0 = 0 := by
  have := π.actual_add 0 0
  rw [add_zero, left_eq_add] at this
  exact this

theorem played_pos (i : b.Wave) : π.played (1, i) = π.note i := by
  simp [played, roll, note, Book.note, Book.letterNote,
    Book.letterVoice, Book.letterFreq, Book.lab]

theorem played_neg (i : b.Wave) : π.played (-1, i) = (π.note i).opp := by
  rw [note, ← s.frame.slide_opp]
  simp [played, roll, Book.note, Book.letterNote, Book.letterVoice, Book.letterFreq, Book.lab,
    s.frame.lab_neg]
  rw [add_comm]; rfl

theorem played_twin (a : b.Letter) : π.played (b.twin a) = (π.played a).opp := by
  rcases a with ⟨u, i⟩
  rcases Int.units_eq_one_or u with rfl|rfl <;>
    simp [Book.twin, played_pos, played_neg, Note.opp_opp]

namespace Valid
variable {π} (v : π.Valid)
include v

theorem reed_note (i : b.Wave) : s.frame.reed (π.note i) = b.reed s i :=
  s.frame.reed_slide _ v.stage.frame.drift.τ_pos.ne' _

theorem reed_played (a : b.Letter) : s.frame.reed (π.played a) =
    s.frame.reed (b.letterNote s a) :=
  s.frame.reed_slide _ v.stage.frame.drift.τ_pos.ne' _

theorem roll_price (m : Ink b.Wave) : Price (s.fy 0.2) (π.roll m) := by
  rw [roll, Word.dot_def]
  apply Price.sum
  intro i _
  rw [zsmul_eq_mul, ← zero_add (s.fy _)]
  exact (Price.intCast _).mul (((v.rho i).mono (by eprice [s.weight_pos])).add
    ((v.delta i).mono (by eprice [s.weight_pos])))

variable [BookTheory]

theorem tuned_played (a : b.Letter) : s.Tuned (π.played a) :=
  ((v.book.laws v.stage).tuned_shift a (v.roll_price {a})).1

theorem tuned_note (i : b.Wave) : s.Tuned (π.note i) :=
  π.played_pos i ▸ v.tuned_played (1, i)

theorem syn_played (a : b.Letter) : (π.played a).lab.Syn (π.actual {a}) := by
  have t := (v.book.laws v.stage).tuned_shift a (v.roll_price {a})
  rw [actual, b.charge_singleton, played]
  exact (t.2.2.symm ▸ t.2.1.lab)

theorem lifts_note : Lifts π.note := by
  have n := (v.book.laws v.stage).lifts_note
  have d := v.lifts_rho.add v.lifts_delta
  unfold note Frame.slide
  exact .pair (.pair (.add n.fst.fst (.mul (.const _) d)) n.fst.snd)
    (.pair n.snd.fst (.pair n.snd.snd.fst (.add n.snd.snd.snd (.mul (.const _) d))))

end Valid
end Pod.Prism

namespace Prim
open Pod

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book}

/-- Consistent dressing on a chord (even including the whole interaction). -/
structure Concert (π : Prism s b) (m : Ink b.Wave) : Prop extends Chord s b m where
  valid : π.Valid
  roll : π.roll m = s.sound (still (b.cue m)) - s.sound (b.cue m)

variable {π : Prism s b} {m n : Ink b.Wave}

theorem concert_balanced (v : π.Valid) (h : Chord s b m) (z : m.word = 0) :
    Concert π m := by
  refine ⟨h, v, ?_⟩
  rw [Prism.roll, z, Word.zero_dot, v.book.cue_of_word_zero v.stage z,
    show still 0 = 0 from rfl, sub_self]

section
variable [BookTheory]

theorem concert_lock (v : π.Valid) {l : b.Lock}
    (d : (b.lock l).dot π.delta = 0) : Concert π (b.lock l).ink := by
  refine ⟨chord_lock v.book v.stage l, v, ?_⟩
  rw [Prism.roll, Word.dot_add, v.ann _ (.lock l), Word.word_ink, d, add_zero,
      v.book.cue_lock v.stage, show still 0 = 0 from rfl, sub_self]

theorem concert_probe (v : π.Valid) (p : b.Probe) (d : π.NoSlow) :
    Concert π (b.probe p).ink := by
  refine ⟨chord_probe v.book v.stage p, v, ?_⟩
  rw [Prism.roll, Word.dot_add, v.ann _ (.probe p), Word.word_ink, d, zero_add,
      v.book.cue_probe v.stage]
  simp [Stage.sound, Clk.tone, still]

theorem concert_duo (v : π.Valid) (i : b.Wave) : Concert π (Ink.duo i) :=
  concert_balanced v (chord_duo v.book v.stage i) (Ink.word_duo _)

theorem concert_bond (v : π.Valid) (i : b.Wave) :
    Concert π (Ink.duo i + Ink.duo (b.bond i)) :=
  concert_balanced v (chord_bond v.book v.stage i) (by simp)

end

namespace Concert
variable (h : Concert π m)
include h

theorem actual : π.actual m = Soft.lab s (still (b.cue m)) := by
  rw [Prism.actual, h.roll, h.valid.book.charge_of_clear h.clear]
  simp [Soft.lab]

theorem ringing : (π.actual m).Syn 0 ↔ (b.cue m).1 = 0 := by
  rw [h.actual, Soft.lab, s.frame.lab_delta, Stage.sound, Clk.tone, Beat.pair_snd,
      show (still _).2 = 0 from rfl, Zed.val_zero, zero_mul, add_zero, Beat.pair_fst]
  have α : s.frame.α ≠ 0 := (mon_pos _).ne'
  constructor
  · intro t
    have v : s.frame.α * (s.frame.ct * ((b.cue m).1.val * s.fast)) = 0 := t.b
    rw [mul_eq_zero, or_iff_right α, mul_eq_zero, or_iff_right h.valid.stage.frame.drift.ct_ne,
        mul_eq_zero, or_iff_left h.valid.stage.clk.fast_pos.ne'] at v
    exact Zed.ext v
  · intro t
    rw [still, t]
    simp only [Zed.val_zero, zero_mul, mul_zero]
    exact .refl 0

theorem live (hn : n ≤ m) : Live s b n 0 :=
  ⟨h.smaller hn, h.sector hn, ⟨fun _ => rfl, .zero⟩⟩

theorem damp {L : Lens} (hd : L.dry) (hn : n ≤ m) : π.damp L n 0 = π.roll n := by
  unfold Prism.damp
  split
  next hw =>
    rw [Lens.change, ite_eq_left hd, tone, zero_add]
    rcases lt_or_eq_of_le hn with t|rfl
    · have z := h.balanced h.valid.book t hw
      rw [h.valid.book.cue_of_word_zero h.valid.stage z, show still 0 = 0 from rfl,
          sub_self, Prism.roll, z, Word.zero_dot]
    · exact h.roll.symm
  rw [show still 0 = 0 from rfl, sub_self, add_zero]
  rfl

theorem label {L : Lens} (hd : L.dry) (hn : n ≤ m) : π.label L n 0 = π.actual n := by
  rw [Prism.label, h.damp hd hn, freq, s.sound_zero]
  rw [show ((0, 0) : Freq) = 0 from rfl, add_zero]
  rfl

variable [BookTheory]

private theorem shift (hn : n ≤ m) (hw : ¬SoftInk b n) :
    s.Audible (π.actual n) ∧ Price (s.fy 0.2) ((π.actual n).pitch - b.hub s n) :=
  (h.valid.book.laws h.valid.stage).shift (h.fits hn).le (h.sector hn) hw
    ((h.valid.roll_price n).mono (by eprice [s.weight_pos]))

theorem audible (hn : n ≤ m) (hw : ¬SoftInk b n) : s.Audible (π.actual n) :=
  (h.shift hn hw).1

theorem near (hn : n ≤ m) (hw : ¬SoftInk b n) {a : b.Letter} (ha : a ∈ m) :
    Price 0 ((π.actual n).pitch - b.pitch s a.2) := by
  have nz : n ≠ 0 := by
    rintro rfl
    apply hw
    rw [SoftInk, Ink.word_zero, b.charge_zero]
    rfl
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero nz
  exact ((h.shift hn hw).2.mono (by eprice [s.weight_pos])).sub_trans
    ((h.valid.book.near (h.fits hn).le (h.loc.mono hn) hw x hx).sub_trans
      (h.loc _ (Multiset.mem_of_le hn hx) _ ha))

omit h [BookTheory] in
private theorem slot0 : slot s b n 0 = b.slot s (b.charge n.word) := by
  rw [slot, freq, s.sound_zero, show ((0, 0) : Freq) = 0 from rfl, add_zero]

theorem gap (hn : n ≤ m) (hw : ¬SoftInk b n) (none : slot s b n 0 = none) :
    s.Gap (π.actual n) (s.fy 0.1) := by
  have g := (h.valid.book.laws h.valid.stage).gap (h.fits hn) (h.sector hn)
    s.allows_zero hw none (h.valid.roll_price n)
  rw [s.sound_zero, add_zero] at g
  exact fun i v l => (g i v l).mono (by eprice [s.weight_pos])

theorem slot_none (hn : n ≤ m) (c : 2 ≤ n.card)
    (c' : (b.cue m).1 = 0 → n.card + 2 ≤ m.card) : slot s b n 0 = none := by
  rw [slot0]
  cases he : b.slot s _ with
  | none => rfl
  | some p =>
    rcases h.only h.valid.book h.valid.stage hn he with e|⟨e, t⟩
    · rw [e, Multiset.card_singleton] at c; omega
    · have := c' t
      rw [e, Multiset.card_add, Multiset.card_singleton] at this; omega

theorem slot_leaf (a : b.Letter) : slot s b {a} 0 = some (a, 0) := by
  rw [slot0, b.charge_singleton]
  exact (h.valid.book.laws h.valid.stage).slot_letter a

theorem pin_leaf (a : b.Letter) : s.frame.modulate (π.roll {a}) (π.pin {a} 0) =
    (s.keys π.G).pin (π.played a) := by
  rw [Prism.pin, h.slot_leaf]
  simp only [s.sound_zero, s.frame.zero_modulate]
  exact ((s.keys π.G).pin_slide _ h.valid.stage.frame.drift.τ_pos.ne' _).symm

theorem slot_co {a : b.Letter} (e : m = n + {a}) (t : (b.cue m).1 = 0) :
    slot s b n 0 = some (b.twin a, b.cue m) := by
  rw [slot0]
  exact h.complement_slot h.valid.book h.valid.stage e t

theorem pin_co {a : b.Letter} (e : m = n + {a}) (t : (b.cue m).1 = 0) :
    s.frame.modulate (π.roll n) (π.pin n 0) = (s.keys π.G).pin (π.played a).opp := by
  have z := h.roll
  rw [show still (b.cue m) = 0 from Prod.ext t rfl, s.sound_zero] at z
  have neg : π.roll {b.twin a} = -π.roll {a} := by
    rw [show ({b.twin a} : Ink b.Wave) = Ink.flip {a} by rw [Ink.flip_singleton]; rfl,
        Prism.roll, Ink.word_flip, Word.neg_dot]
    rfl
  have u : π.roll n + s.sound (b.cue m) = π.roll {b.twin a} := by
    rw [neg, eq_neg_iff_add_eq_zero, add_right_comm, ← π.roll_add, ← e, z, sub_add_cancel]
  rw [Prism.pin, h.slot_co e t, ← π.played_twin]
  simp only [s.frame.modulate_modulate, u]
  exact ((s.keys π.G).pin_slide _ h.valid.stage.frame.drift.τ_pos.ne' _).symm

end Concert
end Prim
end

/-! ## The primitive estimates -/

open ZoomCalc Soft
open scoped ZoomCalc.Tablet

section

variable [Zoom]

/-- Frequency derivative of the normalized quadratic variation. -/
def Keyboard.dVar' (t : Keyboard) (H : MF) (n : Note) : KC :=
  difZ (fun δ => t.dVar H (t.slide δ n)) 0 1

namespace Pod

/-- Standard run to read coefficients. Optionally also with DC velocities. -/
def sandbox (b : Book) (v : b.Wave → KC := 0) : Row b where
  strike _ i := if i = 0 then 1 else 0
  pace k i := if i = 0 then v k else 0
  reset := 0
  thru := 0
  needle := 0

variable [Request] [Design] [Forecast] {s : Stage} {b : Book}

/-- Tested reading with the stationary amplitude counterterm when applicable. -/
def Tree.tested {σ : Type} (T : Tree σ b) (s : Stage) (G : Rest)
    (d : Degree σ) (m : Ink b.Wave) (i : Beat) :=
  b.tested s G (tone b m i) (T.jump d m i) (T.pay d m i)

namespace Prism
variable (π : Prism s b)

/-- Payments with unit amplitudes at pure wave orders. -/
def payment (m : Ink b.Wave) :=
  (π.brew (sandbox b)).pay (waves b m) m 0

/-- Likewise tested readings. -/
def tested (m : Ink b.Wave) :=
  (π.brew (sandbox b)).tested s π.G (waves b m) m 0

/-- Average of the payments. On locks and probes these will be
common values, and zero on fast return. -/
def action (m : Ink b.Wave) : KC :=
  (m.map (π.payment m)).sum / m.card

/-- Input to recognition. First prism for locks, second for probes
and bonds. -/
def input (π' : Prism s b) : Det.Input b where
  n := π'.note
  j h := π.action (b.lock h).ink
  jP p := π'.action (b.probe p).ink
  t h := π.tested (b.lock h).ink
  tP p := π'.tested (b.probe p).ink

/-- Use very well tuned notes. -/
def Fresh := ∀ i, Det.Fresh s (π.note i)

end Prism
end Pod

namespace Prim

open Pod
variable [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} (π : Prism s b)

/-! ## Responses -/

/-- Common slot payment. -/
def Unison (m : Ink b.Wave) :=
  (∀ a ∈ m, π.payment m a = π.action m) ∧
  ((b.cue m).1 ≠ 0 → π.action m = 0)

structure Pair (i : b.Wave) : Prop where
  payment (u) : π.payment (Ink.duo i) (u, i) = ((s.keys π.G).d (π.note i) : KC)
  tested {v} : TestIn s 0 v →
    π.tested (Ink.duo i) v = (s.keys π.G).dVar (test s π.G 0 v) (π.note i)

  ww {l} : Rot s b l →
    (π.brew (sandbox b)).ww (waves b (Ink.duo i)) (Ink.duo i) 0 l =
    ((l i * (s.keys π.G).d' (π.note i) : K) : KC)
  speed (c : b.Wave → KC) : Lifts c →
    let t := s.keys π.G
    let T := π.brew (sandbox b c)
    let d := waves b (Ink.duo i) + Degree.ofToken (.pace (b.side i))
    (∀ u, T.pay d (Ink.duo i) 0 (u, i) = c i * t.d' (π.note i)) ∧
    (∀ v, TestIn s 0 v →
      T.tested s π.G d (Ink.duo i) 0 v = c i * t.dVar' (test s π.G 0 v) (π.note i))
  speed_price {v p q} : TestIn s 0 v → Price p v → Price q ((s.keys π.G).bias (π.note i)) →
    Price (p+q - s.ny (s.v 230.451)) ((s.keys π.G).dVar' (test s π.G 0 v) (π.note i))

structure Quartet (i : b.Wave) : Prop where
  payment : ∀ a ∈ Ink.duo i + Ink.duo (b.bond i),
    Price (-s.ny (s.v 230.468))
      (π.payment (Ink.duo i + Ink.duo (b.bond i)) a - b.swap s π.G π.note i)
  tested {v} : Det.Eligible s 0 v → Det.TestSize s π.G 0 v →
    Price (-s.ny (s.v 230.468))
      (π.tested (Ink.duo i + Ink.duo (b.bond i)) v -
        b.swap s π.G π.note i • b.kappa s π.G π.note (test s π.G 0 v) i)

/-- Primitive responses. Lock and probe formulas use coherent
frequency shifts (totaling the required change at the exit). -/
structure Responses : Prop where
  pair (i) : Pair π i
  quartet {t} : π.Fresh → Det.Bond.TrueScale s t → b.Pairs s t →
    ∀ i, Quartet π i
  lock (h) : (b.lock h).dot π.delta = 0 → Unison π (b.lock h).ink
  probe : π.NoSlow → ∀ p, Unison π (b.probe p).ink
  renders : π.Fresh → (∀ h, (b.lock h).dot π.delta = 0) →
    ∀ {π' : Prism s b}, π'.Valid → π'.G = π.G → π'.Fresh → π'.NoSlow →
      (π.input π').Renders s π'.G

/-! ## Long words -/

/-- Strong wage for strike offsets. -/
def Sharp (s : Stage) (W : Wage b) (r : Row b) :=
  ∀ a i, i ≠ 0 → Price (W.strike a + 100*s.fy s.b') (r.strike a i)

/-- Any subset of probe leaves, occurring in the interaction. -/
def Marked (b : Book) (m : Ink b.Wave) (S : Finset (Atom b)) :=
  (∀ a ∈ S, a ∈ m) ∧ ∃ p u, ∀ a ∈ S, a ∈ b.path p u

def Long (r : Row b) :=
  ∀ (W : Wage b), W.Pays r → Sharp s W r → ∀ (g : ℝ), ExactPrice (-g) s.scale →
    ∀ d m i x, d.size ≤ s.shelves → x.Allowed s → ∀ S, Marked b m S →
      Price (W.sum s d m + S.card*g - Pod.overhead s * (1 + d.size - (S.card : ℝ)))
        ((π.brew r).read d m i x)

end Prim

end

open Pod in
class PrimTheory [Request] [Design] [Forecast] : Prop where
  responses [Zoom] {s : Stage} {b : Book} {π : Prism s b} :
    π.Valid → Prim.Responses π
  long [Zoom] {s : Stage} {b : Book} {π : Prism s b} {r : Row b} {w} :
    π.Valid → b.TannerWF s → r.Valid s w → Prim.Long π r

/-! ## Supplementary lemmas -/

namespace Pod
variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {π : Prism s b} {c : b.Wave → KC}

omit [Request] [Design] [Forecast] in
theorem sandbox_dc (b : Book) (c : b.Wave → KC) : (sandbox b c).DC where
  strike := by simp [sandbox]
  pace := by simp [sandbox]
  thru := by simp [sandbox]
  needle := by simp [sandbox]

theorem sandbox_valid [ColdTheory] (hs : s.Valid) (hb : b.Valid s)
    (lc : Lifts c) {w} (hw : Width s w) :
    (sandbox b c).Valid s w := by
  refine { ((ColdTheory.handbook hs hb).zero hw) with
    lifts_strike := (LiftsOn.id.snd.eq (.const 0)).if_then_else (.const 1) (.const 0)
    lifts_pace := (LiftsOn.id.snd.eq (.const 0)).if_then_else
      (LiftsOn.id.fst.post lc) (.const 0)
    strike := fun a i h => (sandbox_dc b c |>.strike a i h).symm ▸ ⟨s.allows_zero, rfl⟩
    pace := fun k i h => (sandbox_dc b c |>.pace k i h).symm ▸ ⟨s.allows_zero, rfl⟩
  }

private theorem lifts_waves' {σ : Type} [Finite σ] (hb : b.Valid s) :
    Lifts (waves (σ := σ) b) := by
  let f (m : Ink b.Wave) := m.map fun a => b.weight a.2
  have lf : Lifts f := .ms_map .id (LiftsOn.id.snd.snd.post hb.lifts_weight)
  let g (v : Multiset Weight) : Degree σ := (v.map fun w => Degree.ofToken (.wave w)).sum
  refine LiftsOn.glue (fun v m => f m = v) (fun v => (lf.eq (.const v)).detect)
    (fun m _ => ⟨_, rfl⟩) fun v => (LiftsOn.const (g v)).congr ?_
  intro m hm
  have e := hm.2
  rw [← e]
  dsimp only [g, f]
  rw [Multiset.map_map]
  rfl

namespace Prism.Valid
variable [ColdTheory] (h : π.Valid)
include h

abbrev sandboxWidth (s : Stage) := 2*s.fy s.b'

theorem sandbox_sound {c : b.Wave → KC} (lc : Lifts c) :
    Cold.Sound π (sandbox b c) (sandboxWidth s) :=
  h.sound (sandbox_valid h.stage h.book lc ⟨by eprice [s.weight_pos], le_rfl⟩)

theorem standard :
    Cold.Sound π (sandbox b) (sandboxWidth s) :=
  h.sandbox_sound (.const _)

theorem standard_harvest {m : Ink b.Wave} (cap : m.card ≤ s.shelves) :
    (π.brew (sandbox b)).Harvest s (sandbox b) (sandboxWidth s) (waves b m) :=
  h.standard.harvest (by rwa [waves_size])

section
variable {D S : Type} [Reps D S] {U : Set D} {m : D → Ink b.Wave}

omit [ColdTheory] in
private theorem liftsOn_read {A R : Type} [Reps A R]
    (f : Degree Empty → Ink b.Wave → Beat → A → KC)
    (lf : ∀ d : Degree Empty, d.size ≤ s.shelves →
      Lifts (fun z : Ink b.Wave × Beat × A => f d z.1 z.2.1 z.2.2))
    (lm : LiftsOn m U) (cap : ∀ x ∈ U, (m x).card ≤ s.shelves) :
    Rows (fun x => f (waves b (m x)) (m x) 0) U := by
  let M (z : D × A) := m z.1
  let T z : Degree Empty := waves b (M z)
  have lM : LiftsOn M (U ×ˢ Set.univ) := lm.comp LiftsOn.id.fst (fun _ h => h.1)
  have lT : LiftsOn T (U ×ˢ Set.univ) := lM.post (lifts_waves' h.book)
  refine LiftsOn.glue (fun d z => T z = d) (fun d => (lT.eq (.const d)).detect)
    (fun _ _ => ⟨_, rfl⟩) (fun d => ?_)
  by_cases hd : d.size ≤ s.shelves
  · exact (((lM.pair ((LiftsOn.const 0).pair LiftsOn.id.snd)).post (lf d hd)).mono
      (fun _ h => h.1)).congr (fun z hz => by rw [← hz.2]; rfl)
  refine (LiftsOn.const 0).congr (fun z hz => False.elim (hd ?_))
  rw [← hz.2, show T z = waves b (m z.1) from rfl, waves_size]
  exact cap z.1 hz.1.1

theorem liftsOn_payment (lm : LiftsOn m U) (cap : ∀ x ∈ U, (m x).card ≤ s.shelves) :
    Rows (fun x => π.payment (m x)) U :=
  liftsOn_read h _ (fun _ hd => (h.standard.harvest hd).lifts_pay) lm cap

theorem liftsOn_standard_jump (lm : LiftsOn m U) (cap : ∀ x ∈ U, (m x).card ≤ s.shelves) :
    Rows (fun x => (π.brew (sandbox b)).jump (waves b (m x)) (m x) 0) U :=
  liftsOn_read h _ (fun _ hd => (h.standard.harvest hd).lifts_jump) lm cap

theorem liftsOn_action (lm : LiftsOn m U) (cap : ∀ x ∈ U, (m x).card ≤ s.shelves) :
    LiftsOn (fun x => π.action (m x)) U := by
  simp only [action, div_eq_mul_inv]
  exact (lm.ms_sum ((h.liftsOn_payment lm cap).mono (fun _ h => ⟨h.1, Set.mem_univ _⟩))).mul
    (lm.ms_card.standard (fun n => (n : KC)⁻¹))

variable [RoundKit] [GenericTheory] [IntegrationTheory] [ModeTheory] [Test]

theorem liftsOn_tested {v : D → Ribbon} (lm : LiftsOn m U) (lv : Rows v U)
    (cap : ∀ x ∈ U, (m x).card ≤ s.shelves) (pv : ∀ x ∈ U, Padded (v x))
    (tv : ∀ x ∈ U, (b.cue (m x)).1 = 0 → TestIn s 0 (v x)) :
    LiftsOn (fun x => π.tested (m x) (v x)) U := by
  simp only [tested, Tree.tested, tone, zero_add]
  exact (Book.rules h.stage h.book).liftsOn_tested h.pilot
    (lm.post (h.book.lifts_cue h.stage)) (h.liftsOn_standard_jump lm cap)
    (h.liftsOn_payment lm cap) lv
    (fun x hx => (h.standard_harvest (cap x hx)).jump ..) pv tv

end

end Prism.Valid
end Pod

/-!
## Background bond quotations

These functions of a book and its frequencies enter both the
primitive estimates and their use. We collect some estimates and
liftability rules here.
-/

namespace Prim
open Det
open scoped ComplexConjugate
variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {G : Rest}

theorem testIn {i : Beat} {v : Ribbon} (h : Eligible s i v) : TestIn s i v :=
  ⟨h.pad.mono (by eprice [s.weight_pos]), h.free, h.tick, h.pure⟩

theorem scion {v : Ribbon} (h : TestRules s G) (hv : Eligible s 0 v) :
    Scion s 0 (test s G 0 v) := by
  have ti := testIn hv
  obtain ⟨F, _, sh, _, core⟩ := h.broad ti hv.pad
  refine ⟨(h.band ti).reg, (h.normal ti).sym, ?_,
    fun r => ((sh 0 r).mono (fun z hz => ⟨?_, hz.2⟩)).congr
      (fun z hz => (core hz.1).symm)⟩
  · have h0 : tag s 0 = 0 := by simp [tag, Frame.lab]
    rw [h0, ← lab_zero s]; exact (h.band ti).flo
  · rw [mem_disc, sub_zero]
    exact Price.high hz.1 (by eprice [s.weight_pos])

theorem medic (h : b.Rules s) (c : Calm s G)
    {v} (hv : Eligible s 0 v) (t : TestSize s G 0 v) :
    Medic s (test s G 0 v) :=
  ⟨scion (h.testRules c) hv, fun X _ =>
    ((h.tools.linear c).price (testIn hv) t.price X).mono (by eprice [s.weight_pos])⟩

variable {n : b.Wave → Note} {t : ℝ}

/-- Data with bond and frequency estimates available. -/
structure Rates (b : Book) (s : Stage) (G : Rest) (n : b.Wave → Note) (t : ℝ) : Prop where
  rules : b.Rules s
  calm : Calm s G
  fresh (i) : Fresh s (n i)
  reed (i) : s.frame.reed (n i) = b.reed s i
  lifts_note : Lifts n
  pairs : b.Pairs s t
  active (i) : b.SwapReady s G n i
  core : CoreRules s (s.keys G) G.Reversible

theorem rates [ModeTheory] [Test] [BondTheory] [CoreTheory]
    (hs : s.Valid) (hb : b.Valid s) (c : Calm s G)
    (hf : ∀ i, Fresh s (n i)) (hr : ∀ i, s.frame.reed (n i) = b.reed s i)
    (ln : Lifts n) (ht : Bond.TrueScale s t) (hp : b.Pairs s t) :
    Rates b s G n t :=
  ⟨Book.rules hs hb, c, hf, hr, ln, hp,
    hp.active hs ht c.timber hf hr, CoreTheory.rules hs c.timber⟩

namespace Rates
variable (h : Rates b s G n t) (i : b.Wave)
include h

theorem sound : (b.hand s n i).Sound s :=
  Hand.sound_of ((h.rules.board h.calm).playing (h.fresh _).toTuned).opp (h.fresh _).toTuned
    (h.active i).tuned

theorem license : License s (s.keys G) G.Reversible (b.hand s n i) :=
  h.core.license (h.sound i)

theorem swap_eq : (b.swap s G n i : KC) = (b.hand s n i).m (s.keys G) := by
  ext
  · simp [Book.swap]
  · have := congrArg KC.im (h.license i).m_conj
    rw [KC.conj_im, neg_eq_self] at this
    simpa using this.symm

theorem m_low :
    Low (-s.pole (b.weight i) + s.ny (s.v 230.115)) ((b.hand s n i).m (s.keys G)) :=
  h.swap_eq i ▸ low_ofK_iff.mpr (h.active i).low

theorem mVar_eq (H : MF) :
    (b.hand s n i).mVar (s.keys G) H = b.swap s G n i • b.kappa s G n H i := by
  rw [Book.kappa, Hand.kappa, KC.smul_def, h.swap_eq, mul_div_cancel₀ _ (h.m_low i).ne_zero]

theorem kappa_price {v} (hv : Eligible s 0 v) (tv : TestSize s G 0 v) :
    Price (-s.ny (s.v 230.454)) (b.kappa s G n (test s G 0 v) i) :=
  (((h.license i).mVar_price (range_pole ..) (h.active i).gap
      (medic h.rules h.calm hv tv)).div (h.m_low i)).mono (by eprice [s.weight_pos])

theorem swap_bond : b.swap s G n (b.bond i) = b.swap s G n i := by
  simp only [Book.swap, Book.hand, h.pairs.pair_bond h.rules.book.toStructural]

theorem kappa_bond (H : MF) :
    b.kappa s G n H (b.bond i) = b.kappa s G n H i := by
  simp only [Book.kappa, Book.hand, h.pairs.pair_bond h.rules.book.toStructural]

theorem lifts_hand : Lifts (b.hand s n) :=
  h.pairs.lifts_hand h.rules.book.toStructural (lifts_reed h.rules.book) h.lifts_note

theorem lifts_swap : Lifts (b.swap s G n) :=
  (h.core.m_lifts.comp h.lifts_hand (fun i _ =>
    ⟨h.sound i, left_ne_zero_of_mul (h.active i).denom.low.ne_zero⟩)).re

theorem lifts_kappa {H : MF} (hv : Scion s 0 H) :
    Lifts (b.kappa s G n H) :=
  (h.core.kappa_lifts hv).comp h.lifts_hand (fun i _ => ⟨h.sound i, (h.m_low i).ne_zero⟩)

theorem liftsOn_kappa {A R : Type} [Reps A R] {U : Set A}
    {f : A → b.Wave} {v : A → Ribbon}
    (lf : LiftsOn f U) (lv : Rows v U) (hv : ∀ a ∈ U, Eligible s 0 (v a)) :
    LiftsOn (fun a => b.kappa s G n (test s G 0 (v a)) (f a)) U := by
  have r := h.rules.testRules h.calm
  have ti (a) (ha : a ∈ U) := testIn (hv a ha)
  exact h.core.joint (lf.post h.lifts_hand)
    ((h.rules.tools.linear h.calm).rows (.const 0) lv (fun a ha => .inl (ti a ha)))
    (fun a ha => ⟨h.sound _, (h.m_low _).ne_zero, scion r (hv a ha),
      r.uniform (ti a ha) (hv a ha).pad⟩)

end Rates

/-! ## Joint frequency response lift -/

theorem test_support (i : Beat) (v : Ribbon) (X : K4)
    (h : test s G i v X ≠ 0) : Price (-collar s) (X 2) := by
  unfold test at h
  split at h
  · exact (h rfl).elim
  have lt : (mon (collar s) * X 2)^2 < 2 := by
    by_contra! hn
    exact h (by dsimp only; rw [hoop, K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn), zero_smul])
  have sq : (mon (collar s) * X 2)^2 ≤ 2^2 := lt.le.trans (by norm_num)
  have p := (Price.ofNat 2).of_abs_le (sq_le_sq.mp sq)
  have d := p.div (ExactPrice.mon (collar s)).low
  rwa [mul_div_cancel_left₀ _ (mon_pos _).ne', zero_sub] at d

omit [Request] [Design] [Forecast] in
private theorem P_pave (t : Keyboard) (H : MF) (r : Reed) :
    couple (t.directDensity (t.center r)) H = t.P H r := by
  unfold Keyboard.P Keyboard.direct Keyboard.directDensity Rest.trio
  exact couple_comm ..

attribute [local irreducible] couple Keyboard.P Keyboard.directDensity

theorem liftsOn_P [ModeTheory] [Test] [IntegrationTheory] [GenericTheory]
    (hs : s.Valid) (c : Calm s G)
    {A R : Type} [Reps A R] {U : Set A} {v : A → Ribbon} {r : A → Reed}
    (lv : Rows v U) (hv : ∀ a ∈ U, TestIn s 0 (v a))
    (lr : LiftsOn r U) (hr : ∀ a ∈ U, s.TestReed (r a)) :
    LiftsOn (fun a => (s.keys G).P (test s G 0 (v a)) (r a)) U := by
  have h := (ModeTheory.ensemble hs).keys c.timber
  have L := h.liftable.root.comp lr hr
  have N : LiftsOn (fun a => (s.keys G).center (r a)) U :=
    .pair ((lr.fst.fst.add ((LiftsOn.const _).mul L)).pair lr.fst.snd)
      (lr.snd.fst.pair (lr.snd.snd.pair L))

  have D : Rows (fun a => (s.keys G).directDensity ((s.keys G).center (r a))) U :=
    h.liftable.directDensity.comp
      ((N.comp LiftsOn.id.fst (fun _ h => h.1)).pair LiftsOn.id.snd)
      (fun _ ha => (h.calibration (hr _ ha.1)).center)
  exact (liftsOn_couple D (((Test.tools hs).linear c).rows (.const 0) lv
    (fun a ha => .inl (hv a ha))) (fun _ _ => test_support _ _)).congr
      (fun _ _ => P_pave ..)

end Prim

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
