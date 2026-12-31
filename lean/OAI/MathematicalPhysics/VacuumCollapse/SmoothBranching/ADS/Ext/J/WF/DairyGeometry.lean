module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Dairy.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Addresses and grades

Addresses describe both spatial localization (at particular pitches)
and a net "family mark" (a signed count per family, represented by a
word). The costly-leaf grade can be larger than what survives in this
net count.

Here are some elementary facts about addresses, grades and the associated
sectors. We formulate the theorem of existence of the graded modules
(`MilkTheory`), our algebraic way of encoding which interactions need to
be analyzed for the angular suppression argument in ADS janchor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Dairy

open ZoomCalc
open scoped Matrix ComplexConjugate

variable [Zoom]

/-! ## Scale separations -/

section
variable [Request] [Design] [Forecast]

structure Margins (s : Stage) : Prop where
  pitch : 0 < s.pitchR
  band : 0 < s.bandR
  n : 0 < s.bandN
  collar : 0 < Soft.collar s
  shift : 0 < s.fy 0.09
  pin : 0 ≤ s.pinR
  n_pitch : s.bandN ≤ s.pitchR
  n_band : s.bandN ≤ s.bandR
  pitch_band : s.pitchR ≤ s.bandR
  pitch_collar : s.pitchR < Soft.collar s
  band_collar : s.bandR < Soft.collar s
  offset : 2 * s.pitchR + s.bandN ≤ s.bandR
  n_shift : s.bandN ≤ s.fy 0.09
  coarse : Soft.collar s + s.fy s.b' ≤ s.fy 0.2

theorem margins (s : Stage) : Margins s := by
  constructor <;> eprice [s.weight_pos]

variable {s : Stage} {w : ℝ} {c : Cellar}

theorem Env.thin (h : Env s w c) : 2 * w ≤ s.bandN := by
  eprice [s.weight_pos, h.upper]

theorem Env.le_n (h : Env s w c) : w ≤ s.bandN := by
  eprice [s.weight_pos, h.upper]

theorem Env.le_band (h : Env s w c) : w ≤ s.bandR := by
  eprice [s.weight_pos, h.upper]

end

/-! ## Pitches -/

lemma neg_pitch (l : Label) : Label.pitch (-l) = l.pitch := by
  change (-l.b) / (-l.q) = l.b / l.q
  simp only [neg_div, div_neg, neg_neg]

lemma q_nonzero {l : Label} (h : l.q ≠ 0) : l ≠ 0 := by
  rintro rfl
  exact h rfl

lemma Near.neg {l : Label} {y} (h : Near l y) : Near (-l) y :=
  h.imp (fun e => neg_eq_zero.mpr e) (fun h => (neg_pitch l).symm ▸ h)

lemma Stamp.q_opp (i : Stamp) : i.opp.q = -i.q := by
  simp [Stamp.q, Stamp.opp]

lemma Small.nonzero {c l} (h : Small c l) : l.q ≠ 0 := h.1.ne_zero

lemma Small.neg {c l} (h : Small c l) : Small c (-l) :=
  ⟨h.1.neg, neg_pitch l ▸ h.2⟩

lemma Tiny.neg {c l} (h : Tiny c l) : Tiny c (-l) :=
  h.imp (fun e => neg_eq_zero.mpr e) (fun h => h.neg)

section
variable [Request] [Design] [Forecast]
variable {s : Stage} {w : ℝ} {c : Cellar} {l l' : Label} {i j : Stamp} {m : K} {a : Plaque}

lemma Like.neg (h : Like s c l i m) : Like s c (-l) i.opp m where
  family := h.family
  chamber := neg_pitch l ▸ h.chamber
  charge := h.charge.neg
  close := by
    rw [i.q_opp, mul_neg]
    change Price 0 (-l.q - -_)
    rw [neg_sub_neg]
    exact h.close.sub_symm
  pitch := neg_pitch l ▸ h.pitch

lemma Mix.neg (h : Mix s c l i j) : Mix s c (-l) i.opp j.opp where
  first := h.first
  second := h.second
  chamber := neg_pitch l ▸ h.chamber
  nest := h.nest
  pitch₁ := neg_pitch l ▸ h.pitch₁
  pitch₂ := neg_pitch l ▸ h.pitch₂
  charge := h.charge.neg
  close := by
    rw [i.q_opp, j.q_opp, ← neg_add]
    change Price 0 (-l.q - -_)
    rw [neg_sub_neg]
    exact h.close.sub_symm
  torque := by
    rw [neg_pitch, i.q_opp, j.q_opp, mul_neg, mul_neg, ← neg_add]
    exact h.torque.neg

lemma Addr.opp (h : Addr s c l a) : Addr s c (-l) a.opp := by
  cases a with
  | base | two => exact Tiny.neg h
  | one _ | twin _ => exact Like.neg h
  | mix _ _ => exact Mix.neg h

lemma Addr.chamber (h : Addr s c l a) (hl : l ≠ 0) : c.chamber l.pitch := by
  cases a with
  | base | two => exact (show Small c l from Or.resolve_left h hl).2
  | one _ | twin _ => exact Like.chamber h
  | mix _ _ => exact Mix.chamber h

lemma Addr.charge (h : Addr s c l a) (hl : l ≠ 0) :
    ExactPrice (-s.bandN) l.q ∨ ExactPrice 0 l.q := by
  cases a with
  | base | two => exact .inr (show Small c l from Or.resolve_left h hl).1
  | one _ | twin _ => exact .inl (Like.charge h)
  | mix _ _ => exact .inl (Mix.charge h)

lemma Addr.low (h : Addr s c l a) (hl : l ≠ 0) : Low 0 l.q :=
  (h.charge hl).elim (fun h => h.low.mono (neg_nonpos.mpr (margins s).n.le)) (·.low)

lemma Addr.q (h : Addr s c l a) (hl : l ≠ 0) : l.q ≠ 0 :=
  (h.low hl).ne_zero

lemma Env.audible (e : Env s w c) (h : Addr s c l a) (hl : l ≠ 0) : s.Audible l where
  top := (h.charge hl).elim (·.price)
    (fun h => h.price.mono (neg_nonpos.mpr (margins s).n.le))
  low := h.low hl
  pitch := e.reach (h.chamber hl)

lemma Shift.symm (h : Shift s l l') : Shift s l' l where
  ne := h.charge ▸ h.ne
  charge := h.charge.symm
  transverse := h.transverse.sub_symm
  twist := h.twist.sub_symm

lemma Shift.nonzero (h : Shift s l l') : l ≠ 0 := q_nonzero h.ne

lemma Shift.neg (h : Shift s l l') : Shift s (-l) (-l') where
  ne := neg_ne_zero.mpr h.ne
  charge := congrArg (-·) h.charge
  transverse := by
    change Price _ (-l'.b - -l.b)
    rw [neg_sub_neg]
    exact h.transverse.sub_symm
  twist := by
    change Price _ (-l'.ell - -l.ell)
    rw [neg_sub_neg]
    exact h.twist.sub_symm

lemma Shift.pitch (h : Shift s l l') (hl : Low 0 l.q) :
    Price (s.fy 0.09) (l'.pitch - l.pitch) := by
  rw [Label.pitch, Label.pitch, h.charge, ← sub_div]
  exact (h.transverse.div hl).mono (sub_zero _).ge

lemma Addr.shift_pitch (h : Addr s c l a) (k : Shift s l l') :
    Price (s.fy 0.09) (l'.pitch - l.pitch) :=
  k.pitch (h.low k.nonzero)

lemma Stamp.q_large (h : Radial.Large s.bandN i.2.q i.2.h) :
    ExactPrice (-s.bandN) i.q := by
  unfold Stamp.q
  rcases Int.units_eq_one_or i.1 with hh | hh
  · simpa [hh] using h.charge
  · simpa [hh] using h.charge.neg

lemma Env.addr_shift (e : Env s w c) (h : Addr s c l a) (k : Shift s l l') :
    Addr s c l' a := by
  have hn := (h.shift_pitch k).mono (margins s).n_shift
  have hz := hn.mono (margins s).n.le
  have hc := e.nearby (h.chamber k.nonzero) hz.sub_symm
  cases a with
  | base | two =>
    have hs : Small c l := Or.resolve_left h k.nonzero
    exact show Tiny c l' from .inr ⟨k.charge ▸ hs.1, hc⟩
  | one i | twin i =>
    simp only [Addr] at h ⊢
    exact ⟨h.family, hc, k.charge ▸ h.charge, k.charge ▸ h.close, hn.sub_trans h.pitch⟩
  | mix i j =>
    simp only [Addr] at h ⊢
    refine ⟨h.first, h.second, hc, h.nest, hz.sub_trans h.pitch₁, hz.sub_trans h.pitch₂,
      k.charge ▸ h.charge, k.charge ▸ h.close, ?_⟩
    have hq := (Stamp.q_large (i := i) (e.large h.first)).price.add
      (Stamp.q_large (i := j) (e.large h.second)).price
    rw [show (i.2.y - l'.pitch) * i.q + (j.2.y - l'.pitch) * j.q =
        (i.2.y - l.pitch) * i.q + (j.2.y - l.pitch) * j.q -
          (l'.pitch - l.pitch) * (i.q + j.q) by ring]
    exact h.torque.sub ((hn.mul hq).mono (add_neg_cancel _).ge)

end

/-! ## Grades

The word records net signed families. Its number of costly leaves
need not equal the grade. The base plaque is used also at degree four
and single stamps also at degree three.
-/

namespace Stamp

def word (i : Stamp) : Word Trio := Finsupp.single i.2 (i.1 : ℤ)

lemma opp_invol (i : Stamp) : i.opp.opp = i := by
  simp [opp]

lemma word_opp (i : Stamp) : i.opp.word = -i.word := by
  simp [word, opp]

lemma word_inj : Function.Injective word := by
  classical
  rintro ⟨u, i⟩ ⟨v, j⟩ h
  have e := DFunLike.congr_fun h i
  simp only [word, Finsupp.single_eq_same, Finsupp.single_apply] at e
  split_ifs at e
  · exact Prod.ext (Units.ext e) (by symm; assumption)
  · exact (Units.ne_zero u e).elim

lemma word_add_eq_zero {i j : Stamp} (h : i.word + j.word = 0) : j = i.opp :=
  word_inj ((eq_neg_of_add_eq_zero_right h).trans i.word_opp.symm)

lemma ne_opp (i : Stamp) : i ≠ i.opp := by
  intro h
  have e : (i.1 : ℤ) = -(i.1 : ℤ) := congrArg (fun (j : Stamp) => (j.1 : ℤ)) h
  exact i.1.ne_zero (by omega)

lemma either {i j : Stamp} (h : i.2 = j.2) : j = i ∨ j = i.opp := by
  have key : j.1 = i.1 ∨ j.1 = -i.1 := by
    rcases Int.units_eq_one_or i.1 with e | e
    · rw [e]; exact Int.units_eq_one_or j.1
    · rw [e, neg_neg]; exact (Int.units_eq_one_or j.1).symm
  exact key.imp (fun e => Prod.ext e h.symm) (fun e => Prod.ext e h.symm)

lemma mem_pair {i j : Stamp} (h : j ≠ i.opp) :
    i ∈ Word.ink (i.word + j.word) := by
  classical
  apply (Word.mem_ink (a := i.2) (u := i.1)).mpr
  rw [Finsupp.add_apply, word, Finsupp.single_eq_same]
  by_cases g : i.2 = j.2
  · obtain rfl := (either g).resolve_right h
    rw [word, Finsupp.single_eq_same, mul_add]
    exact add_pos (mul_self_pos.mpr j.1.ne_zero) (mul_self_pos.mpr j.1.ne_zero)
  · rw [word, Finsupp.single_eq_of_ne g, add_zero]
    exact mul_self_pos.mpr i.1.ne_zero

lemma pair_inj {i j k l : Stamp} (h : j ≠ i.opp)
    (e : i.word + j.word = k.word + l.word) :
    i = k ∧ j = l ∨ i = l ∧ j = k := by
  have hm : i ∈ Word.ink (Ink.word (k ::ₘ {l})) := by
    rw [Ink.word_cons, Ink.word_singleton]
    change i ∈ Word.ink (k.word + l.word)
    exact e ▸ mem_pair h
  have hm' := Multiset.mem_of_le (Ink.ink_word_le _) hm
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hm'
  rcases hm' with rfl | rfl
  · exact .inl ⟨rfl, word_inj (add_left_cancel e)⟩
  · exact .inr ⟨rfl, word_inj (add_left_cancel (e.trans (add_comm ..)))⟩

end Stamp

namespace Plaque

def grade : Plaque → ℕ
  | .base => 0
  | .one _ => 1
  | _ => 2

def word : Plaque → Word Trio
  | .base | .two => 0
  | .one i => i.word
  | .twin i => i.word + i.word
  | .mix i j => i.word + j.word

lemma grade_opp (a : Plaque) : a.opp.grade = a.grade := by cases a <;> rfl

lemma word_opp (a : Plaque) : a.opp.word = -a.word := by
  cases a <;> simp only [opp, word, Stamp.word_opp, neg_add, neg_zero]

lemma opp_invol (a : Plaque) : a.opp.opp = a := by
  cases a <;> simp only [opp, Stamp.opp_invol]

lemma grade_le (a : Plaque) : a.grade ≤ 2 := by cases a <;> simp [grade]

lemma base_of_zero {a : Plaque} (h : a.grade = 0) : a = .base := by
  cases a with
  | base => rfl
  | _ => cases h

lemma one_of_one {a : Plaque} (h : a.grade = 1) : ∃ i, a = .one i := by
  cases a with
  | one i => exact ⟨_, rfl⟩
  | _ => cases h

end Plaque

section
variable [Request] [Design] [Forecast]
variable {s : Stage} {w : ℝ} {c : Cellar} {l k : Label} {i j : Stamp} {a b : Plaque}

lemma Mix.distinct (h : Mix s c l i j) : i.2 ≠ j.2 := by
  intro e
  have hn := h.nest.pitch.ne_zero
  exact hn (by rw [e, sub_self])

lemma Mix.not_opp (h : Mix s c l i j) : j ≠ i.opp :=
  fun he => h.distinct (by rw [he]; rfl)

lemma Mix.not_reverse (h : Mix s c l i j) (e : Env s w c) :
    ¬Mix s c k j i := by
  intro h'
  -- Test at the center of the inner family. At this coordinate
  -- its momentum is allowed; hence so is that of the outer family.
  let x := 0 + (i.2.y - j.2.y) * s.ξ 0 / s.ρ 0
  have hp : 0 ≤ i.2.energy 0 := by
    have hi := e.large h.first
    rw [Trio.energy, Radial.energy, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact div_nonneg (add_nonneg (mul_nonneg zero_le_two hi.level_pos.le) zero_le_one)
      hi.charge_pos.le
  have hlt : i.2.q ^ 2 * i.2.energy 0 < j.2.q ^ 2 * j.2.energy x :=
    sub_pos.mp (h.nest.separate _ _ (.inl hp)).1
  have hp' : 0 ≤ j.2.energy x :=
    (pos_of_mul_pos_right ((mul_nonneg (sq_nonneg _) hp).trans_lt hlt) (sq_nonneg _)).le
  have hgt := sub_pos.mp (h'.nest.separate 0 x (.inl hp')).1
  rw [show x + _ = 0 from ?_] at hgt
  · exact lt_asymm hlt hgt
  · dsimp only [x]
    rw [zero_add, ← add_div, ← add_mul, sub_add_sub_cancel, sub_self, zero_mul, zero_div]

lemma Addr.two_of_balance (ha : Addr s c l a) (ga : a.grade = 2) (wa : a.word = 0) :
    a = .two := by
  cases a with
  | base | one _ => cases ga
  | two => rfl
  | twin i => exact (i.ne_opp (Stamp.word_add_eq_zero wa)).elim
  | mix _ _ => exact (Mix.not_opp ha (Stamp.word_add_eq_zero wa)).elim

lemma Addr.pair (ha : Addr s c l a) (ga : a.grade = 2)
    (wa : a.word = i.word + j.word) :
    (a = .two ∧ j = i.opp) ∨ (a = .twin i ∧ j = i) ∨
      a = .mix i j ∨ a = .mix j i := by
  cases a with
  | base | one _ => cases ga
  | two => exact .inl ⟨rfl, Stamp.word_add_eq_zero wa.symm⟩
  | twin k =>
    rcases Stamp.pair_inj k.ne_opp wa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact .inr (.inl ⟨rfl, rfl⟩)
  | mix k r =>
    right; right
    rcases Stamp.pair_inj (Mix.not_opp ha) wa with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rfl
    · right; rfl

lemma Addr.unique (e : Env s w c) (ha : Addr s c l a) (hb : Addr s c k b)
    (g : a.grade = b.grade) (h : a.word = b.word) : a = b := by
  cases b with
  | base => exact Plaque.base_of_zero g
  | one i =>
    obtain ⟨j, rfl⟩ := Plaque.one_of_one g
    exact congrArg Plaque.one (Stamp.word_inj h)
  | two => exact ha.two_of_balance g h
  | twin i =>
    rcases ha.pair (i := i) (j := i) g h with ⟨_, he⟩ | ⟨he, _⟩ | rfl | rfl
    · exact (i.ne_opp he).elim
    · exact he
    · exact (Mix.distinct ha rfl).elim
    · exact (Mix.distinct ha rfl).elim
  | mix i j =>
    rcases ha.pair (i := i) (j := j) g h with ⟨_, he⟩ | ⟨_, rfl⟩ | he | rfl
    · exact (Mix.not_opp hb he).elim
    · exact (Mix.distinct hb rfl).elim
    · exact he
    · exact (Mix.not_reverse hb e ha).elim

lemma Addr.soft (ha : Addr s c 0 a) : a = .base ∨ a = .two := by
  cases a with
  | base => left; rfl
  | two => right; rfl
  | one _ | twin _ => exact ((Like.charge ha).ne_zero rfl).elim
  | mix _ _ => exact ((Mix.charge ha).ne_zero rfl).elim

end

namespace Plaque

/-- Degree with duality: e.g. single stamps at one or three. -/
def Degree (a : Plaque) (d : ℕ) : Prop := d = a.grade ∨ d + a.grade = 4

lemma Degree.low {a : Plaque} {d} (g : a.Degree d) (h : d ≤ 2) :
    d = a.grade := by
  have := a.grade_le
  unfold Degree at g
  omega

lemma Degree.high {a : Plaque} {d} (g : a.Degree d) (h : 2 ≤ d) :
    d + a.grade = 4 := by
  have := a.grade_le
  unfold Degree at g
  omega

lemma level_nn {N w} (hn : 0 ≤ N) (hw : 0 ≤ w) (a : Plaque) :
    0 ≤ a.levelCost N w := by
  cases a with
  | two => exact mul_nonneg zero_le_two hw
  | twin _ => exact hn
  | _ => exact le_refl _

lemma level_le {N w} (hn : 0 ≤ N) (h : 2 * w ≤ N) (a : Plaque) :
    a.levelCost N w ≤ N := by
  cases a with
  | two => exact h
  | twin _ => exact le_refl _
  | _ => exact hn

lemma trail_eq (w) (a : Plaque) : a.trailCost w = 0 ∨ a.trailCost w = w := by
  cases a with
  | two => right; rfl
  | _ => left; rfl

lemma trail_le {w} (hw : 0 ≤ w) (a : Plaque) : a.trailCost w ≤ w :=
  (a.trail_eq w).elim (fun h => h.trans_le hw) (·.le)

lemma opp_extra {a : Plaque} (h : a.HasExtra) : a.opp.HasExtra := by
  rcases h with rfl | h
  · exact .inl rfl
  right
  cases a <;> exact h

lemma two_extra {a : Plaque} (h : a.HasExtra) : a.grade = 2 := by
  rcases h with rfl | h
  · rfl
  cases a with
  | mix _ _ => rfl
  | _ => cases h

end Plaque

/-! ## Frequency estimates -/

lemma pmul {x y : K} {p} (hx : Price 0 x) (hy : Price p y) : Price p (x * y) :=
  (hx.mul hy).mono (zero_add p).ge

lemma cost_sign (x : K) : Price 0 (|x| / x) := by
  by_cases h : x = 0
  · rw [h, div_zero]
    exact Price.zero
  obtain ⟨_, hx⟩ := exists_exact h
  exact (hx.price.abs.div hx.low).mono (sub_self _).ge

lemma sign_unit {x : K} (h : x = 1 ∨ x = -1) : Price 0 x := by
  rcases h with rfl|rfl
  · exact Price.one
  · exact Price.one.neg

lemma half : Price 0 (1 / 2 : K) := by
  simpa only [map_div₀, map_one, map_ofNat] using Price.real (1 / 2)

section
variable [Request] [Design] [Forecast]
variable {s : Stage} {w : ℝ} {c : Cellar} {l : Label} {a : Plaque}

namespace Env

lemma center (e : Env s w c) (h : Addr s c l a) : Price (-s.bandR) a.center := by
  apply Price.mono _ (neg_le_neg (margins s).n_band)
  cases a with
  | base | two | mix => exact Price.zero
  | one => exact (e.large (Like.family h)).level.price
  | twin => exact pmul (Price.ofNat 2) (e.large (Like.family h)).level.price

lemma fits (e : Env s w c) (h : Addr s c l a) (hl : l ≠ 0) :
    FitsWindow w s.bandR s.bandR l where
  geometry := e.le_band
  nonneg := (margins s).band.le
  radial := le_refl _
  charge := h.q hl
  offset := by
    have hq := h.q hl
    have ha := e.audible h hl
    rw [show l.b ^ 2 / l.q = l.pitch ^ 2 * l.q by
      rw [Label.pitch, div_pow, sq l.q, ← div_div, div_mul_cancel₀ _ hq]]
    apply ((ha.pitch.pow 2).mul ha.top).mono
    rw [Nat.cast_ofNat, mul_neg, ← neg_add]
    exact neg_le_neg (margins s).offset

lemma cost (e : Env s w c) (a : Plaque) :
    0 ≤ a.levelCost s.bandN w := a.level_nn (margins s).n.le e.pos.le

lemma cost_band (e : Env s w c) (a : Plaque) :
    a.levelCost s.bandN w ≤ s.bandR :=
  (a.level_le (margins s).n.le e.thin).trans (margins s).n_band

variable [PlaneTheory]

lemma key (e : Env s w c) (h : Addr s c l a) (hl : l ≠ 0) :
    Price (-s.bandR) (a.key s.toPlane l) := by
  rw [Plaque.key, mul_div_assoc]
  have b := e.plane.bounds
  exact ((pmul b.c.price (e.fits h hl).offset).add
    (pmul (pmul (cost_sign _) b.Φ.price) (e.center h))).neg

lemma key_delta (e : Env s w c) {i : Voice}
    (hσ : Price 0 i.spin) (hi : Price 0 (i.level - a.center)) :
    Price 0 (s.Λ (l.note i) - (i.key - a.key s.toPlane l)) := by
  rw [Plane.Λ, Plane.baseKey, Plaque.key]
  change Price 0 (i.key -
    -(s.c * l.b ^ 2 / l.q + i.spin * s.Ω + |l.q| / l.q * s.Φ * (i.level + 1 / 2)) -
    (i.key - _))
  rw [sub_neg_eq_add, sub_neg_eq_add, add_sub_add_left_eq_sub, add_assoc, add_sub_add_left_eq_sub,
    add_sub_assoc, ← mul_sub, add_sub_right_comm]
  have b := e.plane.bounds
  exact (pmul hσ b.Ω.price).add (pmul (pmul (cost_sign _) b.Φ.price) (hi.add half))

lemma key_tuned (e : Env s w c) {i : Voice}
    (ht : s.Tuned (l.note i)) (hi : Price 0 (i.level - a.center)) :
    Price (-w) (i.key - a.key s.toPlane l) := by
  have h := (ht.near.mono (margins s).pin).sub
    (e.key_delta (l := l) (i := i) (sign_unit ht.valid.spin) hi)
  rw [sub_sub_cancel] at h
  exact h.mono (neg_nonpos.mpr e.pos.le)

lemma Λ_test (e : Env s w c) {i : Voice}
    (hσ : Price 0 i.spin) (hi : Price 0 (i.level - a.center))
    (hk : Price (-w) (i.key - a.key s.toPlane l)) :
    Price (-w) (s.Λ (l.note i)) := by
  have h := ((e.key_delta (l := l) hσ hi).mono (neg_nonpos.mpr e.pos.le)).add hk
  rwa [sub_add_cancel] at h

end Env
end

/-! ## The scalar modules -/

abbrev Class := Scalar → Prop

def rad (f : Scalar) : Scalar :=
  fun X => X 2 • f X

def ang (u : K → KC) (f : Scalar) : Scalar :=
  fun X => u (X 3) * f X

/-- Approximable at all prices. -/
def Approx (P : Class) (f : Scalar) : Prop :=
  ∀ p, ∃ g, P g ∧ Price p (f - g)

structure Linear (P : Class) : Prop where
  zero : P 0
  add {f g} : P f → P g → P (f + g)
  scale (a : KC) {f} : P f → P (a • f)

lemma Linear.neg {P : Class} (h : Linear P) {f} (hf : P f) : P (-f) := by
  simpa only [neg_one_smul] using h.scale (-1) hf

lemma Linear.sub {P : Class} (h : Linear P) {f g} (hf : P f) (hg : P g) : P (f - g) :=
  sub_eq_add_neg f g ▸ h.add hf (h.neg hg)

section
variable [Request] [Design] [Forecast]

/-- Closure relative to profiles in the belt. -/
def Closed (s : Stage) (l : Label) (P : Class) : Prop :=
  ∀ ⦃f⦄, Jar s l f → Approx P f → P f

/-- Near the center. -/
def Mid (w : ℝ) (f : Scalar) : Prop :=
  ∀ x, Price 0 x → ∀ u, Hol (onSlice f) (disc w x ×ˢ disc w u)

/-- Closure properties. -/
structure Layer (s : Stage) (w : ℝ) (l : Label) (a : Plaque)
    (P : Class) : Prop extends Linear P where
  jar {f} : P f → Jar s l f
  closed : Closed s l P
  radial {f} : P f → P (rad f)
  angular {u} (hu : UniformZ w u) (per : CircuitPeriodic u) {f} :
    P f → P (ang u f)
  deriv (i) {f} : P f → P (Cal.D i f)
  roll (hl : l = 0) {o f} : Soft.Sign o → P f → P (Soft.roll s o f)
  mid (hl : l = 0) {f} : P f → Mid w f
  safe {f} : Safety s w l a f → P f
  osc (hl : l ≠ 0) : Mode.OscPrice s.toPlane s.bandR l (Safety s w l a) →
    Mode.OscRule s.toPlane s.bandR l P

structure Crate (s : Stage) (w : ℝ) (c : Cellar)
    (P : ℕ → Label → Plaque → Class) : Prop where
  layer {d l a} : Addr s c l a → a.Degree d → Layer s w l a (P d l a)
  shift {d l l' a f} : Addr s c l a → a.Degree d → Shift s l l' →
    P d l a f → P d l' a (retime l l' f)
  mul {d e l k a b r f g} :
    Addr s c l a → Addr s c k b → Addr s c (l + k) r →
    a.Degree d → b.Degree e → r.Degree (d + e) → a.word + b.word = r.word →
    Meet l k → P d l a f → P e k b g → P (d + e) (l + k) r (f * g)

end

end Dairy
end

open Dairy ZoomCalc

/-- Scalar fusion respecting the oscillator. -/
class MilkTheory : Prop where
  modules [Zoom] [Request] [Design] [Forecast] {s w c} :
    Env s w c → ∃ P, Crate s w c P

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
