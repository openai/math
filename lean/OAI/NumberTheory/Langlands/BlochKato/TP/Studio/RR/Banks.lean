module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Rectangle
import Mathlib.Tactic.Linarith

/-!
Binary splitting of pole terrain into two independent banks; arithmetic
of critical widths for the explicit obstruction calculation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

class Banks (P : Type*) [AddCommGroup P] [Fuel P] [Lattice P] where
  bank : Bool → P →+ P
  monoBank (s) : Monotone (bank s)
  bothBank (s p) : bank s p + bank (!s) p = p
  sameBank (s p) : bank s (bank s p) = bank s p
  freshBank (s) {p : P} : 0 ≤ p → ∀ {r}, 0 ≤ r →
    ∃ q, Apart p q ∧ bank s q = q ∧ mass q = r
export Banks (bank monoBank bothBank sameBank)

variable {P : Type*} [AddCommGroup P] [Fuel P] [Lattice P] [Banks P]
  {x y : P} {s : Bool}

theorem bank_nn (s) (hx : 0 ≤ x) : 0 ≤ bank s x :=
  by simpa using monoBank s hx

/-- Nonnegative, on the given bank. -/
structure Side (s : Bool) (x : P) : Prop where
  nn : 0 ≤ x
  own : bank s x = x

theorem Side.other (h : Side s x) : bank (!s) x = 0 := by
  have u := bothBank s x
  rwa [h.own, add_eq_left] at u

theorem side_bank (s) (hx : 0 ≤ x) : Side s (bank s x) :=
  ⟨bank_nn s hx, sameBank ..⟩

theorem Side.of_le (h : Side s x) (hy : 0 ≤ y) (le : y ≤ x) : Side s y := by
  refine ⟨hy, ?_⟩
  have z := bothBank s y
  rwa [le_antisymm ((monoBank (!s) le).trans h.other.le) (bank_nn _ hy), add_zero] at z

theorem Side.apart (h : Side s x) (k : Side (!s) y) : Apart x y := by
  have n := le_inf h.nn k.nn
  exact (k.of_le n inf_le_right).own.symm.trans (h.of_le n inf_le_left).other

theorem side_zero (s) : Side s (0 : P) := ⟨le_rfl,map_zero _⟩

theorem fresh_side (s) (hx : 0 ≤ x) {r} (hr : 0 ≤ r) :
    ∃ y, Side s y ∧ Apart x y ∧ mass y = r := by
  obtain ⟨y,d,e,f⟩ := Banks.freshBank s hx hr
  exact ⟨y, ⟨d.right,e⟩, d, f⟩

theorem get_side (s : Bool) {r} (hr : 0 ≤ r) : ∃ x : P, Side s x ∧ mass x = r := by
  obtain ⟨x,h,_,e⟩ := fresh_side s (le_refl (0 : P)) hr
  exact ⟨x,h,e⟩

def debt (t : Weight) (i : ℕ) (p : P) := -(t.w i + mass p)

def shiftOn (p q : P) (s : Bool) := p + bank s (q-p)

theorem shiftOn_here (p q : P) (s) : bank s (shiftOn p q s) = bank s q := by
  rw [shiftOn,map_add,sameBank,map_sub]
  abel

theorem crossBank (s) (p : P) : bank (!s) (bank s p) = 0 := by
  have u := bothBank s (bank s p)
  rwa [sameBank, add_eq_left] at u

theorem shiftOn_there (p q : P) (s) : bank (!s) (shiftOn p q s) = bank (!s) p := by
  rw [shiftOn,map_add,crossBank,add_zero]

theorem shiftOn_debt (t : Weight) (i) (p q : P) (s) :
    debt t i (shiftOn p q s) = debt t i p - mass (bank s (q-p)) := by
  rw [shiftOn,debt,debt,map_add]; ring

/-- Mild: q is covered by some critical point. -/
structure Mild (t : Weight) (i : ℕ) (p q : P) : Prop where
  le : p ≤ q
  low (s : Bool) : mass (bank s (q-p)) ≤ debt t i p

structure Wide (t : Weight) (i : ℕ) (p q : P) : Prop where
  le : p ≤ q
  high (s : Bool) : debt t i p ≤ mass (bank s (q-p))

structure Beat (t : Weight) (i : ℕ) (p q : P) : Prop where
  le : p ≤ q
  eq (s : Bool) : mass (bank s (q-p)) = debt t i p

variable {p q : P} {t : Weight} {i : ℕ}

theorem Beat.mild (h : Beat t i p q) : Mild t i p q := ⟨h.le,fun s => (h.eq s).le⟩
theorem Beat.wide (h : Beat t i p q) : Wide t i p q := ⟨h.le,fun s => (h.eq s).ge⟩

theorem Mild.shift (h : Mild t i p q) (s) : 0 ≤ debt t i (shiftOn p q s) := by
  rw [shiftOn_debt]; exact sub_nonneg.mpr (h.low s)

omit [Lattice P] [Banks P] in
theorem debt_shift (t : Weight) (i) (p q : P) : debt t i q = debt t i p - mass (q-p) := by
  rw [debt,debt,map_sub]; ring

theorem Beat.balance (h : Beat t i p q) : debt t i q = -debt t i p := by
  rw [debt_shift _ _ p, ← bothBank false (q-p), map_add, h.eq, h.eq]
  ring

theorem bank_add_first (hx : Side false x) (hy : Side true y) : bank false (x+y) = x := by
  rw [map_add, hx.own, show bank false y = 0 from hy.other, add_zero]

theorem bank_add_second (hx : Side false x) (hy : Side true y) : bank true (x+y) = y := by
  rw [map_add, hy.own, show bank true x = 0 from hx.other, zero_add]

theorem beat_of_fun {x : Bool → P} (hx : ∀ s, Side s (x s))
    (e : ∀ s, mass (x s) = debt t i p) [IsOrderedAddMonoid P] :
    Beat t i p (p + (x false + x true)) := by
  refine ⟨le_add_of_nonneg_right (add_nonneg (hx _).nn (hx _).nn), ?_⟩
  intro s
  rw [add_sub_cancel_left]
  cases s
  · rw [bank_add_first (hx _) (hx _), e]
  · rw [bank_add_second (hx _) (hx _), e]

theorem get_beat [IsOrderedAddMonoid P] (nn : 0 ≤ debt t i p) :
    ∃ q, Beat t i p q := by
  choose x hx e using fun s => get_side (P := P) s nn
  exact ⟨_, beat_of_fun hx e⟩

variable [IsOrderedAddMonoid P]

theorem Side.add (hx : Side s x) (hy : Side s y) : Side s (x+y) :=
  ⟨add_nonneg hx.nn hy.nn, by rw [map_add,hx.own,hy.own]⟩

theorem bank_le (s) (hx : 0 ≤ x) : bank s x ≤ x :=
  (le_add_of_nonneg_right (bank_nn (!s) hx)).trans (bothBank s x).le

theorem bank_order (s) (l : bank s x ≤ bank s y) (r : bank (!s) x ≤ bank (!s) y) :
    x ≤ y := by rw [← bothBank s x, ← bothBank s y]; exact add_le_add l r

theorem shiftOn_le (le : p ≤ q) (s) : shiftOn p q s ≤ q :=
  bank_order s (shiftOn_here ..).le ((shiftOn_there ..).le.trans (monoBank _ le))

theorem le_shiftOn (le : p ≤ q) (s) : p ≤ shiftOn p q s :=
  le_add_of_nonneg_right (bank_nn _ (sub_nonneg.mpr le))

theorem shiftOn_mono (a : p ≤ x) (b : q ≤ y) (s) :
    shiftOn p q s ≤ shiftOn x y s :=
  bank_order s (by rw [shiftOn_here, shiftOn_here]; exact monoBank _ b)
    (by rw [shiftOn_there, shiftOn_there]; exact monoBank _ a)

theorem Mild.heart (h : Mild t i p q) : ∃ r, Beat t i p r ∧ q ≤ r := by
  have get (s) : ∃ x, Side s x ∧ mass x = debt t i p ∧ bank s (q-p) ≤ x := by
    obtain ⟨x,u,e⟩ := get_side (P := P) s (sub_nonneg.mpr (h.low s))
    exact ⟨_, (side_bank s (sub_nonneg.mpr h.le)).add u, by rw [map_add,e]; abel,
      le_add_of_nonneg_right u.nn⟩
  choose x u e le using get
  refine ⟨_, beat_of_fun u e, ?_⟩
  rw [add_comm, ← sub_le_iff_le_add, ← bothBank false (q-p)]
  exact add_le_add (le _) (le _)

/-- Can make p sufficiently low. -/
theorem get_mild (t : Weight) (i) (q : P) : ∃ p, Mild t i p q := by
  choose x u e using fun s => get_side (P := P) s (le_max_right (-debt t i q) 0)
  let p := q - (x false + x true)
  have pq : q-p = x false + x true := sub_sub_cancel ..
  have eq (s) : mass (bank s (q-p)) = max (-debt t i q) 0 := by
    rw [pq]
    cases s
    · rw [bank_add_first (u _) (u _), e]
    · rw [bank_add_second (u _) (u _), e]
  refine ⟨p, sub_le_self _ (add_nonneg (u _).nn (u _).nn), fun s => ?_⟩
  have h := debt_shift t i p q
  rw [pq, map_add, e, e] at h
  rw [eq]; linarith [le_max_left (-debt t i q) 0]

variable [Flowing P]

theorem Mild.nn (h : Mild t i p q) : 0 ≤ debt t i p :=
  (money (bank_nn false (sub_nonneg.mpr h.le))).trans (h.low _)

omit [Banks P] in
theorem debt_anti (t : Weight) (i) : Antitone (debt t i : P → ℝ) := by
  intro p q le; unfold debt
  exact neg_le_neg (by linarith [mass_le le])

theorem Mild.lower (h : Mild t i p q) (le : x ≤ p) : Mild t i x q :=
  ⟨le.trans h.le, fun s => by
    have u := (h.shift s).trans (debt_anti _ _ (shiftOn_mono le le_rfl s))
    rwa [shiftOn_debt, sub_nonneg] at u⟩

theorem Wide.mono (h : Wide t i p q) (le : q ≤ x) : Wide t i p x :=
  ⟨h.le.trans le, fun s =>
    (h.high s).trans (mass_le (monoBank s (sub_le_sub le le_rfl)))⟩

theorem Wide.up (h : Wide t i p q) (l : p ≤ x) (r : x ≤ q) : Wide t i x q := by
  refine ⟨r, fun s => ?_⟩
  have u : debt t i (shiftOn p q s) ≤ 0 := by
    rw [shiftOn_debt]; exact sub_nonpos.mpr (h.high s)
  have v := (debt_anti _ _ (shiftOn_mono l le_rfl s)).trans u
  rwa [shiftOn_debt, sub_nonpos] at v

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
