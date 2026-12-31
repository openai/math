module

public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.LinearCombination

/-! Call maxima for finite degree on a possibly incomplete cut lattice. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

variable {L : Type*} [Lattice L] [Ranked L]
    {d d' : L → ℝ} {a b x y : L} {t : ℝ}

/-- Bounded above supermodular cut degree. -/
structure Tariff (d : L → ℝ) : Prop where
  bdd : ∃ c, ∀ x, d x ≤ c
  super (x y : L) : d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)

def net (d : L → ℝ) (t : ℝ) (x : L) := d x - t * rk x

/-- Relative objective. -/
def gain (d : L → ℝ) (t : ℝ) (a x : L) := net d t x - net d t a

/-- Call on an interval. -/
def win (d : L → ℝ) (a b : L) (t : ℝ) := ⨆ x : Set.Icc a b, gain d t a x

/-- Put in terms of call. -/
def back (d : L → ℝ) (a b : L) (t : ℝ) := win d a b t - gain d t a b

/-- Upper bound on minus left derivative of a convex function. -/
def Cap (p : ℝ → ℝ) (t r : ℝ) : Prop :=
  ∀ u, (∀ s, p t + (t - s) * u ≤ p s) → u ≤ r

/-- A closed prefix optimizer: attains the call at the left-derivative rank. -/
structure Tip (d : L → ℝ) (a b : L) (t : ℝ) (x : L) : Prop where
  lo : a ≤ x
  hi : x ≤ b
  eq : gain d t a x = win d a b t
  cap : Cap (win d a b) t (rk x - rk a)

theorem gain_self (d : L → ℝ) (t) (x) : gain d t x x = 0 := sub_self _

theorem gain_add (d : L → ℝ) (t) (a x y) :
    gain d t a x + gain d t x y = gain d t a y := by
  unfold gain; ring

theorem gain_eq (d : L → ℝ) (t) (a x) :
    gain d t a x = d x - d a - t * (rk x - rk a) := by
  unfold gain net; ring

theorem gain_le_gain : gain d t a x ≤ gain d t a y ↔ net d t x ≤ net d t y :=
  sub_le_sub_iff_right _

theorem win_le {r} (h : a ≤ b)
    (k : ∀ x, a ≤ x → x ≤ b → gain d t a x ≤ r) :
    win d a b t ≤ r :=
  have : Nonempty (Set.Icc a b) := ⟨a, le_rfl, h⟩
  ciSup_le fun x => k x x.2.1 x.2.2

theorem back_le {r} (h : a ≤ b)
    (k : ∀ x, a ≤ x → x ≤ b → gain d t b x ≤ r) :
    back d a b t ≤ r := by
  apply sub_le_iff_le_add.mpr
  apply win_le h
  intro x l u
  rw [← gain_add _ _ a b x, add_comm r]
  exact add_le_add_right (k x l u) _

namespace Tariff
variable (h : Tariff d)
include h

theorem supmod (t) (x y) :
    net d t x + net d t y ≤ net d t (x ⊔ y) + net d t (x ⊓ y) := by
  unfold net
  linear_combination h.super x y + t * (rk_sup_add_rk_inf x y)

theorem le_win (l : a ≤ x) (u : x ≤ b) (t) : gain d t a x ≤ win d a b t := by
  refine le_ciSup (f := fun y : Set.Icc a b => gain d t a y) ?_ ⟨x,l,u⟩
  obtain ⟨c,k⟩ := h.bdd
  refine ⟨c - d a + |t| * (rk b - rk a), ?_⟩
  rintro _ ⟨⟨y,ly,uy⟩,rfl⟩
  change gain d t a y ≤ _
  rw [gain_eq, sub_eq_add_neg _ (t * _), ← neg_mul]
  exact add_le_add (sub_le_sub_right (k y) _) (mul_le_mul (neg_le_abs t)
    (sub_le_sub_right (rk_mono uy) _) (sub_nonneg.mpr (rk_mono ly)) (abs_nonneg _))

theorem le_back (l : a ≤ x) (u : x ≤ b) (t) : gain d t b x ≤ back d a b t := by
  apply le_sub_iff_add_le.mpr
  rw [add_comm, gain_add]
  exact h.le_win l u t

theorem zero_win (k : a ≤ b) (t) : 0 ≤ win d a b t :=
  gain_self d t a ▸ h.le_win le_rfl k t

theorem zero_back (k : a ≤ b) (t) : 0 ≤ back d a b t :=
  gain_self d t b ▸ h.le_back k le_rfl t

theorem split (l : a ≤ x) (u : x ≤ b) (t) :
    win d a b t ≤ win d a x t + win d x b t := by
  apply win_le (l.trans u)
  intro y ly uy
  apply le_trans _ (add_le_add (h.le_win (le_inf l ly) inf_le_left t)
    (h.le_win le_sup_left (sup_le u uy) t))
  unfold gain
  linear_combination h.supmod t x y

end Tariff

namespace Tip
variable (e : Tip d a b t x) (h : Tariff d)
include e h

theorem max (ly : a ≤ y) (uy : y ≤ b) : net d t y ≤ net d t x :=
  gain_le_gain.mp ((h.le_win ly uy _).trans_eq e.eq.symm)

/-- Comparison with any y of larger objective. -/
theorem rank (ly : a ≤ y) (uy : y ≤ b) (w : net d t x ≤ net d t y) : rk y ≤ rk x := by
  apply sub_le_sub_iff_right (rk a) |>.mp
  apply e.cap
  intro s
  rw [← e.eq]
  refine (add_le_add_left (gain_le_gain.mpr w) _).trans ?_
  apply le_trans _ (h.le_win ly uy s)
  rw [gain_eq, gain_eq]
  exact le_of_eq (by ring)

theorem ge (ly : a ≤ y) (uy : y ≤ b) (w : net d t x ≤ net d t y) : y ≤ x := by
  apply le_sup_right.trans_eq
  symm
  apply eq_of_le_of_rk_ge le_sup_left
  apply e.rank h (e.lo.trans le_sup_left) (sup_le e.hi uy)
  linear_combination h.supmod t x y + w + e.max h (le_inf e.lo ly) (inf_le_right.trans uy)

end Tip

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
