module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GateScore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.CoreDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ShiftDefs

/-! # Interface of charged strands

Abstract data and laws needed by the terminal argument.
A `Series` has a simple flag on a marker V, with growing levels
L(s), and lanes within a set of tape sections for each level.
They have an affine tail size formula involving a toll.

`Rules`, `Admits`: required vertical properties, including gate stability.
`Landed`: required evaluation properties.

In a landing, the destination cut for each level has size proportional
to the size of that level, with factor equal to the mass of the destination
bundle. For an active band, `Landed.launch` maps the lane onto this cut
and its saturation into a sublattice whose depth cost is bounded below. -/

@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory
open BSD.SharedCat BSD.P2 BSD.P2.H BSD.FullSha

namespace BSD.FullSha.Terminal

variable {A : Arith.{u}}

/-- Flag, lanes inside tape sections and vertical degree function. -/
structure Series (T : Tape A) (V : A.C) where
  /-- Temperature / vertical scale. -/
  z : ℝ
  /-- Delay flag. -/
  flag : SimpleScore (Cut V)
  /-- Charged lane. -/
  lane (a : ℝ) (X : Cut V) : Cut (T.obj a ⊗ V)
  /-- Charged degree. -/
  toll (X : Cut V) : ℝ

namespace Series
variable {T : Tape A} {V : A.C} (D : Series T V)

/-- Prefix at delay s. -/
def L (s : ℝ) : Cut V := D.flag.level (-s)

/-- Lane of the prefix at delay s, width a. -/
def E (s a : ℝ) : Cut (T.obj a ⊗ V) := D.lane a (D.L s)

/-- Band of length ε is active at s. -/
def Active (ε s : ℝ) : Prop := D.L s ≠ D.L (s-ε)

/-- Laws of a vertical series. K level, p exceptional prime, ε band length. -/
structure Rules (K : Level) (p : Nat.Primes) (ε : ℝ) : Prop where
  z_pos : 0 < D.z
  toll_bot : D.toll ⊥ = 0
  rational : D.flag.Rational
  core : D.flag.All (T.Core K)
  L_neg {s} (hs : s < 0) : D.L s = ⊥
  clear_E (s a) : Clear (D.E s a)
  mono_E {s t} (h : s ≤ t) (a) : D.E s a ≤ D.E t a
  le_Γ (s a) : D.E s a ≤ T.Γ a (D.L s)
  pull_E {q} (hq : q ≠ p) {a b} (ha : 0 ≤ a) (hab : a ≤ b) (s) :
    pullCut (T.radix q a b ▷ V) (D.E s b) = D.E s a
  size_E {s a} (h : D.z*s ≤ a) (ha : 0 ≤ a) :
    size (D.E s a) = a * size (D.L s) + D.toll (D.L s)
  toll_gap (s) :
    D.toll (D.L s) - D.toll (D.L (s-ε)) ≤
      D.z*(2*ε-s) * (size (D.L s) - size (D.L (s-ε)))

/-- Stability under an admissible gate, including lanes. -/
structure Admits {M : A.C} (u : Gate V M) : Prop where
  fixes : u.Fixes D.flag
  preserves_E (s a) : (u.before (T.obj a)).Preserves (D.E s a)

/-- Price credited at scale t and base rate r. -/
def credit (t r : ℝ) (X : Cut V) : ℝ :=
  r * size X + D.toll X / t

variable {B S : A.C}

/-- Landing data: evaluation / launch transitions
from lanes into the destination bundle B. The launch in a band
at s starts at tape width a = zs + mass B, and lands even in
a deep sublattice, paying the specified cost. -/
structure Landed (ε t r err : ℝ) (j : B ⟶ S ⊗ V) (dest : Cut V → Cut B) : Prop where
  mono : Mono j
  mass_pos : 0 < mass B
  t_pos : 0 < t
  err_nonneg : 0 ≤ err
  degree : deg B ≤ mass B * (D.credit t r ⊤ + err)
  rational_dest (s : ℝ) : Rational (dest (D.L s))
  mono_dest {s s'} (h : s ≤ s') : dest (D.L s) ≤ dest (D.L s')
  size_dest (s : ℝ) : size (dest (D.L s)) = mass B * size (D.L s)
  launch {s} (h : D.Active ε s) :
    let a := D.z*s + mass B
    ∃ (f : T.obj a ⟶ S) (d : Depth A), r - D.z*(s-2*ε)/t ≤ d.cost ∧
      pushCut (f ▷ V) (D.E s a) = pushCut j (dest (D.L s)) ∧
      pushCut (f ▷ V) (D.E (s-ε) a) ≤ pushCut j (dest (D.L (s-ε))) ∧
      (sat (D.E s a)).push (f ▷ V) ≤ (d.down B).push j

theorem L_eq (s) : D.L s = D.flag.level (-s) := rfl
theorem E_eq (s a) : D.E s a = D.lane a (D.L s) := rfl
theorem L_neg_eq (s) : D.L (-s) = D.flag.level s := by rw [L, neg_neg]

theorem mono_L : Monotone D.L := fun _ _ h => D.flag.antitone (neg_le_neg h)

theorem exists_L_top : ∃ s, D.L s = ⊤ := by
  obtain ⟨t,h⟩ := D.flag.exhaustive
  exact ⟨-t,(D.L_neg_eq t).trans h⟩

theorem exists_L_bot : ∃ s, D.L s = ⊥ := by
  obtain ⟨t,h⟩ := D.flag.separates
  exact ⟨-t,(D.L_neg_eq t).trans h⟩

variable {D} {K : Level} {p : Nat.Primes} {ε t r err s : ℝ}
variable {j : B ⟶ S ⊗ V} {dest : Cut V → Cut B}

theorem Rules.active_nonneg (h : D.Rules K p ε) (hε : 0 ≤ ε) (hs : D.Active ε s) : 0 ≤ s := by
  by_contra! h'
  exact hs ((h.L_neg h').trans (h.L_neg ((sub_le_self _ hε).trans_lt h')).symm)

theorem Rules.core_L (h : D.Rules K p ε) (s) : T.Core K (D.L s) := h.core _
theorem Rules.rational_L (h : D.Rules K p ε) (s) : Rational (D.L s) := h.rational _
theorem Admits.preserves_L {M : A.C} {u : Gate V M} (h : D.Admits u) (s) :
    u.Preserves (D.L s) := h.fixes _

theorem Landed.dest_top (h : D.Landed ε t r err j dest) (hV : mass V = 1) :
    dest ⊤ = ⊤ := by
  obtain ⟨s,hs⟩ := D.exists_L_top
  have H := h.size_dest s
  rw [hs, size_top] at H
  apply eq_of_le_of_size_eq le_top
  rw [H, size_top, show len (A.η.obj V) = 1 from hV, mul_one]
  rfl

theorem Landed.dest_bot (h : D.Landed ε t r err j dest) : dest ⊥ = ⊥ := by
  obtain ⟨s,hs⟩ := D.exists_L_bot
  have H := h.size_dest s
  rw [hs, size_bot, mul_zero] at H
  exact (eq_of_le_of_size_eq bot_le (by rw [H, size_bot])).symm

theorem Rules.credit_bot (h : D.Rules K p ε) (t r) : D.credit t r ⊥ = 0 := by
  simp [credit, h.toll_bot]

theorem Rules.credit_gap (h : D.Rules K p ε) (hε : 0 ≤ ε) (ht : 0 < t)
    {c : ℝ} (hc : r - D.z*(s-2*ε)/t ≤ c) :
    D.credit t r (D.L s) - D.credit t r (D.L (s-ε)) ≤
      c * (size (D.L s) - size (D.L (s-ε))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr
    (size_mono (D.mono_L (sub_le_self _ hε)))))
  have hh := div_le_div_of_nonneg_right (h.toll_gap s) ht.le
  unfold credit
  linear_combination hh

theorem Rules.size_gap (h : D.Rules K p ε) (hε : 0 ≤ ε) {μ : ℝ} (hμ : 0 ≤ μ) (s) :
    size (D.E s (D.z*s+μ)) - size (D.E (s-ε) (D.z*s+μ)) ≤
      (μ + 2*ε*D.z) * (size (D.L s) - size (D.L (s-ε))) := by
  by_cases hs : D.Active ε s
  · have ha := add_nonneg (mul_nonneg h.z_pos.le (h.active_nonneg hε hs)) hμ
    have he := mul_le_mul_of_nonneg_left (sub_le_self s hε) h.z_pos.le
    rw [h.size_E (le_add_of_nonneg_right hμ) ha,
      h.size_E (he.trans (le_add_of_nonneg_right hμ)) ha]
    linear_combination h.toll_gap s
  · have he : D.L s = D.L (s-ε) := not_not.mp hs
    rw [E_eq, E_eq, he, sub_self, sub_self, mul_zero]

end Series
end BSD.FullSha.Terminal

end OAI.NumberTheory.BirchSwinnertonDyer
