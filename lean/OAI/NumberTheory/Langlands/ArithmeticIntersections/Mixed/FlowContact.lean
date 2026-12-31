module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Root
public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Motion contact laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-- Scope of a motion test. -/
structure Scope where
  δ : ℚ
  pos : 0 < δ
  H : ℝ
  high : 0 < H
  ks : Finset ℤ

namespace Scope

instance : Preorder Scope where
  le a b := b.δ ≤ a.δ ∧ a.H ≤ b.H ∧ a.ks ⊆ b.ks
  le_refl _ := ⟨le_rfl, le_rfl, Finset.Subset.refl _⟩
  le_trans _ _ _ x y := ⟨y.1.trans x.1, x.2.1.trans y.2.1, x.2.2.trans y.2.2⟩

def J (a : Scope) : Set ℝ := .Icc 0 a.H

theorem zero (a : Scope) : (0:ℝ) ∈ a.J := ⟨le_rfl, a.high.le⟩

theorem sub {a b : Scope} (h : a ≤ b) : a.J ⊆ b.J :=
  Set.Icc_subset_Icc le_rfl h.2.1

end Scope

/-- Schedule of motion contact targets, in an evaluated BT space X.
Rank is expected to be centered (origin of rank 0).
`mass`: rank per unit height.
`strip k h s r`: required lower constraint through from 0 to scalar r,
typically specialization of a level cut (at s). -/
structure Schedule (F : GField) (X : Type*) where
  mass : ℝ
  strip : ℤ → F.G → ℝ → ℝ → X

variable {p : ℕ} [Fact p.Prime] {F : GField} {X : Type*} [Lattice X] [Ranked X]

/-- Contact law with tolerance ε (per unit height). Used on Y lying in the
window through t; no window condition, nor sign assumption on ε, included.
Pair-contact is always exact. -/
structure Contact (r : Request F) (ι : F →+* Cp p)
    (a : Scope) (ε : ℝ) (c : Schedule F X) (Y : AinfC p → ℝ → X) : Prop where
  close {y y' d t} : Thick a.δ y → Thick a.δ y' → r.Close ι y y' d →
    t ∈ a.J → t ≤ r.rate p * d → Y y t = Y y' t
  rank_err {y t} : Thick a.δ y → t ∈ a.J → |rk (Y y t) - t * c.mass| ≤ t * ε
  gap_le {y k h d t} : Thick a.δ y → k ∈ a.ks → r.Hits ι k h y d →
    t ∈ a.J → t ≤ r.rate p * d →
    ∀ s ∈ Set.Ioc (0:ℝ) 1, gap (c.strip k h s (s*t)) (Y y t) ≤ t * ε

variable {r : Request F} {ι : F →+* Cp p} {a : Scope} {c : Schedule F X}
  {Y : AinfC p → ℝ → X} {y : AinfC p} {t : ℝ}

theorem Contact.rk_eq (hc : Contact r ι a 0 c Y) (hy : Thick a.δ y) (ht : t ∈ a.J) :
    rk (Y y t) = t * c.mass := by
  have e := hc.rank_err hy ht
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at e

theorem Contact.strip_le (hc : Contact r ι a 0 c Y) {k h d} (hy : Thick a.δ y)
    (hk : k ∈ a.ks) (hit : r.Hits ι k h y d) (ht : t ∈ a.J) (hv : t ≤ r.rate p * d)
    {s} (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    c.strip k h s (s*t) ≤ Y y t := by
  have g := hc.gap_le hy hk hit ht hv s hs
  rw [mul_zero] at g
  exact gap_eq_zero.mp (g.antisymm (gap_nonneg ..))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
