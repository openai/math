module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Base

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open Tuning

@[implicit_reducible] def span [M : World] (p q : ★ ℤ) : ★ ℕ := ☆(depth p q)

omit [Nonempty Arena] in
theorem span_eq : ∀ᵂ M, ∀ p q : ℤ, span p q = depth p q := by
  eventually M =>
  intro p q
  have h : |(p : ★ ℤ) + q - 1| = depth p q := by
    simpa using congrArg (Int.cast : ℤ → ★ ℤ)
      (show |p+q-1| = depth p q from (Int.natCast_natAbs _).symm)
  transfer [h]
  unfold depth
  rw [← abs_eq_max_neg, ← Int.natCast_natAbs] at h
  exact_mod_cast h

@[implicit_reducible] def fee [M : World] [Arith M] {e : ★ Engine}
    (W : Sheet (engineArena e)) (p q : ★ ℤ) :=
  (cell W p q).H (cell W (p+1) (q-1))

theorem cheap : ∀ᵂ M, ∀ {e n W}, Cert e n W →
    Huge (engineK e) → Huge n → ∀ p q : ℤ,
    Tiny (engineK e * fee W p q / r e) := by
  eventually M =>
  intro e n W c hk hn p q
  let d := depth p q
  have s : span p q = d := ‡span_eq p q
  have high : |(p : ★ ℝ)| + d < n :=
    (((Limited.intCast p).abs).add (Limited.natCast d)).lt hn
  have hp := hk.log.pos
  have t : Tiny ((2:★ ℝ)^d / ((n:★ ℝ)+1)) :=
    ((Limited.ofNat 2).pow d).div_huge (hn.add_limited Limited.one)
  refine t.of_abs_le ?_
  transfer [c,s,high,hp]
  obtain ⟨x,h,rfl⟩ := c
  simp only [Nat.cast_id, Nat.cast_ofNat, Int.cast_id] at *
  rw [← abs_eq_max_neg, ← s, abs_of_nonneg ?_,
    div_le_iff₀ hp, div_mul_eq_mul_div,mul_div_assoc]
  · refine h.diagonal _ _ ?_
    rw [← s,←abs_eq_max_neg] at high
    refine Nat.cast_le (α := ℤ) |>.mp ?_
    rw [Nat.cast_add, Int.natCast_natAbs]
    exact_mod_cast high.le
  · exact div_nonneg (mul_nonneg (zero_le_one.trans e.fuel.k_one) (h.edgeCost_nonneg ..)) hp.le

@[implicit_reducible] def threshold [M : World] [Arith M] : ★ ℝ :=
  1000 * (1 + 50^2)

theorem signs : ∀ᵂ M, ∀ {e n W}, Cert e n W →
    Huge (engineK e) → Huge n → ∀ p q : ℤ,
    (cell W p q).X (cell W (p+1 : ℤ) q) ≤ threshold ∧
    (cell W p (q+1 : ℤ)).Y (cell W p q) ≤ threshold := by
  eventually M =>
  intro e n W c hk hn p q
  have small (i j : ℤ) : fee W i j ≤ 1 := by
    have h := ‡cheap c hk hn i j
    exact (mul_le_mul_iff_right₀ hk.pos).mp (by
      rw [mul_one]
      exact ((div_le_one hk.log.pos).mp (le_of_abs_le h.abs_lt_one.le)).trans
        (RealAPI.log_le_self hk.pos))
  have h := small p q
  have h' := small p (q+1)
  have h'' := small (p-1) (q+1)
  push_cast at *
  transfer [c,h,h',h'']
  obtain ⟨x,m,rfl⟩ := c
  simpa only [Nat.cast_ofNat,wave] using m.signs _ _ h' h h''

theorem xlimits : ∀ᵂ M, ∀ {e n W}, Cert e n W →
    Huge (engineK e) → Huge n →
    (∀ p q : ℤ, Limited ((cell W p q).X (cell W (p+1 : ℤ) q))) ∧
    ∀ p q u v : ℤ, p ≤ u → q ≤ v → u + v ≤ 1 →
      Limited ((cell W u v).X (cell W p q)) := by
  eventually M =>
  intro e n W c hk hn
  have x0 (p q u v : ★ ℤ) : 0 ≤ (cell W p q).X (cell W u v) := by
    transfer [c]
    obtain ⟨x,m,rfl⟩ := c
    exact m.X0 ..
  constructor
  · intro p q
    have t : Limited threshold :=
      (Limited.ofNat _).mul (Limited.one.add ((Limited.ofNat _).pow _))
    exact t.of_le (x0 ..) (‡signs c hk hn p q).1
  intro p q u v h j k
  let d := ((u+v)-(p+q)).toNat
  have l : (d:★ ℤ) = u+v-((p:★ ℤ)+q) := by
    exact_mod_cast (show (d:ℤ) = u+v-(p+q) by dsimp [d]; omega)
  have a : (p:★ ℤ) ≤ u := by exact_mod_cast h
  have b : (q:★ ℤ) ≤ v := by exact_mod_cast j
  have s : (u:★ ℤ) + v ≤ 1 := by exact_mod_cast k
  refine ((Limited.ofNat 2).mul ((((Limited.ofNat 2).pow d).mul
    (Limited.ofNat 100)).pow 2)).of_le (x0 ..) ?_
  transfer [c,l,a,b,s]
  obtain ⟨x,m,rfl⟩ := c
  have r := m.Xlow s a b
  rw [← l] at r
  simpa [wave] using r

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
