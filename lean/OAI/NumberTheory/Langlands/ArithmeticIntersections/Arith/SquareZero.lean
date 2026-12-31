module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
import OAI.NumberTheory.Langlands.AFExact

/-!
# Freshness by self-disjointness

A torsion annihilating itself annihilates every torsion. This makes
freshness easy to transport and to descend from ultrapowers.

If X annihilates itself and V covers X, then the mixed terms VX and XV
are available jointly as a quotient of VV. Iterate: on replacing X by
this joint object, the ratio d(XT)/r(V), bounded by d(T), doubles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

private theorem mix_epic {V X : R.C} (q : Mor V X) (e : q.Epic)
    (z : IsZeroA (X ⊗ₒ X)) :
    (bip.lift (V ◁ₐ q) (q ▷ₐ V)).Epic := by
  let i := q.ker.incl
  let p := bip.lift (V ◁ₐ q) (q ▷ₐ V)
  have e₁ : (i ⊗ₐ q).Epic := by
    have b : (i ▷ₐ X).Epic :=
      ((R.rightExact_right X) q.exact_ker e).1.epic_iff.mpr (z.eq_to _)
    rw [← wl_seq_wr]
    exact ((R.rightExact_left _).map_epic e).seq b
  have h₁ : i ▷ₐ V ≫ₐ p = i ⊗ₐ q ≫ₐ bip.inl := by
    apply bip.ext_in
    · simp [p, wr_seq_wl]
    · simp [p, ← wr_seq, i, Mor.ker_incl_seq]
      exact (tRight V).map_zero _ _
  let k := p.range.proj
  have a : bip.inl ≫ₐ k = 0 := by
    apply e₁.cancel.mp
    rw [← Mor.seq_assoc, ← h₁]
    rw [Mor.seq_assoc, show p ≫ₐ k = 0 from p.seq_range_proj, Mor.seq_zero, Mor.seq_zero]
  apply p.exact_range.epic_iff.mpr
  have b : bip.snd ≫ₐ bip.inr ≫ₐ k = k := by
    apply bip.ext_out <;> simp [a]
  have c : bip.inr ≫ₐ k = 0 := by
    have hp : (p ≫ₐ bip.snd).Epic := by
      simp only [p, bip.lift_snd]
      exact (R.rightExact_right V).map_epic e
    apply hp.cancel.mp
    rw [Mor.seq_zero, Mor.seq_assoc, b]
    exact p.seq_range_proj
  exact b.symm.trans (by rw [c, Mor.seq_zero])

private abbrev mix (V X : R.C) := bip (V ⊗ₒ X) (X ⊗ₒ V)

private theorem mix_deg (V X T : R.C) [IsBundle V] [IsTorsion T] :
    R.deg (mix V X ⊗ₒ T) = 2 * R.rk V * R.deg (X ⊗ₒ T) := by
  have h : IsoA ((X ⊗ₒ V) ⊗ₒ T) (V ⊗ₒ X ⊗ₒ T) := ((tRight T).iso (tBraid X V)).trans (tAssoc ..)
  have k := R.deg_iso ((tRight T).bipIso (V ⊗ₒ X) (X ⊗ₒ V))
  refine k.trans ((R.deg_bip ..).trans ?_)
  change R.deg ((V ⊗ₒ X) ⊗ₒ T) + R.deg ((X ⊗ₒ V) ⊗ₒ T) = _
  rw [R.deg_iso h, R.deg_iso (tAssoc ..), R.deg_tensor]
  simp [two_mul, add_mul]

private theorem base (V X T : R.C) [IsBundle V] [IsTorsion T]
    {q : Mor V X} (e : q.Epic) :
    R.deg (X ⊗ₒ T) ≤ R.rk V * R.deg T := by
  let p := q ▷ₐ T
  have d := R.deg_exact ⟨p.ker.incl_monic, p.exact_ker, (R.rightExact_right T).map_epic e⟩
  rw [R.deg_tensor, IsTorsion.rk_eq T, mul_zero, add_zero] at d
  rw [d]
  exact le_add_of_nonneg_left (R.deg_nonneg _)

private theorem mix_zero (V X : R.C) [IsBundle V] [IsTorsion X]
    (z : IsZeroA (X ⊗ₒ X)) :
    IsZeroA (mix V X ⊗ₒ mix V X) := by
  apply R.deg_eq_zero.mp
  rw [mix_deg, R.deg_iso (tBraid ..), mix_deg, R.deg_eq_zero_of z]
  simp

private theorem bound (T : R.C) [IsTorsion T] (n : ℕ)
    {V X : R.C} [IsBundle V] [IsTorsion X] {q : Mor V X} (e : q.Epic)
    (z : IsZeroA (X ⊗ₒ X)) :
    2 ^ n * R.deg (X ⊗ₒ T) ≤ R.rk V * R.deg T := by
  induction n generalizing V X with
  | zero => simpa using base V X T e
  | succ n ih =>
    rcases (R.rk_nonneg V).eq_or_lt with a|a
    · have b := base V X T e
      rw [← a, zero_mul] at b ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num) _) b
    · apply le_of_mul_le_mul_left _ a
      have d := ih (mix_epic q e z) (mix_zero V X z)
      rw [mix_deg, R.rk_tensor] at d
      rwa [pow_succ, mul_left_comm, mul_assoc (2 ^ n), ← mul_assoc 2, ← mul_assoc (R.rk V)]

theorem fresh_of_square {X : R.C} [IsTorsion X]
    (z : IsZeroA (X ⊗ₒ X)) : (Map.id R).IsFresh X where
  zero_tensor T _ := by
    obtain ⟨V,q,h,e⟩ := R.cover' X
    have : IsBundle V := ⟨h⟩
    change IsZeroA (X ⊗ₒ T)
    refine R.deg_eq_zero.mp (le_antisymm ?_ (R.deg_nonneg _))
    by_contra! t
    obtain ⟨n,d⟩ := pow_unbounded_of_one_lt (R.rk V * R.deg T / R.deg (X ⊗ₒ T))
      (by norm_num : (1 : ℝ) < 2)
    exact ((div_lt_iff₀ t).mp d).not_ge (bound T n e z)

theorem Map.IsFresh.map {X : R.C} (h : (Map.id R).IsFresh X)
    {S : Arith} (m : Map R S) : (Map.id S).IsFresh (m.c X) := by
  have := h.toIsTorsion
  have : IsTorsion (m.c X) :=
    ⟨(m.g.map_isZero IsTorsion.zero).of_iso (m.fiber.app X)⟩
  have z : IsZeroA (X ⊗ₒ X) := h.zero_tensor X
  exact fresh_of_square ((m.c.map_isZero z).of_iso (m.cT.mul X X))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
