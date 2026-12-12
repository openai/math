module

public import OAI.NumberTheory.EffectiveVojta.Transfer.GaloisAction
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields
import Mathlib.FieldTheory.Fixed

/-!
# Bounded heights

If N is Galois of bounded degree (with a `Symmetry`), the subfield of
bounded height elements in `M.ty N` has G-invariants of bounded height
in the internal rationals, hence genuinely rational by an explicit bound.
So all bounded height elements are algebraic.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u}

namespace Northcott

def Rational (M : ManySortedModel C) [M.Basic] : Prop :=
  ∀ q : M.Q, Limited (M.height q) → ∃ r : ℚ, q = r

def rational (C : Type u) : Event fun M : ManySortedModel C => ∀ [M.Basic], Rational M := by
  at_generic M =>
  intro _ q hq
  have h : ∃ a b : M.N,
      M.ofNat a ≤ M.exp (M.height q) ∧ M.ofNat b ≤ M.exp (M.height q) ∧
      |q| = M.ofNat a / M.ofNat b := by
    transfer
    intro c q
    rw [OAI.NumberTheory.Transcendence.Arith.height_eq, Module.finrank_self, Nat.cast_one, div_one,
      Rat.logHeight₁_eq_log_max, Real.exp_log]
    · refine ⟨q.num.natAbs, q.den, Nat.cast_le.mpr (le_max_left _ _),
        Nat.cast_le.mpr (le_max_right _ _), ?_⟩
      change |q| = _
      rw [Rat.abs_def, Rat.divInt_eq_div]
      simp
    · exact Nat.cast_pos.mpr (q.den_pos.trans_le (le_max_right _ _))
  obtain ⟨a, b, ha, hb, he⟩ := h
  obtain ⟨a, rfl⟩ := M.exists_natCast_of_limited (hq.exp.of_le (M.ofNat_nonneg _) ha)
  obtain ⟨b, rfl⟩ := M.exists_natCast_of_limited (hq.exp.of_le (M.ofNat_nonneg _) hb)
  simp only [ofNat_natCast] at he
  let r : ℚ := a / b
  have hr : |q| = r := by simp only [r, Rat.cast_div, Rat.cast_natCast, he]
  rcases abs_choice q with h | h
  · exact ⟨r, h.symm.trans hr⟩
  · exact ⟨-r, by rw [Rat.cast_neg, ← hr, h, neg_neg]⟩

variable (F : Fam C) [∀ c, Field (F c)] [∀ c, NumberField (F c)]
variable (N : Fam C) [∀ c, Field (N c)] [∀ c, NumberField (N c)] [Embeds F N]
variable {F N} {M : ManySortedModel C} [M.Basic] [M.NumberFieldTheory F] [M.NumberFieldTheory N] [M.NumberFieldTheory .rat]
variable [M.NFHom F N] [M.NFHom .rat N]

lemma algebraic (h : Rational M) (S : Symmetry F N M)
    (x : M.ty F) (hx : Limited (M.height x)) : IsAlgebraic ℚ x := by
  let B := M.limitedField N
  have : IsInvariantSubfield S.G B := by
    constructor
    intro g y hy
    change Limited (M.height _)
    rw [S.height_smul]
    exact hy
  let L := FixedPoints.subfield S.G B
  have : Module.Finite ℚ L := by
    refine Module.Finite.of_surjective (Algebra.linearMap ℚ L) ?_
    intro y
    obtain ⟨q, eq⟩ := (S.fixed y.val.val).mp (fun g => congrArg Subtype.val (y.property g))
    obtain ⟨r, rfl⟩ := h q (by rw [← (M.ratHom N).height_map, eq]; exact y.val.property)
    refine ⟨r, (B.subtype.comp L.subtype).injective ?_⟩
    change (B.subtype.comp L.subtype) (r : L) = y.val.val
    change (M.ratHom N).map r = _ at eq
    rw [← eq, map_ratCast, map_ratCast]
  have : Module.Finite ℚ B := Module.Finite.trans L _

  have y : S.e 1 x ∈ B := by
    change Limited (M.height _)
    rwa [(S.e 1).height_map]
  refine (isAlgebraic_algHom_iff (S.e 1).map.toRatAlgHom (S.e 1).injective).mp ?_
  exact (isAlgebraic_algHom_iff B.subtype.toRatAlgHom B.subtype.injective).mpr
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, y⟩ : B))

end Northcott
end OAI.NumberTheory.EffectiveVojta.Transfer
