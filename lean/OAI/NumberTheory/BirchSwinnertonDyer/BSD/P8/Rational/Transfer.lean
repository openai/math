module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Multiplicity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Induced
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Bridge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Induction


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open BSD.Common _root_.Representation Representation
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K] [Places K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (i : F →ₐ[K] AlgebraicClosure K)

open IntermediateField

/-- Artin induction expansion. -/
def Expansion {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    (χ : G → ℂ) (b : Subgroup G → ℚ) : Prop :=
  ∀ g, χ g = ∑ H, (b H : ℂ) * (perm ℂ H).character g

theorem exists_expansion {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    (U V : FiniteRep ℂ G)
    (h : ∀ g, ∃ q : ℚ, U.character g - V.character g = q) :
    ∃ b, Expansion (U.character - V.character) b :=
  artin_induction U.ρ V.ρ h

/-- Base change to the fixed field. -/
abbrev over (H : Subgroup Gal(F/K)) : AV (fixedField H) :=
  A.bc (algebraMap K (fixedField H))

omit [Places K] in
private lemma perm_one (H : Subgroup Gal(F/K)) :
    (perm ℂ H).character 1 = Module.finrank K (fixedField H) := by
  rw [character_perm, permCount]
  simp only [one_smul, Nat.card_subtype_true]
  congr 1
  change H.index = _
  refine mul_right_cancel₀ (show Nat.card H ≠ 0 from Nat.card_pos.ne') ?_
  rw [H.index_mul_card, IsGalois.card_aut_eq_finrank K F,
    ← finrank_fixedField_eq_card, Module.finrank_mul_finrank]

variable [Fintype (Subgroup Gal(F/K))] {U V : FiniteRep ℂ Gal(F/K)}
    {b : Subgroup Gal(F/K) → ℚ}
    (h : Expansion (U.character - V.character) b)

include h

omit [Places K] in
private lemma dimension :
    (U.dim : ℝ) - (V.dim : ℝ) = ∑ H, (b H : ℝ) * Module.finrank K (fixedField H) := by
  have e := h 1
  simp only [Pi.sub_apply, FiniteRep.character, char_one (ρ := U.ρ), char_one (ρ := V.ρ),
    perm_one] at e
  exact_mod_cast e

omit [Places K] in
private lemma ratio (B : Subgroup Gal(F/K) → ℝ) (p : ∀ H, 0 < B H) (δ : ℝ) :
    (∏ H, (B H * Real.exp (Module.finrank ℚ (fixedField H) * δ)) ^ (b H : ℝ)) =
      (∏ H, B H ^ (b H : ℝ)) *
        Real.exp (Module.finrank ℚ K * ((U.dim : ℝ) - V.dim) * δ) := by
  rw [dimension h, Finset.mul_sum, Finset.sum_mul, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun H _ => ?_)
  rw [Real.mul_rpow (p H).le (Real.exp_pos _).le, ← Real.exp_mul,
    ← Module.finrank_mul_finrank ℚ K (fixedField H), Nat.cast_mul]
  ring_nf

variable [∀ H : Subgroup Gal(F/K), Places (fixedField H)]

/-- Euler logarithm relation in absolute convergence. -/
lemma log_relation {z : ℂ} (hz : 1/2 < z.re) :
    (T A i U).logL z - (T A i V).logL z =
      ∑ H, (b H : ℂ) * (over A H).euler.logL z := by
  rw [logL_linear A i U V (fun H => .of (perm ℂ H)) b h hz]
  simp only [perm_logL _ _ _ hz]

private lemma across (c : Subgroup Gal(F/K) → ℝ) (p : ∀ H, 0 < c H)
    (hL : ∀ H, HasLead (over A H).euler.L (over A H).rank (c H)) :
    HasLead ((T A i U).L / (T A i V).L)
      ((A.twistMultiplicity 1 U.ρ : ℤ) - A.twistMultiplicity 1 V.ρ)
      (Complex.ofReal (∏ H, c H ^ (b H : ℝ))) := by
  refine transfer (r := fun H => (over A H).rank)
    (L := fun H => (over A H).euler.logL) b p (fun H => ?_) ?_ (fun z hz => ?_)
  · have g := (over A H).eulerCompatible
    have hh := logLead_Euler (by rw [← neg_div]; exact g.good) g.isReal (hL H)
    simpa using hh
  · push_cast
    exact multiplicity A U V id b h
  · rw [← log_relation A i h hz, Complex.exp_sub, exp_logL _ _ _ hz, exp_logL _ _ _ hz]
    rfl

theorem conditional (B : Subgroup Gal(F/K) → ℝ) (p : ∀ H, 0 < B H) (δ : ℝ)
    (hL : ∀ H, HasLead (over A H).euler.L (over A H).rank
      (Complex.ofReal (B H * Real.exp (Module.finrank ℚ (fixedField H) * δ)))) :
    HasLead ((T A i U).L / (T A i V).L)
      ((A.twistMultiplicity 1 U.ρ : ℤ) - A.twistMultiplicity 1 V.ρ)
      (Complex.ofReal ((∏ H, B H ^ (b H : ℝ)) *
        Real.exp (Module.finrank ℚ K * ((U.dim : ℝ) - V.dim) * δ))) := by
  rw [← ratio h B p δ]
  exact across A i h _ (fun H => mul_pos (p H) (Real.exp_pos _)) hL

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
