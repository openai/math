module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Transfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Weight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Leading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational

open BSD.Common _root_.Representation Representation
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K] [Places K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (i : F →ₐ[K] AlgebraicClosure K)

open P4 IntermediateField

local notation "Ω" => AlgebraicClosure ℚ

variable (B : Basin) (j : K →+* Ω)

omit [Places K] in
/-- The untwisted relative leading coefficient after base change to any
finite extension, in terms of A's geometric discrepancy. -/
theorem leading_bc (L : Type) [Field L] [NumberField L] [Places L] [Algebra K L] :
    let X := A.bc (algebraMap K L)
    HasLead X.euler.L X.rank
      ((X.B * Real.exp (Module.finrank ℚ L * B.δ (A.bc j)) : ℝ) : ℂ) := by
  let := j.toAlgebra
  let k : L →ₐ[K] Ω := IsAlgClosed.lift
  have e : k.toRingHom.comp (algebraMap K L) = j := RingHom.ext (fun x => k.commutes x)
  intro X
  have he : A.bc j = X.bc k.toRingHom := (congrArg A.bc e).symm
  rw [he]
  exact P7.leading_rel ..

section Null

/-! Use a zero representation to specialize to actual representations. -/

abbrev nullRep (G : Type) [Group G] : FiniteRep ℂ G :=
  .of (trivial ℂ G (Fin 0 → ℂ))

lemma null_char (G : Type) [Group G] : (nullRep G).character = 0 := by
  funext g
  change LinearMap.trace ℂ _ ((nullRep G).ρ g) = 0
  rw [show (nullRep G).ρ g = 0 from Subsingleton.elim _ _, map_zero]

lemma null_L (z : ℂ) (hz : 1/2 < z.re) :
    (T A i (nullRep _)).L z = 1 := by
  have h := logL_linear A i (nullRep _) (nullRep _) (fun _ : Unit => nullRep _)
    (fun _ => 1) (fun g => by simp [null_char]) hz
  simp only [sub_self, Fintype.sum_unique, Rat.cast_one, one_mul] at h
  rw [← exp_logL _ _ _ hz, ← h, Complex.exp_zero]

omit [Places K] [NumberField K] [NumberField F] [IsGalois K F] in
lemma null_m :
    A.twistMultiplicity 1 (nullRep Gal(F/K)).ρ = 0 := by
  have : Subsingleton ((nullRep Gal(F/K)).ρ →ᵣ A.ptsRep ℂ F) := by
    constructor
    intro f g
    refine DFunLike.ext _ _ (fun x => ?_)
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  rw [AV.twistMultiplicity_one, Module.finrank_zero_of_subsingleton]

lemma null_dim (G : Type) [Group G] : (nullRep G).dim = 0 :=
  Module.finrank_zero_of_subsingleton

theorem exists_expansion_actual {G : Type} [Group G] [Finite G] [Fintype (Subgroup G)]
    (U : FiniteRep ℂ G) (h : ∀ g, ∃ q : ℚ, U.character g = q) :
    ∃ b, Expansion U.character b := by
  simpa [null_char] using exists_expansion U (nullRep _) (fun g => by simpa [null_char] using h g)

end Null

variable [Fintype (Subgroup Gal(F/K))] [∀ H : Subgroup Gal(F/K), Places (fixedField H)]

/-- Positive number predicted using the intermediate-field BSD constants. -/
def artinValue (b : Subgroup Gal(F/K) → ℚ) : ℝ :=
  ∏ H, (over A H).B ^ (b H : ℝ)

omit [Places K] [IsGalois K F] in
theorem artinValue_pos (b : Subgroup Gal(F/K) → ℚ) : 0 < artinValue A b :=
  Finset.prod_pos (fun H _ => Real.rpow_pos_of_pos (over A H).B_pos _)

variable {U V : FiniteRep ℂ Gal(F/K)} {b : Subgroup Gal(F/K) → ℚ}

/-- Leading coefficient formula including the discrepancy, for any expansion.
For the existence of expansions for rational-valued virtual characters,
see `exists_expansion`. -/
theorem leading_rel (h : Expansion (U.character - V.character) b) :
    HasLead ((T A i U).L / (T A i V).L)
      ((A.twistMultiplicity 1 U.ρ : ℤ) - A.twistMultiplicity 1 V.ρ)
      ((artinValue A b *
        Real.exp (Module.finrank ℚ K * ((U.dim : ℝ) - V.dim) * B.δ (A.bc j)) : ℝ) : ℂ) :=
  conditional A i h _ (fun H => (over A H).B_pos) _ (fun H => leading_bc A B j (fixedField H))

/-- Version for actual representations; for the derivative interpretation,
see `HasLead.unshift`. -/
theorem leading_rel_actual (h : Expansion U.character b) :
    HasLead (T A i U).L (A.twistMultiplicity 1 U.ρ)
      ((artinValue A b * Real.exp (Module.finrank ℚ K * U.dim * B.δ (A.bc j)) : ℝ) : ℂ) := by
  have h' : Expansion (U.character - (nullRep _).character) b := by rwa [null_char, sub_zero]
  have hL := leading_rel A i B j h'
  rw [null_m, null_dim, Nat.cast_zero, sub_zero, Nat.cast_zero, sub_zero] at hL
  exact hL.congr (fun z hz => by rw [Pi.div_apply, null_L _ _ _ hz, div_one])

private lemma exponent (a c x y : ℝ) (d : ℤ) :
    a * Real.exp (x * d * y) / (c * Real.exp (x * y)) ^ d = a / c ^ d := by
  rw [mul_right_comm x (d : ℝ) y, Real.exp_mul, Real.rpow_intCast, mul_zpow,
    mul_div_mul_right _ _ (zpow_ne_zero _ (Real.exp_ne_zero _))]

/-- In the ratio by the untwisted d-th power, the discrepancy cancels. -/
theorem leading_quotient (h : Expansion (U.character - V.character) b) :
    let d := (U.dim : ℤ) - V.dim
    HasLead (fun z => (T A i U).L z / (T A i V).L z / A.euler.L z ^ d)
      ((A.twistMultiplicity 1 U.ρ : ℤ) - A.twistMultiplicity 1 V.ρ - A.rank * d)
      ((artinValue A b / A.B ^ d : ℝ) : ℂ) := by
  intro d
  let B := Basin.chosen
  let j := (IsAlgClosed.lift : K →ₐ[ℚ] Ω).toRingHom
  rw [← exponent _ _ (Module.finrank ℚ K) (B.δ (A.bc j)),
    show (d : ℝ) = (U.dim : ℝ) - V.dim by simp [d], Complex.ofReal_div, Complex.ofReal_zpow]
  exact (leading_rel A i B j h).div ((P7.leading_rel B A j).zpow d)

/-- In virtual dimension zero, the coefficient has no discrepancy term. -/
theorem leading_dim_zero (h : Expansion (U.character - V.character) b) (e : U.dim = V.dim) :
    HasLead ((T A i U).L / (T A i V).L)
      ((A.twistMultiplicity 1 U.ρ : ℤ) - A.twistMultiplicity 1 V.ρ)
      (artinValue A b) := by
  simpa [e] using! leading_quotient A i h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational
