module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Group
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.Induced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Induce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common _root_.Representation Representation IntermediateField
open scoped RepNotation

variable {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [IsGalois K F]

section

variable (H : Subgroup Gal(F/K))

/-- Representation over `F^H`. -/
abbrev overRep (V : FiniteRep ℂ H) : FiniteRep ℂ Gal(F/fixedField H) :=
  .of (V.ρ.pull (subgroupEquivAlgEquiv H).symm.toMonoidHom)

/-- Base change to `F^H`. -/
abbrev overAV (A : AV K) : AV (fixedField H) :=
  A.bc (algebraMap K (fixedField H))

open GalAbs

variable (A : AV K) (i : F →ₐ[fixedField H] AlgebraicClosure (fixedField H))
    (V : FiniteRep ℂ H)

private lemma square
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (fixedField H))
    (b : F →ₐ[K] AlgebraicClosure K) (h : ∀ x, j (b x) = i x) :
    Nonempty ((Rational.inflate b (.of (coind H.subtype V.ρ))) ≃ᵣ
      coind (restrict j).toMonoidHom (Rational.inflate i (overRep H V))) := by
  refine ⟨coindSquare H.subtype V.ρ
    ((subgroupEquivAlgEquiv H).symm.toMonoidHom.comp (quotient i).toMonoidHom)
    _ (restrict j).toMonoidHom ?_ (quotient_surjective b)
    H.subtype_injective ?_⟩
  · intro τ
    ext x
    change quotient i τ x = quotient b (restrict j τ) x
    apply (show Function.Injective i from i.injective)
    rw [GalAbs.quotient_apply, ← h (GalAbs.quotient b _ x),
      GalAbs.quotient_apply, restrict_apply, h]
  · rintro τ ⟨⟨σ, hs⟩, (hσ : σ = quotient b τ)⟩
    subst σ
    refine (mem_range_restrict j τ).mpr (fun x => ?_)
    have hj : embedding j x = b (algebraMap (fixedField H) F x) := by
      apply (show Function.Injective j from j.injective)
      rw [embedding_commutes, h, i.commutes]
    rw [hj, ← GalAbs.quotient_apply]
    exact congrArg b (x.property ⟨_, hs⟩)

variable [Places K] [Places (fixedField H)]

/-- Euler induction formula from twists over `F^H`. -/
theorem induce (a : F →ₐ[K] AlgebraicClosure K) :
    Rational.T A a (.of (coind H.subtype V.ρ)) =
      (Rational.T (overAV H A) i (overRep H V)).induce K := by
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (fixedField H) := IsAlgClosed.lift
  let b := (liftEquiv j).symm.toAlgHom.comp (i.restrictScalars K)
  obtain ⟨s⟩ := square H i V j b (fun x => (liftEquiv j).apply_symm_apply _)
  refine (A.twistEuler_pull_indep 1 _ a b).trans ?_
  change Rational.T A b _ = _
  funext v
  let := padicComplex (auxPrime v)
  have e : Nonempty (((A.ρVC (auxPrime v)).tprod
      (Rational.inflate b (.of (coind H.subtype V.ρ)))) ≃ᵣ
      coind (restrict j).toMonoidHom (((overAV H A).ρVC (auxPrime v)).tprod
        (Rational.inflate i (overRep H V)))) := by
    refine ⟨.trans (.tensorEquiv (.refl _) s) <| .trans
      (coindProjection _ _ _ (restrict_injective j)) <|
      .coindEquiv _ (.tensorEquiv (A.resVpC _ j) (.refl _))⟩
  obtain ⟨e⟩ := e
  have he := frobPoly_equiv true (W := coindV (GalAbs.restrict j).toMonoidHom
    (((overAV H A).ρVC (auxPrime v)).tprod (Rational.inflate i (overRep H V)))) e v
  rw [frobPoly_coind] at he
  rw [Rational.factor]
  refine he.trans ?_
  refine Finset.prod_congr rfl fun w _ => congrArg _ ?_
  rw [Rational.factor]
  have hp : v.p = w.val.p :=
    (congrArg FPlace.p w.property).symm.trans (w.val.p_below K)
  have haux : auxPrime v = auxPrime w.val :=
    congrArg (fun p => (exists_ne p).choose) hp
  exact congrArg (fun p =>
    letI := padicComplex p
    frobPoly true (((overAV H A).ρVC p).tprod (Rational.inflate i (overRep H V))) w.val) haux

theorem L_induce (a : F →ₐ[K] AlgebraicClosure K)
    {z : ℂ} (hz : 1/2 < z.re) :
    (Rational.T A a (.of (coind H.subtype V.ρ))).L z =
      (Rational.T (overAV H A) i (overRep H V)).L z := by
  rw [induce H A i V a]
  exact Euler.Good.L_induce _ (Rational.good ..) (by linarith)

end

omit [IsGalois K F] in
lemma rank_le (A : AV K) (H : Subgroup Gal(F/K)) :
    A.rank ≤ (overAV H A).rank := by
  have : Module.Finite ℤ (A.pts (fixedField H)) := AV.mordellWeil _ (overAV H A)
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (A.extend K (fixedField H)).toIntLinearMap) (A.extend_injective ..)

variable {k : Type} [Field k] [Finite k] [Places K]
    (A : AV K) (e : Gal(F/K) ≃* Γ k)

abbrev M := fixedField (U e)
abbrev N := fixedField (D e)

variable [Places (M e)] [Places (N e)]
    (i : F →ₐ[M e] AlgebraicClosure (M e))
    (χ : U e →* ℂ)

/-- Euler product of the twist over the fixed field of translations. -/
abbrev twist : Euler (FPlace (M e)) :=
  Rational.T (overAV (U e) A) i (overRep (U e) (.of (line χ)))

theorem twist_L (h : χ ≠ 1) {z : ℂ} (hz : 1/2 < z.re) :
    (twist A e i χ).L z = (overAV (D e) A).euler.L z / A.euler.L z := by
  let a : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let unit : FiniteRep ℂ Gal(F/K) := .of (trivial ℂ _ ℂ)
  let ind : FiniteRep ℂ Gal(F/K) := .of (coind (U e).subtype (line χ))
  have relation : Rational.T A a (.of (perm ℂ (D e))) =
      Rational.T A a (unit.prod ind) :=
    Rational.equiv A a _ _ (char_iso (affine e h).choose)
  have hu : Rational.T A a unit = A.euler := A.twistEuler_one_trivial
  have hi : (Rational.T A a ind).L z = (twist A e i χ).L z :=
    L_induce _ A i (.of (line χ)) a hz
  have hz' : -1/2 + 1 < z.re := by linarith
  have hp : (Rational.T A a (.of (perm ℂ (D e)))).L z =
      (overAV (D e) A).euler.L z :=
    Rational.perm_L A a (D e) hz
  rw [← hi, ← hp, ← hu, relation, Rational.prod,
    (Rational.good ..).L_mul (Rational.good ..) hz',
    mul_div_cancel_left₀ _ ((Rational.good ..).L_ne_zero hz')]

omit [Places K] [Places (M e)] [Places (N e)] in
private lemma degree (h : χ ≠ 1) :
    Module.finrank ℚ (N e) = Module.finrank ℚ K + Module.finrank ℚ (M e) := by
  have ind (H : Subgroup Gal(F/K)) : Module.finrank K (fixedField H) = H.index := by
    apply mul_right_cancel₀ (show Nat.card H ≠ 0 from Nat.card_pos.ne')
    rw [H.index_mul_card, IsGalois.card_aut_eq_finrank K F,
      ← finrank_fixedField_eq_card, Module.finrank_mul_finrank]
  have hd : Module.finrank K (N e) = 1 + Module.finrank K (M e) := by
    let := Fintype.ofFinite (Gal(F/K) ⧸ D e)
    have hh := ((permFunEquiv ..).trans (affine e h).choose).toLinearEquiv.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_prod,
      finrank_coindV _ _ (U e).subtype_injective, Subgroup.range_subtype,
      Module.finrank_self, mul_one] at hh
    rw [N, M, ind, ind, Subgroup.index, Nat.card_eq_fintype_card]
    exact hh
  rw [← Module.finrank_mul_finrank ℚ K (N e), hd,
    mul_add, mul_one, Module.finrank_mul_finrank]

/-- Discrepancy normalized by field degree. -/
abbrev Relative (δ : ℝ) (Fz : ℂ → ℂ) (r : ℤ) (b : ℝ) (d : ℕ) : Prop :=
  HasLead Fz r (Complex.ofReal (b * Real.exp (d * δ)))

abbrev RelativeAV (A : AV K) (δ b : ℝ) :=
  Relative δ A.euler.L A.rank b (Module.finrank ℚ K)

/-- Conditional form (as in `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Rational.conditional`). Given
the untwisted formula for K and N with any common discrepancy,
this determines the leading coefficient for the individual twist
over M with that same discrepancy. In particular, given also the
input for M, the discrepancy factors cancel completely in the ratio
of the twisted and untwisted leading coefficients over M. -/
theorem relative (h : χ ≠ 1) (δ bK bN : ℝ) (hK : RelativeAV A δ bK)
    (hN : RelativeAV (overAV (D e) A) δ bN) :
    Relative δ (twist A e i χ).L
      (((overAV (D e) A).rank : ℤ) - A.rank) (bN / bK) (Module.finrank ℚ (M e)) := by
  have he : bN / bK * Real.exp (Module.finrank ℚ (M e) * δ) =
      bN * Real.exp (Module.finrank ℚ (N e) * δ) /
        (bK * Real.exp (Module.finrank ℚ K * δ)) := by
    rw [degree e χ h, Nat.cast_add, add_comm (Module.finrank ℚ K : ℝ),
      add_mul, Real.exp_add, ← mul_assoc, mul_div_mul_right _ _ (Real.exp_ne_zero _)]
    ring
  rw [Relative, he, Complex.ofReal_div]
  exact (HasLead.div hN hK).congr fun _ hz => (twist_L A e i χ h hz).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
