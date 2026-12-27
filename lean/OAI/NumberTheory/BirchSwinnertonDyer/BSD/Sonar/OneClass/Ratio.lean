module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.OneClass.OneClass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Listen
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ComparatorTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.TwistSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Characters
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Equiv
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# The one-class proposition

Take an identity of virtual characters X−Y = X'−Y' supported on the
generator powers of the class. From the count data for A, B:

* we have character equality for A⊗X + B⊗Y' versus B⊗X' + A⊗Y;
* these are semisimple by Faltings and finite-image twisting;
* hence isomorphic;
* this gives matching ratios of L-data.

-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common BSDSpec.Abelian BSDSpec.Sonar.OneClass _root_.Representation Representation
open scoped TensorProduct RepNotation

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F]

public lemma inflation (A : Points K) {T : Type} [AddCommGroup T] [Module ℂ T]
    [FiniteDimensional ℂ T] (τ : Representation ℂ Gal(F/K) T)
    (π : Galois K →* Gal(F/K)) (D : EulerProduct K)
    (hA : A.IsAV) (hπ : BSDSpec.P8.Restriction π) :
    BSDSpec.P8.IsArtin A 1 τ D ↔ BSDSpec.P7.IsTwist A (MonoidHom.comp τ π) D := by
  let := Places.canonical K
  obtain ⟨i,rfl⟩ := (BSDSpec.P8.restriction_iff _).mp hπ
  refine (BSDSpec.P8.isArtin_iff hA.av 1 τ i .one D).trans ?_
  rw [map_one]
  exact (P7.isTwist_iff hA.av _ (openKer_pull_quotient τ i) D).symm

variable (i : F →ₐ[K] AlgebraicClosure K)
    (A B : AV K) (X Y : Twist A.spec F) (X' Y' : Twist B.spec F)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

abbrev inflated := X.τ.pull (GalAbs.quotient i).toMonoidHom
abbrev action := (A.ρVC ℓ).tprod (inflated i A X)

lemma semisimple : IsSemisimpleRepresentation (action i A X ℓ) := by
  have hu : (inflated i A X).ker.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff_finite_quotient]
    exact Subgroup.quotient_finite_of_isOpen _ (openKer_pull_quotient _ _)
  exact ((A.ρVC_isSemisimple ℓ).tprod (ρ := inflated i A X) hu).congr
    (Representation.TensorProduct.comm _ _)

omit [NumberField F] in
lemma character_action (g) :
    (action i A X ℓ).character g =
      (A.ρVC ℓ).character g * X.τ.character (GalAbs.quotient i g) := by
  rw [action, char_tensor]
  rfl

lemma swap {c : Gal(F/K)} {χ : Gal(F/K) → ℂ} (h : Reads A B i c)
    (hx : X.τ.character - Y.τ.character = χ)
    (hx' : X'.τ.character - Y'.τ.character = χ)
    (hs : Supported c χ) :
    Nonempty ((action i A X ℓ).prod (action i B Y' ℓ) ≃ᵣ
      (action i B X' ℓ).prod (action i A Y ℓ)) := by
  refine ((semisimple ..).prod (semisimple ..)).equiv_of_character_eq
    ((semisimple ..).prod (semisimple ..)) ?_
  funext g
  simp only [character_prod, Pi.add_apply, character_action]
  rw [← sub_eq_sub_iff_add_eq_add, ← mul_sub, ← mul_sub, ← Pi.sub_apply, ← Pi.sub_apply, hx, hx']
  by_cases hz : χ (GalAbs.quotient i g) = 0
  · simp [hz]
  · obtain ⟨a,ha,hg⟩ := hs _ hz
    rw [h.character _ _ ha hg]

section
variable [Places K]

abbrev factors := A.twistEuler 1 (inflated i A X)

lemma factor (v : FPlace K) (hv : ℓ ≠ v.p) :
    factors i A X v = frobPoly true (action i A X ℓ) v := by
  obtain ⟨_,h⟩ := A.isogenous_dual
  refine (A.twistEuler_one_eq_frobPoly (openKer_pull_quotient _ _) v _ hv).trans
    (frobPoly_equiv true ?_ v)
  exact (h.equivVpC _).symm.tensorEquiv (.refl _)

lemma good : (factors i A X).Good (-1/2) :=
  A.twistEuler_good .one (openKer_pull_quotient _ _)

lemma formula : X.D = ofCovariant (factors i A X) := by
  have e := (BSDSpec.P8.isArtin_iff A 1 X.τ i .one X.D).mp X.valid
  rw [map_one] at e
  exact e

lemma leading : HasLead (factors i A X).L X.order X.coeff :=
  (BSDSpec.P8.leading_iff _ _ _).mp (by rw [← formula]; exact X.leading)

lemma ratio (eq : factors i A X * factors i B Y' = factors i B X' * factors i A Y) :
    SameRatio X Y X' Y' := by
  have q (z : ℂ) (hz : 1/2 < z.re) :
      (factors i A X).L z / (factors i A Y).L z =
      (factors i B X').L z / (factors i B Y').L z := by
    have hz' : -1/2 + 1 < z.re := by linarith
    rw [div_eq_div_iff ((good ..).L_ne_zero hz') ((good ..).L_ne_zero hz'),
      ← (good ..).L_mul (good ..) hz', ← (good ..).L_mul (good ..) hz', eq]
  have h := (((leading i A X).div (leading i A Y)).congr q).unique
    ((leading i B X').div (leading i B Y'))
  refine ⟨?_, ?_, h.1, h.2⟩
  · rintro v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    simp only [show FPlace.equivPrime v = v.toPrime from rfl, formula i, ofCovariant_apply,
      ← Polynomial.mul_comp, ← Polynomial.reverse_mul_of_domain]
    rw [show factors i A X v * factors i B Y' v = _ from congrFun eq v]
    rfl
  · intro z hz
    simp only [formula i, L_ofCovariant]
    exact q _ (by simp; linarith)

end

lemma determine {c : Gal(F/K)} {χ : Gal(F/K) → ℂ} (hm : Matches A.spec B.spec c)
    (hx : X.τ.character - Y.τ.character = χ)
    (hx' : X'.τ.character - Y'.τ.character = χ)
    (hs : Supported c χ) :
    SameRatio X Y X' Y' := by
  obtain ⟨i,h⟩ := reads_of_matches _ _ _ hm
  let := Places.canonical K
  apply ratio i A B
  funext v
  obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
  let := padicComplex ℓ
  obtain ⟨e⟩ := swap i A B X Y X' Y' ℓ h hx hx' hs
  simp only [Pi.mul_apply, factor _ _ _ _ _ hℓ, ← frobPoly_prod]
  exact frobPoly_equiv true e v

public theorem determines : Determines := by
  intro K F _ _ _ _ _ _ A B c ha hb hm X Y X' Y' χ hx hx' hs
  exact determine ha.av hb.av X Y X' Y' hm hx hx' hs

public lemma prime {G : Type} [Group G] (c : G) (χ : G → ℂ)
    (hp : (Nat.card G).Prime) (hc : c ≠ 1) (hχ : χ 1 = 0) :
    Supported c χ := by
  intro g hg
  exact prime_power hp hc (fun h => hg (h ▸ hχ))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
