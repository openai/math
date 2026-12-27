module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Point
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.Finiteness

/-!
# Arithmetic schemes: FiniteTypeZ, closed points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory
namespace BSDSpec.Moon

variable {X Y Z : Scheme.{0}}

/-! ## Finite type -/

namespace FiniteTypeZ

-- As in Modular/Quasi/Slope/Tidy.
lemma int_jacobson : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P h
  rcases eq_or_ne P ⊥ with rfl | h0
  · refine bot_unique fun x hx => ?_
    have := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    show x = 0
    omega
  · have := IsPrime.to_maximal_ideal h0
    exact Ideal.jacobson_eq_self_of_isMaximal

variable [FiniteTypeZ X]

lemma loft (f : X ⟶ Y) : LocallyOfFiniteType f :=
  have : LocallyOfFiniteType (f ≫ specZIsTerminal.from Y) := by
    rw [specZIsTerminal.hom_ext (f ≫ _) (specZIsTerminal.from X)]
    exact loc
  locallyOfFiniteType_of_comp f (specZIsTerminal.from Y)

lemma noetherian (X : Scheme.{0}) [FiniteTypeZ X] : AlgebraicGeometry.IsNoetherian X where
  toIsLocallyNoetherian :=
    have := loc (X := X)
    LocallyOfFiniteType.isLocallyNoetherian (specZIsTerminal.from X)
  toCompactSpace :=
    (quasiCompact_iff_compactSpace (specZIsTerminal.from X)).mp qc

lemma jacobson (X : Scheme.{0}) [FiniteTypeZ X] : JacobsonSpace X := by
  have := int_jacobson
  have := loc (X := X)
  exact LocallyOfFiniteType.jacobsonSpace (specZIsTerminal.from X)

lemma of_morphism (f : Y ⟶ X) [LocallyOfFiniteType f] [QuasiCompact f] :
    FiniteTypeZ Y := by
  have := loc (X := X)
  have := qc (X := X)
  constructor <;>
    rw [specZIsTerminal.hom_ext (specZIsTerminal.from Y) (f ≫ specZIsTerminal.from X)] <;>
    infer_instance

lemma of_open (f : Y ⟶ X) [IsOpenImmersion f] : FiniteTypeZ Y := by
  have := noetherian X
  exact of_morphism f

lemma spec_iff (R : CommRingCat.{0}) :
    FiniteTypeZ (Spec R) ↔ Algebra.FiniteType ℤ R := by
  let f : CommRingCat.of ℤ ⟶ R := CommRingCat.ofHom (algebraMap ℤ R)
  have e : LocallyOfFiniteType (Spec.map f) ↔ Algebra.FiniteType ℤ R := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap
  constructor
  · exact fun _ => e.mp (loft _)
  · intro h
    constructor
    · rw [specZIsTerminal.hom_ext (specZIsTerminal.from _) (Spec.map f)]
      exact e.mpr h
    · infer_instance

lemma field_iff (K : Type) [Field K] :
    FiniteTypeZ (Spec (.of K)) ↔ Finite K := by
  rw [spec_iff]
  change Algebra.FiniteType ℤ K ↔ _
  constructor
  · intro h
    have := int_jacobson
    have := finite_of_finite_type_of_isJacobsonRing ℤ K
    have h0 : ringChar K ≠ 0 := by
      intro hz
      have : CharP K 0 := hz ▸ (show CharP K (ringChar K) from inferInstance)
      have := CharP.charP_to_charZero K
      exact Int.not_isField (isField_of_isIntegral_of_isField
        (FaithfulSMul.algebraMap_injective ℤ K) (Field.toIsField K))
    have : NeZero (ringChar K) := ⟨h0⟩
    let := (ZMod.castHom (dvd_refl (ringChar K)) K).toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℤ (ZMod (ringChar K)) K
    exact Module.finite_of_finite (ZMod (ringChar K))
  · intro h
    infer_instance

end FiniteTypeZ

/-! ## Closed points -/

namespace CP

variable [FiniteTypeZ X] [FiniteTypeZ Y] [FiniteTypeZ Z]

lemma closed_iff (x : X) :
    IsClosed ({x} : Set X) ↔ Finite (X.residueField x) := by
  have := FiniteTypeZ.jacobson X
  let K := X.residueField x
  rw [isClosed_singleton_iff_locallyOfFiniteType]
  have e : FiniteTypeZ (Spec (X.residueField x)) ↔ Finite K :=
    FiniteTypeZ.field_iff K
  constructor
  · intro h
    refine e.mp (FiniteTypeZ.of_morphism (X.fromSpecResidueField x))
  · intro h
    have := e.mpr h
    exact FiniteTypeZ.loft _

instance finite (x : CP X) : Finite (X.residueField x) :=
  (closed_iff _).mp x.property

lemma one_lt (x : CP X) : 1 < x.q :=
  Finite.one_lt_card

lemma pos (x : CP X) : 0 < x.q :=
  Nat.card_pos

/-- Image of a closed point. -/
def map (f : X ⟶ Y) (x : CP X) : CP Y :=
  ⟨f x, (closed_iff _).mpr (Finite.of_injective _ (f.residueFieldMap x).hom.injective)⟩

@[simp] lemma val_map (f : X ⟶ Y) (x : CP X) : (x.map f).val = f x := rfl

@[simp] lemma map_id (x : CP X) : x.map (𝟙 X) = x := rfl

@[simp] lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : CP X) :
    x.map (f ≫ g) = (x.map f).map g := rfl

lemma pow_q (f : X ⟶ Y) (x : CP X) :
    (x.map f).q ^ f.residueDegree x = x.q := by
  let := (f.residueFieldMap x).hom.toAlgebra
  exact (Module.natCard_eq_pow_finrank (K := Y.residueField (f x)) (V := X.residueField x)).symm

lemma degree_pos (f : X ⟶ Y) (x : CP X) : 0 < f.residueDegree x := by
  apply Nat.pos_iff_ne_zero.mpr
  intro h
  apply (ne_of_lt x.one_lt)
  rw [← pow_q f x, h, pow_zero]

lemma degree_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : CP X) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  change _ = g.residueDegree (x.map f) * _
  apply (pow_right_strictMono₀ (x.map (f ≫ g)).one_lt).injective
  beta_reduce
  rw [pow_q, map_comp, pow_mul, pow_q, pow_q]

section
variable (f : X ⟶ Y) [IsOpenImmersion f]

lemma q_open (x : CP X) : (x.map f).q = x.q :=
  Nat.card_congr ((asIso (f.residueFieldMap x)).commRingCatIsoToRingEquiv).toEquiv

lemma degree_open (x : CP X) : f.residueDegree x = 1 := by
  apply (pow_right_strictMono₀ (x.map f).one_lt).injective
  beta_reduce
  rw [pow_q, pow_one, q_open]

lemma injective_open : Function.Injective (map f) :=
  fun _ _ h => Subtype.ext (f.isOpenEmbedding.injective (congrArg Subtype.val h))

lemma range_open (y : CP Y) :
    y ∈ Set.range (map f) ↔ y.val ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, h⟩
    have hx : x ∈ closedPoints X :=
      preimage_closedPoints_subset f.isOpenEmbedding.injective f.continuous
        (show f x ∈ closedPoints Y from h.symm ▸ y.property)
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
end

end CP

/-! ## Finite fields -/

instance (R : CommRingCat.{0}) [Algebra.FiniteType ℤ R] : FiniteTypeZ (Spec R) :=
  (FiniteTypeZ.spec_iff _).mpr inferInstance

namespace CP

variable (K : Type) [Field K] [Finite K] [FiniteTypeZ X]

/-- The unique point of the spectrum of a field. -/
def sole : CP (Spec (.of K)) :=
  ⟨IsLocalRing.closedPoint K, IsLocalRing.isClosed_singleton_closedPoint K⟩

lemma q_spec (x : CP (Spec (.of K))) : x.q = Nat.card K := by
  let u := Scheme.SpecToEquivOfField K (Spec (.of K))
  obtain ⟨⟨y, φ⟩, -⟩ := u.symm.surjective (𝟙 _)
  obtain rfl := Subsingleton.elim y x.val
  obtain ⟨ψ, -⟩ := Spec.map_surjective ((Spec (.of K)).fromSpecResidueField x)
  exact Nat.le_antisymm
    (Nat.card_le_card_of_injective _ φ.hom.injective)
    (Nat.card_le_card_of_injective _ ψ.hom.injective)

variable {K}

/-- Closed point underlying a point valued in a finite field. -/
def atPt (p : Spec (.of K) ⟶ X) : CP X :=
  (sole K).map p

lemma atPt_val (p : Spec (.of K) ⟶ X) : (atPt p).val = p (IsLocalRing.closedPoint K) := rfl

/-- Degree of a point valued in a finite field over its image. -/
def degPt (p : Spec (.of K) ⟶ X) : ℕ :=
  p.residueDegree (sole K)

lemma pow_atPt (p : Spec (.of K) ⟶ X) : (atPt p).q ^ degPt p = Nat.card K :=
  ((sole K).pow_q p).trans (q_spec K _)

lemma degPt_pos (p : Spec (.of K) ⟶ X) : 0 < degPt p :=
  (sole K).degree_pos p

lemma atPt_comp [FiniteTypeZ Y] (p : Spec (.of K) ⟶ X) (f : X ⟶ Y) :
    atPt (p ≫ f) = (atPt p).map f := rfl

lemma degPt_comp [FiniteTypeZ Y] (p : Spec (.of K) ⟶ X) (f : X ⟶ Y) :
    degPt (p ≫ f) = f.residueDegree (atPt p) * degPt p :=
  (sole K).degree_comp p f

/-- Point valued in its own residue field. -/
abbrev fromCP (x : CP X) : Spec (.of (X.residueField x)) ⟶ X :=
  X.fromSpecResidueField x

@[simp]
lemma atPt_fromCP (x : CP X) : atPt x.fromCP = x :=
  Subtype.ext (Scheme.fromSpecResidueField_apply _ _)

@[simp]
lemma degPt_fromCP (x : CP X) : degPt x.fromCP = 1 := by
  apply (pow_right_strictMono₀ (atPt x.fromCP).one_lt).injective
  beta_reduce
  rw [pow_atPt, pow_one, atPt_fromCP]
  rfl

end CP

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
