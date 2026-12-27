module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine.Draw
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Adjoin.Tower

/-!
# Connected specializations of finite group actions
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine

open Polynomial Filter

namespace Draw

variable {A : Type} [CommRing A] [IsDomain A]
variable (B : Type) [CommRing B] [IsDomain B] [Algebra A B]
variable [FaithfulSMul A B] [Module.Finite A B]

open scoped nonZeroDivisors
open IntermediateField

attribute [local instance] FractionRing.liftAlgebra in
variable (A) in
lemma generator [CharZero A] :
    ∃ x : B, ∀ y : B, ∃ a : A, a ≠ 0 ∧ ∃ p : A[X], a • y = aeval x p := by
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨z, hz⟩ := Field.exists_primitive_element K L
  obtain ⟨⟨x, b, a, ha, rfl⟩, he⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid B A⁰) z
  change z * algebraMap B L (algebraMap A B a) = algebraMap B L x at he
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A K] at he
  let x' := algebraMap B L x
  have hx : K⟮x'⟯ = ⊤ := by
    apply top_unique
    rw [← hz, adjoin_simple_le_iff]
    rw [show z = x' / algebraMap K L (algebraMap A K a) from
      (eq_div_iff (by simp [nonZeroDivisors.ne_zero ha])).mpr he]
    exact K⟮x'⟯.div_mem (mem_adjoin_simple_self K x') (IntermediateField.algebraMap_mem ..)
  rw [adjoin_simple_eq_top_iff_of_isAlgebraic (.of_finite ..)] at hx
  refine ⟨x, fun y => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : K[X], aeval x' p = algebraMap B L y :=
    show algebraMap B L y ∈ (aeval (R := K) x').range by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, hx]; trivial
  obtain ⟨t, ht, hq⟩ := IsLocalization.integerNormalization_spec A⁰ p
  refine ⟨t, nonZeroDivisors.ne_zero ht, IsLocalization.integerNormalization A⁰ p, ?_⟩
  apply (show Function.Injective (IsScalarTower.toAlgHom A B L) from
    IsFractionRing.injective _ _)
  rw [map_smul, ← aeval_algHom_apply, ← aeval_map_algebraMap K, hq]
  change t • algebraMap B L y = ((aeval x').restrictScalars A) (t • p)
  rw [map_smul]
  rw [← hp]
  rfl

variable (D : Draw A)

def ideal (i : D.I) : Ideal B :=
  Ideal.map (algebraMap A B) (RingHom.ker (D.point i))

abbrev Q (i : D.I) := B ⧸ ideal B D i
abbrev residue (i : D.I) : B →ₐ[A] Q B D i :=
  Ideal.Quotient.mkₐ A _

instance nontrivial (i : D.I) : Nontrivial (Q B D i) := by
  rw [Ideal.Quotient.nontrivial_iff, ideal, ne_eq,
    Ideal.map_eq_top_iff _ (FaithfulSMul.algebraMap_injective A B)
      (Algebra.IsIntegral.isIntegral (R := A))]
  exact RingHom.ker_ne_top _

variable [Algebra ℚ A] [Algebra ℚ B]

omit [IsDomain A] [IsDomain B] [FaithfulSMul A B] [Module.Finite A B] in
lemma algebraMap_eq (i : D.I) (a : A) :
    algebraMap A (Q B D i) a = algebraMap ℚ _ (D.point i a) := by
  rw [IsScalarTower.algebraMap_apply ℚ A, ← sub_eq_zero, ← map_sub,
    ← (residue B D i).commutes]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_map_of_mem
  rw [RingHom.mem_ker, map_sub]
  have : (D.point i).comp (algebraMap ℚ A) = .id _ := Subsingleton.elim ..
  exact sub_eq_zero.mpr (DFunLike.congr_fun this _).symm

lemma survives {x : B} (hx : x ≠ 0) :
    ∀ᶠ i in D.u, residue B D i x ≠ 0 := by
  obtain ⟨a, ha, hd⟩ := (Algebra.IsIntegral.isIntegral (R := A) x).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [D.sep ha] with i hi
  have := _root_.map_dvd (residue B D i) hd
  rw [AlgHom.commutes, algebraMap_eq] at this
  exact ne_zero_of_dvd_ne_zero (by simpa using hi) this

omit [IsDomain A] [IsDomain B] [FaithfulSMul A B] [Module.Finite A B] in
lemma aeval_residue (i : D.I) (p : A[X]) (x : B) :
    aeval (residue B D i x) (p.map (D.point i)) =
      residue B D i (aeval x p) := by
  rw [← aeval_algHom_apply, aeval_def, aeval_def, ← eval_map, Polynomial.map_map,
    show (algebraMap ℚ (Q B D i)).comp (D.point i) = _ from
      RingHom.ext fun a => (algebraMap_eq B D i a).symm,
    eval_map]

omit [IsDomain A] [IsDomain B] [FaithfulSMul A B] in
lemma spans {x : B} (hx : ∀ y : B, ∃ a : A, a ≠ 0 ∧ ∃ p : A[X], a • y = aeval x p) :
    ∀ᶠ i in D.u, Function.Surjective (aeval (R := ℚ) (residue B D i x)) := by
  let P (i : D.I) := (aeval (R := ℚ) (residue B D i x)).range
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  have h : ∀ᶠ i in D.u, ∀ y ∈ s, residue B D i y ∈ P i := by
    rw [Finset.eventually_all]
    intro y _
    obtain ⟨a, ha, p, he⟩ := hx y
    filter_upwards [D.sep ha] with i hi
    refine ⟨(D.point i a)⁻¹ • p.map (D.point i), ?_⟩
    change aeval (R := ℚ) (residue B D i x) _ = _
    rw [map_smul, aeval_residue, ← he, map_smul, Algebra.smul_def a,
      algebraMap_eq, ← Algebra.smul_def, inv_smul_smul₀ hi]
  filter_upwards [h] with i hi
  intro y
  obtain ⟨y, rfl⟩ : ∃ y', residue B D i y' = y := Ideal.Quotient.mk_surjective y
  show residue B D i y ∈ P i
  have hy : y ∈ Submodule.span A (s : Set B) := by rw [hs]; trivial
  induction hy using Submodule.span_induction with
  | mem _ h => exact hi _ h
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul a _ _ h =>
    rw [map_smul, Algebra.smul_def, algebraMap_eq, ← Algebra.smul_def]
    exact (P i).smul_mem h _

lemma fibers_field :
    ∃ d, ∀ᶠ i in D.u, (ideal B D i).IsMaximal ∧
      FiniteDimensional ℚ (Q B D i) ∧ Module.finrank ℚ (Q B D i) = d := by
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ A).injective
  obtain ⟨x, hx⟩ := generator A B
  have hxint := Algebra.IsIntegral.isIntegral (R := A) x
  let p := minpoly A x
  have hp : p.Monic := minpoly.monic hxint
  use p.natDegree
  filter_upwards [spans B D hx, D.irreducible hp (minpoly.irreducible hxint)]
    with i hspan hir
  let g := p.map (D.point i)
  have : Fact (Irreducible g) := ⟨hir⟩
  let f : AdjoinRoot g →ₐ[ℚ] Q B D i :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId _ _) (residue B D i x) (by
      change aeval _ (p.map _) = _
      rw [aeval_residue]
      simp [p])
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨t, rfl⟩ := hspan y
    exact ⟨AdjoinRoot.mk g t, rfl⟩
  let e := AlgEquiv.ofBijective f ⟨f.injective, hf⟩
  let b : Module.Basis (Fin g.natDegree) ℚ (Q B D i) :=
    (AdjoinRoot.powerBasisAux hir.ne_zero).map e.toLinearEquiv
  refine ⟨Ideal.Quotient.maximal_of_isField _ ?_, Module.Finite.of_basis b,
    (Module.finrank_eq_card_basis b).trans ?_⟩
  · exact e.symm.toRingEquiv.isField (Field.toIsField _)
  · rw [Fintype.card_fin, hp.natDegree_map]

end Draw

variable (B : Type) [CommRing B] [IsDomain B] [Algebra ℚ B] [Algebra.FiniteType ℚ B]
variable (G : Type) [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G ℚ B]

/-- Closed points stable under the group are dense, even at a fixed degree. -/
public theorem specializes :
    ∃ d : ℕ, ∀ x : B, x ≠ 0 →
      ∃ m : Ideal B, m.IsMaximal ∧ FiniteDimensional ℚ (B ⧸ m) ∧
        Module.finrank ℚ (B ⧸ m) = d ∧
        (∀ g : G, ∀ b ∈ m, g • b ∈ m) ∧ x ∉ m := by
  let C := FixedPoints.subalgebra ℚ B G
  have : Algebra.IsInvariant C B G := ⟨fun x h => ⟨⟨x, h⟩, rfl⟩⟩
  have : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B G
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℚ C B
  have : Module.Finite C B := Algebra.IsIntegral.finite
  have : Algebra.FiniteType ℚ C :=
    ⟨fg_of_fg_of_fg ℚ C B Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective⟩
  obtain ⟨n, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg ℚ C
  let A := MvPolynomial (Fin n) ℚ
  let : Algebra A C := f.toRingHom.toAlgebra
  let : Algebra A B := ((algebraMap C B).comp f.toRingHom).toAlgebra
  have : IsScalarTower A C B := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite A C := hfin
  have : Module.Finite A B := .trans C B
  have : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (Subtype.val_injective.comp hf)
  let D : Draw A := drawLine.affine n
  obtain ⟨d, h⟩ := Draw.fibers_field B D
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨i, ⟨h1,h2,h3⟩, hs⟩ := (h.and (Draw.survives B D hx)).exists
  refine ⟨_, h1, h2, h3, fun g => ?_, fun hn => hs (Ideal.Quotient.eq_zero_iff_mem.mpr hn)⟩
  suffices Draw.ideal B D i ≤ Ideal.comap (MulSemiringAction.toRingHom _ B g)
      (Draw.ideal B D i) by exact fun _ h => this h
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change g • (f a : B) ∈ Draw.ideal B D i
  rw [(f a).prop g]
  exact Ideal.mem_map_of_mem (algebraMap A B) ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
