module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoDimension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniformComponents
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SpreadEmbedding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimImpl

/-!
# Finite projection after shrinking
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD.Plate BSD.Common

namespace BSD.Weight.Hex

section

variable {k : Type} [Field k] (X : Sch k) [IsAffine X.scheme.left]

open Sch

private lemma normalization (d : ℕ) [SmoothOfRelativeDimension d X.scheme.hom] :
    ∃ u : X ⟶ affineSpace k (Fin d), IsProper u.scheme.left := by
  have := SmoothOfRelativeDimension.smooth d X.scheme.hom
  have : X.Aff := ⟨inferInstance⟩
  have : Algebra.FiniteType k X.Func := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
      ((X.prop_func (@LocallyOfFiniteType)).mp inferInstance))
  obtain ⟨i,hi⟩ : ∃ i : MvPolynomial (Fin d) k →ₐ[k] X.Func, i.toRingHom.Finite := by
    cases subsingleton_or_nontrivial X.Func
    · exact ⟨MvPolynomial.aeval 0, RingHom.Finite.of_surjective _
        (fun y => ⟨0,Subsingleton.elim _ _⟩)⟩
    · obtain ⟨n,i,inj,fin⟩ := exists_finite_inj_algHom_of_fg k X.Func
      have := X.funcProbe.surjective.nonempty
      have e := Dimension.normalization k n i.toRingHom inj fin
      rw [← Dimension.spec, ← Dimension.eq_finite X.funcProbe, X.topologicalKrullDim_eq d] at e
      obtain rfl : d = n := by exact_mod_cast e
      exact ⟨i,fin⟩
  have : IsFinite (spMap i.toRingHom) := (IsFinite.SpecMap_iff _).mpr hi
  let Y := affineSpace k (Fin d)
  let p := (affineSpace k (Fin d)).probe (Sch.AffineSpace.generic k (Fin d))
  let v : X.scheme ⟶ Y.scheme := Over.homMk (X.funcProbe ≫ spMap i.toRingHom ≫ p) <| by
    rw [Category.assoc, Category.assoc, probe_over, ← spMap_comp,
      show i.toRingHom.comp MvPolynomial.C = algebraMap k X.Func from i.comp_algebraMap,
      funcProbe_over]
  let u : X ⟶ Y := (toOver k).preimage v
  have eu : u.scheme = v := (toOver k).map_preimage _
  refine ⟨u, ?_⟩
  rw [eu]
  change IsProper (X.funcProbe ≫ spMap i.toRingHom ≫ p)
  infer_instance

end

open scoped nonZeroDivisors

variable {A B : Type} [CommRing A] [CommRing B] {X : QP A}

lemma affine_bc (i : A →+* B) (h : IsAffine X.space.scheme.left) :
    IsAffine (X.bc i).space.scheme.left :=
  have : X.space.Aff := ⟨h⟩
  Sch.Aff.scheme (X.space.bc i)

private lemma fp (X : QP A) : X.space.FP := by constructor <;> infer_instance

private lemma prop_map [IsDomain A] (ha : IsAffine X.space.scheme.left)
    {d : ℕ} (hd : X.Dim d) :
    ∃ x : A, x ≠ 0 ∧ ∃ u : X.bc (algebraMap A (Localization.Away x)) ⟶
      QP.affine (Localization.Away x) (Fin d), IsProper u.hom.scheme.left := by
  let i := algebraMap A (FractionRing A)
  have := affine_bc i ha
  have : SmoothOfRelativeDimension d (X.bc i).space.scheme.hom := hd.bc i
  obtain ⟨u,hu⟩ := normalization (X.bc i).space d
  obtain ⟨⟨x,hx⟩,v,hv,-⟩ := (spreadable_isProper.eventually_hom
    (RingNet.locBase (FractionRing A) A⁰) (fp X) (fp (QP.affine A (Fin d))) u hu).exists
  exact ⟨x, nonZeroDivisors.ne_zero hx, ⟨v⟩,hv⟩

variable {d : ℕ}

@[expose] def Bound (t : X ⟶ QP.affine A (Fin d)) (C : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (b : A →+* L) (v : Fin d → L), Nat.card {x // t.hom.app b x = v} ≤ C

lemma Bound.bc {t : X ⟶ QP.affine A (Fin d)} {C : ℕ} (h : Bound t C) (i : A →+* B) :
    Bound (t.bc i) C :=
  fun L _ b => h L (b.comp i)

private lemma bound (t : X ⟶ QP.affine A (Fin d)) (ht : IsProper t.hom.scheme.left)
    (ha : IsAffine X.space.scheme.left) : ∃ C : ℕ, Bound t C := by
  have : IsFinite t.hom.scheme.left :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨ht,inferInstance⟩
  exact Sch.exists_bound_fiber t.hom (fp X) (fp _)

lemma exists_proj [IsDomain A] (ha : IsAffine X.space.scheme.left) (hd : X.Dim d) :
    ∃ x : A, x ≠ 0 ∧ ∃ t : X.bc (algebraMap A (Localization.Away x)) ⟶
      QP.affine (Localization.Away x) (Fin d), ∃ C, Bound t C := by
  obtain ⟨x,hx,t,ht⟩ := prop_map ha hd
  exact ⟨x,hx,t,bound t ht (affine_bc _ ha)⟩

end BSD.Weight.Hex

end OAI.NumberTheory.BirchSwinnertonDyer
