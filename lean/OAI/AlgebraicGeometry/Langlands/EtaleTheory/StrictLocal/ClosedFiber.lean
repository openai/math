module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RingSpec
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal.Integral
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSh
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-! # Geometric closed fiber of integral algebras -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal

open NumberTheory.Langlands

open _root_.CategoryTheory AG Space IsLocalRing
open scoped Ideal.Quotient

variable {R B K : Type} [CommRing R] [IsLocalRing R] [CommRing B]
  [Field K]

private lemma unique_field (E : Type) [Field E] [Algebra R E]
    [Algebra.IsIntegral R E] [IsLocalHom (algebraMap R E)] [StrictLocal R]
    (x y : E →+* K)
    (h : ∀ a : R, x (algebraMap R E a) = y (algebraMap R E a)) :
    x = y := by
  let i := IsLocalRing.ResidueField.lift (algebraMap R E)
  let := i.toAlgebra
  have : IsScalarTower R (ResidueField R) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral (ResidueField R) E := Algebra.IsIntegral.tower_top R
  have := sep R
  have : IsPurelyInseparable (ResidueField R) E := inferInstance
  let := (x.comp i).toAlgebra
  let x' : E →ₐ[ResidueField R] K := ⟨x,fun _ => rfl⟩
  let y' : E →ₐ[ResidueField R] K := ⟨y,fun a => by
    obtain ⟨b,rfl⟩ := residue_surjective (R := R) a
    exact (h b).symm⟩
  exact congrArg AlgHom.toRingHom (Subsingleton.elim x' y')

variable [Algebra R B] [Algebra.IsIntegral R B]

public lemma field_hom_unique [StrictLocal R]
    (z : R →+* K) [IsLocalHom z]
    (x y : B →+* K) (hx : x.comp (algebraMap R B) = z)
    (hy : y.comp (algebraMap R B) = z) (e : RingHom.ker x = RingHom.ker y) :
    x = y := by
  subst z
  have hm : (RingHom.ker x).IsMaximal := by
    have := RingHom.ker_isPrime x
    rw [max_iff (R := R), Ideal.map_le_iff_le_comap]
    intro a ha
    change (x.comp (algebraMap R B)) a = 0
    by_contra h
    exact ha ((isUnit_map_iff (x.comp (algebraMap R B)) a).mp (isUnit_iff_ne_zero.mpr h))
  let := Ideal.Quotient.field (RingHom.ker x)
  let i := Ideal.Quotient.lift (RingHom.ker x) x (fun _ h => h)
  let j := Ideal.Quotient.lift (RingHom.ker x) y (fun _ h => e.le h)
  have : IsLocalHom (algebraMap R (B ⧸ RingHom.ker x)) :=
    ⟨fun a ha => ((isUnit_map_iff (x.comp (algebraMap R B)) a).mp (ha.map i))⟩
  have e' := unique_field (R := R) _ i j (DFunLike.congr_fun hy.symm)
  exact congrArg (·.comp (Ideal.Quotient.mk _)) e'

private lemma field_rep {X : Spc} (x : X.Pt) :
    ∃ (K : Type) (_ : Field K) (f : spec K ⟶ X) (t : (spec K).Pt), ptMap f t = x := by
  induction x using Pt.inductionField with
  | point K x =>
    refine ⟨K, inferInstance, ?_⟩
    rw [← spec.spec_eq (.of ℤ K)]
    exact ⟨ofPoint x, (ptSpec _).symm ⊥, by rw [ptMap_ofPoint, Homeomorph.apply_symm_apply]⟩

private lemma pt_sp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (t : (spec B).Pt) :
    ptSpec (.of ℤ A) (ptMap (sp f) t) = PrimeSpectrum.comap f (ptSpec (.of ℤ B) t) :=
  ptSpec_ptMap _ t

public lemma ker_sp {A : Type} [CommRing A] (f : A →+* K) (t : (spec K).Pt) :
    (ptSpec (.of ℤ A) (ptMap (sp f) t)).asIdeal = RingHom.ker f := by
  rw [pt_sp, Subsingleton.elim (ptSpec _ t) ⊥]
  rfl

variable (z : R →+* K) [IsLocalHom z] {X : Spc}
  {g : X ⟶ spec B} {v : X ⟶ spec K}
  (sq : IsPullback g v (sp (algebraMap R B)) (sp z))

include sq

private lemma inj_aux [StrictLocal R] {L : Type} [Field L] (a b : spec L ⟶ X)
    (e : a ≫ v = b ≫ v)
    (t : (spec L).Pt) (h : ptMap g (ptMap a t) = ptMap g (ptMap b t)) :
    a = b := by
  refine sq.hom_ext ?_ e
  obtain ⟨x,hx⟩ := spec.sp_surjective (a ≫ g)
  obtain ⟨y,hy⟩ := spec.sp_surjective (b ≫ g)
  obtain ⟨u,hu⟩ := spec.sp_surjective (b ≫ v)
  have eq : x = y := by
    apply field_hom_unique (u.comp z)
    · apply spec.sp_injective
      rw [sp_comp,sp_comp,hx,hu,Category.assoc,sq.w,← Category.assoc,e]
    · apply spec.sp_injective
      rw [sp_comp,sp_comp,hy,hu,Category.assoc,sq.w,Category.assoc]
    · rw [← ker_sp x t, ← ker_sp y t,hx,hy,ptMap_comp,ptMap_comp,h]
  rw [← hx, ← hy, eq]

private lemma inj [StrictLocal R] : Function.Injective (ptMap g) := by
  intro a b h
  obtain ⟨p,rfl,rfl⟩ := (pb.isPullback v v).exists_pt a b
    ((ptSpec _).injective (Subsingleton.elim ..))
  obtain ⟨L, _, x, t, rfl⟩ := field_rep p
  rw [← ptMap_comp x, ← ptMap_comp x] at h ⊢
  rw [inj_aux z sq _ _ (congrArg (x ≫ ·) (pb.condition v v)) t h]

omit sq

@[expose] public def closedPts (A : Type) [CommRing A] : Set (spec A).Pt :=
  {x | (ptSpec (.of ℤ A) x).asIdeal.IsMaximal}

include sq

public lemma range_closedFiber : Set.range (ptMap g) = closedPts B := by
  rw [sq.range_ptMap]
  ext x
  change ptMap _ x ∈ Set.range (ptMap (sp z)) ↔
    (ptSpec (.of ℤ B) x).asIdeal.IsMaximal
  let i := algebraMap R B
  let I := (ptSpec (.of ℤ R) (ptMap (sp i) x)).asIdeal
  have e (t : (spec K).Pt) :
      (ptSpec (.of ℤ R) (ptMap (sp z) t)).asIdeal = maximalIdeal R := by
    rw [pt_sp, Subsingleton.elim (ptSpec _ t) (closedPoint K), comap_closedPoint]
    rfl
  rw [max_iff (R := R), Ideal.map_le_iff_le_comap]
  have ei : Ideal.comap (algebraMap R B) (ptSpec (.of ℤ B) x).asIdeal = I := by
    unfold I; rw [pt_sp]; rfl
  rw [ei]
  constructor
  · rintro ⟨t,h⟩
    unfold I
    rw [← h,e]
  · intro h
    refine ⟨(ptSpec _).symm ⊥,(ptSpec _).injective (PrimeSpectrum.ext ?_)⟩
    rw [e]
    exact (maximalIdeal.isMaximal R).eq_of_le (PrimeSpectrum.isPrime _).ne_top h

public lemma bij_closedFiber [StrictLocal R] :
    Set.BijOn (ptMap g) Set.univ (closedPts B) := by
  rw [← range_closedFiber z sq]
  exact ⟨fun _ _ => ⟨_,rfl⟩, (inj z sq).injOn, by rintro _ ⟨_,rfl⟩; exact ⟨_,trivial,rfl⟩⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.StrictLocal
