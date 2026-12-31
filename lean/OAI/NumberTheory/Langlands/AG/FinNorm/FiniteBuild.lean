module
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.FractionalIdeal.Operations

public import OAI.NumberTheory.Langlands.AG.NormalAPI
import OAI.NumberTheory.Langlands.AG.Patching
import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Partition

/-! # Finite normalization from finiteness for domains -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

namespace FinNorm

open PrimeSpectrum
open scoped nonZeroDivisors

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}

private lemma dense {d : A} (h : d ∈ A⁰) :
    Dense (ptSpec A ⁻¹' (basicOpen d : Set _)) := by
  rw [← localization_away_comap_range (Localization.Away d)]
  refine Dense.preimage
    ((denseRange_comap_iff_ker_le_nilRadical _).mpr ?_) (ptSpec A).isOpenMap
  have hi := IsLocalization.injective (Localization.Away d) (Submonoid.powers_le.mpr h)
  intro x hx
  obtain rfl := hi ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
  exact Ideal.zero_mem _

/-- Having regular common denominator implies birationality. -/
private lemma birational (φ : A ⟶ B) (hi : Function.Injective φ.hom)
    (d : A) (hd : φ.hom d ∈ B⁰)
    (h : ∀ b, ∃ a, b * φ.hom d = φ.hom a) :
    IsBirational (Spec.map φ) := by
  have hd' : d ∈ A⁰ := mem_nonZeroDivisors_iff_right.mpr fun x hx =>
    hi (by rw [map_zero]; exact mem_nonZeroDivisors_iff_right.mp hd _ (by rw [← map_mul, hx, map_zero]))
  refine ⟨_, (basicOpen d).isOpen.preimage (ptSpec A).continuous, dense hd', ?_,
    (dense hd).mono (by intro q hq; rw [Set.mem_preimage, Set.mem_preimage, ptSpec_ptMap]; exact hq)⟩
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun x => (φ.hom.commutes x).symm
  let L := Localization.Away (φ.hom d)
  have e (x : A) : algebraMap A L x = algebraMap B L (φ.hom x) :=
    IsScalarTower.algebraMap_apply _ B _ x
  have : IsLocalization.Away d L := by
    refine .mk d (e d ▸ isUnit_toAway (φ.hom d)) ?_ ?_
    · intro x
      obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (φ.hom d) x
      obtain ⟨a, ha⟩ := h b
      exact ⟨n+1, a, by rw [pow_succ, ← mul_assoc, e, hb, e, ← map_mul, ha]⟩
    · intro a b hab
      rw [e, e] at hab
      obtain rfl := hi (IsLocalization.injective L (Submonoid.powers_le.mpr hd) hab)
      exact ⟨0, rfl⟩
  intro C ψ hψ
  change A ⟶ C at ψ
  have hu : IsUnit (ψ.hom d) := by
    by_contra hn
    obtain ⟨p, hp, hp'⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hn)
    have hx := hψ ⟨p, inferInstance⟩
    erw [Set.mem_preimage, ptSpec_point] at hx
    exact hx (hp' (Ideal.subset_span rfl))
  have hu' (y : Submonoid.powers d) : IsUnit (ψ.hom y.val) := by
    rcases y with ⟨_, n, rfl⟩
    exact map_pow ψ.hom d n ▸ hu.pow n
  let f : L →ₐ[k] C := IsLocalization.liftAlgHom hu'
  let g := CommAlgCat.ofHom (f.comp (IsScalarTower.toAlgHom k B L))
  have hg (a) : g.hom (φ.hom a) = ψ.hom a := by
    change f (algebraMap B L _) = _
    rw [← e]
    exact IsLocalization.lift_eq hu' a
  refine ⟨g, show φ ≫ g = ψ by ext a; exact hg a, ?_⟩
  intro r hr
  change φ ≫ r = ψ at hr
  have hr' (a) : r.hom (φ.hom a) = ψ.hom a := congrArg (·.hom a) hr
  change B ⟶ C at r
  change r = g
  ext b
  obtain ⟨a, ha⟩ := h b
  apply hu.mul_right_cancel
  conv_lhs => rw [← hr', ← map_mul, ha, hr']
  rw [← hg d, ← map_mul, ha, hg]

variable {K : Type} [Field K]

def Japanese (K : Type) [Field K] : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] [Algebra.FiniteType K R] [IsDomain R],
    Module.Finite R (integralClosure R (FractionRing R))

open scoped Ideal.Quotient

private lemma prime (h : Japanese K) (A : CommAlgCat.{0} k)
    [Algebra K A] [Algebra.FiniteType K A]
    (p : Ideal A) [p.IsPrime] :
    ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B) (d : A),
      NormalP (Spec B) ∧ IsDomain B ∧ φ.hom.toRingHom.Finite ∧
      (∀ x, φ.hom x = 0 ↔ x ∈ p) ∧ d ∉ p ∧
      ∀ b, ∃ a, b * φ.hom d = φ.hom a := by
  let R := A ⧸ p
  let Q := FractionRing R
  let B := integralClosure R Q
  have hf : Module.Finite R B := h R
  have hd : IsFractional R⁰ B.toSubmodule :=
    FractionalIdeal.isFractional_of_fg (Module.Finite.iff_fg.mp hf)
  obtain ⟨d, hd, hdb⟩ := hd
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective d
  let φ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  have : FaithfulSMul B Q := (faithfulSMul_iff_algebraMap_injective ..).mpr Subtype.val_injective
  have : IsIntegrallyClosed B := .of_isIntegrallyClosedIn _ Q
  have eq (x) : (φ.hom x).val = algebraMap R Q (Ideal.Quotient.mk p x) :=
    (IsScalarTower.algebraMap_apply _ R B x ▸ rfl)
  refine ⟨_, φ, x, .spec _, inferInstance, (RingHom.finite_algebraMap (A := A) (B := B)).mpr (Module.Finite.trans R B),
    fun z => ?_, fun he => ?_, fun b => ?_⟩
  · rw [← Subtype.val_inj, eq, ← Ideal.Quotient.eq_zero_iff_mem, ← (IsFractionRing.injective R Q).eq_iff, map_zero]
    rfl
  · exact (mem_nonZeroDivisors_iff_ne_zero.mp hd) (hx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr he))
  · obtain ⟨a, ha⟩ := hdb b.val b.property
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨y, Subtype.ext ?_⟩
    change b.val * _ = _
    rw [eq, eq, hx, ha, Algebra.smul_def, mul_comm]

private lemma selector [Finite (minimalPrimes A)] (i : minimalPrimes A) :
    ∃ c ∉ i.val, ∀ j : minimalPrimes A, i ≠ j → c ∈ j.val := by
  classical
  let T := {j : minimalPrimes A // i ≠ j}
  let := Fintype.ofFinite T
  have : i.val.IsPrime := i.property.1.1
  have ne (j : T) : ¬ j.val.val ≤ i.val := fun h =>
    j.property (Subtype.ext (le_antisymm h (i.property.2 j.val.property.1 h)).symm)
  choose x hx using fun j => Set.not_subset.mp (ne j)
  refine ⟨∏ j, x j, ?_, fun j hj => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨j, -, h⟩; exact (hx j).2 h
  · have : j.val.IsPrime := j.property.1.1
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨_, Finset.mem_univ _, (hx ⟨j, hj⟩).1⟩

open OpenPartition

private lemma affine (h : Japanese K) (A : CommAlgCat.{0} k)
    [Algebra K A] [Algebra.FiniteType K A] [IsReduced A] :
    ∃ (Y : Space k) (f : Y ⟶ Spec A), FiniteMap f ∧ IsNormalization f := by
  classical
  have := Algebra.FiniteType.isNoetherianRing K A
  let I := minimalPrimes A
  let : Fintype I := (minimalPrimes.finite_of_isNoetherianRing A).fintype
  have (i : I) : i.val.IsPrime := i.property.1.1
  choose B φ d hn dom hf ker hd mul using fun i : I => prime h A i.val
  choose c hc hc' using fun i : I => selector i
  let D := ∑ i, d i * c i
  let f : A ⟶ piAlg B := CommAlgCat.ofHom (AlgHom.pi (fun i => (φ i).hom))
  let alg (i) : Algebra A (B i) := (φ i).hom.toRingHom.toAlgebra
  have modfin (i) : Module.Finite A (B i) := hf i
  have hf : FiniteMap (Spec.map f) := (finiteMap_spec f).mpr
    ((RingHom.finite_algebraMap (A := A) (B := ∀ i, B i)).mpr inferInstance)
  have sum (i) (x : I → A) :
      f.hom (∑ j, x j * c j) i = (φ i).hom (x i) * (φ i).hom (c i) := by
    change (φ i).hom _ = _
    rw [map_sum, Fintype.sum_eq_single i, map_mul]
    intro j ne
    rw [map_mul, (ker _ _).mpr (hc' j i ne), mul_zero]
  refine ⟨_, _, hf, ?_, hf.integralMap, birational f ?_ D ?_ ?_⟩
  · refine .local_of fun q => ?_
    obtain ⟨i, hq⟩ := (specPi B).cover q
    exact ⟨_, _, ((specPi B).openImm i).etale, hq, hn i⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x ∈ sInf (minimalPrimes A) := Ideal.mem_sInf.mpr
      (fun p hp => (ker ⟨p, hp⟩ _).mp (congrFun hx ⟨p, hp⟩))
    rw [minimalPrimes, Ideal.sInf_minimalPrimes] at hx'
    exact (mem_nilradical.mp hx').eq_zero
  · rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    funext i
    refine (mul_eq_zero.mp (show x i * f.hom D i = 0 from congrFun hx i)).resolve_right ?_
    rw [sum]
    exact mul_ne_zero (mt (ker _ _).mp (hd i)) (mt (ker _ _).mp (hc i))
  · intro b
    choose x hx using fun i => mul i (b i)
    refine ⟨∑ i, x i * c i, ?_⟩
    funext i
    change b i * f.hom D i = f.hom _ i
    rw [sum, sum, ← mul_assoc, hx]

theorem of_japanese (h : ∀ K : Type, [Field K] → [PerfectField K] → Japanese K) :
    FiniteNormalizationAPI k where
  normalization {K} _ _ _ {X p} hp hr := by
    have := hp.representable.scheme
    choose A u hu cov using IsScheme.exists_chart (X := X)
    let f i := ofPoint (u i)
    have hf i : OpenImm (f i) := hu i
    have joint : FpqcJoint f := .of_flat_lfp (fun i => (hf i).etale.smooth.flat)
      (fun i => (hf i).etale.smooth.locallyFinitePresentation)
      (fun i => ⟨i, (range_ptMap_ofPoint _).ge (cov i)⟩)
    have ex i : ∃ (Y : Space k) (g : Y ⟶ Spec (A i)), FiniteMap g ∧ IsNormalization g := by
      let φ : CommAlgCat.of k K ⟶ A i := p.app (u i)
      let : Algebra K (A i) := φ.hom.toRingHom.toAlgebra
      have hr' := (hu i).isReduced hr
      have : Algebra.FiniteType K (A i) := by
        change φ.hom.toRingHom.FiniteType
        apply locally_spec.mp
        rw [show Spec.map φ = f i ≫ p from (ofPoint_comp ..).symm]
        exact ((hf i).locally _).comp hp.locallyFiniteType
      exact affine (h K) (A i)
    choose Y g hg hn using ex
    obtain ⟨Z, a, ha, b, sq⟩ := IsNormalization.patch joint (fun i => (hf i).etale) hn
    exact ⟨Z, a, FpqcLocal.of_joint FiniteMap ha.integral.representable.relFpqc joint
      (fun i => BaseStable.factor _ (sq i) (hg i) (pb.isPullback ..) (𝟙 _) (Category.id_comp _)), ha⟩

end FinNorm
end OAI.NumberTheory.Langlands.AG
