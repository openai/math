module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Marker
public import OAI.NumberTheory.Langlands.AG.LineFacts
import OAI.NumberTheory.Langlands.AG.Lyn.PolynomialSection
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.StampOps
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

/-! # Markers over finite fields -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space QC

variable [LynFacts] {K : Type} [Field K]

local notation "F" => CommAlgCat.of ℤ K
local notation "L" => Lyn (spec K)
local notation "j" => ofPoint (Lyn.polyPoint F)

lemma marked_open : OpenImm j := by
  rw [Lyn.ofPoint_polyPoint]
  exact (OpenImm.of_isIso _).comp ((Lyn.facts _).chart_open _)

lemma marker_basic {U : Set (L).Pt} (h : IsOpen U) (h' : U.Nonempty) :
    ∃ f : Polynomial K, f ≠ 0 ∧
      ∀ p : PrimeSpectrum (Bar.Poly F), f ∉ p.asIdeal →
        point (Lyn.polyPoint F) p ∈ U := by
  have : IrreducibleSpace (spec K).Pt :=
    (ptSpec F).symm.surjective.irreducibleSpace (ptSpec F).symm.continuous
  have := (Lyn.facts _).irreducible (X := spec K) inferInstance inferInstance
  have ho : IsOpen (Set.range (point (Lyn.polyPoint F))) :=
    by rw [← range_ptMap_ofPoint]; exact marked_open.pt.isOpen_range
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := (h.dense h').inter_open_nonempty _ ho (Set.range_nonempty _)
  obtain ⟨_,⟨f,rfl⟩,hf,e⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show p ∈ point (Lyn.polyPoint F) ⁻¹' U from hp) (h.preimage (continuous_point _))
  exact ⟨f,fun he => hf (he ▸ p.asIdeal.zero_mem),fun _ h => e h⟩

open QIdeal

lemma marker_off {p : Polynomial K} (hp : p.Monic)
    (q : PrimeSpectrum (Bar.Poly F)) (hm : q.asIdeal.IsMaximal)
    (eq : Ideal.span {p} = q.asIdeal)
    {V : Space ℤ} (i : V ⟶ L) (hi : point (Lyn.polyPoint F) q ∉ Set.range (ptMap i)) :
    Pic.pull i (p.natDegree • (Lyn.O1 _).cls) = 0 := by
  obtain ⟨M,s,-,e,u,hc,he,hu,-⟩ := Lyn.section_monic (K := F) p hp
  rw [← hc, ← neg_eq_zero, ← map_neg]
  apply (Stamp.ofSec M s).pull_cls_eq_zero
  intro z hz
  by_cases ht : z ∈ Set.range (ptMap (Lyn.top _))
  · obtain ⟨r,rfl⟩ := ht
    obtain ⟨t,rfl⟩ := (ptSpec F).symm.surjective r
    erw [ptSpec_symm_apply,ptMap_point]
    apply (mem_good _ (Lyn.topPoint F) _).mpr
    rw [Stamp.val_ofSec _ _ u, hu, Ideal.span_singleton_one]
    exact fun h => t.isPrime.ne_top (top_unique h)
  obtain ⟨b,hb⟩ := (Lyn.facts _).chart_range.ge ht
  have hz' : z ∈ Set.range (point (Lyn.polyPoint F)) := by
    rw [← range_ptMap_ofPoint,Lyn.ofPoint_polyPoint]
    exact ⟨ptMap (inv (Bar.ofSpec _)) b, by rw [← ptMap_comp, IsIso.inv_hom_id_assoc,hb]⟩
  obtain ⟨t,rfl⟩ := hz'
  rw [mem_good, Stamp.val_ofSec _ _ e, he, eq]
  exact fun h => hi ((show q = t from PrimeSpectrum.ext (hm.eq_of_le t.isPrime.ne_top h)) ▸ hz)

variable [Finite K]

lemma by_extension (E : Type) [Field E] [Algebra K E] [Module.Finite K E]
    {U : Set (L).Pt} {f : Polynomial K} (hf : f ≠ 0)
    (hs : ∀ p : PrimeSpectrum (Bar.Poly F), f ∉ p.asIdeal → point (Lyn.polyPoint F) p ∈ U)
    {ℓ : ℕ} (hc : ℓ.Coprime (Module.finrank K E))
    (hd : f.natDegree < Module.finrank K E) : Nonempty (Marker U ℓ) := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element_of_finite_bot K E
  let A := CommAlgCat.of ℤ E
  let φ := Polynomial.aeval a (R := K)
  have hi₀ := IsAlgebraic.isIntegral (Algebra.IsAlgebraic.isAlgebraic (R := K) a)
  have hφ : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top]
    rw [show φ = Polynomial.aeval a from rfl, ← Algebra.adjoin_singleton_eq_range_aeval,
      ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi₀.isAlgebraic, ha]
    rfl
  let ψ : Bar.Poly F ⟶ A := CommAlgCat.ofHom (φ.restrictScalars ℤ)
  let p := primeMap ψ ⊥
  have hm : p.asIdeal.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ
  have eq : Ideal.span {minpoly K a} = p.asIdeal := (minpoly.ker_aeval_eq_span_minpoly ..).symm
  have he := (Field.primitive_element_iff_minpoly_natDegree_eq K a).mp ha
  let x := Spec.map ψ ≫ j
  have ho : x ≫ Lyn.π _ = sp (algebraMap K E) := by
    rw [show x = _ ≫ j from rfl, Lyn.ofPoint_polyPoint, Category.assoc, Category.assoc,
      Lyn.chart_π,Bar.ofSpec_π, ← Spec.map_comp]
    unfold sp
    congr 1
    ext c
    exact φ.commutes c
  have hp (t : (spec E).Pt) : ptMap x t = point (Lyn.polyPoint F) p := by
    have : Subsingleton (spec E).Pt := (ptSpec A).injective.subsingleton
    rw [Subsingleton.elim t ((ptSpec A).symm ⊥), show x = ofPoint _ from
      (ofPoint_map ψ (Lyn.polyPoint F)).symm, ptMap_ofPoint]
    rw [(ptSpec A).apply_symm_apply]
    exact point_map ..
  have hn : FiniteMap (x ≫ Lyn.π _) := by
    rw [ho]
    exact (finiteMap_spec _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  refine ⟨⟨E,x,ho,?_,?_,?_,hn,hc,?_⟩⟩
  · have : ClosedImm (Spec.map ψ) := (closedImm_spec ψ).mpr hφ
    apply (this.immersion.comp marked_open.immersion).closedImm
    exact (hn.proper.of_comp (Lyn.facts _).proper.separated).universallyClosed.isClosed_range
  · rintro _ ⟨t,rfl⟩
    rw [hp]
    apply hs
    rw [← eq, Ideal.mem_span_singleton]
    exact fun he' => hd.not_ge (he.ge.trans (Polynomial.natDegree_le_of_dvd he' hf))
  · rw [ho]
    have := Algebra.FormallyEtale.of_isSeparable K E
    have : Algebra.FinitePresentation K E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact locally_spec.mpr (RingHom.etale_algebraMap.mpr {})
  · intro V i hi
    rw [← he]
    exact marker_off (minpoly.monic hi₀) p hm eq i
      (Set.disjoint_left.mp hi ⟨_,hp ((ptSpec A).symm ⊥)⟩)

public theorem markerAPI : MarkerAPI where
  marker {K _ _ U} h h' ℓ hℓ := by
    obtain ⟨f,hf,hs⟩ := marker_basic h h'
    have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
    apply by_extension (FiniteField.Extension K (ringChar K) (ℓ * f.natDegree + 1)) hf hs
    · rw [FiniteField.finrank_extension,Nat.coprime_mul_left_add_right]
      simp
    · rw [FiniteField.finrank_extension]
      exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hℓ.pos)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
