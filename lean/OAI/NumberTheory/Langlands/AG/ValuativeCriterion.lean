module

public import OAI.NumberTheory.Langlands.AG.ValuativeBasic
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Langlands.AG.StalkBasic
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Valuative criterion for universal closedness

Quasi-compactness plus valuative existence suffices. Conversely
universal closedness implies valuative existence for representable
morphisms.
-/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space IsLocalRing

variable {k : Type} [CommRing k] {X Y : Space k} {A : CommAlgCat.{0} k}

private theorem exists_center [IsScheme Y] {K : Type} [Field K] [Algebra k K]
    (s : Y (CommAlgCat.of k K)) (y : Y.Pt) (h : point s ⊥ ⤳ y) :
    ∃ (V : CommAlgCat.{0} k) (_ : IsDomain V) (_ : ValuationRing V)
      (_ : Algebra V K) (_ : IsScalarTower k V K) (_ : IsFractionRing V K)
      (t : Y V), point t (closedPoint _) = y ∧
      Y.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k V K)) t = s := by
  obtain ⟨a, ha⟩ := (isStalk y).lift s (fun p => by rw [Subsingleton.elim p ⊥]; exact h)
  obtain ⟨V, hV, hl⟩ := exists_factor_valuationRing a.hom.toRingHom
  let r := a.hom.toRingHom.codRestrict V.toSubring hV
  let : Algebra k V := (r.comp (algebraMap k (stalk y))).toAlgebra
  let : IsScalarTower k V K := .of_algebraMap_eq fun x => (a.hom.commutes x).symm
  let b : stalk y ⟶ CommAlgCat.of k V := CommAlgCat.ofHom ⟨r, fun _ => rfl⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Y.map b (stalkPoint y), (localHom_stalk_iff _ _).mp hl, ?_⟩
  rw [← Y.map_comp]
  exact ha

/-- A valuation ring witnessing any specialization in a scheme. -/
theorem exists_valuation [IsScheme X] {x y : X.Pt} (h : x ⤳ y) :
    ∃ (V : CommAlgCat.{0} k) (_ : IsDomain V) (_ : ValuationRing V)
      (_ : IsAlgClosed (FractionRing V)) (t : X V),
      point t ⊥ = x ∧ point t (closedPoint _) = y := by
  induction x using Pt.inductionField with
  | @point K F A s =>
    let i := CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K))
    have e : point (X.map i s) ⊥ = point s ⊥ := by
      rw [point_map, Subsingleton.elim (primeMap i _) ⊥]
    obtain ⟨V, _, _, _, _, _, t, ht, he⟩ := exists_center (X.map i s) y (e.symm ▸ h)
    refine ⟨V, inferInstance, inferInstance, ?_, t, ?_, ht⟩
    · exact IsAlgClosed.of_ringEquiv _ _
        (IsLocalization.algEquiv (nonZeroDivisors V) (AlgebraicClosure K) (FractionRing V)).toRingEquiv
    · rw [← e, ← he, point_map]
      congr 1
      exact (PrimeSpectrum.ext
        (Ideal.comap_bot_of_injective _ (IsFractionRing.injective V _))).symm

theorem ValuativeExistence.specializingMap [IsScheme Y] {f : X ⟶ Y}
    (hf : ValuativeExistence f) : SpecializingMap (ptMap f) := by
  intro x y hx
  induction x using Pt.inductionField with
  | @point K F A x =>
    obtain ⟨V, _, _, _, _, _, t, ht, he⟩ := exists_center (f.app x) y hx
    obtain ⟨z, hz, hz'⟩ := hf.exists_lift x t he.symm
    refine ⟨point z (closedPoint _), ?_, by rw [ptMap_point, hz', ht]⟩
    rw [← hz, point_map]
    exact point_le_closed ..

theorem IsQuasiCompact.mem_closure {f : X ⟶ Spec A} (hq : IsQuasiCompact X)
    {s : Set X.Pt} (hs : IsClosed s) {p : PrimeSpectrum A}
    (hp : p ∈ closure ((ptSpec A ∘ ptMap f) '' s)) :
    ∃ x ∈ s, ptSpec A (ptMap f x) ≤ p := by
  obtain ⟨ι, _, B, x, h⟩ := hq
  have hi : (ptSpec A ∘ ptMap f) '' s ⊆
      ⋃ i, primeMap (f.app (x i)) '' (point (x i) ⁻¹' s) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, q, rfl⟩ := h z
    exact Set.mem_iUnion.mpr ⟨i, q, hz, rfl⟩
  have hm := closure_mono hi hp
  rw [closure_iUnion_of_finite] at hm
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp
    (hs.preimage (continuous_point (x i)))
  erw [hI, primeMap, PrimeSpectrum.closure_image_comap_zeroLocus] at hi
  obtain ⟨q, hq, hq', hle⟩ := p.asIdeal.exists_ideal_comap_le_prime I hi
  refine ⟨point (x i) ⟨q, hq'⟩, ?_, hle⟩
  exact Set.ext_iff.mp hI _ |>.mpr hq

theorem IsQuasiCompact.isClosedMap {f : X ⟶ Spec A} (hq : IsQuasiCompact X)
    (hf : SpecializingMap (ptMap f)) : IsClosedMap (ptMap f) := by
  intro s hs
  apply closure_subset_iff_isClosed.mp
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hq.mem_closure (f := f) hs (p := ptSpec A y)
    (by rw [Set.image_comp]; exact image_closure_subset_closure_image
          (ptSpec A).continuous ⟨y, hy, rfl⟩)
  apply hf.stableUnderSpecialization_image hs.stableUnderSpecialization _ ⟨x, hx, rfl⟩
  rwa [← (ptSpec A).isInducing.specializes_iff, ← PrimeSpectrum.le_iff_specializes]

theorem ValuativeExistence.universallyClosed {f : X ⟶ Y}
    (hf : ValuativeExistence f) (hq : QuasiCompact f) : UniversallyClosed f :=
  fun _ _ _ _ _ sq => (hq sq).isClosedMap (specializingMap (hf.baseChange sq))

private theorem retract {V : CommAlgCat.{0} k} [IsDomain V] [ValuationRing V]
    [IsLocalRing A] (φ : V ⟶ A) (ψ : A ⟶ fracAlg V)
    (hl : IsLocalHom φ.hom.toRingHom) (e : φ ≫ ψ = toFrac V) :
    ∃ r, φ ≫ r = 𝟙 V ∧ r ≫ toFrac V = ψ := by
  let i : V ≃ₐ[k] ψ.hom.range := .ofBijective (ψ.hom.rangeRestrict.comp φ.hom)
    (bijective_rangeRestrict_comp_of_valuationRing φ.hom.toRingHom ψ.hom.toRingHom
      (congrArg (fun f => f.hom.toRingHom) e))
  refine ⟨CommAlgCat.ofHom (i.symm.toAlgHom.comp ψ.hom.rangeRestrict), ?_, ?_⟩
  · ext a
    exact i.symm_apply_apply a
  · rw [← e]; ext a
    exact congrArg Subtype.val (i.apply_symm_apply (ψ.hom.rangeRestrict a))

private theorem factor {V : CommAlgCat.{0} k} [IsDomain V] [ValuationRing V]
    [IsScheme X] (f : X ⟶ Spec V) (hf : SpecializingMap (ptMap f))
    (x : X (fracAlg V)) (hx : f.app x = toFrac V) :
    ∃ z : X V, X.map (toFrac V) z = x ∧ f.app z = 𝟙 V := by
  obtain ⟨p, hp, hp'⟩ := (hf.comp (ptSpec V).isClosedMap.specializingMap)
    (a := point x ⊥) (b := closedPoint V) ((PrimeSpectrum.le_iff_specializes ..).mp le_top)
  obtain ⟨ψ, hψ⟩ := (isStalk p).lift x fun q => by rw [Subsingleton.elim q ⊥]; exact hp
  let φ : V ⟶ stalk p := f.app (stalkPoint p)
  have hl : IsLocalHom φ.hom.toRingHom := by
    have hc : primeMap φ (closedPoint _) = closedPoint _ := by
      unfold φ
      rw [← ptSpec_point, ← ptMap_point, point_stalkPoint_closed]
      exact hp'
    exact ((local_hom_TFAE _).out 1 5).mpr (congrArg PrimeSpectrum.asIdeal hc)
  obtain ⟨r, h1, h2⟩ := retract φ ψ hl (by rw [← hψ, f.naturality] at hx; exact hx)
  exact ⟨_, by rw [← X.map_comp r, h2]; exact hψ, by rw [f.naturality]; exact h1⟩

theorem UniversallyClosed.valuativeExistence {f : X ⟶ Y}
    (hf : UniversallyClosed f) (hr : Representable f) :
    ValuativeExistence f := by
  intro V _ _ x y he
  have := hr (pb.isPullback f (ofPoint y))
  obtain ⟨z, hz, hz'⟩ := factor _ (hf (pb.isPullback f (ofPoint y))).specializingMap
    ⟨(x, toFrac V), he⟩ rfl
  refine ⟨z.1.1, congrArg (fun a => a.1.1) hz, z.2.trans ?_⟩
  change z.1.2 = _ at hz'
  rw [hz']
  exact Y.map_id _

theorem valuativeUniqueness_iff (f : X ⟶ Y) :
    ValuativeUniqueness f ↔ ValuativeExistence (diagonal f) := by
  refine ⟨?_, ?_⟩
  · intro h V _ _ x
    rintro ⟨⟨a, b⟩, e⟩ hx
    have ha : x = X.map (toFrac V) a := congrArg (fun z => z.1.1) hx
    have hb : x = X.map (toFrac V) b := congrArg (fun z => z.1.2) hx
    obtain rfl := h a b (ha.symm.trans hb) e
    exact ⟨a, ha.symm, rfl⟩
  · intro h V _ _ a b e he
    obtain ⟨x, _, hx⟩ := h _ ⟨(a, b), he⟩ (Subtype.ext (Prod.ext rfl e))
    have ha : x = a := congrArg (fun z => z.1.1) hx
    have hb : x = b := congrArg (fun z => z.1.2) hx
    exact ha.symm.trans hb

theorem Separated.valuativeUniqueness {f : X ⟶ Y} (hf : Separated f) :
    ValuativeUniqueness f :=
  (valuativeUniqueness_iff f).mpr
    (hf.diagonal.universallyClosed.valuativeExistence hf.diagonal.representable)

end OAI.NumberTheory.Langlands.AG
