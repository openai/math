module
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Isomorphism locus in target

Given a proper birational morphism, this contains every valuation point.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Largest open over which f is an isomorphism. -/
@[expose] public def isoOpen : Y.Opens :=
  ⨆ U : Y.Opens, ⨆ _ : IsIso (f ∣_ U), U

public lemma mem_isoOpen (y : Y) :
    y ∈ f.isoOpen ↔ ∃ U : Y.Opens, IsIso (f ∣_ U) ∧ y ∈ U := by
  simp [isoOpen]

public lemma isIso_of_isoOpen {X' Y' : Scheme.{u}} {i : X' ⟶ X} {j : Y' ⟶ Y}
    {g : X' ⟶ Y'} (sq : IsPullback i g f j)
    (h : ∀ y, j y ∈ f.isoOpen) : IsIso g := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms _)
  intro y
  obtain ⟨U, _, hy⟩ := (f.mem_isoOpen _).mp (h y)
  let V := j ⁻¹ᵁ U
  refine ⟨V, hy, ?_⟩
  have pb := (isPullback_morphismRestrict g V).flip.paste_horiz sq
  rw [show V.ι ≫ j = (j ∣_ U) ≫ U.ι from (isPullback_morphismRestrict j U).flip.w] at pb
  have W := (isPullback_morphismRestrict f U).flip
  have e := pb.w.trans (Category.assoc _ (j ∣_ U) _).symm
  exact (IsPullback.of_right (by rw [W.lift_fst]; exact pb) (W.lift_snd _ _ e) W).isIso_snd_of_isIso

public lemma isIso_restrict_isoOpen : IsIso (f ∣_ f.isoOpen) :=
  f.isIso_of_isoOpen (isPullback_morphismRestrict _ _).flip (fun y => y.property)

public lemma isIso_restrict_of_section [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.IsSeparated f] {U : Y.Opens}
    (s : (U : Scheme) ⟶ X) [IsDominant s] (hs : s ≫ f = U.ι) :
    IsIso (f ∣_ U) := by
  have sq := (isPullback_morphismRestrict f U).flip
  let t := sq.lift s (𝟙 _) (by rwa [Category.id_comp])
  have e : t ≫ (f ∣_ U) = 𝟙 _ := sq.lift_snd ..
  have d : t ≫ (f ⁻¹ᵁ U).ι = s := sq.lift_fst ..
  have : IsDominant (t ≫ (f ⁻¹ᵁ U).ι) := by rw [d]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion t (f ⁻¹ᵁ U).ι
  refine ⟨t, ?_, e⟩
  apply ext_of_isDominant_of_isSeparated (f ∣_ U) (by simp [e]) t
  rw [← Category.assoc, e, Category.id_comp, Category.comp_id]

variable [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]

public lemma mem_isoOpen_of_valuation [hf : IsProper f]
    (s : Spec Y.functionField ⟶ X) [IsDominant s]
    (hs : s ≫ f = Y.fromSpecStalk (genericPoint Y))
    (y : Y) [ValuationRing (Y.presheaf.stalk y)] : y ∈ f.isoOpen := by
  have vc := hf
  rw [IsProper.eq_valuativeCriterion] at vc
  let i := Spec.map (Y.presheaf.stalkSpecializes (genericPoint_specializes y))
  obtain ⟨t, et, ht⟩ : ∃ t, i ≫ t = s ∧ t ≫ f = Y.fromSpecStalk y := by
    have c : CommSq s i f (Y.fromSpecStalk y) := ⟨by
      have e : i ≫ Y.fromSpecStalk y = Y.fromSpecStalk (genericPoint Y) :=
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
      rw [e, hs]⟩
    let w : ValuativeCommSq f :=
      ValuativeCommSq.mk (Y.presheaf.stalk y) (commRing := inferInstanceAs (CommRing (Y.presheaf.stalk y)))
        Y.functionField (field := inferInstanceAs (Field Y.functionField))
        (algebra := inferInstanceAs (Algebra (Y.presheaf.stalk y) Y.functionField))
        s (Y.fromSpecStalk y) c
    obtain ⟨⟨t, et, ht⟩⟩ := (vc.1.1.1.existence w).exists_lift
    exact ⟨t, et, ht⟩
  have : IsDominant (i ≫ t) := by rw [et]; infer_instance
  have := IsDominant.of_comp i t
  obtain ⟨U, hy, j, eq, hj⟩ := spread_out_of_isGermInjective' (𝟙 Y) f t (by simpa using ht)
  have := IsDominant.of_comp (U.fromSpecStalkOfMem y hy) j (H := by rw [← eq]; infer_instance)
  exact (f.mem_isoOpen _).mpr ⟨U, f.isIso_restrict_of_section j (by simpa using hj), hy⟩

public lemma exists_generic_section {U : Y.Opens} (h : (U : Set Y).Nonempty)
    (iso : IsIso (f ∣_ U)) :
    ∃ s : Spec Y.functionField ⟶ X,
      IsDominant s ∧ s ≫ f = Y.fromSpecStalk (genericPoint Y) := by
  obtain ⟨y, hy⟩ := h
  have heta := (genericPoint_specializes y).mem_open U.isOpen hy
  let j := U.fromSpecStalkOfMem (genericPoint Y) heta
  have : IsDominant (j ≫ U.ι) := by
    rw [Opens.fromSpecStalkOfMem_ι]
    constructor
    intro z
    refine (genericPoint_specializes z).mem_closed isClosed_closure (subset_closure ?_)
    rw [range_fromSpecStalk]
    exact specializes_refl _
  have := IsDominant.of_comp_of_isOpenImmersion j U.ι
  have : IsDominant (f ⁻¹ᵁ U).ι := by
    let x := inv (f ∣_ U) ⟨y, hy⟩
    exact Opens.isDominant_ι ((f ⁻¹ᵁ U).isOpen.dense ⟨x.val, x.property⟩)
  refine ⟨j ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι, inferInstance, ?_⟩
  rw [Category.assoc, Category.assoc, ← (isPullback_morphismRestrict f U).w,
      IsIso.inv_hom_id_assoc]
  exact Opens.fromSpecStalkOfMem_ι ..

end AlgebraicGeometry.Scheme.Hom
