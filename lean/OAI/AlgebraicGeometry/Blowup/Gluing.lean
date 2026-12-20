module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import OAI.AlgebraicGeometry.Blowup
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.SpreadingOut

/-!
# Gluing proper models by a lifting criterion

A `LiftingModel` is a proper dominant morphism from an integral scheme.
Each dominant point with values in a local domain lifts at most once,
and a prescribed condition characterizes which points lift.

* `LiftingModel.exists_iso` compares any two models of the same condition.
* `LiftingModel.restrict` restricts a model to a dense open.
* `LiftingModel.glue_affine` constructs a model over an integral base from
  models over its nonempty affine opens.

We construct the comparison maps on stalks, spread them out to open
neighborhoods and glue them by uniqueness.
-/

@[expose] public section

universe u

namespace OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {X Y T : Scheme.{u}}

/-- A predicate on points with values in rings. -/
abbrev LiftCondition (X : Scheme.{u}) := ∀ R : CommRingCat, (Spec R ⟶ X) → Prop

/-- Restrict a point predicate along a morphism. -/
def LiftCondition.restrict (P : LiftCondition X) (i : T ⟶ X) : LiftCondition T :=
  fun R g => P R (g ≫ i)

/-- A proper integral model characterized by lifts of dominant points with values in local domains. -/
structure LiftingModel (P : LiftCondition X) (f : Y ⟶ X) : Prop where
  integral : IsIntegral Y
  dominant : IsDominant f
  proper : IsProper f
  lifts {R : CommRingCat} [IsDomain R] [IsLocalRing R]
    (g : Spec R ⟶ X) [IsDominant g] : UniqueLiftWhen f g (P R g)

lemma dominant_of_open (i : T ⟶ X) [IsOpenImmersion i]
    [PreirreducibleSpace X] [Nonempty T] : IsDominant i :=
  ⟨i.opensRange.isOpen.dense (Set.range_nonempty _)⟩

lemma dominant_fromSpecStalk [IrreducibleSpace T] (t : T) : IsDominant (T.fromSpecStalk t) := by
  rw [isDominant_iff, DenseRange, Scheme.range_fromSpecStalk]
  intro x
  exact (genericPoint_specializes x).mem_closed isClosed_closure
    (subset_closure (genericPoint_specializes t))

namespace LiftingModel

variable {P : LiftCondition X} {f : Y ⟶ X}

/-- Lifts of dominant maps are unique on integral test schemes. -/
lemma lift_unique (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X) [IsDominant g]
    {a b : T ⟶ Y} (ha : a ≫ f = g) (hb : b ≫ f = g) : a = b := by
  let t := genericPoint T
  have := dominant_fromSpecStalk t
  have := h.proper
  refine ext_of_isDominant_of_isSeparated f (ha.trans hb.symm) (T.fromSpecStalk t) ?_
  exact (h.lifts (T.fromSpecStalk t ≫ g)).unique
    (by rw [Category.assoc, ha]) (by rw [Category.assoc, hb])

private lemma lift_unique_open (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X)
    [IsDominant g] {U : Scheme.{u}} (i : U ⟶ T) [IsOpenImmersion i]
    {a b : U ⟶ Y} (ha : a ≫ f = i ≫ g) (hb : b ≫ f = i ≫ g) : a = b := by
  cases isEmpty_or_nonempty U with
  | inl _ => exact isInitialOfIsEmpty.hom_ext _ _
  | inr _ =>
    have := isIntegral_of_isOpenImmersion i
    have := dominant_of_open i
    exact h.lift_unique (i ≫ g) ha hb

/-- A dominant map from an integral scheme lifts if the predicate holds
on all stalks. -/
lemma exists_lift (h : LiftingModel P f) [IsIntegral T] (g : T ⟶ X) [IsDominant g]
    (hg : ∀ t : T, P _ (T.fromSpecStalk t ≫ g)) :
    ∃ a : T ⟶ Y, a ≫ f = g := by
  have localLift (t : T) :
      ∃ U : T.Opens, t ∈ U ∧ ∃ a : U.toScheme ⟶ Y, a ≫ f = U.ι ≫ g := by
    have := dominant_fromSpecStalk t
    have := h.proper
    obtain ⟨φ, hφ⟩ := (h.lifts _).exists_iff.mpr (hg t)
    obtain ⟨U, ht, a, -, ha⟩ := spread_out_of_isGermInjective' g f φ hφ
    exact ⟨U, ht, a, ha⟩
  choose U hU a ha using localLift
  let 𝒰 := T.openCoverOfIsOpenCover U (by
    refine top_unique fun t _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨t, hU t⟩)
  obtain ⟨a, ha⟩ : ∃ a : ∀ i, 𝒰.X i ⟶ Y, ∀ i, a i ≫ f = 𝒰.f i ≫ g :=
    ⟨a, ha⟩
  have compatible (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ a i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ a j := by
    apply h.lift_unique_open g (pullback.fst _ _ ≫ 𝒰.f i)
    · rw [Category.assoc, ha, Category.assoc]
    · rw [Category.assoc, ha, pullback.condition, Category.assoc]
  refine ⟨𝒰.glueMorphisms a compatible, 𝒰.hom_ext _ _ fun i => ?_⟩
  rw [← Category.assoc, 𝒰.ι_glueMorphisms, ha]

private lemma exists_hom {g : T ⟶ X} (hg : LiftingModel P g) (hf : LiftingModel P f) :
    ∃ a : T ⟶ Y, a ≫ f = g := by
  have := hg.integral
  have := hg.dominant
  apply hf.exists_lift
  intro t
  have := dominant_fromSpecStalk t
  exact (hg.lifts _).exists_iff.mp ⟨T.fromSpecStalk t, rfl⟩

/-- Models are unique up to isomorphism (the isomorphism is unique too,
by `lift_unique`). -/
lemma exists_iso {g : T ⟶ X} (hg : LiftingModel P g) (hf : LiftingModel P f) :
    ∃ e : T ≅ Y, e.hom ≫ f = g := by
  obtain ⟨a, ha⟩ := hg.exists_hom hf
  obtain ⟨b, hb⟩ := hf.exists_hom hg
  have := hg.integral
  have := hg.dominant
  have := hf.integral
  have := hf.dominant
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact hg.lift_unique g (by rw [Category.assoc, hb, ha]) (Category.id_comp g)
  · exact hf.lift_unique f (by rw [Category.assoc, ha, hb]) (Category.id_comp f)

private lemma liftIff_pullback {V W : Scheme.{u}}
    {i : V ⟶ X} {j : W ⟶ Y} {f' : W ⟶ V} (sq : IsPullback j f' f i)
    (g : T ⟶ V) (p : Prop) :
    UniqueLiftWhen f' g p ↔ UniqueLiftWhen f (g ≫ i) p := by
  have push a (ha : a ≫ f' = g) : (a ≫ j) ≫ f = g ≫ i := by
    rw [Category.assoc, sq.w, ← Category.assoc, ha]
  have hex : (∃ a, a ≫ f' = g) ↔ ∃ b, b ≫ f = g ≫ i :=
    ⟨fun ⟨a, ha⟩ => ⟨_, push a ha⟩, fun ⟨b, hb⟩ => ⟨_, sq.lift_snd b g hb⟩⟩
  constructor
  · intro h
    refine ⟨hex.symm.trans h.exists_iff, ?_⟩
    intro a b ha hb
    obtain ⟨a', rfl, ha'⟩ := sq.exists_lift a g ha
    obtain ⟨b', rfl, hb'⟩ := sq.exists_lift b g hb
    rw [h.unique ha' hb']
  · intro h
    refine ⟨hex.trans h.exists_iff, ?_⟩
    intro a b ha hb
    exact sq.hom_ext (h.unique (push a ha) (push b hb)) (ha.trans hb.symm)

section Restrict

variable {V W : Scheme.{u}} {i : V ⟶ X} [IsOpenImmersion i] [IsDominant i]
  {j : W ⟶ Y} {f' : W ⟶ V}

/-- The restriction of a model to a dense open is a model. -/
lemma restrict (h : LiftingModel P f) (sq : IsPullback j f' f i) :
    LiftingModel (P.restrict i) f' := by
  have := h.integral
  have : IsOpenImmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  have hd : IsDominant f' := IsZariskiLocalAtTarget.of_isPullback sq h.dominant
  have : Nonempty X := ⟨f (genericPoint Y)⟩
  have : Nonempty V := i.denseRange.nonempty
  have : Nonempty W := f'.denseRange.nonempty
  refine ⟨isIntegral_of_isOpenImmersion j, hd, ?_, ?_⟩
  · exact IsZariskiLocalAtTarget.of_isPullback sq h.proper
  · intro R _ _ g _
    exact (liftIff_pullback sq g _).mpr (h.lifts _)

/-- Cartesian comparison map to the global model. -/
lemma exists_isPullback (h : LiftingModel P f) (h' : LiftingModel (P.restrict i) f') :
    ∃ j : W ⟶ Y, IsPullback j f' f i := by
  obtain ⟨e, he⟩ := h'.exists_iso (h.restrict (IsPullback.of_hasPullback f i))
  refine ⟨e.hom ≫ pullback.fst f i, IsPullback.of_iso_pullback ?_ e rfl he⟩
  exact ⟨by rw [Category.assoc, pullback.condition, ← Category.assoc, he]⟩

end Restrict

private lemma integral_cover (𝒰 : Y.OpenCover) (h : ∀ i, IsIntegral (𝒰.X i))
    (y : Y) (hy : ∀ i, y ∈ (𝒰.f i).opensRange) : IsIntegral Y := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, IsReduced.of_openCover Y 𝒰⟩
  suffices PreirreducibleSpace Y from .mk ⟨y⟩
  refine PreirreducibleSpace.of_isOpenCover ?_ 𝒰.iSup_opensRange ?_
  · intro i j _ hd
    have hmem : y ∈ (𝒰.f i).opensRange ⊓ (𝒰.f j).opensRange := ⟨hy i, hy j⟩
    rw [hd.eq_bot] at hmem
    exact hmem
  · intro i
    have : Nonempty (𝒰.f i).opensRange.toScheme := ⟨⟨y, hy i⟩⟩
    have := isIntegral_of_isOpenImmersion (𝒰.f i).isoOpensRange.inv
    exact inferInstanceAs (PreirreducibleSpace (𝒰.f i).opensRange.toScheme)

lemma factor_local {R : CommRingCat} [IsLocalRing R] (g : Spec R ⟶ X)
    (i : T ⟶ X) [IsOpenImmersion i]
    (hi : g (IsLocalRing.closedPoint R) ∈ i.opensRange) :
    ∃ g' : Spec R ⟶ T, g' ≫ i = g := by
  refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
  rintro _ ⟨x, rfl⟩
  have h : x ⤳ IsLocalRing.closedPoint R := IsLocalRing.specializes_closedPoint x
  exact (h.map g.continuous).mem_open i.opensRange.isOpen hi

/-- Being a model can be checked on an open cover. -/
lemma of_openCover [IsIntegral X] (𝒰 : X.OpenCover)
    (h : ∀ i, LiftingModel (P.restrict (𝒰.f i)) (pullback.snd f (𝒰.f i))) :
    LiftingModel P f := by
  have hd : IsDominant f := IsZariskiLocalAtTarget.of_openCover 𝒰 fun i => (h i).dominant
  have hp : IsProper f := IsZariskiLocalAtTarget.of_openCover 𝒰 fun i => (h i).proper
  refine ⟨?_, hd, hp, ?_⟩
  · have := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
    obtain ⟨y, hy⟩ := f.surjective (genericPoint X)
    refine integral_cover (𝒰.pullback₁ f) (fun i => (h i).integral) y fun i => ?_
    change y ∈ Set.range (pullback.fst f (𝒰.f i))
    rw [Scheme.Pullback.range_fst, Set.mem_preimage, hy]
    have := (h i).integral
    have : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
    let z := pullback.snd f (𝒰.f i) (genericPoint _)
    exact (genericPoint_specializes (𝒰.f i z)).mem_open (𝒰.f i).opensRange.isOpen ⟨z, rfl⟩
  · intro R _ _ g hg
    obtain ⟨i, hi⟩ := 𝒰.exists_eq (g (IsLocalRing.closedPoint R))
    obtain ⟨g', rfl⟩ := factor_local g (𝒰.f i) hi
    have := IsDominant.of_comp_of_isOpenImmersion g' (𝒰.f i)
    exact (liftIff_pullback (.of_hasPullback _ _) g' _).mp ((h i).lifts g')

private lemma transport (h : LiftingModel P f) {g : T ⟶ X} (a : T ⟶ Y) (haIso : IsIso a)
    (ha : a ≫ f = g) : LiftingModel P g := by
  have sq : IsPullback a g f (𝟙 X) :=
    .of_horiz_isIso ⟨by rw [ha, Category.comp_id]⟩
  have hP : P.restrict (𝟙 X) = P := by
    funext R g
    exact congrArg (P R) (Category.comp_id g)
  exact hP ▸ h.restrict sq

/-- Any locally directed gluing data consisting of local models yields
a global model. -/
private lemma of_gluing [IsIntegral X] (𝒰 : X.OpenCover)
    [Category 𝒰.I₀] [𝒰.LocallyDirected] [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
    (d : 𝒰.RelativeGluingData)
    (h : ∀ i, LiftingModel (P.restrict (𝒰.f i)) (d.natTrans.app i)) :
    LiftingModel P d.toBase := by
  refine of_openCover 𝒰 fun i => ?_
  have sq := (d.isPullback_natTrans_ι_toBase i).flip
  exact (h i).transport sq.isoPullback.inv sq.isoPullback.isIso_inv sq.isoPullback_inv_snd

/-- Existence of models can be checked on a locally directed dense open cover. -/
lemma glue [IsIntegral X] (𝒰 : X.OpenCover)
    [Category 𝒰.I₀] [𝒰.LocallyDirected] [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
    (h : ∀ i, ∃ (Y : Scheme.{u}) (f : Y ⟶ 𝒰.X i), LiftingModel (P.restrict (𝒰.f i)) f) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), LiftingModel P f := by
  choose Y f hf using h
  have hint i := (hf i).integral
  have hdom i := (hf i).dominant
  have transDom (i j) (a : i ⟶ j) : IsDominant (𝒰.trans a) := by
    have : Nonempty (𝒰.X i) := ⟨f i (genericPoint _)⟩
    have : IsDominant (𝒰.trans a ≫ 𝒰.f j) := by
      rw [𝒰.trans_map]
      exact dominant_of_open _
    exact IsDominant.of_comp_of_isOpenImmersion _ (𝒰.f j)
  -- Obtain Cartesian transition maps.
  have hex (i j) (a : i ⟶ j) :
      ∃ b, IsPullback b (f i) (f j) (𝒰.trans a) := by
    have eq : (P.restrict (𝒰.f j)).restrict (𝒰.trans a) = P.restrict (𝒰.f i) := by
      funext R g
      change P R ((g ≫ _) ≫ _) = P R _
      rw [Category.assoc, 𝒰.trans_map]
    exact (hf j).exists_isPullback (by rw [eq]; exact hf i)
  choose b hb using hex
  -- Identities and composition follow by uniqueness.
  let F : 𝒰.I₀ ⥤ Scheme.{u} := {
    obj := Y
    map := fun {i j} a => b i j a
    map_id i := by
      apply (hf i).lift_unique _ (hb i i _).w
      rw [Category.id_comp, 𝒰.trans_id, Category.comp_id]
    map_comp {i j k} a a' := by
      apply (hf k).lift_unique _ (hb i k _).w
      rw [𝒰.trans_comp]
      exact ((hb i j a).paste_horiz (hb j k a')).w
  }
  let d : 𝒰.RelativeGluingData := {
    functor := F
    natTrans := {
      app := f
      naturality i j a := (hb i j a).w
    }
    equifibered := fun {i j} a => hb i j a
  }
  exact ⟨_, _, of_gluing 𝒰 d hf⟩

/-- Existence can be checked on all nonempty affine opens. -/
lemma glue_affine [IsIntegral X]
    (h : ∀ U : X.affineOpens, (U.val : Set X).Nonempty →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec Γ(X, U)),
        LiftingModel (P.restrict (IsAffineOpen.fromSpec U.property)) f) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), LiftingModel P f := by
  have basis := X.isBasis_affineOpens
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at basis
  -- As in mathlib directedAffineCover, but omit empty opens and use fromSpec.
  let 𝒰 : X.OpenCover := {
    I₀ := {U : X.affineOpens // (U.val : Set X).Nonempty}
    X i := Spec Γ(X, i.val)
    f i := IsAffineOpen.fromSpec i.val.property
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun x => ?_, fun i => IsAffineOpen.isOpenImmersion_fromSpec i.val.property⟩
      obtain ⟨U, hU, hx, -⟩ := basis (TopologicalSpace.Opens.mem_top x)
      refine ⟨⟨⟨U, hU⟩, x, hx⟩, ?_⟩
      exact (IsAffineOpen.range_fromSpec hU).ge hx
  }
  have (i : 𝒰.I₀) : IsOpenImmersion (𝒰.f i) := 𝒰.map_prop i
  let : Preorder 𝒰.I₀ := Preorder.lift (fun i => (𝒰.f i).opensRange)
  let : 𝒰.LocallyDirected := .ofIsBasisOpensRange (fun {_ _} => Iff.rfl) (by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro V x hx
    obtain ⟨U, hU, hxU, hUV⟩ := basis hx
    exact ⟨U, ⟨⟨⟨U, hU⟩, x, hxU⟩, IsAffineOpen.opensRange_fromSpec hU⟩, hxU, hUV⟩)
  exact glue 𝒰 fun i => h i.val i.property

end LiftingModel

end OAI.AlgebraicGeometry.Blowup
