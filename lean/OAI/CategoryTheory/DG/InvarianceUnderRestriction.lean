import OAI.CategoryTheory.DG.RestrictionEquivalence
import OAI.CategoryTheory.DG.SplitCofibrations

/-!
A slot-preserving equivalence detects projective cofibrations on active arrows and the acyclic
matching condition.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

universe v u v' u' v'' u''
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K] {F : J ⥤ K}

private def slotMapOfIso {x y : J} (e : x ≅ y) (i : Slot x) :=
  (Active.fromIso e.hom i).choose

private lemma slotMap_iso {x y : J} (e : x ≅ y) (i : Slot x) :
    slotMap e.hom i = some (slotMapOfIso e i) :=
  (Active.fromIso e.hom i).choose_spec

private lemma slotMapOfIso_symm {x y : J} (e : x ≅ y) (i : Slot x) :
    slotMapOfIso e.symm (slotMapOfIso e i) = i := by
  apply Option.some.inj
  rw [← slotMap_iso, ← slotMap_id i, ← e.hom_inv_id, slotMap_comp, slotMap_iso e i]
  rfl

def slotEquiv {x y : J} (e : x ≅ y) : Slot x ≃ Slot y :=
  ⟨slotMapOfIso e, slotMapOfIso e.symm, slotMapOfIso_symm e, slotMapOfIso_symm e.symm⟩

lemma slotMap_slotEquiv {x y : J} (e : x ≅ y) (i) :
    slotMap e.hom i = some (slotEquiv e i) := slotMap_iso e i

lemma arity_iso {x y : J} (e : x ≅ y) : arity x = arity y :=
  Nat.card_congr (slotEquiv e)

lemma PreservesSlots.of_comp_iso {L : Type u''} [Category.{v''} L] [HasProjections L]
    {G : K ⥤ L} {H : J ⥤ L}
    (e : H ≅ F ⋙ G) (h : PreservesSlots H) (g : PreservesSlots G)
    (p : ∀ {x y : J} (f : x ⟶ y), Projects f → Projects (F.map f)) :
    PreservesSlots F := by
  let k (x : J) : Slot x ≃ Slot (F.obj x) :=
    (h.equivalence x).trans ((slotEquiv (e.app x)).trans (g.equivalence _).symm)
  refine ofSlotMap k ?_ p
  intro x y f i
  apply Option.map_injective (g.equivalence (F.obj y)).injective
  have r (z : J) (i : Slot z) :
      g.equivalence _ (k z i) = slotEquiv (e.app z) (h.equivalence z i) :=
    (g.equivalence _).apply_symm_apply _
  rw [← g.slotMap_map, r]
  have t : _ = _ := congrArg (fun f => slotMap f (h.equivalence x i))
    (show (e.app x).hom ≫ G.map (F.map f) = H.map f ≫ (e.app y).hom from
      (e.hom.naturality f).symm)
  rw [slotMap_comp, slotMap_comp, slotMap_slotEquiv, h.slotMap_map] at t
  refine t.trans ?_
  cases slotMap f i with
  | none => rfl
  | some i =>
    exact (slotMap_slotEquiv _ _).trans (congrArg some (r y i).symm)

lemma PreservesSlots.lift_subsetProbe (t : PreservesSlots F) {I : Type} [Finite I]
    (P : SubsetProbe I K)
    {x : J} (e : F.obj x ≅ P.obj Set.univ) :
    ∃ Q : SubsetProbe I J, Nonempty (Q.functor ⋙ F ≅ P.functor) := by
  let s (i : SubsetIndex I) : t.LiftedProjection (Active.fromIso e.hom)
      (P.good (Set.subset_univ i.val)) := default
  let a {i j : SubsetIndex I} (f : i ⟶ j) :=
    (s i).quotient (s j) (P.good f.sub) (P.proj_comp ..)
  let b {i j : SubsetIndex I} (f : i ⟶ j) : (s i).obj ⟶ (s j).obj := (a f).projection
  have h {i j : SubsetIndex I} (f : i ⟶ j) : (s i).projection ≫ b f = (s j).projection :=
    (s i).projection_factor _ (P.proj_comp (Set.subset_univ _) f.sub)
  have (i : SubsetIndex I) : Epi (s i).projection := HasProjections.proj_epi (s i).good
  let G : SubsetIndex I ⥤ J :=
    { obj := fun i => (s i).obj
      map := b
      map_id := fun i => by rw [← cancel_epi (s i).projection, h (𝟙 i), comp_id]
      map_comp := fun {i _ _} f g => by
        rw [← cancel_epi (s i).projection, h (f ≫ g), ← assoc, h f, h g] }
  have (i : SubsetIndex I) : IsIso (s i).tail := (s i).iso_tail
  let k : G ⋙ F ≅ P.functor := NatIso.ofComponents
    (fun i => asIso (s i).tail) (fun f => (a f).w)
  exact ⟨⟨G, of_comp_iso k.symm P.preservesSlots t (fun f _ => (a f).good)⟩, ⟨k⟩⟩

variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]
    {G : J ⥤ K}

private def pullMapOfIso (s : PreservesCuts F) (t : PreservesCuts G) (e : F ≅ G)
    (X : SplitDiagram K C) : s.pullObj X ⟶ t.pullObj X where
  app i := X.map (.fromIso (e.hom.app i))
  natural {x y f} hf := by
    change X.map (s.active hf) ≫ _ = _ ≫ X.map (t.active hf)
    rw [← X.map_comp, ← X.map_comp]
    simp only [show _ = _ from e.hom.naturality f]
  unit _ := X.unit_natural _ _ _
  split _ := X.natural _ _ _ _ _
    (e.hom.naturality _).symm (e.hom.naturality _).symm

private lemma pullMapOfIso_inv (s : PreservesCuts F) (t : PreservesCuts G) (e : F ≅ G)
    (X : SplitDiagram K C) :
    pullMapOfIso s t e X ≫ pullMapOfIso t s e.symm X = 𝟙 _ := by
  refine SplitDiagram.Hom.ext (funext fun i => ?_)
  change X.map (.fromIso (e.hom.app i)) ≫ X.map (.fromIso (e.inv.app i)) = 𝟙 _
  rw [← X.map_comp]
  simp

def PreservesCuts.pullPair (s : PreservesCuts F) (t : PreservesCuts G) (e : F ≅ G)
    (X : SplitDiagram K C) :
    s.pullObj X ≅ t.pullObj X :=
  ⟨pullMapOfIso s t e X, pullMapOfIso t s e.symm X, pullMapOfIso_inv s t e X,
      pullMapOfIso_inv t s e.symm X⟩

variable [Limits.HasLimitsOfSize.{0, 0} C] [HasCofFactorization C]

lemma SplitDiagram.AcyclicMatching.of_iso {X Y : SplitDiagram J C} (h : X.AcyclicMatching)
    (e : X ≅ Y) :
    Y.AcyclicMatching := by
  intro I _ P s hs
  let S := P.matchingObject C s
  change trivialFib C (S.comparison Y)
  have : IsIso (e.hom.app (P.obj s)) :=
    ⟨_, congrArg (fun a => SplitDiagram.Hom.app a (P.obj s)) e.hom_inv_id,
        congrArg (fun a => SplitDiagram.Hom.app a (P.obj s)) e.inv_hom_id⟩
  rw [← (trivialFib C).cancel_left_of_respectsIso (e.hom.app (P.obj s)),
    ← S.comparison_nat, (trivialFib C).cancel_right_of_respectsIso]
  exact h P hs

lemma PreservesSlots.acyclicMatching_pull_iff [F.EssSurj] (t : PreservesSlots F)
    (X : SplitDiagram K C) :
    (t.pullObj X).AcyclicMatching ↔ X.AcyclicMatching := by
  refine ⟨fun h I _ P => ?_, fun g => g.pull t⟩
  obtain ⟨Q, ⟨e⟩⟩ := t.lift_subsetProbe P (F.objObjPreimageIso _)
  have g : (P.preservesSlots.pullObj X).AcyclicMatching :=
    (h.pull Q.preservesSlots).of_iso ((Q.preservesSlots.comp t).pullPair P.preservesSlots.toPreservesCuts e X)
  let z : SubsetProbe I (SubsetIndex I) := ⟨𝟭 _, PreservesSlots.id _⟩
  exact g z

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor Category

universe v u v' u' v'' u''
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K] {F : J ⥤ K}

lemma PreservesSlots.activeCat_isEquivalence (t : PreservesSlots F) [F.IsEquivalence] :
    t.activeCat.IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y f g e
    exact ActiveCat.Hom.ext (F.map_injective (congrArg ActiveCat.Hom.underlying e))
  · intro x y f
    refine ⟨⟨F.preimage f.underlying, ?_⟩, ActiveCat.Hom.ext (F.map_preimage _)⟩
    intro i
    rw [← mem_live, ← t.mem_live_map, F.map_preimage]
    exact f.active _
  · rintro ⟨y⟩
    let e := F.objObjPreimageIso y
    exact ⟨⟨F.objPreimage y⟩, ⟨⟨⟨e.hom, .fromIso _⟩, ⟨e.inv, .fromIso _⟩,
      ActiveCat.Hom.ext e.hom_inv_id, ActiveCat.Hom.ext e.inv_hom_id⟩⟩⟩

open SplitDiagram Limits

variable {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasCofFactorization C]

private def projectiveCofibration : MorphismProperty (ActiveCat J ⥤ C) :=
  MorphismProperty.llp (fun _ _ f => ∀ x, trivialFib C (f.app x))

def SplitDiagram.largeUnderlyingCof : MorphismProperty (SplitDiagram J C) :=
  projectiveCofibration.inverseImage (forget J C)

instance : (largeUnderlyingCof (J := J) (C := C)).RespectsIso := by
  unfold largeUnderlyingCof projectiveCofibration; infer_instance

lemma PreservesSlots.largeUnderlyingCof_pull_iff (t : PreservesSlots F) [F.IsEquivalence]
    {X Y : SplitDiagram K C} (f : X ⟶ Y) :
    largeUnderlyingCof ((t.pull C).map f) ↔ largeUnderlyingCof f := by
  have := t.activeCat_isEquivalence
  let e : (ActiveCat K ⥤ C) ≌ (ActiveCat J ⥤ C) :=
    t.activeCat.asEquivalence.symm.congrLeft
  change projectiveCofibration (e.functor.map ((forget K C).map f)) ↔ projectiveCofibration _
  constructor
  · intro h _ _ p hp
    constructor
    intro _ _ s
    have := h (e.functor.map p) (fun _ => hp _)
    exact ⟨⟨⟨e.functor.preimage (s.map e.functor).lift,
      e.functor.map_injective (by simp), e.functor.map_injective (by simp)⟩⟩⟩
  · exact fun h _ _ p hp =>
      (e.toAdjunction.hasLiftingProperty_iff _ p).mpr
        (h (e.inverse.map p) (fun _ => hp _))

def SplitDiagram.LargeUnderlyingCofibrant (X : SplitDiagram J C) :=
  ∀ (Y) (h : IsInitial Y), largeUnderlyingCof (h.to X)

lemma SplitDiagram.LargeUnderlyingCofibrant.of_from {X Y : SplitDiagram J C} (h : IsInitial Y)
    {f : Y ⟶ X}
    (hf : largeUnderlyingCof f) : X.LargeUnderlyingCofibrant := by
  intro Z hz
  rw [hz.hom_ext (hz.to X) ((hz.uniqueUpToIso h).hom ≫ f),
    largeUnderlyingCof.cancel_left_of_respectsIso]
  exact hf

lemma SplitDiagram.LargeUnderlyingCofibrant.of_iso {X Y : SplitDiagram J C}
    (h : X.LargeUnderlyingCofibrant) (e : X ≅ Y) :
    Y.LargeUnderlyingCofibrant := by
  intro Z hz
  rw [hz.hom_ext (hz.to Y) (hz.to X ≫ e.hom), largeUnderlyingCof.cancel_right_of_respectsIso]
  exact h Z hz

lemma PreservesSlots.largeUnderlyingCofibrant_pull_iff (t : PreservesSlots F) [F.IsEquivalence]
    (X : SplitDiagram K C) :
    (t.pullObj X).LargeUnderlyingCofibrant ↔ X.LargeUnderlyingCofibrant := by
  have := t.isEquivalence_pull (C := C)
  let e := (t.pull C).asEquivalence
  constructor
  · intro h Y hy
    have a := hy.isInitialObj (t.pull C) _
    exact (t.largeUnderlyingCof_pull_iff _).mp (by
      rw [a.hom_ext ((t.pull C).map (hy.to X)) (a.to _)]
      exact h _ a)
  · intro h Y hy
    let b := hy.isInitialObj e.inverse _
    have a := b.isInitialObj (t.pull C) _
    exact SplitDiagram.LargeUnderlyingCofibrant.of_from a
      ((t.largeUnderlyingCof_pull_iff _).mpr (h _ b)) Y hy

variable [HasColimitsOfSize.{0, 0} C] {I : Type} [SmallCategory I] [HasProjections I]

lemma SplitDiagram.largeUnderlyingCof_small : largeUnderlyingCof = underlyingCof I C := rfl

lemma SplitDiagram.largeUnderlyingCofibrant_small (X : SplitDiagram I C) :
    X.LargeUnderlyingCofibrant ↔ X.UnderlyingCofibrant := by
  unfold LargeUnderlyingCofibrant
  rw [largeUnderlyingCof_small]
  exact ⟨fun h => h _ initialIsInitial, fun h _ hy => h.from hy _⟩

end

end OAI.CategoryTheory.DG
