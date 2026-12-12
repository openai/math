import OAI.CategoryTheory.DG.LaxLabels

/-!
Two sections of the augmentation of a tensor interval define homotopies and lifting conditions for
subset diagrams.
-/

/-! Joint lifting against multiple arrows in `SubsetDiagram`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v v' v'' u u' u''
universe w

variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [SymmetricCategory D]
  {F : LaxLabels.{w} C}

namespace SubsetDiagram

variable {I : Type} [Finite I] [HasLimitsOfSize.{0, 0} C]
    {R S X Y : SubsetDiagram I C}

set_option backward.isDefEq.respectTransparency false

theorem lift_of_matching {J : Type} (p : R ⟶ S)
    (i : J → (X ⟶ Y)) (f : J → (X ⟶ R)) (g : Y ⟶ S)
    (comm : ∀ j, f j ≫ p = i j ≫ g)
    (fill : ∀ s : Set I, s.Nonempty →
      ∀ k, (∀ j, (f j).app s ≫ p.relMatching s = (i j).app s ≫ k) →
        ∃ h, (∀ j, (i j).app s ≫ h = (f j).app s) ∧ h ≫ p.relMatching s = k) :
    ∃ h, (∀ j, i j ≫ h = f j) ∧ h ≫ p = g := by
  let req (s) (l : Y.obj s ⟶ R.obj s) :=
    (∀ j, (i j).app s ≫ l = (f j).app s) ∧ l ≫ p.app s = g.app s
  have make : ∃ l : LocalMap Y R Set.univ, ∀ s hs, req s (l.app s hs) := by
    apply LocalMap.fill _ (fun _ _ => Set.subset_univ _) req
    intro s _ l hl

    have lower_right : l.matching ≫ p.matching s = g.matching s := by
      apply S.hom_ext
      intro a b q
      rw [assoc, p.matching_leg, l.matching_leg_assoc, tensorHom_comp_tensorHom,
        (hl _ _).2, (hl _ _).2, g.matching_leg]
    let k : Y.obj s ⟶ pullback (p.matching s) (S.toMatching s) :=
      pullback.lift (Y.toMatching s ≫ l.matching) (g.app s) (by
        rw [assoc, lower_right, g.toMatching_naturality])
    have sq (j) : (f j).app s ≫ p.relMatching s = (i j).app s ≫ k := by
      have lower : (i j).matching s ≫ l.matching = (f j).matching s := by
        apply R.hom_ext
        intro a b q
        rw [assoc, l.matching_leg, (i j).matching_leg_assoc, tensorHom_comp_tensorHom,
          (hl _ _).1, (hl _ _).1, (f j).matching_leg]
      apply pullback.hom_ext
      · rw [assoc, assoc, Hom.relMatching_fst]
        unfold k
        rw [pullback.lift_fst, ← (i j).toMatching_naturality_assoc, lower,
            (f j).toMatching_naturality]
      · unfold k
        rw [assoc, assoc, pullback.lift_snd, Hom.relMatching_snd,
          ← comp_app, ← comp_app, comm]
    obtain ⟨h, h₁, h₂⟩ : ∃ h, (∀ j, (i j).app s ≫ h = (f j).app s) ∧ h ≫ p.relMatching s = k := by
      rcases Set.eq_empty_or_nonempty s with rfl | ne
      · have := p.empty_relMatching_iso
        exact ⟨k ≫ inv (p.relMatching ∅),
          fun j => by rw [← assoc, ← sq]; simp, by simp⟩
      exact fill s ne k sq

    refine ⟨h, ⟨h₁, ?_⟩, ?_⟩
    · rw [← p.relMatching_snd, ← assoc, h₂]
      exact pullback.lift_snd ..
    · rw [← p.relMatching_fst, ← assoc, h₂]
      exact pullback.lift_fst ..
  obtain ⟨l, hl⟩ := make
  let h : Y ⟶ R := {
    app := fun s => l.app s (Set.mem_univ s)
    unit := by rw [← p.unit, ← assoc, (hl _ _).2, g.unit]
    split := fun _ => l.split _ _ _ _
  }
  exact ⟨h,
    fun j => hom_app_ext (fun _ => (hl _ _).1 j),
    hom_app_ext (fun _ => (hl _ _).2)⟩

theorem section_of_relMatching (p : R ⟶ S)
    (split : ∀ s : Set I, s.Nonempty → ∃ t, t ≫ p.relMatching s = 𝟙 _) :
    ∃ t, t ≫ p = 𝟙 _ := by
  obtain ⟨t, _, h⟩ := lift_of_matching (J := Empty) (X := S) p
    Empty.elim Empty.elim (𝟙 S) (fun j => j.elim)
    (fun s ne k _ => by
      obtain ⟨v, hv⟩ := split s ne
      exact ⟨k ≫ v, fun j => j.elim, by rw [assoc, hv, comp_id]⟩)
  exact ⟨t, h⟩

end SubsetDiagram

theorem detectsFromMatching_splitEpi
    [HasLimitsOfSize.{0, 0} C] :
    DetectsFromMatching (C := C) (fun _ _ f => ∃ g, g ≫ f = 𝟙 _) := by
  intro I _ R S f h
  obtain ⟨g, hg⟩ := SubsetDiagram.section_of_relMatching f (fun s _ => h s)

  exact ⟨g.app _, by rw [← SubsetDiagram.comp_app, hg]; rfl⟩

end

end OAI.CategoryTheory.DG

/-! An interval criterion for the full-block root test. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v v' v'' u u' u''
universe w

variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [SymmetricCategory D]
  {F : LaxLabels.{w} C}

/-- Interval with two endpoints. -/
structure TensorInterval (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  obj : C
  pt (i : Bool) : 𝟙_ C ⟶ obj
  drop : obj ⟶ 𝟙_ C
  fac (i : Bool) : pt i ≫ drop = 𝟙 _

namespace TensorInterval

omit [SymmetricCategory C] in
def endpoint (A : TensorInterval C) (i : Bool) (X : C) :
    X ⟶ A.obj ⊗ X :=
  (λ_ _).inv ≫ A.pt i ▷ X

variable {X Y : C}

def TensorHomotopy (A : TensorInterval C) (f g : X ⟶ Y) : Prop :=
  ∃ h, A.endpoint false X ≫ h = f ∧ A.endpoint true X ≫ h = g

def HomotopyChain (A : TensorInterval C) (f g : X ⟶ Y) : Prop :=
  Relation.ReflTransGen A.TensorHomotopy f g

/-- Endpoints tensored into anything lift jointly against W. -/
def ExtendsAlong (A : TensorInterval C) (W : MorphismProperty C) : Prop :=
  ∀ ⦃X Y Z : C⦄ (p : Y ⟶ Z), W p →
    ∀ (f : Bool → (X ⟶ Y)) (g : A.obj ⊗ X ⟶ Z),
      (∀ i, f i ≫ p = A.endpoint i X ≫ g) →
      ∃ h, (∀ i, A.endpoint i X ≫ h = f i) ∧ h ≫ p = g

/-- Three hypotheses of the interval criterion. -/
structure MatchingLiftingCriterion (A : TensorInterval C) (W : MorphismProperty C) : Prop where
  split ⦃X Y : C⦄ (f : X ⟶ Y) : W f → ∃ g, g ≫ f = 𝟙 _
  extend : A.ExtendsAlong W
  detect ⦃X Y : C⦄ (f : X ⟶ Y) (g : Y ⟶ X) :
    g ≫ f = 𝟙 _ → A.HomotopyChain (𝟙 X) (f ≫ g) → W f

end TensorInterval

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v v' v'' u u' u''
universe w

variable {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [SymmetricCategory D]
  {F : LaxLabels.{w} C}

namespace TensorInterval

variable {A : TensorInterval C} {W : MorphismProperty C}
  {X Y Z : C}

omit [SymmetricCategory C]

lemma HomotopyChain.post {f g : X ⟶ Y} (w : A.HomotopyChain f g) (h : Y ⟶ Z) :
    A.HomotopyChain (f ≫ h) (g ≫ h) := by
  induction w with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    apply Relation.ReflTransGen.tail ih
    obtain ⟨p, x, y⟩ := e
    exact ⟨p ≫ h, by rw [← assoc, x], by rw [← assoc, y]⟩

@[reassoc]
lemma endpoint_natural (A : TensorInterval C) (i : Bool) (h : X ⟶ Y) :
    A.endpoint i X ≫ _ ◁ h = h ≫ A.endpoint i Y := by
  rw [endpoint, endpoint, assoc, ← whisker_exchange]
  monoidal

lemma HomotopyChain.pre {f g : Y ⟶ Z} (w : A.HomotopyChain f g) (h : X ⟶ Y) :
    A.HomotopyChain (h ≫ f) (h ≫ g) := by
  induction w with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    apply Relation.ReflTransGen.tail ih
    obtain ⟨p, x, y⟩ := e
    exact ⟨_ ◁ h ≫ p, by rw [endpoint_natural_assoc, x], by rw [endpoint_natural_assoc, y]⟩

structure LiftingHomotopy (A : TensorInterval C) (W : MorphismProperty C)
    (u : Bool → (X ⟶ Y)) : Prop where
  homotopyChain : A.HomotopyChain (u false) (u true)
  fill ⦃U V : C⦄ (p : U ⟶ V) : W p →
    ∀ (f : Bool → (X ⟶ U)) (g : Y ⟶ V), (∀ i, f i ≫ p = u i ≫ g) →
      ∃ h, (∀ i, u i ≫ h = f i) ∧ h ≫ p = g

lemma MatchingLiftingCriterion.liftingHomotopy (ea : A.MatchingLiftingCriterion W) (X : C) :
    LiftingHomotopy A W (fun i => A.endpoint i X) where
  homotopyChain := Relation.ReflTransGen.single ⟨𝟙 _, comp_id _, comp_id _⟩
  fill _ _ p := ea.extend p

lemma LiftingHomotopy.comp {u : Bool → (X ⟶ Y)} {v : Bool → (Y ⟶ Z)}
    (ea : A.MatchingLiftingCriterion W) (hu : LiftingHomotopy A W u) (hv : LiftingHomotopy A W v) :
    LiftingHomotopy A W (fun i => u i ≫ v i) where
  homotopyChain := Relation.ReflTransGen.trans (hu.homotopyChain.post _) (hv.homotopyChain.pre _)
  fill := by
    intro U V p hp f g eq
    obtain ⟨s, hs⟩ := ea.split p hp
    have one (i : Bool) :
        ∃ h, u i ≫ h = f i ∧ h ≫ p = v i ≫ g := by
      obtain ⟨h, h₁, h₂⟩ := hu.fill p hp
        (fun j => if j = i then f i else u j ≫ v i ≫ g ≫ s)
        (v i ≫ g) (by
          intro j
          split
          · subst j
            rw [eq, assoc]
          · simp [hs])
      exact ⟨h, by simpa using h₁ i, h₂⟩

    choose k k₁ k₂ using one
    obtain ⟨h, h₁, h₂⟩ := hv.fill p hp k g k₂
    exact ⟨h, fun i => by rw [assoc, h₁, k₁], h₂⟩

lemma LiftingHomotopy.cancel {u : Bool → (X ⟶ Y)}
    (e : Y ⟶ Z) [IsIso e] (h : LiftingHomotopy A W (fun i => u i ≫ e)) :
    LiftingHomotopy A W u where
  homotopyChain := by simpa using h.homotopyChain.post (inv e)
  fill := by
    intro U V p hp f g eq
    obtain ⟨k, k₁, k₂⟩ := h.fill p hp f (inv e ≫ g) (by simp [eq])
    exact ⟨e ≫ k,
      fun i => by rw [← assoc,k₁],
      by rw [assoc,k₂,IsIso.hom_inv_id_assoc]⟩

end TensorInterval

namespace IndexedTensor

abbrev tensorUnit (I : Type) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] :
    IndexedTensor (fun _ : I => 𝟙_ C) where
  diagram := {
    obj := fun _ => 𝟙_ C
    unit := Iso.refl _
    split := fun _ => (λ_ _).inv
    flip := fun _ => by rw [leftUnitor_inv_braiding]; monoidal
    coassoc := fun _ _ _ _ => by monoidal
  }
  strong := SubsetDiagram.strong_of_split _ (fun _ _ _ _ =>
    (inferInstance : IsIso (λ_ (𝟙_ C)).inv))
  singletonIso _ := Iso.refl _

end IndexedTensor

namespace SubsetDiagram

set_option backward.isDefEq.respectTransparency false

variable {I : Type} {R S : SubsetDiagram I C}

def isoPointwise (e : ∀ s, R.obj s ≅ S.obj s)
    (unit : (e ∅).hom ≫ S.unit.hom = R.unit.hom)
    (split : ∀ {s a b} (p : ProperSplit s a b),
      (e s).hom ≫ S.split p = R.split p ≫ ((e a).hom ⊗ₘ (e b).hom)) :
    R ≅ S where
  hom := ⟨fun s => (e s).hom, unit, split⟩
  inv := {
    app := fun s => (e s).inv
    unit := by rw [← unit]; simp
    split := by
      intro s a b p
      rw [← cancel_epi (e s).hom, Iso.hom_inv_id_assoc,
        ← assoc, split, assoc, tensorHom_comp_tensorHom]
      simp
  }
  hom_inv_id := hom_app_ext (fun _ => Iso.hom_inv_id _)
  inv_hom_id := hom_app_ext (fun _ => Iso.inv_hom_id _)

def tensorUnitIso (R : SubsetDiagram I C) :
    ((IndexedTensor.tensorUnit I C).diagram.product R) ≅ R :=
  isoPointwise (fun s => λ_ _) (by
    change (λ_ _).hom ≫ R.unit.hom =
      (𝟙 _ ⊗ₘ R.unit.hom) ≫ (λ_ _).hom
    simp) (by
    intro s a b p
    change (λ_ _).hom ≫ R.split p =
      (((λ_ (𝟙_ C)).inv ⊗ₘ R.split p) ≫ tensorμ _ _ _ _) ≫ ((λ_ _).hom ⊗ₘ (λ_ _).hom)
    rw [← leftUnitor_naturality, tensor_left_unitality, tensorHom_def' _ (R.split p), assoc, assoc])

def tensorRightMap (f : R ⟶ S) (T : SubsetDiagram I C) : R.product T ⟶ S.product T where
  app s := f.app s ▷ T.obj s
  unit := by
    change f.app ∅ ▷ T.obj ∅ ≫ (S.unit.hom ⊗ₘ T.unit.hom) ≫ (λ_ _).hom =
      (R.unit.hom ⊗ₘ T.unit.hom) ≫ (λ_ _).hom
    rw [whiskerRight_comp_tensorHom_assoc, f.unit]
  split := by
    intro s a b p
    rw [product_split, product_split, whiskerRight_comp_tensorHom_assoc,
      f.split, ← tensorHom_comp_whiskerRight_assoc, tensorμ_natural_left, assoc]

end SubsetDiagram

namespace TensorInterval

variable {I : Type} [Finite I] {A : TensorInterval C} {W : MorphismProperty C}
    (B : IndexedTensor (fun _ : I => A.obj))

def includeEndpoint (i : Bool) : (IndexedTensor.tensorUnit I C).diagram ⟶ B.diagram :=
  (IndexedTensor.tensorUnit I C).map B (fun _ => A.pt i)

def retractEndpoint : B.diagram ⟶ (IndexedTensor.tensorUnit I C).diagram :=
  B.map (IndexedTensor.tensorUnit I C) (fun _ => A.drop)

lemma includeEndpoint_retractEndpoint (i : Bool) :
    includeEndpoint B i ≫ retractEndpoint B = 𝟙 _ := by
  simp [includeEndpoint, retractEndpoint, IndexedTensor.map_comp, A.fac, IndexedTensor.map_id]

def tensorEndpoint (i : Bool) (s : Set I) (X : C) : X ⟶ B.diagram.obj s ⊗ X :=
  (λ_ _).inv ≫ (includeEndpoint B i).app s ▷ X

lemma tensorEndpoint_singleton (i : Bool) (j : I) (X : C) :
    tensorEndpoint B i {j} X ≫ (B.singletonIso j).hom ▷ X = A.endpoint i X := by
  rw [tensorEndpoint, includeEndpoint, assoc, ← comp_whiskerRight,
      IndexedTensor.map_app_singletonIso]
  change (λ_ X).inv ≫ (𝟙 _ ≫ _) ▷ X = _
  rw [id_comp]
  rfl

lemma tensorEndpoint_split (i : Bool) {s a b : Set I} (p : ProperSplit s a b) (X : C) :
    tensorEndpoint B i s X ≫ B.diagram.split p ▷ X ≫ (α_ _ _ _).hom =
      tensorEndpoint B i b X ≫ tensorEndpoint B i a _ := by
  rw [tensorEndpoint, tensorEndpoint, tensorEndpoint, assoc, ← comp_whiskerRight_assoc,
      (includeEndpoint B i).split]
  change (λ_ X).inv ≫
    ((λ_ _).inv ≫ ((includeEndpoint B i).app a ⊗ₘ (includeEndpoint B i).app b)) ▷ X ≫
    (α_ _ _ _).hom = _
  rw [tensorHom_def']
  monoidal

lemma tensorEndpoint_liftingHomotopy (ea : MatchingLiftingCriterion A W) (s : Set I) (hs : s.Nonempty) (X : C) :
    LiftingHomotopy A W (fun i => tensorEndpoint B i s X) := by
  induction s using (wellFounded_lt (α := Set I)).induction generalizing X with
  | h s ih =>
    rcases s.subsingleton_or_nontrivial with sub | nt
    · obtain ⟨j, rfl⟩ := (show ∃ j, s = {j} from
        hs.elim fun j hj => ⟨j, sub.eq_singleton_of_mem hj⟩)
      apply LiftingHomotopy.cancel ((B.singletonIso j).hom ▷ X)
      simpa only [tensorEndpoint_singleton] using ea.liftingHomotopy X
    · obtain ⟨a, b, p⟩ := ProperSplit.exists_of_nontrivial nt
      have := B.strong.split p
      apply LiftingHomotopy.cancel (B.diagram.split p ▷ X ≫ (α_ _ _ _).hom)
      simp only [tensorEndpoint_split]
      exact LiftingHomotopy.comp ea (ih _ p.right_ssub p.right X) (ih _ p.left_ssub p.left _)

def includeEndpointMap (R : SubsetDiagram I C) (i : Bool) :
    R ⟶ B.diagram.product R :=
  R.tensorUnitIso.inv ≫ SubsetDiagram.tensorRightMap (includeEndpoint B i) R

def retractEndpointMap (R : SubsetDiagram I C) :
    B.diagram.product R ⟶ R :=
  SubsetDiagram.tensorRightMap (retractEndpoint B) R ≫ R.tensorUnitIso.hom

lemma includeEndpointMap_retractEndpointMap (R : SubsetDiagram I C) (i : Bool) :
    includeEndpointMap B R i ≫ retractEndpointMap B R = 𝟙 _ := by
  have k :
      SubsetDiagram.tensorRightMap (includeEndpoint B i) R ≫ SubsetDiagram.tensorRightMap
        (retractEndpoint B) R = 𝟙 _ := by
    apply SubsetDiagram.hom_app_ext
    intro s
    change (includeEndpoint B i).app s ▷ _ ≫ (retractEndpoint B).app s ▷ _ = 𝟙 _
    rw [← comp_whiskerRight, ← SubsetDiagram.comp_app, includeEndpoint_retractEndpoint,
        SubsetDiagram.id_app, id_whiskerRight]
  rw [includeEndpointMap, retractEndpointMap, assoc, ← assoc (SubsetDiagram.tensorRightMap _ _), k,
      id_comp, Iso.inv_hom_id]

lemma includeEndpointMap_liftingHomotopy (ea : MatchingLiftingCriterion A W) (R : SubsetDiagram I C)
    (s : Set I) (hs : s.Nonempty) :
    LiftingHomotopy A W (fun i => (includeEndpointMap B R i).app s) :=
  tensorEndpoint_liftingHomotopy B ea s hs _

variable [HasLimitsOfSize.{0, 0} C]

lemma MatchingLiftingCriterion.app (ea : MatchingLiftingCriterion A W)
    {R S : SubsetDiagram I C} (f : R ⟶ S)
    (gaps : ∀ s, W (f.relMatching s)) (s : Set I) :
    W (f.app s) := by
  obtain ⟨g, hg⟩ := SubsetDiagram.section_of_relMatching f (fun s _ => ea.split _ (gaps s))
  have sec : g.app s ≫ f.app s = 𝟙 _ := by rw [← SubsetDiagram.comp_app,hg,SubsetDiagram.id_app]
  apply ea.detect _ _ sec

  rcases Set.eq_empty_or_nonempty s with rfl | hs
  · have : IsIso (f.app ∅) := IsIso.of_isIso_fac_right f.unit
    have id : f.app ∅ ≫ g.app ∅ = 𝟙 _ := by
      rw [← cancel_mono (f.app ∅), assoc, sec, comp_id, id_comp]
    rw [id]
    exact Relation.ReflTransGen.refl
  let L := IndexedTensor.choose (fun _ : I => A.obj)
  let top (i : Bool) : R ⟶ R := cond i (f ≫ g) (𝟙 _)
  have square (i) : top i ≫ f = includeEndpointMap L R i ≫ (retractEndpointMap L R ≫ f) := by
    rw [← assoc (includeEndpointMap L R i), includeEndpointMap_retractEndpointMap]
    cases i
    · rfl
    · change (f ≫ g) ≫ f = _
      rw [assoc, hg, comp_id, id_comp]
  obtain ⟨h, top_eq, _⟩ := SubsetDiagram.lift_of_matching f (includeEndpointMap L R) top _ square
    (fun t ht => (includeEndpointMap_liftingHomotopy L ea R t ht).fill _ (gaps t) _)
  have e := (includeEndpointMap_liftingHomotopy L ea R s hs).homotopyChain.post (h.app s)
  change A.HomotopyChain ((includeEndpointMap L R false ≫ h).app s)
    ((includeEndpointMap L R true ≫ h).app s) at e
  rw [top_eq, top_eq] at e
  exact e

theorem MatchingLiftingCriterion.detectsTrivialFib (ea : MatchingLiftingCriterion A W) : DetectsFromMatching W := by
  intro I _ R S f h
  exact ea.app f h _

end TensorInterval

end

end OAI.CategoryTheory.DG
