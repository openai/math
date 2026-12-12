import Mathlib.Basic.Finite.Sum
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.Data.Set.Card
import OAI.CategoryTheory.DG.PointedIteration
import OAI.CategoryTheory.DG.SubsetDiagram

/-!
The relative matching map of a subset diagram is the comparison with a pullback of matching objects.
Sequential colimits preserve this comparison under finite limit hypotheses.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Limits MonoidalCategory
universe v u

variable {I : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C]
variable {x a b : Set I}

namespace SubsetDiagram

variable {R S : SubsetDiagram I C}

def SegalBelow [Relative C] (R : SubsetDiagram I C) (p : ℕ → Prop) : Prop :=
  ∀ ⦃x : Set I⦄, p x.ncard → ∀ ⦃a b⦄ (q : ProperSplit x a b), WeakEq (R.split q)

def AcyclicMatchingBelow [HasLimitsOfSize.{0, 0} C] [HasCofFactorization C] (R : SubsetDiagram I C)
    (p : ℕ → Prop) :
    Prop :=
  ∀ ⦃x : Set I⦄, p x.ncard → x.Nontrivial → trivialFib C (R.toMatching x)

def pointwiseCof (I : Type) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [HasCofFactorization C] : MorphismProperty (SubsetDiagram I C) :=
  fun _ _ f => ∀ x, cof C (f.app x)

def matchingTrivialFib (I : Type) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [HasLimitsOfSize.{0, 0} C] [HasCofFactorization C] :
      MorphismProperty (SubsetDiagram I C) :=
  fun _ _ f => ∀ x, trivialFib C (f.relMatching x)

abbrev Hom.matchingTrivialFib [HasLimitsOfSize.{0, 0} C] [HasCofFactorization C] (f : R ⟶ S) :
    Prop :=
  SubsetDiagram.matchingTrivialFib I C f

end SubsetDiagram

def properPieces (x : Set I) : Set (Set I) := {y | y ⊂ x ∧ y.Nonempty}

lemma ProperSplit.left_mem (q : ProperSplit x a b) : a ∈ properPieces x := ⟨q.left_ssub, q.left⟩

lemma ProperSplit.right_mem (q : ProperSplit x a b) : b ∈ properPieces x := ⟨q.right_ssub, q.right⟩

lemma properPieces.trans (h : a ∈ properPieces x) : properPieces a ⊆ properPieces x :=
  fun _ hy => ⟨hy.1.trans h.1, hy.2⟩

lemma properPieces.lt_ncard [Finite I] (h : a ∈ properPieces x) : a.ncard < x.ncard :=
  Set.ncard_lt_ncard h.1 (Set.toFinite _)

lemma ProperSplit.nontrivial (q : ProperSplit x a b) : x.Nontrivial := by
  obtain ⟨i, hi⟩ := q.left
  obtain ⟨j, hj⟩ := q.right
  exact ⟨i, q.left_sub hi, j, q.right_sub hj, fun e =>
    Set.disjoint_left.mp q.disj hi (e.symm ▸ hj)⟩

lemma ProperSplit.exists_of_nontrivial (h : x.Nontrivial) : ∃ a b, ProperSplit x a b := by
  obtain ⟨i, hi, j, hj, hij⟩ := h
  refine ⟨{i}, x \ {i}, ⟨⟨disjoint_sdiff_self_right, ?_⟩, ⟨i, rfl⟩, j, hj, ?_⟩⟩
  · exact Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hi)
  · exact Ne.symm hij

namespace SubsetDiagram

structure LocalMap (R S : SubsetDiagram I C) (d : Set (Set I)) where
  app (x : Set I) (hx : x ∈ d) : R.obj x ⟶ S.obj x
  split {x a b : Set I} (q : ProperSplit x a b) hx ha hb :
    app x hx ≫ S.split q = R.split q ≫ (app a ha ⊗ₘ app b hb)

attribute [reassoc] LocalMap.split

variable {R S : SubsetDiagram I C}

lemma hom_app_ext {f g : R ⟶ S} (h : ∀ x, f.app x = g.app x) : f = g :=
  Hom.ext (funext h)

namespace LocalMap
variable {d e : Set (Set I)}

def restrict (f : LocalMap R S d) (h : e ⊆ d) : LocalMap R S e where
  app x hx := f.app x (h hx)
  split _ _ _ _ := f.split _ _ _ _

variable [HasLimitsOfSize.{0, 0} C]

def matching (f : LocalMap R S (properPieces x)) : R.matching x ⟶ S.matching x :=
  S.lift {
    val := fun p => R.leg p ≫ (f.app _ p.left_mem ⊗ₘ f.app _ p.right_mem)
    flip := by
      intro a b p
      rw [R.leg_flip p, assoc, assoc, BraidedCategory.braiding_naturality]
    coassoc := by
      intro a b c ab bc p q r s
      have hb := properPieces.trans p.left_mem r.right_mem
      rw [assoc, assoc, tensorHom_comp_whiskerRight_assoc,
        tensorHom_comp_whiskerLeft, f.split r _ q.left_mem hb, f.split s _ hb p.right_mem,
        ← whiskerRight_comp_tensorHom_assoc, associator_naturality,
        R.leg_assoc_assoc p q r s, whiskerLeft_comp_tensorHom]
  }

@[reassoc]
lemma matching_leg (f : LocalMap R S (properPieces x)) (q : ProperSplit x a b) :
    f.matching ≫ S.leg q =
      R.leg q ≫ (f.app a q.left_mem ⊗ₘ f.app b q.right_mem) := by
  rw [LocalMap.matching, lift_leg]

variable [Finite I]

/-- Extend piece-by-piece on any set of blocks closed under proper parts. -/
lemma fill (d : Set (Set I)) (down : ∀ x ∈ d, properPieces x ⊆ d)
    (req : ∀ x : Set I, (R.obj x ⟶ S.obj x) → Prop)
    (step : ∀ (x) (_ : x ∈ d) (f : LocalMap R S (properPieces x)),
      (∀ y hy, req y (f.app y hy)) →
      ∃ g, req x g ∧ g ≫ S.toMatching x = R.toMatching x ≫ f.matching) :
    ∃ f : LocalMap R S d, ∀ x hx, req x (f.app x hx) := by
  classical
  induction d using (wellFounded_lt (α := Set (Set I))).induction with
  | h d ih =>
    rcases Set.eq_empty_or_nonempty d with rfl | hne
    · exact ⟨⟨fun _ h => h.elim, fun _ h => h.elim⟩, fun _ h => h.elim⟩
    obtain ⟨x, hx, hmax⟩ := d.toFinite.exists_maximal hne
    let s := d \ {x}
    have lt : s < d := Set.sdiff_singleton_ssubset.mpr hx
    have down' (z) (hz : z ∈ d) : properPieces z ⊆ s := by
      intro y hy
      refine ⟨down _ hz hy, ?_⟩
      rintro (rfl : y = x)
      exact hy.1.2 (hmax hz hy.1.1)
    obtain ⟨f, hf⟩ := ih s lt (fun z hz => down' z hz.1)
      (fun z hz => step z hz.1)
    obtain ⟨g, hg, hg'⟩ := step x hx (f.restrict (down' x hx))
      (fun y hy => hf y (down' _ hx hy))

    let app (y) (hy : y ∈ d) : R.obj y ⟶ S.obj y :=
      if e : y = x then e ▸ g else f.app y ⟨hy, e⟩
    have app_x : app x hx = g := dite_eq_left rfl
    have app_s (y) (hy : y ∈ s) : app y hy.1 = f.app y hy :=
      dite_eq_right hy.2
    refine ⟨⟨app, ?_⟩, ?_⟩
    · intro z a b q hz ha hb
      rw [app_s a (down' z hz q.left_mem), app_s b (down' z hz q.right_mem)]
      by_cases e : z = x
      · subst z
        rw [app_x, ← S.toMatching_leg q, ← assoc, hg', assoc, matching_leg, toMatching_leg_assoc]
        rfl
      · erw [app_s z ⟨hz, e⟩, f.split q _ (down' z hz q.left_mem) (down' z hz q.right_mem)]
    · intro y hy
      change req y (app y hy)
      by_cases e : y = x
      · subst y
        rwa [app_x]
      · rw [app_s y ⟨hy, e⟩]
        apply hf

end LocalMap

variable [HasLimitsOfSize.{0, 0} C]

lemma Hom.isIso_matching (f : R ⟶ S)
    (h : ∀ y ∈ properPieces x, IsIso (f.app y)) : IsIso (f.matching x) := by
  let app (y) (hy : y ∈ properPieces x) : S.obj y ⟶ R.obj y := by
    have := h y hy
    exact inv (f.app y)
  let g : LocalMap S R (properPieces x) := {
    app := app
    split := by
      intro z a b q hz ha hb
      have := h z hz
      have := h a ha
      have := h b hb
      simp only [app]
      rw [← cancel_epi (f.app z), IsIso.hom_inv_id_assoc, f.split_assoc q,
        tensorHom_comp_tensorHom]
      simp
  }
  refine ⟨g.matching, ?_, ?_⟩
  · apply R.hom_ext
    intro a b q
    have := h a q.left_mem
    have := h b q.right_mem
    rw [assoc, g.matching_leg, f.matching_leg_assoc, tensorHom_comp_tensorHom]
    simp [g, app]
  · apply S.hom_ext
    intro a b q
    have := h a q.left_mem
    have := h b q.right_mem
    rw [assoc, f.matching_leg, g.matching_leg_assoc, tensorHom_comp_tensorHom]
    simp [g, app]

set_option backward.isDefEq.respectTransparency false

section gauge
variable (x : Set I) {f g h : Arrow (SubsetDiagram I C)}

def gapArrowMap (t : f ⟶ g) :
    pullback (f.hom.matching x) (f.right.toMatching x) ⟶
      pullback (g.hom.matching x) (g.right.toMatching x) :=
  pullback.map _ _ _ _ (t.left.matching x) (t.right.app x)
    (t.right.matching x) (by rw [← comp_matching, ← comp_matching, t.w])
    (t.right.toMatching_naturality x)

@[reassoc]
lemma gapArrowMap_fst (t : f ⟶ g) :
    gapArrowMap x t ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ t.left.matching x := by
  simp [gapArrowMap]

@[reassoc]
lemma gapArrowMap_snd (t : f ⟶ g) :
    gapArrowMap x t ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ t.right.app x := by
  simp [gapArrowMap]

lemma gapArrowMap_id (f : Arrow (SubsetDiagram I C)) :
    gapArrowMap x (𝟙 f) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [gapArrowMap_fst, gapArrowMap_snd]

lemma gapArrowMap_comp (t : f ⟶ g) (u : g ⟶ h) :
    gapArrowMap x (t ≫ u) = gapArrowMap x t ≫ gapArrowMap x u := by
  apply pullback.hom_ext
  · simp [gapArrowMap_fst, gapArrowMap_fst_assoc]
  · simp [gapArrowMap_snd, gapArrowMap_snd_assoc]

@[reassoc]
lemma gapArrowMap_w (t : f ⟶ g) :
    t.left.app x ≫ g.hom.relMatching x = f.hom.relMatching x ≫ gapArrowMap x t := by
  apply pullback.hom_ext
  · simp [gapArrowMap_fst, t.left.toMatching_naturality]
  · simp [gapArrowMap_snd]
    rw [← comp_app, ← comp_app, t.w]

lemma gapArrowMap_iso (t : f ⟶ g)
    (left : IsIso (t.left.matching x))
    (right : IsIso (t.right.matching x))
    (app : IsIso (t.right.app x)) :
    IsIso (gapArrowMap x t) := by
  unfold gapArrowMap
  apply pullback.map_isIso

/-- Functorial gap map. -/
def gapArrow : Arrow (SubsetDiagram I C) ⥤ Arrow C where
  obj f := Arrow.mk (f.hom.relMatching x)
  map t := Arrow.homMk (t.left.app x) (gapArrowMap x t) (gapArrowMap_w x t)
  map_id := by
    intro f
    ext
    · rfl
    · exact gapArrowMap_id x f
  map_comp := by
    intro f g h t u
    ext
    · rfl
    · exact gapArrowMap_comp x t u

end gauge

variable [HasCofFactorization C]

instance : (matchingTrivialFib I C).IsStableUnderRetracts where
  of_retract {X Y Z W f g} h hg x := by
    have h' : RetractArrow (f.relMatching x) (g.relMatching x) :=
      Retract.map h (gapArrow x)
    exact MorphismProperty.of_retract h' (hg x)

lemma trivialFib_base (D : Type u) [Category.{v} D] [HasCofFactorization D] :
    (trivialFib D).IsStableUnderBaseChange := by
  rw [← MorphismProperty.rlp_eq_of_wfs (cof D) (trivialFib D)]
  infer_instance

lemma trivialFib_mul (D : Type u) [Category.{v} D] [HasCofFactorization D] :
    (trivialFib D).IsMultiplicative := by
  rw [← MorphismProperty.rlp_eq_of_wfs (cof D) (trivialFib D)]
  infer_instance

attribute [local instance] trivialFib_base trivialFib_mul

lemma matchingTrivialFib_trivialFib_app [Finite I] [MatchingAcyclicity C] {f : R ⟶ S}
    (h : matchingTrivialFib I C f) (x : Set I) :
    trivialFib C (f.app x) := by
  rw [← f.relMatching_snd]
  exact (trivialFib C).comp_mem _ _ (h x) (MorphismProperty.pullback_snd _ _
    (MatchingAcyclicity.trivialFib_matching f x fun y _ _ => h y))

lemma pointwiseCof_matchingTrivialFib [Finite I] {A B X Y : SubsetDiagram I C} {i : A ⟶ B}
    {p : X ⟶ Y}
    (hi : pointwiseCof I C i) (hp : matchingTrivialFib I C p) :
    HasLiftingProperty i p where
  sq_hasLift {f g} sq := by
    let req (x) (l : B.obj x ⟶ X.obj x) :=
      i.app x ≫ l = f.app x ∧ l ≫ p.app x = g.app x
    have make : ∃ l : LocalMap B X Set.univ, ∀ x hx, req x (l.app x hx) := by
      apply LocalMap.fill _ (fun _ _ => Set.subset_univ _) req
      intro x _ l hl
      have lower_left : i.matching x ≫ l.matching = f.matching x := by
        apply X.hom_ext
        intro a b q
        rw [assoc, l.matching_leg, i.matching_leg_assoc, tensorHom_comp_tensorHom,
          (hl _ _).1, (hl _ _).1, f.matching_leg]
      have lower_right : l.matching ≫ p.matching x = g.matching x := by
        apply Y.hom_ext
        intro a b q
        rw [assoc, p.matching_leg, l.matching_leg_assoc, tensorHom_comp_tensorHom,
          (hl _ _).2, (hl _ _).2, g.matching_leg]
      let glue : B.obj x ⟶ pullback (p.matching x) (Y.toMatching x) :=
        pullback.lift (B.toMatching x ≫ l.matching) (g.app x) (by
          rw [assoc, lower_right, g.toMatching_naturality])
      have sq' : CommSq (f.app x) (i.app x) (p.relMatching x) glue := by
        constructor
        unfold glue
        apply pullback.hom_ext
        · rw [assoc, assoc, pullback.lift_fst, Hom.relMatching_fst,
            ← i.toMatching_naturality_assoc, lower_left, f.toMatching_naturality]

        · rw [assoc, assoc, pullback.lift_snd, Hom.relMatching_snd,
            ← comp_app, ← comp_app, sq.w]
      have : HasLiftingProperty (i.app x) (p.relMatching x) := (hi x) _ (hp x)
      refine ⟨sq'.lift, ⟨sq'.fac_left, ?_⟩, ?_⟩
      · rw [← p.relMatching_snd, ← assoc, sq'.fac_right]
        exact pullback.lift_snd ..
      · rw [← p.relMatching_fst, ← assoc, sq'.fac_right]
        exact pullback.lift_fst ..
    obtain ⟨l, hl⟩ := make
    let L : B ⟶ X := {
      app := fun x => l.app x (Set.mem_univ x)
      unit := by rw [← p.unit, ← assoc, (hl _ _).2, g.unit]
      split := fun _ => l.split _ _ _ _
    }
    refine ⟨⟨⟨L, ?_, ?_⟩⟩⟩
    · apply hom_app_ext
      intro x
      exact (hl _ _).1
    · apply hom_app_ext
      intro x
      exact (hl _ _).2

end SubsetDiagram

end

end OAI.CategoryTheory.DG

/-! ## Finite data of matching objects and sequential continuity -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

namespace SubsetDiagram

variable {I : Type}

section
variable [Finite I]

instance (x : Set I) : Finite (Two x) :=
  Finite.of_injective (fun t => (t.a, t.b)) (by
    rintro ⟨⟩ ⟨⟩ h
    cases h
    rfl)

instance (x : Set I) : Finite (Triple x) :=
  Finite.of_injective (fun t => (t.a, t.b, t.c, t.ab, t.bc)) (by
    rintro ⟨⟩ ⟨⟩ h
    cases h
    rfl)

private abbrev Ix (x : Set I) := WalkingMulticospan (shape x)

private theorem fin_obj (x : Set I) : Finite (Ix x) :=
  Finite.of_surjective
    (Sum.elim (@WalkingMulticospan.left (shape x)) (@WalkingMulticospan.right (shape x)) :
        Two x ⊕ (Two x ⊕ Triple x) → Ix x)
    (by
      rintro (u|u)
      · exact ⟨Sum.inl u, rfl⟩
      · exact ⟨Sum.inr u, rfl⟩)

private theorem fin_hom (x : Set I) (i j : Ix x) : Finite (i ⟶ j) := by
  have : Finite (Σ i j : Ix x, (i ⟶ j)) := by
    have := fin_obj x
    apply Finite.of_surjective
      (Sum.elim (fun i => ⟨i, i, 𝟙 i⟩) (Sum.elim
        (fun r : Two x ⊕ Triple x => ⟨_, _, WalkingMulticospan.Hom.fst r⟩)
        (fun r : Two x ⊕ Triple x => ⟨_, _, WalkingMulticospan.Hom.snd r⟩)))
    rintro ⟨i,j,a|b|c⟩
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr (.inl _), rfl⟩
    · exact ⟨.inr (.inr _), rfl⟩
  exact Finite.of_injective
    (fun f => (⟨i, j, f⟩ : Σ i j : Ix x, i ⟶ j)) (by intro f g h; simpa using h)

@[reducible] def index_small (x : Set I) : FinCategory (WalkingMulticospan (shape x)) where
  fintypeObj := @Fintype.ofFinite _ (fin_obj x)
  fintypeHom i j := @Fintype.ofFinite _ (fin_hom x i j)

end

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {R S : SubsetDiagram I C}

def Hom.index (f : R ⟶ S) (x : Set I) :
    (R.index x).multicospan ⟶ (S.index x).multicospan where
  app
    | .left t => f.app t.a ⊗ₘ f.app t.b
    | .right (.inl t) => f.app t.b ⊗ₘ f.app t.a
    | .right (.inr t) => f.app t.a ⊗ₘ f.app t.b ⊗ₘ f.app t.c
  naturality := by
    intro m n g
    cases g with
    | id => simp
    | fst t =>
      rcases t with t|t
      · exact (id_comp _).trans (comp_id _).symm
      change (R.split t.r ▷ _ ≫ (α_ _ _ _).hom) ≫
        (f.app _ ⊗ₘ f.app _ ⊗ₘ f.app _) =
        (f.app _ ⊗ₘ f.app _) ≫ (S.split t.r ▷ _ ≫ (α_ _ _ _).hom)
      rw [assoc, ← associator_naturality, tensorHom_comp_whiskerRight_assoc,
        f.split, ← whiskerRight_comp_tensorHom_assoc]
    | snd t =>
      rcases t with t|t
      · exact (BraidedCategory.braiding_naturality (f.app _) (f.app _)).symm
      change (_ ◁ R.split t.s) ≫ (f.app _ ⊗ₘ f.app _ ⊗ₘ f.app _) =
        (f.app _ ⊗ₘ f.app _) ≫ (_ ◁ S.split t.s)
      rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, f.split]

def indexFunctor (x : Set I) :
    SubsetDiagram I C ⥤ WalkingMulticospan (shape x) ⥤ C where
  obj R := (R.index x).multicospan
  map f := f.index x
  map_id R := by
    ext (t|t)
    · change (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _; simp
    · rcases t with t|t
      · change (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _; simp
      · change (𝟙 _ ⊗ₘ 𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _
        simp
  map_comp f g := by
    ext (t|t)
    · exact (tensorHom_comp_tensorHom _ _ _ _).symm
    · rcases t with t|t
      · exact (tensorHom_comp_tensorHom _ _ _ _).symm
      · dsimp [Hom.index]
        rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]

variable [HasLimitsOfSize.{0, 0} C]

theorem Hom.matching_eq (f : R ⟶ S) (x : Set I) :
    f.matching x = lim.map (f.index x) := by
  apply S.hom_ext
  intro a b p
  rw [f.matching_leg]
  exact (limMap_π (f.index x) (.left ⟨a, b, p⟩)).symm

theorem matchingFunctor_eq (x : Set I) :
    matchingFunctor (C := C) x = indexFunctor x ⋙ lim :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro _ _ f
    simp [Hom.matching_eq, indexFunctor])

end SubsetDiagram

theorem preservesFiniteLimits_seqColim
    (C : Type u) [Category.{v} C] [HasColimitsOfShape ℕ C]
    [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
    (J : Type) [SmallCategory J] [FinCategory J] [HasLimitsOfShape J C] :
    PreservesColimitsOfShape ℕ (lim : (J ⥤ C) ⥤ C) where
  preservesColimit {F} := by
    refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F) ?_
    refine IsColimit.ofIsoColimit (colimit.isColimit _) (Cocone.ext
      (colim.mapIso (limitFlipIsoCompLim F).symm ≪≫ colimitLimitIso F.flip) ?_)
    intro n
    apply limit.hom_ext (F := colimit F.flip.flip)
    intro j
    change (colimit.ι (F ⋙ lim) n ≫ colimMap (limitFlipIsoCompLim F).inv ≫
      (colimitLimitIso F.flip).hom) ≫ limit.π _ j =
      limMap (colimit.ι F.flip.flip n) ≫ limit.π _ j
    rw [assoc, assoc, ι_colimMap_assoc, ι_colimitLimitIso_limit_π, limMap_π]
    simp [comp_evaluation]
    rfl

lemma preservesSeqColimits_prod {A C D : Type*} [Category* A] [Category* C] [Category* D]
    (F : A ⥤ C) (G : A ⥤ D)
    [PreservesColimitsOfShape ℕ F] [PreservesColimitsOfShape ℕ G] :
    PreservesColimitsOfShape ℕ (F.prod' G) where
  preservesColimit := by
    refine ⟨fun {c} hc => ?_⟩
    let h := isColimitOfPreserves F hc
    let k := isColimitOfPreserves G hc
    let p := CategoryTheory.Prod.fst C D
    let q := CategoryTheory.Prod.snd C D
    exact ⟨{
      desc := fun s => ⟨h.desc (p.mapCocone s), k.desc (q.mapCocone s)⟩
      fac := fun s j => by
        ext
        · exact h.fac (p.mapCocone s) j
        · exact k.fac (q.mapCocone s) j
      uniq := fun s f hf => by
        ext
        · exact h.uniq (p.mapCocone s) f.1 (fun j => congrArg (fun a => a.1) (hf j))
        · exact k.uniq (q.mapCocone s) f.2 (fun j => congrArg (fun a => a.2) (hf j))
    }⟩

attribute [local instance] preservesSeqColimits_prod

namespace SubsetDiagram
open MonoidalCategory
variable {I : Type} [Finite I]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [HasLimitsOfSize.{0, 0} C] [HasColimitsOfShape ℕ C]
  [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (tensor C)]
  [∀ x, PreservesColimitsOfShape ℕ (ev (C := C) (I := I) x)]

theorem seq_matching (x : Set I) :
    PreservesColimitsOfShape ℕ (matchingFunctor (C := C) x) := by
  let := index_small x
  have := preservesFiniteLimits_seqColim C (WalkingMulticospan (shape x))
  have : PreservesColimitsOfShape ℕ (indexFunctor (C := C) x) := by
    apply preservesColimitsOfShape_of_evaluation
    rintro (t|t)
    · change PreservesColimitsOfShape ℕ ((ev t.a).prod' (ev t.b) ⋙ tensor C)
      infer_instance
    rcases t with t|t
    · change PreservesColimitsOfShape ℕ ((ev t.b).prod' (ev t.a) ⋙ tensor C)
      infer_instance
    change PreservesColimitsOfShape ℕ
      ((ev t.a).prod' ((ev t.b).prod' (ev t.c) ⋙ tensor C) ⋙ tensor C)
    infer_instance
  rw [matchingFunctor_eq]
  infer_instance

private def gapArrowSpan (x : Set I) :
    Arrow (SubsetDiagram I C) ⥤ WalkingCospan ⥤ C where
  obj f := cospan (f.hom.matching x) (f.right.toMatching x)
  map t := cospanHomMk (t.right.matching x) (t.left.matching x) (t.right.app x)
    (by simp only [cospan_map_inl, ← comp_matching, t.w])
    (t.right.toMatching_naturality x)
  map_id f := by
    ext k
    rcases k with _|(_|_) <;> simp
  map_comp t u := by
    ext k
    rcases k with _|(_|_) <;> simp

omit [Finite I] [HasColimitsOfShape ℕ C] [PreservesFiniteLimits (colim (J := ℕ) (C := C))]
  [PreservesColimitsOfShape ℕ (tensor C)]
  [∀ x, PreservesColimitsOfShape ℕ (ev (C := C) (I := I) x)] in
private theorem right_gapArrow (x : Set I) :
    gapArrow (C := C) x ⋙ Arrow.rightFunc = gapArrowSpan x ⋙ lim :=
  CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro f g t
    simp only [eqToHom_refl, id_comp, comp_id]
    change gapArrowMap x t = limMap ((gapArrowSpan x).map t)
    apply pullback.hom_ext
    · rw [gapArrowMap_fst]
      exact (limMap_π ((gapArrowSpan x).map t) WalkingCospan.left).symm
    · rw [gapArrowMap_snd]
      exact (limMap_π ((gapArrowSpan x).map t) WalkingCospan.right).symm)

variable [HasColimitsOfShape ℕ (SubsetDiagram I C)]

theorem seq_gapArrow (x : Set I) :
    PreservesColimitsOfShape ℕ (gapArrow (C := C) x) := by
  have := seq_matching (C := C) x
  have : PreservesColimitsOfShape ℕ (gapArrowSpan (C := C) x) := by
    apply preservesColimitsOfShape_of_evaluation
    rintro (_|(_|_))
    · change PreservesColimitsOfShape ℕ (Arrow.rightFunc ⋙ matchingFunctor (C := C) x)
      infer_instance
    · change PreservesColimitsOfShape ℕ (Arrow.leftFunc ⋙ matchingFunctor (C := C) x)
      infer_instance
    · change PreservesColimitsOfShape ℕ (Arrow.rightFunc ⋙ ev (C := C) x)
      infer_instance
  have : PreservesColimitsOfShape ℕ (gapArrow (C := C) x ⋙ Arrow.leftFunc) := by
    change PreservesColimitsOfShape ℕ (Arrow.leftFunc ⋙ ev (C := C) x)
    infer_instance
  have : PreservesColimitsOfShape ℕ (gapArrow (C := C) x ⋙ Arrow.rightFunc) := by
    rw [right_gapArrow]
    have := preservesFiniteLimits_seqColim C WalkingCospan
    infer_instance
  exact ⟨⟨fun hc => ⟨arrowColimit
    (isColimitOfPreserves (gapArrow x ⋙ Arrow.leftFunc) hc)
    (isColimitOfPreserves (gapArrow x ⋙ Arrow.rightFunc) hc)⟩⟩⟩

variable [HasCofFactorization C]

theorem seqClosed_matchingTrivialFib :
    SeqColimitClosed (fun f : Arrow (SubsetDiagram I C) => matchingTrivialFib I C f.hom) := by
  intro _ _ hc h x
  have := seq_gapArrow (C := C) x
  exact seqColimitClosed_arrow (trivialFib C) (isColimitOfPreserves (gapArrow x) hc)
    (fun n => h n x)

omit [HasColimitsOfShape ℕ (SubsetDiagram I C)] in
theorem seqClosed_acyclicMatching (p : ℕ → Prop) :
    SeqColimitClosed (fun R : SubsetDiagram I C => R.AcyclicMatchingBelow p) := by
  intro X c hc h x px nx
  have := seq_matching (C := C) x
  exact MorphismProperty.IsStableUnderColimitsOfShape.condition _ _ _ _
    (isColimitOfPreserves (ev x) hc)
    (isColimitOfPreserves (matchingFunctor x) hc)
    ⟨fun n => (X.obj n).toMatching x,
      fun _ _ f => ((X.map f).toMatching_naturality x).symm⟩
    (fun n => h n px nx) _ (fun n => ((c.ι.app n).toMatching_naturality x).symm)

end SubsetDiagram

end

end OAI.CategoryTheory.DG
