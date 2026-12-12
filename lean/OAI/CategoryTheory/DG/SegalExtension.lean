import OAI.CategoryTheory.DG.ActiveFactorization
import OAI.CategoryTheory.DG.SplitCofibrations
import OAI.CategoryTheory.DG.TensorCocones
import OAI.CategoryTheory.DG.UniqueNullary

/-!
A comparison of incoming active arrows across cuts ensures that derived left extension preserves the
Segal condition.
-/

/-! ## Segal preservation criterion -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open MonoidalCategory SplitDiagram

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [HasProjections J] [HasProjections K] {F : J ⥤ K}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A family of cuts indexed by I. -/
structure DiagramCuts (u l r : I ⥤ ActiveCat J) where
  fst i : (u.obj i).underlying ⟶ (l.obj i).underlying
  snd i : (u.obj i).underlying ⟶ (r.obj i).underlying
  cuts i : Cuts (fst i) (snd i)
  fst_nat {i j} (f : i ⟶ j) : (u.map f).underlying ≫ fst j = fst i ≫ (l.map f).underlying
  snd_nat {i j} (f : i ⟶ j) : (u.map f).underlying ≫ snd j = snd i ≫ (r.map f).underlying

namespace DiagramCuts

variable {u l r : I ⥤ ActiveCat J} (d : DiagramCuts u l r)

def split (X : SplitDiagram J C) :
    u ⋙ X.activeCat ⟶ (l ⋙ X.activeCat) ⊗ (r ⋙ X.activeCat) where
  app i := X.split (d.cuts i)
  naturality _ _ f := X.natural _ _ (u.map f).active _ _ (d.fst_nat f) (d.snd_nat f)

variable [Relative C]

lemma weakEq {X : SplitDiagram J C} (hx : X.Segal) : WeakEq (d.split X) := fun i => hx (d.cuts i)

variable [RelativeTensor C]

@[reassoc]
lemma square {X Y : SplitDiagram J C} (f : DerivedHom X Y) :
    res u (derivedForget f) ≫ ho (d.split Y) =
      ho (d.split X) ≫ DerivedHom.tensor (res l (derivedForget f)) (res r (derivedForget f)) := by
  let t : HoAction (fun Z : SplitDiagram J C => (l ⋙ Z.activeCat) ⊗ (r ⋙ Z.activeCat)) := {
    map f := DerivedHom.tensor (res l (derivedForget f)) (res r (derivedForget f))
    id _ := by simp only [HoAction.id, DerivedHom.tensor_id]
    comp _ _ := by simp only [HoAction.comp, DerivedHom.tensor_comp] }
  exact HoAction.natural (derivedForget.trans (res u)) t (fun Z => ho (d.split Z)) (by
    intro _ _ g
    dsimp only [HoAction.trans_apply, t]
    rw [derivedForget_ho, res_ho, res_ho, res_ho, DerivedHom.tensor_ho, ← ho_comp, ← ho_comp]
    congr 1
    ext i
    exact g.split (d.cuts i)) f

end DiagramCuts

namespace PreservesCuts

abbrev Incoming (s : PreservesCuts F) (y : K) :=
  CostructuredArrow s.activeCat (⟨y⟩ : ActiveCat K)

abbrev fromIncoming (s : PreservesCuts F) (y : K) : s.Incoming y ⥤ ActiveCat J :=
  CostructuredArrow.proj _ _

abbrev commaCocone [Relative C] (s : PreservesCuts F)
    {X : SplitDiagram J C} {Y : SplitDiagram K C} (f : DerivedHom X (s.pullObj Y)) (y : K) :
    DerivedHom (s.fromIncoming y ⋙ X.activeCat) ((Functor.const _).obj (Y.obj y)) :=
  leftAt s.activeCat (s.underlyingMap f) ⟨y⟩

variable {y a b : K} {p : y ⟶ a} {q : y ⟶ b}

/-- A family of cuts mapping into one given cut. -/
structure LiftedCut (s : PreservesCuts F) (_ : Cuts p q)
    (u : I ⥤ s.Incoming y) (l : I ⥤ s.Incoming a) (r : I ⥤ s.Incoming b) extends
    DiagramCuts (u ⋙ s.fromIncoming y) (l ⋙ s.fromIncoming a) (r ⋙ s.fromIncoming b) where
  fst_comm i : (u.obj i).hom.underlying ≫ p = F.map (fst i) ≫ (l.obj i).hom.underlying
  snd_comm i : (u.obj i).hom.underlying ≫ q = F.map (snd i) ≫ (r.obj i).hom.underlying

namespace LiftedCut

variable [Relative C] [RelativeTensor C]
  {s : PreservesCuts F} {c : Cuts p q}
  {u : I ⥤ s.Incoming y} {l : I ⥤ s.Incoming a} {r : I ⥤ s.Incoming b}
  (d : s.LiftedCut c u l r)
  {X : SplitDiagram J C} {Y : SplitDiagram K C}

@[reassoc]
lemma square (f : DerivedHom X (s.pullObj Y)) :
    res u (s.commaCocone f y) ≫ hoConst _ (ho (Y.split c)) =
      ho (d.split X) ≫
        tensorCocone (res l (s.commaCocone f a)) (res r (s.commaCocone f b)) := by
  simp only [commaCocone, leftAt, underlyingMap, HoAction.comp, ← res_comp, res_ho, hoConst_ho]
  erw [assoc, tensorCocone_pre, ← d.toDiagramCuts.square_assoc]
  rw [tensorCocone_ho, ← ho_comp, ← ho_comp]
  congr 2
  ext i
  exact (Y.natural (s.cuts (d.cuts i)) c (u.obj i).hom.active
      (l.obj i).hom.active (r.obj i).hom.active (d.fst_comm i) (d.snd_comm i)).trans
    (congrArg (_ ≫ ·) (comp_id _).symm)

include d in
lemma isIso {f : DerivedHom X (s.pullObj Y)} (hx : X.Segal)
    (h : IsHocolim (res u (s.commaCocone f y)))
    (k : IsHocolim (tensorCocone (res l (s.commaCocone f a)) (res r (s.commaCocone f b)))) :
    IsIso (ho (Y.split c)) := by
  have := (d.weakEq hx).isIso
  rw [← h.post_iff, d.square]
  exact k.pre _

end LiftedCut

end PreservesCuts

namespace PreservesCuts.Incoming

variable {y : K}

abbrev mk (s : PreservesCuts F) {x : J} {g : F.obj x ⟶ y} (hg : Active g) : s.Incoming y :=
  CostructuredArrow.mk (Y := (⟨x⟩ : ActiveCat J)) ⟨g, hg⟩

variable {s : PreservesCuts F} {i j k : s.Incoming y}

abbrev src (i : s.Incoming y) : J := i.left.underlying

abbrev leg (i : s.Incoming y) : F.obj i.src ⟶ y := i.hom.underlying

lemma active (i : s.Incoming y) : Active i.leg := i.hom.active

abbrev base (f : i ⟶ j) : i.src ⟶ j.src := f.left.underlying

lemma base_id (i : s.Incoming y) : base (𝟙 i) = 𝟙 _ := rfl

lemma base_comp (f : i ⟶ j) (g : j ⟶ k) :
    base (f ≫ g) = base f ≫ base g := rfl

@[reassoc]
lemma fac (f : i ⟶ j) :
    F.map (base f) ≫ j.leg = i.leg :=
  congrArg ActiveCat.Hom.underlying (CostructuredArrow.w f)

abbrev homMk {m : i.src ⟶ j.src} (hm : Active m)
    (w : F.map m ≫ j.leg = i.leg) : i ⟶ j :=
  CostructuredArrow.homMk ⟨m, hm⟩ (ActiveCat.Hom.ext w)

lemma hom_ext {f g : i ⟶ j} (e : base f = base g) : f = g :=
  CostructuredArrow.hom_ext _ _ (ActiveCat.Hom.ext e)

end PreservesCuts.Incoming

open PreservesCuts PreservesCuts.Incoming

namespace PreservesSlots

variable {y a b : K} {p : y ⟶ a} {q : y ⟶ b}

def LiftedProjection.asIncoming {h : PreservesSlots F} {i : h.Incoming y} {hp : Projects p}
    (l : h.LiftedProjection i.active hp) : h.Incoming a :=
  Incoming.mk h.toPreservesCuts l.active

private lemma exists_mapLift {h : PreservesSlots F} {i j : h.Incoming y} {hp : Projects p}
    (f : i ⟶ j) (l : h.LiftedProjection i.active hp) (r : h.LiftedProjection j.active hp) :
    ∃ g : l.asIncoming ⟶ r.asIncoming, base f ≫ r.projection = l.projection ≫ base g := by
  obtain ⟨z, m, k, hm, hk, w⟩ := HasProjections.factor (base f ≫ r.projection)
  let l' : h.LiftedProjection i.active hp :=
    ⟨z, m, F.map k ≫ r.tail, hm, (h.active hk).comp r.active, by
      rw [← F.map_comp_assoc, w, F.map_comp, assoc, r.w, fac_assoc]⟩
  rw [Subsingleton.elim l l']
  exact ⟨homMk hk rfl, w.symm⟩

variable (h : PreservesSlots F) (hp : Projects p)

def incomingLiftedProjection (i : h.Incoming y) : h.LiftedProjection i.active hp := default

private def mapLift {i j : h.Incoming y} (f : i ⟶ j) :
    (h.incomingLiftedProjection hp i).asIncoming ⟶ (h.incomingLiftedProjection hp j).asIncoming :=
  (exists_mapLift f _ _).choose

private lemma lift_naturality {i j : h.Incoming y} (f : i ⟶ j) :
    base f ≫ (h.incomingLiftedProjection hp j).projection =
      (h.incomingLiftedProjection hp i).projection ≫ base (h.mapLift hp f) :=
  (exists_mapLift f _ _).choose_spec

def liftedProjectionIncoming : h.Incoming y ⥤ h.Incoming a where
  obj i := (h.incomingLiftedProjection hp i).asIncoming
  map f := h.mapLift hp f
  map_id i := by
    have := HasProjections.proj_epi (h.incomingLiftedProjection hp i).good
    apply Incoming.hom_ext
    rw [← cancel_epi (h.incomingLiftedProjection hp i).projection, ← h.lift_naturality, base_id,
        base_id,
      id_comp]
    exact (comp_id _).symm
  map_comp {i} _ _ f g := by
    have := HasProjections.proj_epi (h.incomingLiftedProjection hp i).good
    apply Incoming.hom_ext
    rw [← cancel_epi (h.incomingLiftedProjection hp i).projection, ← h.lift_naturality, base_comp,
        base_comp,
      assoc, h.lift_naturality hp g, ← assoc, h.lift_naturality hp f, assoc]

def projectionIncoming (i : h.Incoming y) :
    i.src ⟶ ((h.liftedProjectionIncoming hp).obj i).src :=
  (h.incomingLiftedProjection hp i).projection

lemma projects_projectionIncoming (i : h.Incoming y) : Projects (h.projectionIncoming hp i) :=
  (h.incomingLiftedProjection hp i).good

@[reassoc]
lemma projection_nat {i j : h.Incoming y} (f : i ⟶ j) :
    base f ≫ h.projectionIncoming hp j =
      h.projectionIncoming hp i ≫ base ((h.liftedProjectionIncoming hp).map f) :=
  h.lift_naturality hp f

@[reassoc]
lemma projection_comm (i : h.Incoming y) :
    F.map (h.projectionIncoming hp i) ≫ ((h.liftedProjectionIncoming hp).obj i).leg = i.leg ≫ p :=
  (h.incomingLiftedProjection hp i).w

lemma liftedProjectionIncoming_obj (i : h.Incoming y) (j : h.Incoming a)
    (m : i.src ⟶ j.src) (hm : Projects m) (w : F.map m ≫ j.leg = i.leg ≫ p) :
    (h.liftedProjectionIncoming hp).obj i = j :=
  congrArg (LiftedProjection.asIncoming (i := i) (hp := hp))
    (Subsingleton.elim (h.incomingLiftedProjection hp i) ⟨_, m, _, hm, j.active, w⟩)

lemma liftedProjectionIncoming_map_iff {i j : h.Incoming y} (f : i ⟶ j)
    (g : (h.liftedProjectionIncoming hp).obj i ⟶ (h.liftedProjectionIncoming hp).obj j) :
    (h.liftedProjectionIncoming hp).map f = g ↔
      base f ≫ h.projectionIncoming hp j = h.projectionIncoming hp i ≫ base g := by
  have := HasProjections.proj_epi (h.projects_projectionIncoming hp i)
  rw [h.projection_nat, cancel_epi]
  exact ⟨congrArg base, Incoming.hom_ext⟩

lemma cuts_projection (c : Cuts p q) (i : h.Incoming y) :
    Cuts (h.projectionIncoming c.fst i) (h.projectionIncoming c.snd i) :=
  (h.incomingLiftedProjection _ i).cuts (h.incomingLiftedProjection _ i) c

def pairLiftedCut (c : Cuts p q) :
    h.LiftedCut c (𝟭 _) (h.liftedProjectionIncoming c.fst) (h.liftedProjectionIncoming c.snd) where
  fst := h.projectionIncoming c.fst
  snd := h.projectionIncoming c.snd
  cuts := h.cuts_projection c
  fst_nat := h.projection_nat c.fst
  snd_nat := h.projection_nat c.snd
  fst_comm i := (h.projection_comm c.fst i).symm
  snd_comm i := (h.projection_comm c.snd i).symm

def pairIncoming (c : Cuts p q) :
    h.Incoming y ⥤ h.Incoming a × h.Incoming b :=
  (h.liftedProjectionIncoming c.fst).prod' (h.liftedProjectionIncoming c.snd)

lemma pair_weakEq [Relative C] [RelativeTensor C] [ContinuousTensor C]
    [HasCofFactorization C] [CofCategory C] [PointwiseConservative C] [ExtendsLeft C]
    {X : SplitDiagram J C} {Y : SplitDiagram K C} {f : DerivedHom X (h.pullObj Y)}
    (hf : IsLan h.activeCat (h.underlyingMap f)) (hx : X.Segal)
    (c : Cuts p q)
    (final : PreservesHocolim (h.pairIncoming c)
      ((CategoryTheory.Prod.fst _ _ ⋙ h.fromIncoming a ⋙ X.activeCat) ⊗
       (CategoryTheory.Prod.snd _ _ ⋙ h.fromIncoming b ⋙ X.activeCat))) :
    WeakEq (Y.split c) := by
  have coc (z : K) : IsHocolim (h.commaCocone f z) := hf.pointwise ⟨z⟩
  apply CofCategory.sat
  apply (h.pairLiftedCut c).isIso (f := f) hx
  · rw [res_id]; exact coc y
  · have := final.cocone ((coc a).external (coc b))
    rw [res_tensorCocone, ← res_comp, ← res_comp] at this
    exact this

end PreservesSlots

lemma LiftsCuts.pair_surjective (h : LiftsCuts F)
    {y a b : K} {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q) :
    Function.Surjective (h.pairIncoming c).obj := by
  rintro ⟨i, j⟩
  obtain ⟨x, m, n, g, d, hg, el, er⟩ := h.combine c i.active j.active
  exact ⟨Incoming.mk h.toPreservesCuts hg, Prod.ext
    (h.liftedProjectionIncoming_obj c.fst _ i m d.fst el.symm)
    (h.liftedProjectionIncoming_obj c.snd _ j n d.snd er.symm)⟩

namespace TermContext
variable {A : Type u} [SubstitutionSystem.{v} A] {y a b : TermContext A}

lemma glue_ext {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q)
    {x : TermContext A} {f g : x ⟶ y} (l : f ≫ p = g ≫ p) (r : f ≫ q = g ≫ q) :
    f = g := by
  obtain ⟨⟨u, _⟩, ⟨v, _⟩, d⟩ := c
  rw [pick_live, pick_live] at d
  apply TermContext.hom_ext
  intro i
  have : i ∈ Set.range u ∨ i ∈ Set.range v := by rw [d]; exact em _
  rcases this with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · simpa only [term_comp, pick_term, SubstitutionSystem.var_sub] using
      congrArg (fun k => Hom.term k j) l
  · simpa only [term_comp, pick_term, SubstitutionSystem.var_sub] using
      congrArg (fun k => Hom.term k j) r

end TermContext

namespace PreservesSlots
variable {A B : Type} [SubstitutionSystem.{0} A] [SubstitutionSystem.{0} B]
  {F : TermContext A ⥤ TermContext B} (h : PreservesSlots F)
  {y a b : TermContext B} {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q)

lemma pairIncoming_isEquivalence : (h.pairIncoming c).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro i j f g eq
    have l : (h.liftedProjectionIncoming c.fst).map f = (h.liftedProjectionIncoming c.fst).map g :=
      congrArg Prod.fst eq
    have r : (h.liftedProjectionIncoming c.snd).map f = (h.liftedProjectionIncoming c.snd).map g :=
      congrArg Prod.snd eq
    exact Incoming.hom_ext (TermContext.glue_ext (h.cuts_projection c j)
      (by rw [h.projection_nat, h.projection_nat, l]) (by rw [h.projection_nat, h.projection_nat, r]))
  · intro i j w
    obtain ⟨l, r⟩ := w
    change (h.liftedProjectionIncoming c.fst).obj i ⟶ (h.liftedProjectionIncoming c.fst).obj j at l
    change (h.liftedProjectionIncoming c.snd).obj i ⟶ (h.liftedProjectionIncoming c.snd).obj j at r
    obtain ⟨f, hf, el, er⟩ := TermContext.glue_cut (h.cuts_projection c j)
      ((h.cuts_projection c i).complementary.post (show Active (base l) from l.left.active)
        (show Active (base r) from r.left.active))
    have w : F.map f ≫ j.leg = i.leg := by
      apply TermContext.glue_ext c
      · rw [assoc, ← h.projection_comm c.fst, ← F.map_comp_assoc, el, F.map_comp, assoc, fac,
          h.projection_comm]
      · rw [assoc, ← h.projection_comm c.snd, ← F.map_comp_assoc, er, F.map_comp, assoc, fac,
          h.projection_comm]
    exact ⟨homMk hf w, Prod.hom_ext ((h.liftedProjectionIncoming_map_iff _ _ l).mpr el)
      ((h.liftedProjectionIncoming_map_iff _ _ r).mpr er)⟩
  · intro x
    obtain ⟨i, rfl⟩ := h.liftsCuts.pair_surjective c x
    exact ⟨i, ⟨Iso.refl _⟩⟩

lemma lan_segal [Relative C] [RelativeTensor C] [ContinuousTensor C]
    [HasCofFactorization C] [CofCategory C] [PointwiseConservative C] [ExtendsLeft C]
    {X : SplitDiagram (TermContext A) C} {Y : SplitDiagram (TermContext B) C}
      {f : DerivedHom X (h.pullObj Y)}
    (hf : IsLan h.activeCat (h.underlyingMap f)) (hx : X.Segal) :
    Y.Segal := by
  intro _ _ _ _ _ c
  have := h.pairIncoming_isEquivalence c
  exact h.pair_weakEq hf hx c
    (PreservesHocolim.of_adjunction (h.pairIncoming c).asEquivalence.symm.toAdjunction _)

end PreservesSlots

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Category

set_option backward.isDefEq.respectTransparency false

universe v v' u u'

open _root_.CategoryTheory Limits Functor SplitDiagram ActiveCat

variable {J K K' : Type} [SmallCategory J] [SmallCategory K] [SmallCategory K']
  {C : Type u} [Category.{v} C]

lemma initial_lke (u : J ⥤ K) [u.Initial] (x : C) :
    ((const K).obj x).IsLeftKanExtension (L := u) (𝟙 _) := by
  refine LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
    (E := LeftExtension.mk _ _) ?_
  intro k
  refine IsColimit.ofIsoColimit (isColimitConstCocone (CostructuredArrow u k) x)
    (Cocone.ext (Iso.refl _) ?_)
  intro i
  rfl

lemma then_lke_iff {u : J ⥤ K} {v : K ⥤ K'}
    {X : J ⥤ C} {Y : K ⥤ C} {Z : K' ⥤ C} (a : X ⟶ u ⋙ Y)
    [Y.IsLeftKanExtension a] (b : Y ⟶ v ⋙ Z) :
    Z.IsLeftKanExtension (L := u ⋙ v) (a ≫ whiskerLeft u b) ↔ Z.IsLeftKanExtension b := by
  refine (isLeftKanExtension_iff_postcompose a _ (Iso.refl _) b _ ?_).symm
  ext
  simp

variable [HasColimitsOfSize.{0, 0} C]

section
variable [HasCofFactorization C]

lemma Cofibrant.lke (u : J ⥤ K) {X : J ⥤ C} (hx : Cofibrant X)
    (Y : K ⥤ C) (a : X ⟶ u ⋙ Y) [Y.IsLeftKanExtension a] :
    Cofibrant Y :=
  letI := (u.lanAdjunction C).isLeftAdjoint
  ((preservesCof_lan u).cofibrant hx).target
    ((cof _).of_isIso (leftKanExtensionUnique _ (u.lanUnit.app X) Y a).hom)

lemma Cofibrant.const_of_initial {i : J} (hi : IsInitial i) {x : C} (hx : Cofibrant x) :
    Cofibrant ((const J).obj x) := by
  intro A B p hp
  constructor
  intro _ f _
  let sq : CommSq (initial.to _) (initial.to x) (p.app i) (f.app i) :=
    ⟨initial.hom_ext _ _⟩
  have := hx (p.app i) ((trivialFib_iff_app _).mp hp i)
  refine ⟨⟨⟨{
    app j := sq.lift ≫ A.map (hi.to j)
    naturality j k g := by
      change 𝟙 x ≫ _ = (sq.lift ≫ A.map (hi.to j)) ≫ A.map g
      rw [id_comp, assoc, ← A.map_comp, hi.hom_ext (hi.to j ≫ g) (hi.to k)]
  }, initial.hom_ext _ _, ?_⟩⟩⟩
  ext j
  change (sq.lift ≫ A.map (hi.to j)) ≫ p.app j = f.app j
  rw [assoc, p.naturality, sq.fac_right_assoc, ← f.naturality]
  exact id_comp _

end

open MonoidalCategory
variable [MonoidalCategory C] [SymmetricCategory C] [HasProjections J] [HasProjections K]
  {F : J ⥤ K} {X : SplitDiagram J C} {Y : SplitDiagram K C}

lemma SplitDiagram.initial_activeCat_cofibrant [HasCofFactorization C] (hx : IsInitial X)
    (h : Cofibrant ((const (Nullary J)).obj (𝟙_ C))) : Cofibrant X.activeCat :=
  letI := SplitDiagram.fillLan hx
  h.lke _ _ X.fill

omit [HasColimitsOfSize.{0, 0} C] in

def PreservesCuts.InitialNullary (s : PreservesCuts F) : Prop :=
  ((nullaryPair K).lift (includeNullary J ⋙ s.activeCat) (fun i => s.blank _ i.property)).Initial

lemma PreservesCuts.initial_activeCat_lke (s : PreservesCuts F) (h : s.InitialNullary)
    (hx : IsInitial X) (hy : IsInitial Y) (f : X ⟶ s.pullObj Y) :
    Y.activeCat.IsLeftKanExtension (L := s.activeCat) ((SplitDiagram.forget J C).map f) := by
  let u := (nullaryPair K).lift (includeNullary J ⋙ s.activeCat) (fun i => s.blank _ i.property)
  have : u.Initial := h
  have := SplitDiagram.fillLan hx
  erw [← then_lke_iff X.fill, SplitDiagram.fill_natural]
  have := initial_lke u (𝟙_ C)
  have e := (then_lke_iff (u := u) (𝟙 _) Y.fill).mpr (SplitDiagram.fillLan hy)
  rw [id_comp] at e
  exact e

namespace PreservesSlots

variable (h : PreservesSlots F)

lemma splitExtension_lke_iff (X : SplitDiagram J C) :
    ((h.splitExtension C).obj X).activeCat.IsLeftKanExtension (L := h.activeCat)
      ((SplitDiagram.forget J C).map ((h.splitExtensionAdj C).unit.app X)) ↔
      IsIso ((h.normalizeLan C).app X) :=
  isLeftKanExtension_iff_isIso (F' := h.activeCat.lan.obj X.activeCat) _
    (h.activeCat.lanUnit.app X.activeCat)
    _ (h.normalizeLan_unit X)

lemma iso_normalizeLan (e : h.InitialNullary) (X : SplitDiagram J C) :
    IsIso ((h.normalizeLan C).app X) := by
  refine (h.normalizeLan_push (initial.to X)).isIso_inl_of_isIso ?_
  exact (h.splitExtension_lke_iff _).mp (h.toPreservesCuts.initial_activeCat_lke e initialIsInitial
    (initialIsInitial.isInitialObj (h.splitExtension C)) _)

lemma splitExtension_unit_lan (e : h.InitialNullary) (X : SplitDiagram J C) :
    ((h.splitExtension C).obj X).activeCat.IsLeftKanExtension (L := h.activeCat)
      ((SplitDiagram.forget J C).map ((h.splitExtensionAdj C).unit.app X)) :=
  (h.splitExtension_lke_iff X).mpr (h.iso_normalizeLan e X)

end PreservesSlots

section
variable [HasCofFactorization C] [Relative C] [CofCategory C] (h : PreservesSlots F)

lemma PreservesSlots.splitExtension_isLan (e : h.InitialNullary) (hx : Cofibrant X.activeCat) :
    IsLan h.activeCat (h.underlyingMap (ho ((h.splitExtensionAdj C).unit.app X))) := by
  rw [PreservesCuts.underlyingMap_ho]
  exact hx.isLan _ _ (h.splitExtension_unit_lan e X)

end

namespace UniqueNullary

variable (w : UniqueNullary J)

def start (x : Nullary J) : IsInitial x :=
  IsInitial.ofUniqueHom (fun y => SplitExtension.Initial.homMk (w.move x.property y.property)) (by
    intro y f
    ext
    exact ActiveCat.Hom.ext ((w.only x.property y.property).elim ..))

include w

lemma initial_nullary : HasInitial (Nullary J) :=
  let ⟨x, hx⟩ := w.exists_nullary
  (w.start ⟨⟨x⟩, hx⟩).hasInitial

lemma map_initial (v : UniqueNullary K) (g : Nullary J ⥤ Nullary K) : g.Initial := by
  have := w.initial_nullary
  have : PreservesColimit (Functor.empty.{0} _) g :=
    ⟨fun {_} _ => ⟨{
      desc := fun _ => (v.start _).to _
      fac := fun _ j => isEmptyElim j
      uniq := fun _ _ _ => (v.start _).hom_ext _ _
    }⟩⟩
  infer_instance

lemma initialNullary (v : UniqueNullary K) (s : PreservesCuts F) : s.InitialNullary :=
  w.map_initial v _

end UniqueNullary

lemma SplitDiagram.UnderlyingCofibrant.cofibrant_activeCat [HasCofFactorization C] [CofibrantUnit C]
    [HasInitial (Nullary J)]
    (hx : X.UnderlyingCofibrant) : Cofibrant X.activeCat :=
  (SplitDiagram.initial_activeCat_cofibrant initialIsInitial
      (CofibrantUnit.cofibrant.const_of_initial initialIsInitial)).target
    (f := (SplitDiagram.forget J C).map (initial.to X)) hx

namespace PreservesSlots
variable {A B : Type} [SubstitutionSystem.{0} A] [SubstitutionSystem.{0} B]
  {F : TermContext A ⥤ TermContext B} (h : PreservesSlots F)
  {X : SplitDiagram (TermContext A) C} {Y : SplitDiagram (TermContext B) C}

variable [HasCofFactorization C] [Relative C] [CofCategory C] [CofibrantUnit C]

lemma splitExtension_ctx_isLan (hx : X.UnderlyingCofibrant) :
    IsLan h.activeCat (h.underlyingMap (ho ((h.splitExtensionAdj C).unit.app X))) :=
  have := (TermContext.uniqueNullary A).initial_nullary
  h.splitExtension_isLan ((TermContext.uniqueNullary A).initialNullary
      (TermContext.uniqueNullary B) _) hx.cofibrant_activeCat

lemma splitExtension_segal [RelativeTensor C] [ContinuousTensor C]
    (hx : X.UnderlyingCofibrant) (hs : X.Segal) : ((h.splitExtension C).obj X).Segal :=
  h.lan_segal (h.splitExtension_ctx_isLan hx) hs

end PreservesSlots

end

end OAI.CategoryTheory.DG
