import OAI.CategoryTheory.DG.ActiveFactorization

/-!
Restriction along a slot-preserving equivalence is an equivalence on split diagrams. Essential
surjectivity suffices to detect the Segal condition.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category Functor MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe v v' u u'
universe v'' u''
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {K : Type u'} [Category.{v'} K] [HasProjections K] {F : J ⥤ K}
  {C : Type u''} [Category.{v''} C] [MonoidalCategory C] [SymmetricCategory C]

private lemma isIso_of_components
    {X Y : SplitDiagram J C} (f : X ⟶ Y) (h : ∀ x, IsIso (f.app x)) : IsIso f := by
  let := h
  refine ⟨{
    app := fun x => CategoryTheory.inv (f.app x)
    natural := fun hg => by
      rw [← cancel_epi (f.app _), ← f.natural_assoc hg,
        IsIso.hom_inv_id, comp_id, IsIso.hom_inv_id_assoc]
    unit := fun e => by rw [← cancel_epi (f.app _), IsIso.hom_inv_id_assoc, f.unit]
    split := fun c => by
      rw [← cancel_epi (f.app _), IsIso.hom_inv_id_assoc, f.split_assoc,
        tensorHom_comp_tensorHom, IsIso.hom_inv_id, IsIso.hom_inv_id]
      simp
  }, SplitDiagram.Hom.ext (funext (fun x => IsIso.hom_inv_id (f.app x))),
     SplitDiagram.Hom.ext (funext (fun x => IsIso.inv_hom_id (f.app x)))⟩

namespace PreservesSlots

lemma complementary_back (h : PreservesSlots F) {x a b : J} {p : x ⟶ a} {q : x ⟶ b}
    (s : Complementary (F.map p) (F.map q)) :
    Complementary p q := by
  ext i
  rw [← h.mem_live_map, Set.mem_compl_iff, ← h.mem_live_map, s, Set.mem_compl_iff]

namespace InversePull

variable [F.IsEquivalence]
variable (h : PreservesSlots F)
include h

variable {x y a b : K}
local notation "e" => F.asEquivalence.counitIso
local notation "s" => F.asEquivalence.unitIso

omit h [HasProjections J] [HasProjections K] in
private lemma map_map (f : x ⟶ y) :
    F.map (F.inv.map f) = (e).hom.app x ≫ f ≫ (e).inv.app y :=
  by
    rw [← assoc]
    exact (Iso.eq_comp_inv ((e).app y)).mpr ((e).hom.naturality f)

private lemma active {f : x ⟶ y} (hf : Active f) : Active (F.inv.map f) := by
  intro i
  rw [← mem_live, ← h.mem_live_map, map_map]
  exact ((Active.fromIso _).comp (hf.comp (Active.fromIso _))) _

private lemma complementary {f : x ⟶ a} {g : x ⟶ b}
    (c : Complementary f g) : Complementary (F.inv.map f) (F.inv.map g) := by
  apply h.complementary_back
  rw [map_map, map_map]
  exact (c.post (.fromIso _) (.fromIso _)).pre (.fromIso _)

private lemma blank (hx : IsEmpty (Slot x)) : IsEmpty (Slot (F.inv.obj x)) :=
  ⟨fun i => ((Active.fromIso ((e).hom.app x)).isEmpty hx).false (h.equivalence _ i)⟩

private def back (X : SplitDiagram J C) : SplitDiagram K C where
  obj x := X.obj (F.inv.obj x)
  map hf := X.map (active h hf)
  map_id _ := by simp
  map_comp hf hg := by simpa using X.map_comp (active h hf) (active h hg)
  unit hx := X.unit (blank h hx)
  unit_natural _ _ _ := X.unit_natural _ _ _
  split c := X.fork (complementary h c.complementary)
  natural _ _ _ _ _ el er :=
    X.fork_natural _ _ _ _ _ (by rw [← map_comp, ← map_comp, el])
      (by rw [← map_comp, ← map_comp, er])
  flip _ := X.fork_flip _
  cons _ eq _ := X.fork_cons _ (by rw [eq, F.inv.map_id]) _
  coassoc _ _ _ _ e₁ e₂ e₃ :=
    X.fork_coassoc _ _ _ _ (by rw [← map_comp, e₁]) (by rw [← map_comp, ← map_comp, e₂])
      (by rw [← map_comp, e₃])

variable (C) in
private def inverse : SplitDiagram J C ⥤ SplitDiagram K C where
  obj := back h
  map k := {
    app _ := k.app _
    natural _ := k.natural _
    unit _ := k.unit _
    split c := k.fork (complementary h c.complementary)
  }
  map_id _ := rfl
  map_comp _ _ := rfl

private def unitIso (X : SplitDiagram J C) : X ⟶ h.pullObj (back h X) where
  app x := X.map (.fromIso ((s).hom.app x))
  natural {x y f} hf := by
    change _ = _ ≫ X.map (active h (h.active hf))
    rw [← X.map_comp, ← X.map_comp]
    simp only [show f ≫ _ = _ from (s).hom.naturality f]
  unit hx := X.unit_natural _ hx _
  split c := by
    change _ ≫ X.fork (complementary h (h.cuts c).complementary) = _
    rw [← X.fork_cut]
    apply X.fork_natural <;> exact ((s).hom.naturality _).symm

private def counitIso (X : SplitDiagram K C) : back h (h.pullObj X) ⟶ X where
  app x := X.map (.fromIso ((e).hom.app x))
  natural {x y f} hf := by
    change X.map (h.active (active h hf)) ≫ _ = _
    rw [← X.map_comp, ← X.map_comp]
    simp only [show F.map (F.inv.map f) ≫ _ = _ from (e).hom.naturality f]
  unit hx := X.unit_natural _ _ hx
  split c := by
    change _ = (h.pullObj X).fork (complementary h c.complementary) ≫ _
    rw [← X.fork_cut, PreservesCuts.pull_fork]
    apply X.fork_natural <;> exact ((e).hom.naturality _).symm

end InversePull

open InversePull in
lemma isEquivalence_pull (h : PreservesSlots F) [F.IsEquivalence] :
    (h.pull C).IsEquivalence := by
  refine IsEquivalence.mk' (inverse C h) (Iso.symm ?_) (Iso.symm ?_)
  · have (X : SplitDiagram K C) : IsIso (counitIso h X) :=
      isIso_of_components _ fun _ => X.map_iso _
    exact NatIso.ofComponents (fun X => @asIso _ _ _ _ (counitIso h X) (this X))
      (fun k => SplitDiagram.Hom.ext (funext fun _ => (k.natural _).symm))
  · have (X : SplitDiagram J C) : IsIso (unitIso h X) :=
      isIso_of_components _ fun _ => X.map_iso _
    exact NatIso.ofComponents (fun X => @asIso _ _ _ _ (unitIso h X) (this X))
      (fun k => SplitDiagram.Hom.ext (funext fun _ => (k.natural _).symm))

end PreservesSlots

/-- If projection sees all wires that continue, factor through it. -/
lemma through_projection {x y z : J} (f : x ⟶ y)
    {p : x ⟶ z} (hp : Projects p) (h : live f ⊆ live p) :
    ∃ t, p ≫ t = f := by
  let P : ProjectionFrom x := ⟨_, p, hp⟩
  let Q : ActiveFactor f := default
  obtain ⟨t, _, w⟩ := P.exists_restrict Q.toProjectionFrom (by rw [Q.live_map]; exact h)
  exact ⟨t ≫ Q.tail, by change P.map ≫ _ = _; rw [← assoc, w, Q.w]⟩

lemma PreservesSlots.LiftedProjection.iso_tail {h : PreservesSlots F} {x : J} {y a : K}
    {f : F.obj x ⟶ y} [IsIso f] {hf : Active f}
    {p : y ⟶ a} {hp : Projects p} (S : h.LiftedProjection hf hp) :
    IsIso S.tail := by
  let g := CategoryTheory.inv f
  have gf : g ≫ f = 𝟙 _ := IsIso.inv_hom_id f
  obtain ⟨t, w⟩ := through_projection (g ≫ F.map S.projection) hp (by
    rw [← S.active.live_comp, assoc, S.w, ← assoc, gf, id_comp])
  have := HasProjections.proj_epi hp
  have := HasProjections.proj_epi (h.projects S.good)
  exact ⟨t, by rw [← cancel_epi (F.map S.projection), S.w_assoc, w,
                    ← assoc]; simp [g],
            by rw [← cancel_epi p, ← assoc, w, assoc, S.w, ← assoc,
                   gf, id_comp, comp_id]⟩

variable [F.EssSurj]

lemma PreservesCuts.weakEq_pull_iff [Relative C] (h : PreservesCuts F)
    {X Y : SplitDiagram K C} (a : X ⟶ Y) :
    WeakEq ((h.pull C).map a) ↔ WeakEq a := by
  refine ⟨fun w y => ?_, fun w x => w (F.obj x)⟩
  have hf := Active.fromIso (F.objObjPreimageIso y).hom
  have := X.map_iso hf
  have := Y.map_iso hf
  rw [← WeakEq.right (WeakEq.iso (X.map hf)), a.natural]
  exact WeakEq.comp (w (F.objPreimage y)) (WeakEq.iso _)

lemma PreservesSlots.of_pull_split (h : PreservesSlots F) (X : SplitDiagram K C)
    (P : MorphismProperty C) [P.RespectsIso]
    (g : ∀ ⦃x a b : J⦄ {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q), P ((h.pullObj X).split c))
    {y a b : K} {p : y ⟶ a} {q : y ⟶ b} (c : Cuts p q) :
    P (X.split c) := by
  have hf := Active.fromIso (F.objObjPreimageIso y).hom
  let S : h.LiftedProjection hf c.fst := default
  let T : h.LiftedProjection hf c.snd := default
  have := S.iso_tail
  have := T.iso_tail
  have := X.map_iso S.active
  have := X.map_iso T.active
  have := X.map_iso hf
  rw [← P.cancel_left_of_respectsIso (X.map hf),
    X.natural (h.cuts (S.cuts T c)) c hf S.active T.active S.w.symm T.w.symm,
    P.cancel_right_of_respectsIso]
  exact g (S.cuts T c)

lemma PreservesSlots.segal_pull_iff [Relative C] (h : PreservesSlots F) (X : SplitDiagram K C) :
    (h.pullObj X).Segal ↔ X.Segal := by
  have : (equivs C).RespectsIso :=
    MorphismProperty.respectsIso_of_isStableUnderComposition
      (fun _ _ f h => by have : IsIso f := h; exact WeakEq.iso f)
  exact ⟨fun g _ _ _ _ _ => h.of_pull_split X (equivs C) g, fun g => g.pull _⟩

end

end OAI.CategoryTheory.DG
