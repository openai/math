import OAI.CategoryTheory.DG.ParameterizedKan

/-!
Comma categories give fiberwise criteria for changes of index in homotopy limits and colimits.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Functor Category Limits Opposite

set_option backward.isDefEq.respectTransparency false

universe v w

variable {C : Type w} [Category.{v} C] [Relative C]
variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

lemma PreservesHolim.on_right {u : I ⥤ J} {v : J ⥤ I}
    (a : u ⊣ v) (Y : I ⥤ C) (hw : ∀ i, WeakEq (Y.map (a.unit.app i))) : PreservesHolim v Y := by
  apply (PreservesHolim.of_adjunction a (v ⋙ Y)).then_iff.mp
  let : IsIso (ho (whiskerRight a.unit Y)) := WeakEq.isIso hw
  exact (PreservesHolim.mate_iff a.unit Y).mp (.id _)

/-- Exhibit a universal arrow into the functor, inverted by Y. -/
lemma PreservesHolim.by_unit (u : I ⥤ J) (Y : J ⥤ C)
    (h : ∀ j, ∃ i, ∃ p : j ⟶ u.obj i, WeakEq (Y.map p) ∧
      ∀ x (f : j ⟶ u.obj x), ∃! g, p ≫ u.map g = f) : PreservesHolim u Y := by
  choose v p hw h using h
  let e (j x) : (v j ⟶ x) ≃ (j ⟶ u.obj x) := Equiv.ofBijective
    (fun g => p j ≫ u.map g) ((Function.bijective_iff_existsUnique _).mpr (h j x))
  apply PreservesHolim.on_right (Adjunction.adjunctionOfEquivLeft e _)
  · intro j
    change WeakEq (Y.map (p j ≫ u.map (𝟙 _)))
    rw [u.map_id, comp_id]
    exact hw j
  · intro j i i' g f
    change _ ≫ u.map (f ≫ g) = (_ ≫ u.map f) ≫ _
    rw [u.map_comp, assoc]

/-- Exhibit a universal arrow out of the functor. -/
lemma PreservesHolim.by_counit (u : I ⥤ J) (Y : J ⥤ C)
    (h : ∀ j, ∃ i, ∃ p : u.obj i ⟶ j,
      ∀ x (f : u.obj x ⟶ j), ∃! g, u.map g ≫ p = f) : PreservesHolim u Y := by
  choose v p h using h
  let e (x j) : (x ⟶ v j) ≃ (u.obj x ⟶ j) := Equiv.ofBijective
    (fun g => u.map g ≫ p j) ((Function.bijective_iff_existsUnique _).mpr (h j x))
  apply PreservesHolim.of_adjunction (Adjunction.adjunctionOfEquivRight (fun x j => (e x j).symm) _)
  intro x x' j f g
  apply (Equiv.symm_apply_eq _).mpr
  change _ = u.map _ ≫ _
  rw [u.map_comp, assoc]
  exact congrArg _ ((e x' j).apply_symm_apply g).symm

namespace Variance

structure CommaPair (p : J ⥤ K) where
  l : J
  r : K
  arrow : p.obj l ⟶ r

variable {p : J ⥤ K}

structure Link (x y : CommaPair p) where
  l : x.l ⟶ y.l
  r : y.r ⟶ x.r
  comm : p.map l ≫ y.arrow ≫ r = x.arrow

instance : SmallCategory (CommaPair p) where
  Hom := Link
  id x := ⟨𝟙 _, 𝟙 _, by simp⟩
  comp f g := ⟨f.l ≫ g.l, g.r ≫ f.r, by rw [p.map_comp, assoc, ← assoc _ g.r, ← assoc (p.map g.l),
    g.comm, f.comm]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc _ _ _ := by simp [assoc]

lemma ext {x y : CommaPair p} (f g : x ⟶ y) (hl : f.l = g.l) (hr : f.r = g.r) : f = g := by
  change Link x y at f g
  cases f; cases g; cases hl; cases hr; rfl

variable (p)

def outer : CommaPair p ⥤ J where
  obj x := x.l
  map f := f.l

def inner : CommaPair p ⥤ Kᵒᵖ where
  obj x := op x.r
  map f := f.r.op

def pre (u : I ⥤ J) : CommaPair (u ⋙ p) ⥤ CommaPair p where
  obj x := ⟨u.obj x.l, x.r, x.arrow⟩
  map f := ⟨u.map f.l, f.r, f.comm⟩
  map_id _ := ext _ _ (u.map_id _) rfl
  map_comp _ _ := ext _ _ (u.map_comp ..) rfl

open StructuredArrow

def O (j : J) :
    (StructuredArrow (p.obj j) (𝟭 K))ᵒᵖ ⥤ StructuredArrow j (outer p) where
  obj x := StructuredArrow.mk (T := outer p) (S := j) (Y := (⟨j, x.unop.right, x.unop.hom⟩ : CommaPair p)) (𝟙 j)
  map {x y} f := homMk ⟨𝟙 j, f.unop.right, by
    change p.map (𝟙 j) ≫ y.unop.hom ≫ _ = x.unop.hom
    rw [p.map_id, id_comp]; exact w _⟩ (id_comp _)
  map_id _ := hom_ext _ _ (ext _ _ rfl rfl)
  map_comp _ _ := hom_ext _ _ (ext _ _ (id_comp _).symm rfl)

lemma O_test (j : J) (D : StructuredArrow j (outer p) ⥤ C) :
    PreservesHolim (O p j) D := by
  apply PreservesHolim.by_counit
  intro y
  let z : StructuredArrow (p.obj j) (𝟭 K) := mk (p.map y.hom ≫ y.right.arrow)
  refine ⟨op z, homMk ⟨y.hom, 𝟙 _, ?_⟩ (id_comp _), ?_⟩
  · rw [comp_id]; rfl
  intro x f
  have hl : f.right.l = y.hom := by
    simpa only [show ((O p j).obj x).hom = 𝟙 j from rfl, id_comp] using! w f

  refine ⟨(homMk (f := z) (f' := x.unop) f.right.r ?_).op, ?_, ?_⟩
  · change (p.map y.hom ≫ _) ≫ _ = _
    rw [assoc, ← hl]
    exact f.right.comm
  · exact hom_ext _ _ (ext _ _ ((id_comp _).trans hl.symm) (id_comp _))
  · intro g hg
    apply Quiver.Hom.unop_inj
    apply hom_ext
    exact (id_comp _).symm.trans (congrArg (fun h => h.right.r) hg)

variable [ExtendsRight C] [PointwiseConservative C]

lemma outer_test (Y : J ⥤ C) : PreservesHolim (outer p) Y := by
  apply PreservesHolim.over _ _ (𝟭 J)
  intro j
  apply (PreservesHolim.then_iff (u := O p j) (O_test p j _)).mp
  apply PreservesHolim.by_counit
  intro y
  let z : StructuredArrow (p.obj j) (𝟭 K) := mk (𝟙 _)
  refine ⟨op z, homMk y.hom (id_comp _), ?_⟩
  intro x f
  refine ⟨(homMk (f := z) (f' := x.unop) x.unop.hom (id_comp _)).op, ?_, ?_⟩
  · apply hom_ext
    exact (id_comp _).trans ((w f).symm.trans (id_comp _))
  · intro g _
    apply Quiver.Hom.unop_inj
    apply hom_ext
    exact (id_comp _).symm.trans (w g.unop)

def inside (k : Kᵒᵖ) :
    CostructuredArrow p k.unop ⥤ StructuredArrow k (inner p) where
  obj x := StructuredArrow.mk (Y := (⟨x.left, k.unop, x.hom⟩ : CommaPair p)) (𝟙 k)
  map f := homMk ⟨f.left, 𝟙 k.unop, by
    erw [comp_id]; exact CostructuredArrow.w _⟩ (id_comp _)
  map_id _ := hom_ext _ _ (ext _ _ rfl rfl)
  map_comp _ _ := hom_ext _ _ (ext _ _ rfl (id_comp _).symm)

omit [ExtendsRight C] [PointwiseConservative C] in
lemma inside_test (k : Kᵒᵖ) (D : StructuredArrow k (inner p) ⥤ C) :
    PreservesHolim (inside p k) D := by
  apply PreservesHolim.by_counit
  intro y
  let z : CostructuredArrow p k.unop := CostructuredArrow.mk (y.right.arrow ≫ y.hom.unop)
  refine ⟨z, homMk ⟨𝟙 y.right.l, y.hom.unop, ?_⟩ (id_comp _), ?_⟩
  · erw [p.map_id, id_comp]; rfl
  intro x f
  have hr : f.right.r = y.hom.unop := congrArg Quiver.Hom.unop
    ((id_comp _).symm.trans (w f) : (inner p).map f.right = _)
  refine ⟨CostructuredArrow.homMk f.right.l ?_, ?_, ?_⟩
  · change _ ≫ _ ≫ y.hom.unop = _
    rw [← hr]
    exact f.right.comm
  · exact hom_ext _ _ (ext _ _ (comp_id _) ((comp_id _).trans hr.symm))
  · intro g hg
    apply CostructuredArrow.hom_ext
    exact (comp_id _).symm.trans (congrArg (fun h => h.right.l) hg)

end Variance

open Variance

theorem PreservesHolim.viaIncoming [ExtendsRight C] [PointwiseConservative C]
    (u : I ⥤ J) (Y : J ⥤ C) (p : J ⥤ K)
    (h : ∀ k, PreservesHolim (CostructuredArrow.pre u p k) (CostructuredArrow.proj p k ⋙ Y)) :
    PreservesHolim u Y := by
  apply (outer_test (u ⋙ p) (u ⋙ Y)).then_iff.mp
  change PreservesHolim (pre p u ⋙ outer p) _
  refine (outer_test p Y).before_iff _ |>.mpr ?_
  apply PreservesHolim.over _ _ (inner p)
  intro k
  let w := StructuredArrow.pre k (pre p u) (inner p)
  let D := StructuredArrow.proj k (inner p) ⋙ outer p ⋙ Y
  apply (inside_test (u ⋙ p) k (w ⋙ D)).then_iff.mp
  exact PreservesHolim.trans (u := CostructuredArrow.pre u p k.unop)
    (v := inside p k) (Z := D) (h _) (inside_test p k D)

end

end OAI.CategoryTheory.DG
