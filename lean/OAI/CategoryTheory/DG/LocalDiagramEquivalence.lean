import OAI.CategoryTheory.DG.AsphericCovers
import OAI.CategoryTheory.DG.Displayed

/-!
We give tests for restriction to induce an equivalence on diagrams inverting specified arrows.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

variable {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {W : MorphismProperty I} {V : MorphismProperty J} {R : MorphismProperty K}
  {C : Type u} [Category.{v} C] [Relative C]

lemma inverts_iso_iff [Saturated C] (W : MorphismProperty I)
    {X Y : I ⥤ C} (f : DerivedHom X Y) [IsIso f] : Inverts W X ↔ Inverts W Y :=
  ⟨fun h _ _ g hg => (Saturated.hoEval_iff f g).mp (h g hg),
   fun h _ _ g hg => (Saturated.hoEval_iff f g).mpr (h g hg)⟩

/-- Relative equivalence of derived diagram categories via restriction. -/
structure LocalDiagramEquiv (C : Type u) [Category.{v} C] [Relative C]
    (W : MorphismProperty I) (V : MorphismProperty J) (u : I ⥤ J) : Prop where
  pre {Y : J ⥤ C} : Inverts V Y → Inverts W (u ⋙ Y)
  ff {Y Z : J ⥤ C} : Inverts V Y → Inverts V Z →
    Function.Bijective (fun f : DerivedHom Y Z => res u f)
  ess_surj {X : I ⥤ C} : Inverts W X →
    ∃ (Y : J ⥤ C) (e : DerivedHom X (u ⋙ Y)), Inverts V Y ∧ IsIso e

namespace LocalDiagramEquiv

variable {u : I ⥤ J} {w : J ⥤ K} {Y Z : J ⥤ C}

lemma detects (h : LocalDiagramEquiv C W V u) (hY : Inverts V Y) (hZ : Inverts V Z)
    (f : DerivedHom Y Z) (hf : IsIso (res u f)) : IsIso f := by
  obtain ⟨g, hg⟩ := (h.ff hZ hY).2 (inv (res u f))
  refine ⟨g, (h.ff hY hY).1 ?_, (h.ff hZ hZ).1 ?_⟩ <;> simp [hg]

lemma preservesHolim (h : LocalDiagramEquiv C W V u) (hY : Inverts V Y) : PreservesHolim u Y :=
  (PreservesHolim.iff_bijective _ _).mpr fun _ => h.ff (fun _ _ _ _ => WeakEq.id _) hY

lemma comp (h : LocalDiagramEquiv C W V u) (k : LocalDiagramEquiv C V R w) :
    LocalDiagramEquiv C W R (u ⋙ w) where
  pre hZ := h.pre (k.pre hZ)
  ff hX hY := by
    simp only [res_comp]
    exact (h.ff (k.pre hX) (k.pre hY)).comp (k.ff hX hY)
  ess_surj hX := by
    obtain ⟨Y, e, hY, he⟩ := h.ess_surj hX
    obtain ⟨Z, f, hZ, hf⟩ := k.ess_surj hY
    exact ⟨Z, e ≫ res u f, hZ, by infer_instance⟩

lemma right (h : LocalDiagramEquiv C W V u) (k : LocalDiagramEquiv C W R (u ⋙ w))
    (pre : ∀ {Z : K ⥤ C}, Inverts R Z → Inverts V (w ⋙ Z)) :
    LocalDiagramEquiv C V R w where
  pre := pre
  ff hX hY := by
    have := k.ff hX hY
    simp only [res_comp] at this
    exact ((h.ff (pre hX) (pre hY)).of_comp_iff' _).mp this
  ess_surj hY := by
    obtain ⟨Z, e, hZ, he⟩ := k.ess_surj (h.pre hY)
    obtain ⟨f, hf⟩ := (h.ff hY (pre hZ)).2 e
    exact ⟨Z, f, hZ, h.detects hY (pre hZ) _ (by dsimp only at hf; rw [hf]; exact he)⟩

lemma res_bijective_iff {Y' Z' : J ⥤ C}
    (u : I ⥤ J) (e : DerivedHom Y Y') (f : DerivedHom Z' Z) [IsIso e] [IsIso f] :
    Function.Bijective (fun a : DerivedHom Y Z => res u a) ↔
      Function.Bijective (fun a : DerivedHom Y' Z' => res u a) := by
  let p := (asIso e).symm.homCongr (asIso f)
  let q := (asIso (res u e)).symm.homCongr (asIso (res u f))
  rw [← p.bijective.of_comp_iff, ← q.bijective.of_comp_iff' (fun a : DerivedHom Y' Z' => res u a)]
  exact iff_of_eq (congrArg Function.Bijective (funext fun a => by
    change res u (e ≫ a ≫ f) = _
    rw [HoAction.comp, HoAction.comp]
    rfl))

variable [Saturated C]

lemma left (h : LocalDiagramEquiv C V R w) (k : LocalDiagramEquiv C W R (u ⋙ w)) :
    LocalDiagramEquiv C W V u where
  pre hX := by
    obtain ⟨Z, e, hZ, he⟩ := h.ess_surj hX
    exact (inverts_iso_iff _ (res u e)).mpr (k.pre hZ)
  ff hX hY := by
    obtain ⟨X', e, hX', he⟩ := h.ess_surj hX
    obtain ⟨Y', f, hY', hf⟩ := h.ess_surj hY
    have := k.ff hX' hY'
    simp only [res_comp] at this
    exact (res_bijective_iff _ e (inv f)).mpr (((h.ff hX' hY').of_comp_iff _).mp this)
  ess_surj hX := by
    obtain ⟨Z, e, hZ, he⟩ := k.ess_surj hX
    exact ⟨w ⋙ Z, e, h.pre hZ, he⟩

/-- Restrict further to full subcategories cut out compatibly. -/
lemma narrow (h : LocalDiagramEquiv C W V u) {W' : MorphismProperty I} {V' : MorphismProperty J}
    (hw : ∀ {X : I ⥤ C}, Inverts W' X → Inverts W X)
    (hv : ∀ {Y : J ⥤ C}, Inverts V' Y → Inverts V Y)
    (iff : ∀ {Y : J ⥤ C}, Inverts V Y → (Inverts W' (u ⋙ Y) ↔ Inverts V' Y)) :
    LocalDiagramEquiv C W' V' u where
  pre hY := (iff (hv hY)).mpr hY
  ff hY hZ := h.ff (hv hY) (hv hZ)
  ess_surj hX := by
    obtain ⟨Y, e, hY, he⟩ := h.ess_surj (hw hX)
    exact ⟨Y, e, (iff hY).mp ((inverts_iso_iff _ e).mp hX), he⟩

omit [Saturated C] in
lemma retarget (h : LocalDiagramEquiv C W V u)
    (V' : MorphismProperty J) (iff : ∀ Y : J ⥤ C, Inverts V Y ↔ Inverts V' Y) :
    LocalDiagramEquiv C W V' u where
  pre hY := h.pre ((iff _).mpr hY)
  ff hY hZ := h.ff ((iff _).mpr hY) ((iff _).mpr hZ)
  ess_surj hX := by
    obtain ⟨Y, e, hY, he⟩ := h.ess_surj hX
    exact ⟨Y, e, (iff _).mp hY, he⟩

omit [Saturated C] in
lemma remark (h : LocalDiagramEquiv C W V u)
    (W' : MorphismProperty I) (iff : ∀ X : I ⥤ C, Inverts W X ↔ Inverts W' X) :
    LocalDiagramEquiv C W' V u where
  pre hY := (iff _).mp (h.pre hY)
  ff := h.ff
  ess_surj hX := h.ess_surj ((iff _).mpr hX)

end LocalDiagramEquiv

/-! ## Testing equivalence via the left adjoint -/

variable {u : I ⥤ J} {X : I ⥤ C} {Y Z : J ⥤ C}

/-- Lan into the local diagrams. -/
structure MarkedLan (V : MorphismProperty J) (u : I ⥤ J)
    {X : I ⥤ C} {Y : J ⥤ C} (f : DerivedHom X (u ⋙ Y)) : Prop where
  inverts : Inverts V Y
  exists_desc {Z : J ⥤ C} (hZ : Inverts V Z) (g : DerivedHom X (u ⋙ Z)) :
    ∃ a : DerivedHom Y Z, f ≫ res u a = g
  ext {Z : J ⥤ C} (hZ : Inverts V Z) {a b : DerivedHom Y Z} :
    f ≫ res u a = f ≫ res u b → a = b

lemma IsLan.marked {f : DerivedHom X (u ⋙ Y)} (h : IsLan u f) (hY : Inverts V Y) :
    MarkedLan V u f :=
  ⟨hY, fun _ => h.exists_desc, fun _ => h.ext⟩

namespace MarkedLan

variable {f : DerivedHom X (u ⋙ Y)} (h : MarkedLan V u f)
include h

def desc (h : MarkedLan V u f) (hZ : Inverts V Z) (g : DerivedHom X (u ⋙ Z)) : DerivedHom Y Z :=
  (h.exists_desc hZ g).choose

@[reassoc]
lemma fac (hZ : Inverts V Z) (g : DerivedHom X (u ⋙ Z)) :
    f ≫ res u (h.desc hZ g) = g :=
  (h.exists_desc hZ g).choose_spec

attribute [local simp] fac fac_assoc

lemma isIso_desc {g : DerivedHom X (u ⋙ Z)} (k : MarkedLan V u g) :
    IsIso (h.desc k.inverts g) :=
  ⟨k.desc h.inverts f, h.ext h.inverts (by simp), k.ext k.inverts (by simp)⟩

lemma post [Saturated C] (a : DerivedHom Y Z) [IsIso a] :
    MarkedLan V u (f ≫ res u a) where
  inverts := (inverts_iso_iff _ a).mp h.inverts
  exists_desc ht g := ⟨inv a ≫ h.desc ht g, by
    rw [assoc, ← HoAction.comp, IsIso.hom_inv_id_assoc, h.fac]⟩
  ext ht _ _ e := (cancel_epi a).mp (h.ext ht (by simpa using e))

lemma pre {X' : I ⥤ C} (b : DerivedHom X' X) [IsIso b] :
    MarkedLan V u (b ≫ f) where
  inverts := h.inverts
  exists_desc ht g := ⟨h.desc ht (inv b ≫ g), by simp⟩
  ext ht _ _ e := h.ext ht ((cancel_epi b).mp (by simpa using e))

lemma post_iff [Saturated C] (a : DerivedHom Y Z) :
    MarkedLan V u (f ≫ res u a) ↔ IsIso a := by
  refine ⟨fun k => ?_, fun _ => h.post a⟩
  have e : h.desc k.inverts (f ≫ res u a) = a := h.ext k.inverts (by simp)
  rw [← e]
  exact h.isIso_desc k

lemma iff_isIso_desc [Saturated C] (hZ : Inverts V Z) (g : DerivedHom X (u ⋙ Z)) :
    MarkedLan V u g ↔ IsIso (h.desc hZ g) := by
  simpa using h.post_iff (h.desc hZ g)

lemma trans_iff {w : J ⥤ K}
    (p : ∀ {T : K ⥤ C}, Inverts R T → Inverts V (w ⋙ T))
    {Z : K ⥤ C} (g : DerivedHom Y (w ⋙ Z)) :
    MarkedLan R (u ⋙ w) (Y := Z) (f ≫ res u g) ↔ MarkedLan R w g := by
  constructor
  · intro k
    refine ⟨k.inverts, ?_, ?_⟩
    · intro T ht b
      obtain ⟨a, ha⟩ := k.exists_desc ht (f ≫ res u b)
      exact ⟨a, h.ext (p ht) (by simpa [res_comp] using ha)⟩
    · intro T ht a b e
      exact k.ext ht (by simp only [assoc, res_comp, ← HoAction.comp, e])
  · intro k
    refine ⟨k.inverts, ?_, ?_⟩
    · intro T ht b
      exact ⟨k.desc ht (h.desc (p ht) b),
        by rw [assoc, res_comp, ← HoAction.comp, k.fac, h.fac]⟩
    · intro T ht a b e
      exact k.ext ht (h.ext (p ht) (by simpa [res_comp] using e))

end MarkedLan

lemma inverts_bot (X : I ⥤ C) : Inverts ⊥ X := fun _ _ _ => False.elim

lemma IsLan.trans_marked_iff {f : DerivedHom X (u ⋙ Y)} (h : IsLan u f)
    {w : J ⥤ K} {Z : K ⥤ C} (g : DerivedHom Y (w ⋙ Z)) :
    MarkedLan R (u ⋙ w) (Y := Z) (f ≫ res u g) ↔ MarkedLan R w g :=
  (h.marked (inverts_bot _)).trans_iff (fun _ => inverts_bot _) g

lemma MarkedLan.hocolimEquiv {f : DerivedHom X (u ⋙ Y)} (h : MarkedLan V u f) :
    HocolimEquiv u f := by
  -- Maps into constants.
  intro a
  have c : Inverts V ((const J).obj a) := fun _ _ _ _ => WeakEq.id _
  exact ⟨fun _ _ => h.ext c, h.exists_desc c⟩

namespace LocalDiagramEquiv

lemma ff_iff :
    (∀ {Y Z : J ⥤ C}, Inverts V Y → Inverts V Z →
      Function.Bijective (fun f : DerivedHom Y Z => res u f)) ↔
    (∀ {Y : J ⥤ C}, Inverts V Y → MarkedLan V u (Y := Y) (𝟙 _)) := by
  constructor
  · intro h Y hY
    refine ⟨hY, ?_, ?_⟩
    · intro Z hZ g
      obtain ⟨a, ha⟩ := (h hY hZ).2 g
      exact ⟨a, (id_comp _).trans ha⟩
    · intro Z hZ a b e
      exact (h hY hZ).1 ((cancel_epi _).mp e)
  · intro h Y Z hY hZ
    constructor
    · exact fun _ _ e => (h hY).ext hZ (by simpa using e)
    · intro g
      obtain ⟨a, ha⟩ := (h hY).exists_desc hZ g
      exact ⟨a, (id_comp _).symm.trans ha⟩

lemma marked_id (h : LocalDiagramEquiv C W V u) (hY : Inverts V Y) :
    MarkedLan V u (Y := Y) (𝟙 _) :=
  ff_iff.mp h.ff hY

lemma marked_iso (h : LocalDiagramEquiv C W V u) (hY : Inverts V Y)
    (f : DerivedHom X (u ⋙ Y)) [IsIso f] : MarkedLan V u f := by
  simpa using (h.marked_id hY).pre f

lemma isIso (h : LocalDiagramEquiv C W V u) (hX : Inverts W X)
    {f : DerivedHom X (u ⋙ Y)} (hf : MarkedLan V u f) : IsIso f := by
  obtain ⟨Z, e, hZ, he⟩ := h.ess_surj hX
  let k := h.marked_iso hZ e
  have := k.isIso_desc hf
  rw [← k.fac hf.inverts f]
  infer_instance

lemma of_marked [Saturated C]
    (pre : ∀ {Y : J ⥤ C}, Inverts V Y → Inverts W (u ⋙ Y))
    (detects : ∀ {Y Z : J ⥤ C}, Inverts V Y → Inverts V Z →
      ∀ f : DerivedHom Y Z, IsIso (res u f) → IsIso f)
    (iso : ∀ {X : I ⥤ C}, Inverts W X →
      ∃ (Y : J ⥤ C) (f : DerivedHom X (u ⋙ Y)), MarkedLan V u f ∧ IsIso f) :
    LocalDiagramEquiv C W V u where
  pre := pre
  ff := by
    apply ff_iff.mpr
    intro Y hY
    obtain ⟨Z, f, k, hf⟩ := iso (pre hY)
    refine (k.iff_isIso_desc hY (𝟙 _)).mpr (detects k.inverts hY _ ?_)
    rw [← isIso_comp_left_iff f, k.fac]
    infer_instance
  ess_surj hX := by
    obtain ⟨Y, f, k, hf⟩ := iso hX
    exact ⟨Y, f, k.inverts, hf⟩

lemma of_ran
    (pre : ∀ {Y : J ⥤ C}, Inverts V Y → Inverts W (u ⋙ Y))
    (detects : ∀ {Y Z : J ⥤ C}, Inverts V Y → Inverts V Z →
      ∀ f : DerivedHom Y Z, IsIso (res u f) → IsIso f)
    (iso : ∀ {X : I ⥤ C}, Inverts W X →
      ∃ (Y : J ⥤ C) (f : DerivedHom (u ⋙ Y) X), IsRan u f ∧ Inverts V Y ∧ IsIso f) :
    LocalDiagramEquiv C W V u where
  pre := pre
  ff {Y Z} _ hZ := by
    obtain ⟨T, f, k, hT, hf⟩ := iso (pre hZ)
    have r : IsRan u (Y := Z) (𝟙 _) := by
      refine (k.iff_isIso_lift (𝟙 _)).mpr (detects hZ hT _ ?_)
      rw [← isIso_comp_right_iff _ f, k.fac]
      infer_instance
    refine ⟨fun _ _ e => r.ext (by simpa using e), ?_⟩
    intro g
    exact ⟨r.lift g, (comp_id _).symm.trans (r.fac g)⟩
  ess_surj hX := by
    obtain ⟨Y, f, _, hY, hf⟩ := iso hX
    exact ⟨Y, inv f, hY, by infer_instance⟩

end LocalDiagramEquiv

lemma hoEval_iso_along {j j' : J} (α : j ⟶ j')
    (hY : WeakEq (Y.map α)) (hZ : WeakEq (Z.map α)) (f : DerivedHom Y Z) :
    IsIso (hoEval j f) ↔ IsIso (hoEval j' f) := by
  have := hY.isIso
  have := hZ.isIso
  rw [← isIso_comp_right_iff _ (ho (Z.map α)), hoEval_natural, isIso_comp_left_iff]

lemma res_detects_essSurj [PointwiseConservative C] (u : I ⥤ J) [u.EssSurj]
    (f : DerivedHom Y Z) (hf : IsIso (res u f)) : IsIso f := by
  apply PointwiseConservative.pointwise
  intro j
  rw [← hoEval_iso_along (u.objObjPreimageIso j).hom (WeakEq.iso _) (WeakEq.iso _), ← hoEval_res]
  infer_instance

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

variable {C : Type u} [Category.{v} C] [Relative C]
variable {I J : Type} [SmallCategory I] [SmallCategory J]
variable [Finality C] [FlatSections C]

lemma Aspheric.cone_iff {X : I ⥤ C} (h : Aspheric I) {x : C}
    (hX : Inverts ⊤ X) (p : DerivedHom ((const I).obj x) X) :
    IsHolim p ↔ IsIso p := by
  constructor
  · intro hp
    obtain ⟨y, q, hq⟩ := FlatSections.constant h X hX
    have g : IsHolim (inv q) := by simpa only [id_comp] using (h.isCone y).post (inv q)
    have := g.isIso_lift hp
    rw [← g.fac p]
    infer_instance
  · intro _
    simpa only [id_comp] using (h.isCone x).post p

namespace CommaTest

variable [Saturated C] [PointwiseConservative C]
variable (W : MorphismProperty I) (u : I ⥤ J)
variable {V : MorphismProperty J}

def Left : Prop :=
  ∀ i : I, ∃ (K : Type) (_ : SmallCategory K)
    (v : K ⥤ CostructuredArrow u (u.obj i)) (k : K),
    v.obj k = CostructuredArrow.mk (𝟙 _) ∧
    Aspheric K ∧ HomotopyFinal v ∧
    ∀ ⦃x y : K⦄ (f : x ⟶ y), W (v.map f).left

def Right : Prop :=
  ∀ i : I, ∃ (K : Type) (_ : SmallCategory K)
    (v : K ⥤ StructuredArrow (u.obj i) u) (k : K),
    v.obj k = StructuredArrow.mk (𝟙 _) ∧
    Aspheric K ∧ HomotopyInitial v ∧
    ∀ ⦃x y : K⦄ (f : x ⟶ y), W (v.map f).right

variable {W u}

lemma Left.localDiagramEquiv [ExtendsLeft C]
    (h : Left W u) (s : Function.Surjective u.obj)
    (r : ∀ Y : J ⥤ C, Inverts W (u ⋙ Y) ↔ Inverts V Y) :
    LocalDiagramEquiv C W V u := by
  have := essSurj_of_surj s
  refine LocalDiagramEquiv.of_marked (fun a => (r _).mpr a)
    (fun _ _ => res_detects_essSurj u) ?_
  intro X hX
  obtain ⟨Y, f, hf⟩ := lan_exists u X
  have iso : IsIso f := by
    refine PointwiseConservative.pointwise f fun i => ?_
    obtain ⟨K, _, v, k, e, t, b, m⟩ := h i
    have hv := (b.preservesHocolim _).cocone (hf.pointwise (u.obj i))
    have := (t.cocone_iff (by exact fun _ _ g _ => hX _ (m g)) _).mp hv
    have l : IsIso (hoEval (v.obj k) (leftAt u f _)) := by rw [← hoEval_res]; infer_instance
    rwa [e, hoEval_leftAt_self] at l
  exact ⟨Y, f, hf.marked ((r _).mp ((inverts_iso_iff W f).mp hX)), iso⟩

lemma Right.localDiagramEquiv [ExtendsRight C] [Initiality C]
    (h : Right W u) (s : Function.Surjective u.obj)
    (r : ∀ Y : J ⥤ C, Inverts W (u ⋙ Y) ↔ Inverts V Y) :
    LocalDiagramEquiv C W V u := by
  have := essSurj_of_surj s
  refine LocalDiagramEquiv.of_ran (fun a => (r _).mpr a)
    (fun _ _ => res_detects_essSurj u) ?_
  intro X hX
  obtain ⟨Y, f, hf⟩ := ran_exists u X
  have iso : IsIso f := by
    refine PointwiseConservative.pointwise f fun i => ?_
    obtain ⟨K, _, v, k, e, t, b, m⟩ := h i
    have hv := (b.preservesHocolim _).cone (hf.pointwise (u.obj i))
    have := (t.cone_iff (by exact fun _ _ g _ => hX _ (m g)) _).mp hv
    have l : IsIso (hoEval (v.obj k) (rightAt u f _)) := by rw [← hoEval_res]; infer_instance
    rwa [e, hoEval_rightAt_self] at l
  exact ⟨Y, f, hf, (r _).mp ((inverts_iso_iff W f).mpr hX), iso⟩

end CommaTest

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG.Displayed

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open StructuredArrow
variable {I : Type} [SmallCategory I] (W : Displayed.{0, 0, 0, 0} I)

def fiberToComma (i) : W.FiberCat i ⥤ StructuredArrow i W.fst where
  obj x := StructuredArrow.mk (Y := (⟨i, x.val⟩ : W.Total)) (𝟙 i)
  map f := StructuredArrow.homMk (totalHom f) (id_comp _)
  map_id _ := rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ (totalHom_comp ..)

namespace HasPrecartesianLifts

variable {W}

lemma fiberToComma_homotopyInitial (h : W.HasPrecartesianLifts) (i) :
    HomotopyInitial (W.fiberToComma i) := by
  intro t
  obtain ⟨x, a, l⟩ := h t.hom t.right.val
  let x' : W.FiberCat i := ⟨x⟩
  let pt : CostructuredArrow (W.fiberToComma i) t :=
    CostructuredArrow.mk (show (W.fiberToComma i).obj x' ⟶ t from
      StructuredArrow.homMk (totalHom a) (id_comp _))
  refine Aspheric.isTerminal (i := pt) ?_
  have ne (b : CostructuredArrow (W.fiberToComma i) t) : Nonempty (b ⟶ pt) := by
    have e : b.hom.right.base = t.hom := (id_comp _).symm.trans (StructuredArrow.w b.hom)
    obtain ⟨g, eq⟩ := exists_overHom b.hom.right e
    obtain ⟨v, rfl⟩ := (l _).2 g
    exact ⟨CostructuredArrow.homMk v (StructuredArrow.hom_ext _ _
      ((totalHom_comp v a (id_comp _)).symm.trans eq))⟩
  refine Limits.IsTerminal.ofUniqueHom (fun b => (ne b).some) ?_
  intro b α
  refine CostructuredArrow.hom_ext _ _ ((l _).1 (via_totalHom ?_))
  rw [totalHom_comp, totalHom_comp]
  exact congrArg (·.right) ((CostructuredArrow.w α).trans (CostructuredArrow.w _).symm)

variable (h : W.HasPrecartesianLifts) (m : ∀ i, Aspheric (W.FiberCat i))

include h m in
theorem homotopyFinal : HomotopyFinal W.fst :=
  fun i => (h.fiberToComma_homotopyInitial i).aspheric_iff.mp (m i)

universe v u

variable (C : Type u) [Category.{v} C] [Relative C]
  [Saturated C] [PointwiseConservative C] [Finality C] [FlatSections C]
  [Initiality C] [ExtendsRight C]

include h m in
theorem localDiagramEquiv (V : MorphismProperty I) (id : ∀ i, V (𝟙 i)) :
    LocalDiagramEquiv C (V.inverseImage W.fst) V W.fst := by
  refine CommaTest.Right.localDiagramEquiv (fun x =>
    ⟨_, _, W.fiberToComma x.base, ⟨x.val⟩, rfl, m _, h.fiberToComma_homotopyInitial _, fun _ _ _ => id _⟩)
    (fun i => ⟨⟨_, (m i).nonempty.some.val⟩, rfl⟩) ?_
  intro Y
  refine ⟨?_, fun s _ _ _ hf => s _ hf⟩
  intro s i j f hf
  obtain ⟨x, a, _⟩ := h f (m j).nonempty.some.val
  exact s (totalHom a) hf

end HasPrecartesianLifts

end

end OAI.CategoryTheory.DG.Displayed
