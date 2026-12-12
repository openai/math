import OAI.CategoryTheory.DG.ConnectedCovers
import OAI.CategoryTheory.DG.LocalDiagramCriteria
import OAI.CategoryTheory.DG.SimplicialHomotopy.LocalSystems

/-!
Interchanging chains in the base and simplices in the fibers proves the string criterion for descent
of local diagrams.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

universe v u

/-! ## Gluing equivalence over a base -/

section

variable {I : Type} [SmallCategory I]
  {B : I → Type} [∀ i, SmallCategory (B i)]
  {D : I → Type} [∀ i, SmallCategory (D i)]
  {s : IndexedCat B} {t : IndexedCat D}

section

variable {C : Type u} [Category.{v} C] [Relative C]

lemma markedLan_id {W : MorphismProperty I} {X Y : I ⥤ C} (p : DerivedHom X Y) :
    MarkedLan W (𝟭 I) (Y := Y) p ↔ Inverts W Y ∧ ∀ Z : I ⥤ C, Inverts W Z →
      Function.Bijective (fun a : DerivedHom Y Z => p ≫ a) := by
  constructor
  · intro h
    exact ⟨h.inverts, fun _ hZ =>
      ⟨fun _ _ e => h.ext hZ (by simpa), fun g => by simpa using h.exists_desc hZ g⟩⟩
  · rintro ⟨hY, h⟩
    exact ⟨hY, fun hZ g => by simpa using (h _ hZ).2 g,
      fun hZ _ _ e => (h _ hZ).1 (by simpa using e)⟩

lemma markedLan_res_id {J : Type} [SmallCategory J] {V : MorphismProperty J}
    {X Y : J ⥤ C} {p : DerivedHom X Y} (h : MarkedLan V (𝟭 J) (Y := Y) p)
    {u : I ⥤ J} {W : MorphismProperty I} (hY : Inverts W (u ⋙ Y))
    (hr : ∀ {A : I ⥤ C}, Inverts W A →
      ∃ (T : J ⥤ C) (q : DerivedHom (u ⋙ T) A), IsRan u q ∧ Inverts V T) :
    MarkedLan W (𝟭 I) (Y := u ⋙ Y) (res u p) := by
  rw [markedLan_id]
  refine ⟨hY, fun A hA => ?_⟩
  obtain ⟨T, q, r, hT⟩ := hr hA
  have h' := ((markedLan_id p).mp h).2 T hT
  have k (Z : J ⥤ C) : Function.Bijective (fun a : DerivedHom Z T => res u a ≫ q) :=
    ⟨fun _ _ => r.ext, r.exists_lift⟩
  rw [← (k Y).of_comp_iff]
  simpa only [Function.comp_def, HoAction.comp, assoc] using (k X).comp h'

namespace Grothendieck

inductive Marked (s : IndexedCat B) (W : ∀ i, MorphismProperty (B i))
    (S : MorphismProperty I) : {x y : Grothendieck s} → (x ⟶ y) → Prop where
  | fiberInclusion {i : I} {b b' : B i} (g : b ⟶ b') (hw : W i g) : Marked s W S ((fiberInclusion s i).map g)
  | lift {i j : I} (a : i ⟶ j) (h : S a) (b : B i) : Marked s W S (lift s a b)

def marking (s : IndexedCat B) (W : ∀ i, MorphismProperty (B i))
    (S : MorphismProperty I) : MorphismProperty (Grothendieck s) := fun _ _ => Marked s W S

variable {W : ∀ i, MorphismProperty (B i)} {S : MorphismProperty I} {X : Grothendieck s ⥤ C}

lemma inverts_marking :
    Inverts (marking s W S) X ↔ (∀ i, Inverts (W i) (fiberInclusion s i ⋙ X)) ∧
      ∀ {i j : I} (a : i ⟶ j), S a → ∀ b, WeakEq (X.map (lift s a b)) := by
  constructor
  · exact fun h => ⟨fun _ _ _ g hw => h _ (.fiberInclusion g hw), fun a ha b => h _ (.lift a ha b)⟩
  · rintro ⟨h,k⟩ _ _ _ (⟨g,hw⟩|⟨a,ha,b⟩)
    · exact h _ g hw
    · exact k a ha b

lemma inverts_marking_bot :
    Inverts (marking s W ⊥) X ↔ ∀ i, Inverts (W i) (fiberInclusion s i ⋙ X) :=
  inverts_marking.trans ⟨And.left, fun h => ⟨h, fun _ => False.elim⟩⟩

lemma inverts_marking_cocart :
    Inverts (marking s (fun _ => ⊥) ⊤) X ↔ Inverts (cocart s) X := by
  rw [inverts_marking]
  exact ⟨fun h _ _ _ => InvertsCocart.cocart (X := X) (fun _ _ a => h.2 a trivial),
    fun h => ⟨fun _ => inverts_bot _, fun _ _ _ => h _ (cocart_lift ..)⟩⟩

def PreservesMarking (s : IndexedCat B) (W : ∀ i, MorphismProperty (B i)) : Prop :=
  ∀ {i j : I} (a : i ⟶ j) {b b' : B i} (g : b ⟶ b'), W i g → W j ((s.act a).map g)

lemma markedLan_fiberInclusion [ExtendsRight C] [Saturated C] (hw : PreservesMarking s W)
    {Y : Grothendieck s ⥤ C} {p : DerivedHom X Y} (h : MarkedLan (marking s W ⊥) (𝟭 _) (Y := Y) p)
    (i : I) : MarkedLan (W i) (𝟭 _) (Y := fiberInclusion s i ⋙ Y) (res (fiberInclusion s i) p) := by
  apply markedLan_res_id h ((inverts_marking_bot.mp h.inverts) i)
  intro A hA
  obtain ⟨T, q, r, _⟩ := ExtendsRight.local_ran (fiberInclusion s i) A
  exact ⟨T, q, r, inverts_marking_bot.mpr fun _ _ _ g hg =>
    Saturated.sat _ (ran_fiberInclusion_iso r g (fun a => hA _ (hw a g hg)))⟩

end Grothendieck
end

namespace IndexedCat.Change
open Grothendieck

variable (c : s.Change t (𝟭 I))
  {W : ∀ i, MorphismProperty (B i)} {V : ∀ i, MorphismProperty (D i)}

lemma localDiagramEquiv_vertical (hv : PreservesMarking t V)
    (h : ∀ i, LocalDiagramEquiv SmallSSet (W i) (V i) (c.fiberMap i)) :
    LocalDiagramEquiv SmallSSet (marking s W ⊥) (marking t V ⊥) c.totalMap := by
  apply LocalDiagramEquiv.of_marked
  · intro Y hY
    rw [inverts_marking_bot] at hY ⊢
    intro i
    rw [← Functor.assoc, c.totalMap_fiberInclusion]
    exact (h i).pre (hY i)
  · intro Y Z hY hZ f hf
    rw [inverts_marking_bot] at hY hZ
    rw [iso_fiberwise] at hf ⊢
    intro i
    apply (h i).detects (hY i) (hZ i)
    specialize hf i
    rw [← res_comp] at hf
    change IsIso (res (fiberInclusion s i ⋙ c.totalMap) f) at hf
    rw [c.totalMap_fiberInclusion, res_comp] at hf
    exact hf
  · intro X hX
    obtain ⟨Y, f, hf, _⟩ := ExtendsLeft.local_lan c.totalMap X
    obtain ⟨Z, p, hp⟩ := SimplicialHomotopy.HasInverters.reflect (marking t V ⊥) Y
    replace hp := (markedLan_id _).mpr hp
    refine ⟨Z, f ≫ res c.totalMap p, (hf.trans_marked_iff (w := 𝟭 _) p).mpr hp, ?_⟩
    rw [c.onFiber_iso_iff]
    intro i
    rw [onFiber_post]
    exact (h i).isIso (inverts_marking_bot.mp hX i)
      ((((c.lan_iff _).mp hf i).trans_marked_iff (w := 𝟭 _) _).mpr
        (markedLan_fiberInclusion hv hp i))

lemma step_totalMap_iff {i j : I} (a : i ⟶ j) (b : B i) (Y : Grothendieck t ⥤ SmallSSet) :
    WeakEq ((c.totalMap ⋙ Y).map (lift s a b)) ↔
      WeakEq (Y.map (lift t a ((c.fiberMap i).obj b))) := by
  have k {x y : Grothendieck t} (f : x ⟶ y) (hf : cocart t f) :
      WeakEq (Y.map f) ↔ WeakEq (Y.map (lift t f.base x.fiber)) := by
    have := (mem_cocart_iff f).mp hf
    have w := WeakEq.iso ((fiberInclusion t _ ⋙ Y).map f.fiber)
    nth_rw 1 [← factor t f]
    rw [Y.map_comp]
    exact w.left
  exact k _ (cocart_move c _ (lift_cocart s a b))

lemma localDiagramEquiv_sections (hv : PreservesMarking t V)
    (h : ∀ i, LocalDiagramEquiv SmallSSet (W i) (V i) (c.fiberMap i)) (S : MorphismProperty I) :
    LocalDiagramEquiv SmallSSet (marking s W S) (marking t V S) c.totalMap := by
  apply (c.localDiagramEquiv_vertical hv h).narrow
  · exact fun hx => inverts_marking_bot.mpr (inverts_marking.mp hx).1
  · exact fun hy => inverts_marking_bot.mpr (inverts_marking.mp hy).1
  intro Y hY
  have hR := inverts_marking_bot.mp ((c.localDiagramEquiv_vertical hv h).pre hY)
  rw [inverts_marking_bot] at hY
  rw [inverts_marking, inverts_marking]
  refine ⟨fun h' => ⟨hY, ?_⟩, fun h' => ⟨hR, fun a ha b =>
    (step_totalMap_iff ..).mpr (h'.2 a ha _)⟩⟩
  intro i j a ha
  change WeakEq (whiskerRight (liftNat a) Y)
  rw [Saturated.weakEq_iff]
  apply (h i).detects (hY i) (fun _ _ g hg => hY j _ (hv a g hg))
  rw [res_ho, ← Saturated.weakEq_iff]
  exact fun b => (step_totalMap_iff ..).mp (h'.2 a ha b)

end IndexedCat.Change

end

/-! ## Localization at the first vertex -/

section

open SimplexCategory Limits

abbrev NerveSimplices (B : Type) [SmallCategory B] := (nerve B).Elements

namespace NerveSimplices

variable {B D : Type} [SmallCategory B] [SmallCategory D]
  {x y z : NerveSimplices B}

abbrev dim (x : NerveSimplices B) := x.1.unop.len

abbrev chain (x : NerveSimplices B) : ComposableArrows B x.dim := x.2

lemma first_eq (f : x ⟶ y) :
    x.chain.obj (f.1.unop 0) = y.chain.obj 0 :=
  congrArg (fun T : ComposableArrows B y.dim => T.obj 0) f.2

abbrev start : MorphismProperty SimplexCategoryᵒᵖ :=
  fun _ _ a => a.unop 0 = 0

abbrev starts (B : Type) [SmallCategory B] : MorphismProperty (NerveSimplices B) :=
  fun _ _ f => start f.1

def first (B : Type) [SmallCategory B] : NerveSimplices B ⥤ B where
  obj x := x.chain.obj 0
  map {x} _ f := x.chain.map (homOfLE (Fin.zero_le _)) ≫ eqToHom (first_eq f)
  map_id x := by erw [eqToHom_refl, comp_id]; exact x.chain.map_id _
  map_comp := by
    rintro x @⟨n, Y⟩ @⟨m, Z⟩ ⟨a, h⟩ ⟨b, k⟩
    change x.obj ⟶ n at a
    change n ⟶ m at b
    change (nerve B).map a x.val = Y at h
    change (nerve B).map b Y = Z at k
    subst Y
    subst Z
    erw [eqToHom_refl, eqToHom_refl, comp_id, comp_id, comp_id]
    exact x.chain.map_comp _ _

abbrev post (F : B ⥤ D) : NerveSimplices B ⥤ NerveSimplices D :=
  (nerveMap F).mapElements

lemma natural (F : B ⥤ D) : first B ⋙ F = post F ⋙ first D := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  simp [first, eqToHom_map]
  rfl

lemma firstEq_zero (f : x ⟶ y) (hf : starts B f) :
    (first B).obj x = (first B).obj y :=
  (congrArg x.chain.obj hf.symm).trans (first_eq f)

lemma first_map_zero (f : x ⟶ y) (hf : starts B f) :
    (first B).map f = eqToHom (firstEq_zero f hf) := by
  have e : homOfLE (Fin.zero_le (f.1.unop 0)) = eqToHom hf.symm := Subsingleton.elim _ _
  simp [first, e, eqToHom_map]

structure Based (b : B) where
  flag : NerveSimplices B
  first_eq : (first B).obj flag = b

variable {b : B}

instance : SmallCategory (Based b) where
  Hom v w := {f : v.flag ⟶ w.flag // starts B f}
  id _ := ⟨𝟙 _, rfl⟩
  comp f g := ⟨f.1 ≫ g.1,
    (congrArg (fun i => f.1.1.unop i) g.2).trans f.2⟩
  id_comp f := Subtype.ext (id_comp f.1)
  comp_id f := Subtype.ext (comp_id f.1)
  assoc f g h := Subtype.ext (assoc f.1 g.1 h.1)

def includeBased (b : B) : Based b ⥤ StructuredArrow b (first B) where
  obj v := StructuredArrow.mk (eqToHom v.first_eq.symm)
  map {v w} f := StructuredArrow.homMk f.1 (by
    change eqToHom v.first_eq.symm ≫ (first B).map f.1 = eqToHom w.first_eq.symm
    rw [first_map_zero f.1 f.2, eqToHom_trans])
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev prepend (s : StructuredArrow b (first B)) : Based b :=
  ⟨(nerve B).elementsMk (.op (SimplexCategory.mk (s.right.dim + 1))) (s.right.chain.precomp s.hom),
      rfl⟩

def skip (s : StructuredArrow b (first B)) :
    (includeBased b).obj (prepend s) ⟶ s :=
  StructuredArrow.homMk ⟨Quiver.Hom.op (SimplexCategory.Hom.mk
    ⟨Fin.succ, fun _ _ => Fin.succ_le_succ_iff.mpr⟩), rfl⟩
    (show 𝟙 _ ≫ s.hom ≫ 𝟙 _ = s.hom by simp)

def addZero {n k : SimplexCategory} (a : n ⟶ k) : (SimplexCategory.mk (n.len + 1)) ⟶ k :=
  SimplexCategory.Hom.mk ⟨Fin.cons 0 (fun i => a i), by
    intro i j h
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact False.elim (not_le_of_gt (Fin.succ_pos _) h)
      | succ j => exact a.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)⟩

def toPrepend {s : StructuredArrow b (first B)} {v : Based b}
    (g : (includeBased b).obj v ⟶ s) : v ⟶ prepend s := by
  refine ⟨⟨(addZero g.right.1.unop).op, ?_⟩, rfl⟩
  refine ComposableArrows.ext_succ v.first_eq g.right.2 ?_
  have e : eqToHom v.first_eq.symm ≫
      v.flag.chain.map (homOfLE (Fin.zero_le _)) ≫ eqToHom (first_eq g.right) = s.hom :=
    StructuredArrow.w g
  change v.flag.chain.map _ = eqToHom v.first_eq ≫ s.hom ≫ eqToHom (first_eq g.right).symm
  rw [← e]
  simp
  rfl

def prependEquiv (v : Based b) (s : StructuredArrow b (first B)) :
    ((includeBased b).obj v ⟶ s) ≃ (v ⟶ prepend s) where
  toFun := toPrepend
  invFun f := (includeBased b).map f ≫ skip s
  left_inv _ := StructuredArrow.hom_ext _ _
    (Functor.Elements.hom_ext (Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ (fun _ => rfl))))
  right_inv f := by
    refine Subtype.ext (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
          (ConcreteCategory.hom_ext _ _ ?_)))
    exact Fin.cases f.2.symm (fun _ => rfl)

instance (b : B) : (includeBased b).IsLeftAdjoint := by
  refine (Adjunction.adjunctionOfEquivRight prependEquiv ?_).isLeftAdjoint
  intro v w s f g
  apply (prependEquiv v s).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (includeBased b).map (f ≫ (prependEquiv w s) g) ≫ _
  rw [Functor.map_comp, assoc]
  exact congrArg ((includeBased b).map f ≫ ·) ((prependEquiv w s).symm_apply_apply _).symm

def vertex (b : B) : NerveSimplices B := (nerve B).elementsMk (.op ⟨0⟩) (ComposableArrows.mk₀ b)

def basedVertex (b : B) : Based b := ⟨vertex b, rfl⟩

def terminal (b : B) : IsTerminal (basedVertex b) :=
  IsTerminal.ofUniqueHom (fun v =>
    ⟨⟨(SimplexCategory.const _ _ 0).op, ComposableArrows.ext₀ v.first_eq⟩, rfl⟩)
    (by
      intro v f
      refine Subtype.ext (Functor.Elements.hom_ext (Quiver.Hom.unop_inj
            (ConcreteCategory.hom_ext _ _ ?_)))
      intro i
      obtain rfl : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
      exact f.2)

lemma ran_iso {X : NerveSimplices B ⥤ SmallSSet} {Y : B ⥤ SmallSSet}
    (hX : Inverts (starts B) X)
    {f : DerivedHom (first B ⋙ Y) X} (hf : IsRan (first B) f) :
    IsIso f := by
  apply PointwiseConservative.pointwise
  intro x
  let b := (first B).obj x
  let pick := (Functor.const (Discrete Unit)).obj (⟨x, rfl⟩ : Based b)
  have hw := (Aspheric.initial (Discrete Unit)).nerveMap_weakEq
    (Aspheric.isTerminal (terminal b)) pick
  have h : Inverts ⊤ (includeBased b ⋙ StructuredArrow.proj b (first B) ⋙ X) :=
    fun _ _ g _ => hX g.1 g.2
  have k := (SimplicialHomotopy.LocalSystems.preservesHolim hw h).cone
    ((PreservesHolim.of_adjunction (Adjunction.ofIsLeftAdjoint (includeBased b)) _).cone
      (hf.pointwise b))
  rw [isHolim_root_iff initialIsInitial, hoEval_res, hoEval_res] at k
  rw [← hoEval_rightAt_self (first B) f x]
  exact k

lemma localDiagramEquiv (B : Type) [SmallCategory B] :
    LocalDiagramEquiv SmallSSet (starts B) ⊥ (first B) := by
  apply LocalDiagramEquiv.of_ran
  · intro Y _ x y f hf
    rw [Functor.comp_map, first_map_zero f hf]
    exact WeakEq.iso _
  · intro Y Z _ _ f hf
    apply PointwiseConservative.pointwise
    intro b
    change IsIso (hoEval ((first B).obj (vertex b)) f)
    rw [← hoEval_res]
    infer_instance
  · intro X hX
    obtain ⟨Y,f,hf,_⟩ := ExtendsRight.local_ran (first B) X
    exact ⟨Y, f, hf, inverts_bot _, ran_iso hX hf⟩

end NerveSimplices

end

/-! ## Two views of the same category -/

variable {I J : Type} [SmallCategory I] [SmallCategory J]
  {B : I → Type} [∀ i, SmallCategory (B i)]
  {D : J → Type} [∀ j, SmallCategory (D j)]
  {s : IndexedCat B} {t : IndexedCat D} {u : I ⥤ J}

lemma LocalDiagramEquiv.of_equivalence [u.IsEquivalence]
    {C : Type u} [Category.{v} C] [Relative C] [Saturated C] [PointwiseConservative C]
      [ExtendsRight C]
    {W : MorphismProperty I} {V : MorphismProperty J}
    (h : ∀ Y : J ⥤ C, Inverts W (u ⋙ Y) ↔ Inverts V Y) :
    LocalDiagramEquiv C W V u := by
  apply LocalDiagramEquiv.of_ran ((h _).mpr) (fun _ _ => res_detects_essSurj u)
  intro X hX
  obtain ⟨Y, f, hf, _⟩ := ExtendsRight.local_ran u X
  have := hf.iso_ff
  exact ⟨Y, f, hf, (h Y).mp ((inverts_iso_iff W f).mpr hX), this⟩

lemma LocalDiagramEquiv.of_onto [u.Full] [u.Faithful] (hu : Function.Surjective u.obj)
    {C : Type u} [Category.{v} C] [Relative C] [Saturated C] [PointwiseConservative C]
      [ExtendsRight C]
    {W : MorphismProperty I} {V : MorphismProperty J}
    (h : ∀ {i i' : I} (f : i ⟶ i'), W f ↔ V (u.map f)) :
    LocalDiagramEquiv C W V u := by
  let : u.IsEquivalence := { essSurj := ⟨fun j =>
    by obtain ⟨i,rfl⟩ := hu j; exact ⟨i,⟨Iso.refl _⟩⟩⟩ }
  apply LocalDiagramEquiv.of_equivalence
  intro Y
  refine ⟨fun k j j' g => ?_, fun k _ _ f hf => k _ ((h f).mp hf)⟩
  obtain ⟨i, rfl⟩ := hu j
  obtain ⟨i', rfl⟩ := hu j'
  obtain ⟨f, rfl⟩ := u.map_surjective g
  exact fun hg => k f ((h f).mpr hg)

namespace NerveSimplices

abbrev project (B : Type) [SmallCategory B] : NerveSimplices B ⥤ SimplexCategoryᵒᵖ :=
  Functor.Elements.π _

lemma project_cast {B : Type} [SmallCategory B] {x y z : NerveSimplices B}
    (e : x = y) (g : y ⟶ z) :
    (Grothendieck.castSrc e g).1 = eqToHom (congrArg Functor.Elements.obj e) ≫ g.1 := by
  subst y; simp

end NerveSimplices

namespace IndexedCat
open NerveSimplices Grothendieck

def simplices (s : IndexedCat B) : IndexedCat (fun i => NerveSimplices (B i)) where
  act a := post (s.act a)
  id_act i := by rw [s.id_act]; rfl
  comp_act a b := by rw [s.comp_act]; rfl

def Change.simplices (c : s.Change t u) : s.simplices.Change t.simplices u where
  fiberMap i := post (c.fiberMap i)
  match_act f := congrArg post (c.match_act f)

def firstSimplex (s : IndexedCat B) : s.simplices.Change s (𝟭 I) where
  fiberMap _ := first _
  match_act _ := natural _

lemma simplices_first_square (c : s.Change t u) :
    s.firstSimplex.totalMap ⋙ c.totalMap = c.simplices.totalMap ⋙ t.firstSimplex.totalMap := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  simp only [Functor.comp_map, eqToHom_refl, id_comp, comp_id]
  refine Grothendieck.ext rfl ?_
  simp [eqToHom_map]
  congr 1
  have h := cast_map (natural (c.fiberMap y.base)) f.fiber
  erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp] at h
  exact h

def simplexStarts (s : IndexedCat B) : MorphismProperty (Grothendieck s.simplices) :=
  fun _ _ f => start f.fiber.1

lemma inverts_simplexStarts (X : Grothendieck s.simplices ⥤ SmallSSet) :
    Inverts (marking s.simplices (fun _ => starts _) ⊤) X ↔ Inverts s.simplexStarts X := by
  rw [inverts_marking]
  constructor
  · rintro ⟨hv, hs⟩ _ _ f hf
    rw [← factor s.simplices f, X.map_comp]
    exact (hs f.base trivial _).comp (hv _ f.fiber hf)
  · intro h
    refine ⟨fun i x _ g hg => h _ ?_, fun _ _ _ => h _ rfl⟩
    change start (castSrc (by simp : (s.simplices.act (𝟙 i)).obj x = x) g).1
    erw [project_cast, eqToHom_refl, id_comp]
    exact hg

lemma localDiagramEquiv_firstSimplex (s : IndexedCat B) :
    LocalDiagramEquiv SmallSSet s.simplexStarts (cocart s) s.firstSimplex.totalMap :=
  ((s.firstSimplex.localDiagramEquiv_sections (by intro _ _ _ _ _ _ h; exact h)
    (fun _ => localDiagramEquiv _) ⊤).remark _ inverts_simplexStarts).retarget _
      (fun _ => inverts_marking_cocart)

def restrictChain (s : IndexedCat B) {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    s.chains m.unop.len ⟶ s.chains n.unop.len where
  app i := (nerve (B i)).map a
  naturality _ _ _ := rfl

def levels (s : IndexedCat B) :
    IndexedCat (fun n : SimplexCategoryᵒᵖ => (s.chains n.unop.len).Elements) where
  act a := (s.restrictChain a).mapElements
  id_act _ := rfl
  comp_act _ _ := rfl

def Change.levels (c : s.Change t u) : s.levels.Change t.levels (𝟭 _) where
  fiberMap _ := mapElements u (c.chains _)
  match_act _ := rfl

lemma level_ext {x y : Grothendieck s.levels} {f g : x ⟶ y}
    (h : f.base = g.base)
    (k : (f.fiber.1 : x.fiber.1 ⟶ y.fiber.1) = g.fiber.1) : f = g := by
  obtain ⟨a, p⟩ := f
  obtain ⟨b, q⟩ := g
  change a = b at h
  subst b
  obtain rfl : p = q := Functor.Elements.hom_ext k
  rfl

def interchange (s : IndexedCat B) : Grothendieck s.simplices ⥤ Grothendieck s.levels where
  obj x := ⟨x.fiber.1, Functor.elementsMk _ x.base x.fiber.2⟩
  map f := ⟨f.fiber.1, f.base, f.fiber.2⟩
  map_id x := by
    refine level_ext ?_ rfl
    exact eqToHom_map (project (B x.base))
      (by simp : (s.simplices.act (𝟙 x.base)).obj x.fiber = x.fiber)
  map_comp f g := by
    refine level_ext ?_ rfl
    change (f ≫ g).fiber.1 = f.fiber.1 ≫ g.fiber.1
    dsimp only [CategoryStruct.comp, Hom.comp]
    erw [project_cast, eqToHom_refl, id_comp]
    rfl

instance (s : IndexedCat B) : (interchange s).Full where
  map_surjective g := ⟨⟨g.fiber.1, g.base, g.fiber.2⟩, rfl⟩

instance (s : IndexedCat B) : (interchange s).Faithful where
  map_injective {_ _} := Function.LeftInverse.injective (g :=
    fun g => ⟨g.fiber.1, g.base, g.fiber.2⟩) (fun _ => rfl)

def levelStarts (s : IndexedCat B) : MorphismProperty (Grothendieck s.levels) :=
  fun _ _ f => start f.base

lemma localDiagramEquiv_interchange (s : IndexedCat B) :
    LocalDiagramEquiv SmallSSet s.simplexStarts s.levelStarts s.interchange :=
  LocalDiagramEquiv.of_onto (fun y => ⟨⟨y.fiber.1, Functor.elementsMk _ y.base y.fiber.2⟩, rfl⟩)
    (fun _ => Iff.rfl)

lemma interchange_square (c : s.Change t u) :
    c.simplices.totalMap ⋙ t.interchange = s.interchange ⋙ c.levels.totalMap := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  simp only [eqToHom_refl, id_comp, comp_id, Functor.comp_map]
  refine level_ext ?_ rfl
  change (castSrc (c.simplices.agree f.base _) ((c.simplices.fiberMap _).map f.fiber)).1 = _
  erw [project_cast, eqToHom_refl, id_comp]
  rfl

lemma inverts_levelStarts (Y : Grothendieck s.levels ⥤ SmallSSet) :
    Inverts (marking s.levels (fun _ => ⊤) start) Y ↔ Inverts s.levelStarts Y := by
  rw [inverts_marking]
  refine ⟨?_, fun h => ⟨fun _ _ _ _ _ => h _ rfl, fun _ ha _ => h _ ha⟩⟩
  rintro ⟨hv, hs⟩ _ _ f hf
  rw [← factor _ f, Y.map_comp]
  exact (hs f.base hf _).comp (hv _ f.fiber trivial)

lemma localDiagramEquiv_levels
    {c : s.Change t u} (h : c.StringEquivalences) :
    LocalDiagramEquiv SmallSSet s.levelStarts t.levelStarts c.levels.totalMap := by
  refine ((c.levels.localDiagramEquiv_sections ?_ ?_ start).remark _
    inverts_levelStarts).retarget _ inverts_levelStarts
  · intro _ _ _ _ _ _ _
    trivial
  · intro i
    have hw : WeakEq (nerveMap (c.levels.fiberMap i)) :=
      (hocolimEquivD_iff ..).mp ((c.strings_iff_chains.mp h) i.unop.len)
    exact ⟨fun hY _ _ _ _ => hY _ trivial, SimplicialHomotopy.LocalSystems.ff hw,
      SimplicialHomotopy.LocalSystems.ess_surj hw⟩

instance : ElementsComparison.StringTest where
  localDiagramEquiv _ := by
    rename_i s t u c h
    have q : LocalDiagramEquiv SmallSSet s.simplexStarts t.simplexStarts c.simplices.totalMap := by
      apply t.localDiagramEquiv_interchange.left
      rw [interchange_square]
      exact s.localDiagramEquiv_interchange.comp (localDiagramEquiv_levels h)
    apply s.localDiagramEquiv_firstSimplex.right
    · rw [simplices_first_square]
      exact q.comp t.localDiagramEquiv_firstSimplex
    · exact fun hY => (hY.stable.res c).inverts

end IndexedCat

end

end OAI.CategoryTheory.DG
