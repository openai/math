import OAI.CategoryTheory.DG.ChangeOfIndex
import OAI.CategoryTheory.DG.LocalDiagramCriteria

/-!
A resolution of a labeled diagram transports the right Kan extension along maps of substitutions.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Functor OAI.CategoryTheory.DG
open Category Opposite
local notation "Δ" => SimplexCategory

structure OperationCategory where
  Color : Type
  Op : Topology.Prism → Color → Color → Type
  id (P a) : Op P a a
  seq {P a b c} : Op P a b → Op P b c → Op P a c
  id_seq {P a b} (f : Op P a b) : seq (id _ _) f = f
  seq_id {P a b} (f : Op P a b) : seq f (id _ _) = f
  seq_seq {P a b c d} (f : Op P a b) (g : Op P b c) (h : Op P c d) :
    seq (seq f g) h = seq f (seq g h)
  pull {P Q : Topology.Prism} {a b} (r : Q ⟶ P) : Op P a b → Op Q a b
  pull_id {P Q} (r : Q ⟶ P) (a) : pull r (id _ a) = id _ a

  pull_seq {P Q a b c} (r : Q ⟶ P) (f : Op P a b) (g : Op P b c) :
    pull r (seq f g) = seq (pull r f) (pull r g)
  id_pull {P a b} (f : Op P a b) : pull (𝟙 P) f = f
  pull_pull {P Q R a b} (r : Q ⟶ P) (s : R ⟶ Q) (f : Op P a b) :
    pull s (pull r f) = pull (s ≫ r) f

structure ActionSystem (A : OperationCategory) where
  State : Topology.Prism → A.Color → Type
  act {P Q : Topology.Prism} {a b} (r : Q ⟶ P) (f : A.Op Q a b) : State P a → State Q b
  unit {P a} (x : State P a) : act (𝟙 _) (A.id _ _) x = x
  assoc {P Q R : Topology.Prism} {a b c} (r : Q ⟶ P) (s : R ⟶ Q)
    (f : A.Op Q a b) (g : A.Op R b c) (x : State P a) :
    act s g (act r f x) = act (s ≫ r) (A.seq (A.pull s f) g) x

variable {A B : OperationCategory} {X : ActionSystem A} {Y : ActionSystem B}

structure Element (X : ActionSystem A) where
  prism : Topology.Prism
  color : A.Color
  state : X.State prism color

namespace Element

structure Hom (x y : Element X) where
  base : y.prism ⟶ x.prism
  operation : A.Op y.prism x.color y.color
  act_eq : X.act base operation x.state = y.state

lemma Hom.ext {x y : Element X} {f g : Hom x y}
    (b : f.base = g.base) (c : f.operation = g.operation) : f = g := by
  cases f; cases g; cases b; cases c; rfl

instance : SmallCategory (Element X) where
  Hom := Hom
  id x := ⟨𝟙 _, A.id _ _, X.unit x.state⟩
  comp f g := ⟨g.base ≫ f.base, A.seq (A.pull g.base f.operation) g.operation,
    by rw [← X.assoc, f.act_eq, g.act_eq]⟩
  id_comp _ := Hom.ext (comp_id _) (by simp [A.pull_id, A.id_seq])
  comp_id _ := Hom.ext (id_comp _) (by simp [A.id_pull, A.seq_id])
  assoc _ _ _ := Hom.ext (assoc ..).symm (by simp [A.pull_seq, A.pull_pull, A.seq_seq])

lemma ext {x y : Element X} {f g : x ⟶ y} (b : f.base = g.base) (c : f.operation = g.operation) :
    f = g := Hom.ext b c

def pull (x : Element X) {Q} (r : Q ⟶ x.prism) : Element X :=
  ⟨Q, x.color, X.act r (A.id _ _) x.state⟩

def pullHom (x : Element X) {Q} (r : Q ⟶ x.prism) : x ⟶ x.pull r :=
  ⟨r, A.id _ _, rfl⟩

def InvertsPullbacks (F : Element X ⥤ SmallSSet) : Prop :=
  ∀ (x : Element X) (Q) (r : Q ⟶ x.prism), WeakEq (F.map (x.pullHom r))

/-- Compare states alone in a fixed prism and color. -/
def same {P a} {x y : X.State P a} (h : x = y) :
    (⟨P, a, x⟩ : Element X) ⟶ (⟨P, a, y⟩ : Element X) :=
  ⟨𝟙 _, A.id _ _, (X.unit x).trans h⟩

instance {P a} {x y : X.State P a} (h : x = y) : IsIso (same h) := by
  subst y; exact IsIso.id _

lemma fixed {P a} {x y : X.State P a}
    (f : (⟨P, a, x⟩ : Element X) ⟶ ⟨P, a, y⟩) (hb : f.base = 𝟙 P) (hc : f.operation = A.id P a) :
    IsIso f := by
  have e := f.act_eq
  erw [hb, hc, X.unit] at e
  have : f = same (X := X) (show x = y from e) := ext hb hc
  rw [this]
  infer_instance

lemma InvertsPullbacks.edge {F : Element X ⥤ SmallSSet} (h : InvertsPullbacks F)
    (x : Element X) {Q} (y : X.State Q x.color) (f : x ⟶ ⟨Q, x.color, y⟩)
    (hc : f.operation = A.id _ x.color) :
    WeakEq (F.map f) := by
  have e := f.act_eq
  erw [hc] at e
  have hf : f = x.pullHom f.base ≫ same e :=
    ext (id_comp _).symm (by
      change _ = A.seq (A.pull (𝟙 _) _) (A.id ..)
      erw [A.seq_id, A.id_pull]
      exact hc)
  rw [hf, F.map_comp]
  exact WeakEq.comp (h _ _ _) (.iso _)

lemma slide {P Q a b} {x y : X.State P a} {z w : X.State Q b}
    (e : x = y) (e' : z = w)
    {f : (⟨P, a, x⟩ : Element X) ⟶ ⟨Q, b, z⟩}
    {g : (⟨P, a, y⟩ : Element X) ⟶ ⟨Q, b, w⟩}
    (hb : f.base = g.base) (hc : f.operation = g.operation) :
    f = eqToHom (congrArg _ e) ≫ g ≫ eqToHom (congrArg _ e'.symm) := by
  subst y w
  simpa using ext hb hc

end Element

structure OperationCategory.Change (A B : OperationCategory) where
  recolor : A.Color → B.Color
  act {P a b} : A.Op P a b → B.Op P (recolor a) (recolor b)
  id (P a) : act (A.id P a) = B.id _ _
  seq {P a b c} (f : A.Op P a b) (g : A.Op P b c) :
    act (A.seq f g) = B.seq (act f) (act g)
  pull {P Q a b} (r : Q ⟶ P) (f : A.Op P a b) :
    act (A.pull r f) = B.pull r (act f)

def OperationCategory.ident (A : OperationCategory) : A.Change A where
  recolor a := a
  act f := f
  id _ _ := rfl
  seq _ _ := rfl
  pull _ _ := rfl

structure ActionMap (c : A.Change B) (X : ActionSystem A) (Y : ActionSystem B) where
  mapState {P a} : X.State P a → Y.State P (c.recolor a)
  natural {P Q a b} (r : Q ⟶ P) (f : A.Op Q a b) (x : X.State P a) :
    mapState (X.act r f x) = Y.act r (c.act f) (mapState x)

variable {c : A.Change B}

def ActionMap.elementMap (u : ActionMap c X Y) : Element X ⥤ Element Y where
  obj x := ⟨x.prism, c.recolor x.color, u.mapState x.state⟩
  map f := ⟨f.base, c.act f.operation, by
    change Y.act _ _ (u.mapState _) = u.mapState _
    rw [← u.natural, f.act_eq]⟩
  map_id _ := Element.ext rfl (c.id ..)
  map_comp _ _ := Element.ext rfl (by
    change c.act (A.seq (A.pull _ _) _) = _
    rw [c.seq, c.pull]
    rfl)

lemma Element.InvertsPullbacks.pull (u : ActionMap c X Y) {F : Element Y ⥤ SmallSSet}
    (h : Element.InvertsPullbacks F) :
    Element.InvertsPullbacks (u.elementMap ⋙ F) := by
  intro x Q r
  exact h.edge (u.elementMap.obj x) (u.mapState (x.pull r).state) (u.elementMap.map (x.pullHom r))
    (c.id _ _)

namespace OperationCategory

structure Object (A : OperationCategory) (_ : Topology.Prismᵒᵖ) where
  color : A.Color

variable (A)

instance (P : Topology.Prismᵒᵖ) : SmallCategory (A.Object P) where
  Hom x y := A.Op P.unop x.color y.color
  id _ := A.id _ _
  comp := A.seq
  id_comp := A.id_seq
  comp_id := A.seq_id
  assoc := A.seq_seq

def shift : IndexedCat A.Object where
  act f := {
    obj x := ⟨x.color⟩
    map := A.pull f.unop
    map_id _ := A.pull_id _ _
    map_comp := A.pull_seq _
  }
  id_act _ := CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro x y f
    simp
    exact A.id_pull f)
  comp_act _ _ := CategoryTheory.Functor.ext (fun _ => rfl) (by
    intro x y f
    simp
    exact (A.pull_pull _ _ f).symm)

def constantColors : A.shift.ConstantObjects A.Color where
  obj _ a := ⟨a⟩
  agree _ _ := rfl
  bijective _ := ⟨fun _ _ => congrArg Object.color, fun x => ⟨x.color, rfl⟩⟩

end OperationCategory

namespace ActionSystem

variable (X)

def actionFunctor : Grothendieck A.shift ⥤ Type where
  obj x := X.State x.base.unop x.fiber.color
  map f := ↾X.act f.base.unop f.fiber
  map_id _ := by ext; exact X.unit _
  map_comp _ _ := by ext; exact (X.assoc _ _ _ _ _).symm

def toElement : X.actionFunctor.Elements ⥤ Element X where
  obj x := ⟨x.1.base.unop, x.1.fiber.color, x.2⟩
  map f := ⟨f.hom.base.unop, f.hom.fiber, f.map_val⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def ofElement : Element X ⥤ X.actionFunctor.Elements where
  obj x := X.actionFunctor.elementsMk ⟨op x.prism, ⟨x.color⟩⟩ x.state
  map f := ⟨⟨f.base.op, f.operation⟩, f.act_eq⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def elementsEquiv : X.actionFunctor.Elements ≌ Element X where
  functor := X.toElement
  inverse := X.ofElement
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := by simp

lemma test_read (F : Element X ⥤ SmallSSet) : PreservesHolim X.toElement F :=
  PreservesHolim.of_adjunction X.elementsEquiv.toAdjunction F

lemma test_stable {F : Element X ⥤ SmallSSet} (h : Element.InvertsPullbacks F) :
    Inverts (ElementsComparison.overSteps A.shift X.actionFunctor) (X.toElement ⋙ F) := by
  intro x y f hf
  let a := Grothendieck.lift A.shift f.hom.base x.1.fiber
  let b := (Grothendieck.fiberInclusion A.shift y.1.base).map f.hom.fiber
  have e : a ≫ b = f.hom := Grothendieck.factor ..
  let z := X.actionFunctor.elementsMk _ (X.actionFunctor.map a x.2)
  let s : x ⟶ z := ⟨a, rfl⟩
  let t : z ⟶ y := ⟨b, by
    change X.actionFunctor.map b (X.actionFunctor.map a _) = _
    rw [← X.actionFunctor.map_comp_apply, e]
    exact f.map_val⟩
  have : IsIso f.hom.fiber := (Grothendieck.mem_cocart_iff _).mp hf
  have : IsIso ((Functor.Elements.π X.actionFunctor).map t) := by
    exact (Grothendieck.iso_fiberInclusion_iff ..).mpr ((Grothendieck.mem_cocart_iff _).mp hf)
  have := isIso_of_reflects_iso t (Functor.Elements.π X.actionFunctor)
  rw [← show s ≫ t = f from CategoryTheory.Functor.Elements.Hom.ext e, Functor.map_comp]
  exact WeakEq.comp (h (X.toElement.obj x) _ f.hom.base.unop) (.iso _)

/-- Simplex restriction. -/
def singular (a : A.Color) : SmallSSet :=
  (Topology.Prism.simplexFunctor).op ⋙ A.constantColors.sec a ⋙ X.actionFunctor

end ActionSystem

namespace ActionMap

variable {Z : ActionSystem A} (u : ActionMap A.ident X Z)

def toNatTrans : X.actionFunctor ⟶ Z.actionFunctor where
  app _ := ↾u.mapState
  naturality _ _ _ := by ext; exact u.natural ..

def singular (a : A.Color) : X.singular a ⟶ Z.singular a :=
  whiskerLeft ((Topology.Prism.simplexFunctor).op ⋙ A.constantColors.sec a) u.toNatTrans

theorem rightKan_elementMap [ElementsComparison.ElementTest] (hw : ∀ a, WeakEq (u.singular a))
    {F : Element Z ⥤ SmallSSet} (h : Element.InvertsPullbacks F) :
    PreservesHolim u.elementMap F := by
  apply (X.test_read (u.elementMap ⋙ F)).then_iff.mp
  change PreservesHolim (u.toNatTrans.mapElements ⋙ Z.toElement) F
  refine ((Z.test_read F).before_iff _).mpr ?_
  exact ElementsComparison.ElementTest.preservesHolim A.constantColors u.toNatTrans hw
    (Z.test_stable h)

end ActionMap

structure Resolution (X : ActionSystem A) where
  level : Δᵒᵖ → ActionSystem A
  face {i j} (f : i ⟶ j) : ActionMap A.ident (level i) (level j)
  aug (i) : ActionMap A.ident (level i) X
  id {i P a} (x : (level i).State P a) : (face (𝟙 i)).mapState x = x
  comp {i j k P a} (f : i ⟶ j) (g : j ⟶ k) (x : (level i).State P a) :
    (face (f ≫ g)).mapState x = (face g).mapState ((face f).mapState x)
  comm {i j P a} (f : i ⟶ j) (x : (level i).State P a) :
    (aug _).mapState ((face f).mapState x) = (aug _).mapState x

namespace Resolution

variable (S : Resolution X)

def actionFunctor : Δᵒᵖ × Grothendieck A.shift ⥤ Type where
  obj q := (S.level q.1).State q.2.base.unop q.2.fiber.color
  map f := ↾fun x =>
    (S.level _).act f.2.base.unop f.2.fiber ((S.face f.1).mapState x)
  map_id q := by
    ext x
    change (S.level q.1).act (𝟙 _) (A.id _ _) ((S.face (𝟙 _)).mapState x) = x
    rw [ActionSystem.unit, S.id]
  map_comp f g := by
    ext x
    change (S.level _).act _ _ ((S.face (f.1 ≫ g.1)).mapState x) =
      (S.level _).act _ _ ((S.face g.1).mapState ((S.level _).act _ _ _))
    erw [S.comp, ActionMap.natural, ActionSystem.assoc]; rfl

def augmentation : S.actionFunctor ⟶ CategoryTheory.Prod.snd _ _ ⋙ X.actionFunctor where
  app q := ↾(S.aug q.1).mapState
  naturality _ _ f := by
    ext x
    change (S.aug _).mapState ((S.level _).act _ _ ((S.face f.1).mapState x)) =
      X.act _ _ ((S.aug _).mapState x)
    erw [ActionMap.natural, S.comm]; rfl

def diag (a : A.Color) : SmallSSet :=
  (𝟭 _).prod' ((Topology.Prism.simplexFunctor).op ⋙ A.constantColors.sec a) ⋙ S.actionFunctor

def diagonalAugmentation (a : A.Color) : S.diag a ⟶ X.singular a :=
  whiskerLeft ((𝟭 _).prod' ((Topology.Prism.simplexFunctor).op ⋙ A.constantColors.sec a))
    S.augmentation

def IsResolution : Prop := ∀ a, WeakEq (S.diagonalAugmentation a)

abbrev Total := S.actionFunctor.Elements

def forgetLevel : S.Total ⥤ Element X :=
  mapElements _ S.augmentation ⋙ X.toElement

theorem rightKan_forgetLevel [ElementsComparison.ElementTest] (g : S.IsResolution)
    {F : Element X ⥤ SmallSSet} (h : Element.InvertsPullbacks F) :
    PreservesHolim S.forgetLevel F :=
  PreservesHolim.trans (ElementsComparison.ElementTest.preservesHolim_diag A.constantColors
      S.augmentation g
    (X.test_stable h)) (X.test_read _)

def degree : S.Total ⥤ Δᵒᵖ :=
  Functor.Elements.π S.actionFunctor ⋙ CategoryTheory.Prod.fst _ _

def atLevel (i) : Element (S.level i) ⥤ CostructuredArrow S.degree i where
  obj x := CostructuredArrow.mk (Y := S.actionFunctor.elementsMk (i, ⟨op x.prism, ⟨x.color⟩⟩) x.state) (𝟙 i)

  map {x y} f := CostructuredArrow.homMk ⟨(𝟙 i, ⟨f.base.op, f.operation⟩), by
    change (S.level i).act f.base f.operation ((S.face (𝟙 i)).mapState x.state) = y.state
    erw [S.id]; exact f.act_eq⟩ (comp_id _)
  map_id _ := rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _
    (CategoryTheory.Functor.Elements.Hom.ext (Prod.hom_ext (id_comp _).symm rfl))

variable {S}

/-- Include a level into its incoming category by the identity arrow. This is right adjoint to
face transport, with unit inverted after erasure. -/
lemma atLevel_test (i) (F : Element X ⥤ SmallSSet) :
    PreservesHolim (S.atLevel i) (CostructuredArrow.proj S.degree i ⋙ S.forgetLevel ⋙ F) := by
  apply PreservesHolim.by_unit
  intro z
  let a := z.left.1.2
  let x : Element (S.level i) := ⟨a.base.unop, a.fiber.color, (S.face z.hom).mapState z.left.2⟩
  let p : z ⟶ (S.atLevel i).obj x :=
    CostructuredArrow.homMk ⟨(z.hom, 𝟙 a), (S.level i).unit _⟩ (comp_id _)
  refine ⟨x, p, ?_, ?_⟩
  · have : IsIso (S.forgetLevel.map p.left) :=
      Element.fixed (x := (S.forgetLevel.obj z.left).state) (y := (S.aug i).mapState x.state) _ rfl rfl
    exact WeakEq.iso (F.map (S.forgetLevel.map p.left))
  intro y f
  have e : f.left.hom.1 = z.hom := (comp_id _).symm.trans (CostructuredArrow.w f)
  let g := f.left.hom.2
  have w := f.left.map_val
  change (S.level i).act g.base.unop g.fiber ((S.face f.left.hom.1).mapState z.left.2) =
    y.state at w
  erw [e] at w
  refine ⟨⟨g.base.unop, g.fiber, w⟩, CostructuredArrow.hom_ext _ _
    (CategoryTheory.Functor.Elements.Hom.ext (Prod.hom_ext ((comp_id _).trans e.symm) (id_comp g))), ?_⟩

  intro k hk
  have hk' : ((S.atLevel i).map k).left.hom.2 = g :=
    (id_comp _).symm.trans (congrArg (fun f => f.left.hom.2) hk)
  exact Element.ext (congrArg (fun h => h.base.unop) hk')
    (congrArg (fun h => show A.Op y.prism x.color y.color from h.fiber) hk')

variable (S)

structure Lift (T : Resolution Y) (u : ActionMap c X Y) where
  level (i) : ActionMap c (S.level i) (T.level i)
  face {i j P a} (f : i ⟶ j) (x : (S.level i).State P a) :
    (level j).mapState ((S.face f).mapState x) = (T.face f).mapState ((level i).mapState x)
  aug {i P a} (x : (S.level i).State P a) :
    (T.aug i).mapState ((level i).mapState x) = u.mapState ((S.aug i).mapState x)

variable {S} {T : Resolution Y} {u : ActionMap c X Y}

namespace Lift

variable (v : S.Lift T u)

private lemma shift_hom_ext {a b : Grothendieck B.shift} {f g : a ⟶ b}
    (e : f.base = g.base)
    (w : (show B.Op b.base.unop a.fiber.color b.fiber.color from f.fiber) = g.fiber) : f = g := by
  change Grothendieck.Hom a b at f g
  cases f; cases g; cases e; cases w; rfl

def total : S.Total ⥤ T.Total where
  obj z := T.actionFunctor.elementsMk (z.1.1, ⟨z.1.2.base, ⟨c.recolor z.1.2.fiber.color⟩⟩)
    ((v.level _).mapState z.2)
  map {z w} f := ⟨(f.hom.1, ⟨f.hom.2.base, c.act f.hom.2.fiber⟩), by
    change (T.level w.1.1).act _ _
      ((T.face f.hom.1).mapState ((v.level _).mapState z.2)) = (v.level _).mapState w.2
    erw [← v.face, ← ActionMap.natural]
    exact congrArg _ f.map_val⟩
  map_id _ := CategoryTheory.Functor.Elements.Hom.ext (Prod.hom_ext rfl (shift_hom_ext rfl (c.id _ _)))
  map_comp f g := CategoryTheory.Functor.Elements.Hom.ext (Prod.hom_ext rfl (shift_hom_ext rfl (by
    change c.act (A.seq (A.pull _ f.hom.2.fiber) g.hom.2.fiber) = _
    rw [c.seq, c.pull]
    rfl)))

lemma square : v.total ⋙ T.forgetLevel = S.forgetLevel ⋙ u.elementMap := by
  refine CategoryTheory.Functor.ext (fun z =>
    congrArg (Element.mk (X := Y) _ _) (v.aug z.2)) ?_
  exact fun z w _ => Element.slide (v.aug z.2) (v.aug w.2) rfl rfl

theorem rightKan_map [ElementsComparison.ElementTest] (s : S.IsResolution) (t : T.IsResolution)
    {F : Element Y ⥤ SmallSSet} (h : Element.InvertsPullbacks F)
    (step : ∀ i, PreservesHolim (v.level i).elementMap ((T.aug i).elementMap ⋙ F)) :
    PreservesHolim u.elementMap F := by
  apply (S.rightKan_forgetLevel s (h.pull u)).then_iff.mp
  rw [← v.square]
  refine ((T.rightKan_forgetLevel t h).before_iff _).mpr ?_
  apply PreservesHolim.viaIncoming _ _ T.degree
  intro i
  let forget := CostructuredArrow.proj T.degree i ⋙ T.forgetLevel ⋙ F
  let pre := CostructuredArrow.pre v.total T.degree i
  have l : PreservesHolim (S.atLevel i) (pre ⋙ forget) := by
    change PreservesHolim _ (CostructuredArrow.proj S.degree i ⋙ (v.total ⋙ T.forgetLevel) ⋙ F)
    rw [v.square]
    exact atLevel_test i (u.elementMap ⋙ F)
  apply l.then_iff.mp
  change PreservesHolim ((v.level i).elementMap ⋙ T.atLevel i) forget
  exact (atLevel_test i F).before_iff _ |>.mpr (step i)

end Lift
end Resolution

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon
