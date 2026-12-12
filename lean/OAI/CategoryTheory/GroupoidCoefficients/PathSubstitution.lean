import OAI.CategoryTheory.GroupoidCoefficients.FreePresentations
import OAI.CategoryTheory.GroupoidCoefficients.ParameterSpaces

/-!
Holonomy on paths and pullback by word substitution in a presented groupoid.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic _root_.CategoryTheory

variable {P Q R : Type} [Group P] [Group Q] [Group R] {S : DilationGroup P} {T : DilationGroup Q}
variable {I J K E : Type}

/-- Pull back and relabel vertex gauges. -/
def pullGroups (f : I → J) (p : Q →* P) : (J → Q) →* (I → P) :=
  MonoidHom.pi (fun i => p.comp (Pi.evalMonoidHom _ (f i)))

abbrev productGroup (S : DilationGroup P) (I : Type) := DilationGroup.pi (fun _ : I => S)

theorem pullGroups_arrow (f : I → J) {p : Q →* P} (hp : T.DilationMap S p) :
    (productGroup T J).DilationMap (productGroup S I) (pullGroups f p) :=
  .pi fun i => hp.comp (.eval _ (f i))

abbrev pullCoordinates (f : I → J) : (J → P) →* (I → P) :=
  pullGroups f (.id _)

theorem pullCoordinates_arrow (S : DilationGroup P) (f : I → J) :
    (productGroup S J).DilationMap (productGroup S I) (pullCoordinates f) :=
  pullGroups_arrow _ (.id S)

namespace PresentedGroupoid
variable (X : PresentedGroupoid) {u v w : X.V}

def holonomySpace (S : DilationGroup P) : ParameterSpace (productGroup S X.V) :=
  .path (pullCoordinates_arrow S X.src) (pullCoordinates_arrow S X.tgt)

private structure SingleObject (_ : Type) where

private instance : Groupoid.{0} (SingleObject P) where
  Hom _ _ := P
  id _ := 1
  comp f g := g * f
  id_comp _ := mul_one _
  comp_id _ := one_mul _
  assoc _ _ _ := (mul_assoc ..).symm
  inv f := f⁻¹
  inv_comp _ := mul_inv_cancel _
  comp_inv _ := inv_mul_cancel _

/-- Evaluate holonomy, in composition order. -/
def pathProduct (x : X.E → P) (f : u ⟶ v) : P :=
  (X.functorData (fun _ => (⟨⟩ : SingleObject P)) x).map f

@[simp] theorem pathProduct_edge (x : X.E → P) (e) :
    X.pathProduct x (X.edge e) = x e :=
  X.functorData_map (fun _ => (⟨⟩ : SingleObject P)) x e

@[simp] theorem pathProduct_id (x : X.E → P) (u : X.V) :
    X.pathProduct x (𝟙 u) = 1 :=
  (X.functorData (fun _ => (⟨⟩ : SingleObject P)) x).map_id _

theorem pathProduct_comp (x : X.E → P) (f : u ⟶ v) (g : v ⟶ w) :
    X.pathProduct x (f ≫ g) = X.pathProduct x g * X.pathProduct x f :=
  (X.functorData (fun _ => (⟨⟩ : SingleObject P)) x).map_comp f g

@[simp] theorem pathProduct_inv (x : X.E → P) (f : u ⟶ v) :
    X.pathProduct x (inv f) = (X.pathProduct x f)⁻¹ := by
  apply mul_right_cancel (b := X.pathProduct x f)
  rw [← X.pathProduct_comp, IsIso.hom_inv_id, pathProduct_id, inv_mul_cancel]

theorem pathProduct_map (p : P →* Q) (x : X.E → P) (f : u ⟶ v) :
    X.pathProduct (fun e => p (x e)) f = p (X.pathProduct x f) := by
  induction f using X.induction with
  | id => simp
  | edge => simp
  | comp => simp [pathProduct_comp, *]
  | inv => simp [*]

set_option backward.isDefEq.respectTransparency false in
theorem reg_pathProduct (S : DilationGroup P) (f : u ⟶ v) :
    IsRegular (X.holonomySpace S).O S.O (fun x => X.pathProduct x f) := by
  induction f using X.induction with
  | id => simpa using IsRegular.const (O := (X.holonomySpace S).O) (P := S.O) 1
  | comp f g hf hg =>
    simp only [pathProduct_comp]
    exact S.regular.reg_mul.comp (hg.pair hf)
  | inv f hf =>
    simp only [pathProduct_inv]
    exact S.regular.reg_inv.comp hf
  | edge e =>
    simp only [pathProduct_edge]
    exact (DilationGroup.DilationMap.eval (fun _ => S) e).reg

theorem pathProduct_dilate (S : DilationGroup P) (z x) (f : u ⟶ v) :
    X.pathProduct ((X.holonomySpace S).dilate z x) f = S.dilate z (X.pathProduct x f) :=
  X.pathProduct_map (S.dilate z) x f

set_option backward.isDefEq.respectTransparency false in
theorem pathProduct_act (S : DilationGroup P) (g x) (f : u ⟶ v) :
    X.pathProduct ((X.holonomySpace S).act g x) f = g v * X.pathProduct x f * (g u)⁻¹ := by
  induction f using X.induction with
  | id => simp
  | edge => erw [pathProduct_edge,pathProduct_edge]; rfl
  | comp => simp [pathProduct_comp, *, mul_assoc]
  | inv => simp [*, mul_assoc]

variable {X} {Y Z : PresentedGroupoid} {p : Q →* P}

def pullbackWithGroupMap (F : X.V ⥤ Y.V) (hp : T.DilationMap S p) :
    (Y.holonomySpace T).Map (X.holonomySpace S) (pullGroups F.obj p) where
  toFun y e := p (Y.pathProduct y (F.map (X.edge e)))
  reg := IsRegular.pi (fun e => hp.reg.comp (Y.reg_pathProduct T (F.map (X.edge e))))
  dilate z y := by
    funext e
    rw [Y.pathProduct_dilate, hp.dilate]
    rfl
  act g y := by
    funext e
    rw [Y.pathProduct_act, map_mul, map_mul, map_inv]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem pathProduct_pullbackWithGroupMap (F : X.V ⥤ Y.V) (hp : T.DilationMap S p) (y)
    {u v : X.V} (f : u ⟶ v) :
    X.pathProduct (pullbackWithGroupMap F hp y) f = p (Y.pathProduct y (F.map f)) := by
  induction f using X.induction with
  | id => simp
  | edge => erw [X.pathProduct_edge]; rfl
  | comp => simp [pathProduct_comp, *]
  | inv => simp [*]

abbrev pullback (S : DilationGroup P) (F : X.V ⥤ Y.V) :
    (Y.holonomySpace S).Map (X.holonomySpace S) (pullCoordinates F.obj) :=
  pullbackWithGroupMap F (.id S)

theorem pathProduct_pullback (S : DilationGroup P) (F : X.V ⥤ Y.V) (y)
    {u v : X.V} (f : u ⟶ v) :
    X.pathProduct (pullback S F y) f = Y.pathProduct y (F.map f) :=
  pathProduct_pullbackWithGroupMap F (.id S) y f

theorem pullback_unit (X : PresentedGroupoid) (S : DilationGroup P) (x) :
    pullback S (𝟭 X.V) x = x := funext fun e => X.pathProduct_edge x e

theorem pullback_pullback (S : DilationGroup P) (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (z) :
    pullback S F (pullback S G z) = pullback S (F ⋙ G) z :=
  funext fun e => pathProduct_pullback S G z (F.map (X.edge e))

end PresentedGroupoid

def LoopGroup (E : Type) := End (default : (bouquet E).V)

instance : Group (LoopGroup E) := inferInstanceAs (Group (End (default : (bouquet E).V)))

def asLoop (E : Type) : LoopGroup E ≃* End (default : (bouquet E).V) := MulEquiv.refl _

theorem asLoop_inv (w : LoopGroup E) :
    asLoop E w⁻¹ = inv (asLoop E w) := by
  apply (cancel_epi (asLoop E w)).mp
  rw [IsIso.hom_inv_id]
  exact inv_mul_cancel w

def generatorLoop : E → LoopGroup E := (bouquet E).edge

def evaluateLoops (x : E → P) : LoopGroup E →* P where
  toFun w := (bouquet E).pathProduct x w
  map_one' := (bouquet E).pathProduct_id x _
  map_mul' _ _ := (bouquet E).pathProduct_comp x _ _

@[simp] theorem evaluateLoops_generatorLoop (x : E → P) (e) :
    evaluateLoops x (generatorLoop e) = x e :=
  (bouquet E).pathProduct_edge x e

theorem LoopGroup.induction (w : LoopGroup E) {motive : LoopGroup E → Prop}
    (one : motive 1)
    (spike : ∀ e, motive (generatorLoop e))
    (mul : ∀ a b, motive a → motive b → motive (a*b))
    (inv : ∀ a, motive a → motive a⁻¹) : motive w :=
  (bouquet E).induction (P := fun f => motive f)
    (fun _ => one)
    (fun f g hf hg => mul g f hg hf)
    (fun f hf => (congrArg motive (asLoop_inv f)).mp (inv f hf))
    spike w

theorem evaluateLoops_ext (f g : LoopGroup E →* P) (h : ∀ e, f (generatorLoop e) =
      g (generatorLoop e)) :
    f = g := by
  apply MonoidHom.ext; intro w
  induction w using LoopGroup.induction with
  | one => simp
  | spike => exact h _
  | mul => simp [*]
  | inv => simp [*]

theorem evaluateLoops_map (p : P →* Q) (x : E → P) (w) :
    evaluateLoops (p ∘ x) w = p (evaluateLoops x w) :=
  (bouquet E).pathProduct_map p x w

variable {A : Type} [Groupoid.{0} A] {a : A}

theorem liftLoops_map (x : E → End a) (w : LoopGroup E) :
    (liftLoops x).map (asLoop E w) = evaluateLoops x w :=
  DFunLike.congr_fun (evaluateLoops_ext (((liftLoops x).mapEnd _).comp
    (asLoop E).toMonoidHom) (evaluateLoops x) (fun e => (liftLoops_edge x e).trans
      (evaluateLoops_generatorLoop x e).symm)) w

def substitution (s : I → LoopGroup J) : (bouquet I).V ⥤ (bouquet J).V :=
  liftLoops (fun e => asLoop J (s e))

theorem substitution_edge (s : I → LoopGroup J) (e) :
    (substitution s).map ((bouquet I).edge e) = asLoop J (s e) := liftLoops_edge ..

theorem substitution_map (s : I → LoopGroup J) (w : LoopGroup I) :
    (substitution s).map (asLoop I w) = asLoop J (evaluateLoops s w) :=
  (liftLoops_map _ w).trans (evaluateLoops_map (asLoop J).toMonoidHom s w)

theorem substitution_generatorLoop (E : Type) : substitution generatorLoop = 𝟭 (bouquet E).V := by
  refine (bouquet E).functor_ext (fun _ => rfl) ?_
  intro e
  rw [substitution_edge]
  change (bouquet E).edge e ≫ 𝟙 _ = 𝟙 _ ≫ (bouquet E).edge e
  simp

theorem substitution_comp (s : I → LoopGroup J) (t : J → LoopGroup K) :
    substitution s ⋙ substitution t = substitution (evaluateLoops t ∘ s) := by
  refine (bouquet I).functor_ext (fun _ => rfl) ?_
  intro e
  erw [Functor.comp_map, substitution_edge, substitution_map, substitution_edge]
  let f := asLoop K (evaluateLoops t (s e))
  change f ≫ 𝟙 _ = 𝟙 _ ≫ f
  simp

open PresentedGroupoid ParameterSpace

variable (S)

def toBouquetHolonomy (E : Type) :
    (bouquetSpace S E).Map ((bouquet E).holonomySpace S) (diagonal _) :=
  ⟨fun x => x, IsRegular.id, fun _ _ => rfl, fun _ _ => rfl⟩

def wordMap (s : I → LoopGroup J) : (bouquetSpace S J).Map (bouquetSpace S I) (.id _) where
  toFun x i := evaluateLoops x (s i)
  reg := IsRegular.pi fun i => (bouquet J).reg_pathProduct S (s i)
  dilate z x := funext fun i => (bouquet J).pathProduct_dilate S z x (s i)
  act g x := funext fun i => (bouquet J).pathProduct_act S (fun _ => g) x (s i)

theorem wordMap_commutes (s : I → LoopGroup J) :
    (toBouquetHolonomy S I).comp (wordMap S s) =
      (pullback S (substitution s)).comp (toBouquetHolonomy S J) := by
  refine ParameterSpace.Map.ext _ _ fun x => funext fun i => ?_
  change evaluateLoops x (s i) = (bouquet J).pathProduct x ((substitution s).map
      ((bouquet I).edge i))
  rw [substitution_edge]; rfl

theorem wordMap_row (s : I → LoopGroup J) (x) :
    wordMap S s x = pullback S (substitution s) x :=
  congrArg (fun m => m.toFun x) (wordMap_commutes S s)

theorem wordMap_generatorLoop (E : Type) :
    wordMap S generatorLoop = ParameterSpace.Map.id (bouquetSpace S E) :=
  ParameterSpace.Map.ext _ _ fun x => funext (evaluateLoops_generatorLoop x)

end

end OAI.CategoryTheory.GroupoidCoefficients
