import OAI.CategoryTheory.GroupoidCoefficients.EdgeGenerators

/-!
Holonomy-compatible changes of coefficient algebra preserve the distinguished vertex and edge
generators.
-/

/-! Multiplicative path strings and strand transports on graph fibers. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory
open SuperAlgebra Shuffle

set_option backward.isDefEq.respectTransparency false

variable {P : Type} [Group P] {S : DilationGroup P}

namespace CoefficientModule

variable (D : CoefficientModule S)

variable {A : SuperAlgebra}

/-- Holonomy extended by a shuffle point. -/
structure HolonomyPair (D : CoefficientModule S) (A : SuperAlgebra) where
  r : P
  p : Point D.desuspend A

abbrev actOnPoints (g : P) : Point D.desuspend A →* Point D.desuspend A :=
  (D.actionHom g).pull

lemma actOnPoints_one (p : Point D.desuspend A) :
    D.actOnPoints 1 p = p := by rw [actOnPoints,map_one,EvenEnd.pull_one]

lemma actOnPoints_mul (p : Point D.desuspend A) (g h) :
    D.actOnPoints (g*h) p = D.actOnPoints h (D.actOnPoints g p) := by
  rw [actOnPoints, map_mul, EvenEnd.pull_mul]

namespace HolonomyPair

variable {D}

lemma ext {a b : HolonomyPair D A} (r : a.r = b.r) (p : a.p = b.p) : a = b := by
  cases a; cases b; cases r; cases p; rfl

instance : One (HolonomyPair D A) := ⟨⟨1, 1⟩⟩

instance : Mul (HolonomyPair D A) :=
  ⟨fun b a => ⟨b.r * a.r, a.p * D.actOnPoints a.r b.p⟩⟩

instance : Inv (HolonomyPair D A) :=
  ⟨fun a => ⟨a.r⁻¹, (D.actOnPoints a.r⁻¹ a.p)⁻¹⟩⟩

lemma r_mul (a b : HolonomyPair D A) : (b*a).r = b.r * a.r := rfl

lemma p_mul (a b : HolonomyPair D A) :
    (b*a).p = a.p * D.actOnPoints a.r b.p := rfl

lemma p_inv (a : HolonomyPair D A) :
    a⁻¹.p = (D.actOnPoints a.r⁻¹ a.p)⁻¹ := rfl

instance : Group (HolonomyPair D A) where
  mul_assoc c b a := ext (mul_assoc _ _ _) (by
    rw [p_mul, p_mul, p_mul, p_mul, r_mul, map_mul, actOnPoints_mul, mul_assoc])
  mul_one a := ext (mul_one _) (by
    change 1 * D.actOnPoints 1 a.p = _
    rw [one_mul, actOnPoints_one])
  one_mul a := ext (one_mul _) (by
    change a.p * D.actOnPoints a.r 1 = _
    rw [map_one, mul_one])
  inv_mul_cancel a := ext (inv_mul_cancel _) (by
    rw [p_mul, p_inv, map_inv, ← actOnPoints_mul, inv_mul_cancel, actOnPoints_one, mul_inv_cancel]
    rfl)

def proj : HolonomyPair D A →* P where
  toFun := r
  map_one' := rfl
  map_mul' _ _ := rfl

end HolonomyPair

variable {X Y Z : PresentedGroupoid} {i j k : X.V}

def extendHolonomy (x : X.E → P) (f : i ⟶ j) : HolonomyPair D (D.graphAlgebra X) :=
  X.pathProduct (fun e => (⟨x e, D.edgeValue X e⟩ : HolonomyPair D (D.graphAlgebra X))) f

lemma extendHolonomy_r (x : X.E → P) (f : i ⟶ j) :
    (D.extendHolonomy x f).r = X.pathProduct x f :=
  (X.pathProduct_map HolonomyPair.proj
    (fun e => (⟨x e, D.edgeValue X e⟩ : HolonomyPair D (D.graphAlgebra X))) f).symm

/-- Path point of the universal shuffle system at x. -/
def pathValue (x : X.E → P) (f : i ⟶ j) : Point D.desuspend (D.graphAlgebra X) :=
  (D.extendHolonomy x f).p

lemma pathValue_id (x : X.E → P) (i) :
    D.pathValue x (𝟙 i) = 1 := by rw [pathValue,extendHolonomy,X.pathProduct_id]; rfl

lemma pathValue_edge (x : X.E → P) (e) :
    D.pathValue x (X.edge e) = D.edgeValue X e := by rw [pathValue,extendHolonomy,X.pathProduct_edge]

lemma pathValue_comp (x : X.E → P) (f : i ⟶ j) (g : j ⟶ k) :
    D.pathValue x (f ≫ g) =
      D.pathValue x f * D.actOnPoints (X.pathProduct x f) (D.pathValue x g) := by
  rw [← D.extendHolonomy_r x f, pathValue, extendHolonomy, X.pathProduct_comp]
  rfl

lemma pathValue_inv (x : X.E → P) (f : i ⟶ j) :
    D.pathValue x (inv f) =
      (D.actOnPoints (X.pathProduct x (inv f)) (D.pathValue x f))⁻¹ := by
  rw [X.pathProduct_inv, ← D.extendHolonomy_r x f, pathValue, extendHolonomy, X.pathProduct_inv]
  rfl

lemma pathValue_family (f : i ⟶ j) :
    Family (X.holonomySpace S).O (fun x => D.pathValue x f) := by
  induction f using X.induction with
  | id => simp only [pathValue_id]; exact Family.const _
  | edge => simp only [pathValue_edge]; exact Family.const _
  | comp f g ih jh =>
    simp only [pathValue_comp]
    exact ih.mul (D.actionHom_family (X.reg_pathProduct S f) jh)
  | inv f ih =>
    simp only [pathValue_inv]
    exact (D.actionHom_family (X.reg_pathProduct S (inv f)) ih).inv

/-- The threading criterion for algebra maps over a functor. -/
structure Intertwines (F : X.V ⥤ Y.V) (x : X.E → P) (y : Y.E → P)
    (u : X.V → D.EvenEnd) (c : ℂ) (m : D.graphAlgebra X ⟶ D.graphAlgebra Y) : Prop where
  actionHom {i j : X.V} (f : i ⟶ j) :
    u j * D.actionHom (X.pathProduct x f) =
      D.actionHom (Y.pathProduct y (F.map f)) * u i
  vertexLetter (i : X.V) (v : D.V) :
    m (D.vertexLetter X i v) = D.vertexLetter Y (F.obj i) ((u i).m v)
  edge (e) :
    post D.desuspend m (D.edgeValue X e) =
      ((u (X.src e)).weightOperator c).pull (D.pathValue y (F.map (X.edge e)))

namespace Intertwines

variable {D}
variable {F : X.V ⥤ Y.V} {x : X.E → P} {y : Y.E → P}
  {u : X.V → D.EvenEnd} {c : ℂ} {m : D.graphAlgebra X ⟶ D.graphAlgebra Y}
  (h : D.Intertwines F x y u c m)
include h

lemma scaling_natural (f : i ⟶ j) :
    (u j).weightOperator c * D.actionHom (X.pathProduct x f) =
      D.actionHom (Y.pathProduct y (F.map f)) * (u i).weightOperator c := by
  simpa only [EvenEnd.rate_one, mul_one] using
    ((u j).rate_mul (D.actionHom (X.pathProduct x f)) c 1).trans (by
      rw [h.actionHom, mul_one, ← one_mul c, ← EvenEnd.rate_mul, EvenEnd.rate_one, one_mul])

lemma pull_actOnPoints (f : i ⟶ j) (p : Point D.desuspend A) :
    D.actOnPoints (X.pathProduct x f) (((u j).weightOperator c).pull p) =
      ((u i).weightOperator c).pull (D.actOnPoints (Y.pathProduct y (F.map f)) p) := by
  rw [actOnPoints, ← EvenEnd.pull_mul, h.scaling_natural, EvenEnd.pull_mul]

omit h in
lemma post_actOnPoints (f : i ⟶ j) (p : Point D.desuspend (D.graphAlgebra X)) :
    post D.desuspend m (D.actOnPoints (X.pathProduct x f) p) =
      D.actOnPoints (X.pathProduct x f) (post D.desuspend m p) :=
  EvenEnd.post_pull ..

lemma path (f : i ⟶ j) :
    post D.desuspend m (D.pathValue x f) =
      ((u i).weightOperator c).pull (D.pathValue y (F.map f)) := by
  induction f using X.induction with
  | id => rw [F.map_id,pathValue_id,pathValue_id,map_one,map_one]
  | edge => rw [pathValue_edge,h.edge]
  | comp f g ih jh =>
    rw [F.map_comp, pathValue_comp, pathValue_comp, map_mul, map_mul,
      post_actOnPoints, jh, ih, h.pull_actOnPoints]
  | inv f ih =>
    rw [pathValue_inv, map_inv, post_actOnPoints, ih, h.pull_actOnPoints, F.map_inv, pathValue_inv,
        map_inv]

lemma comp {G : Y.V ⥤ Z.V} {z : Z.E → P}
    {v : Y.V → D.EvenEnd} {d : ℂ} {n : D.graphAlgebra Y ⟶ D.graphAlgebra Z}
    (k : D.Intertwines G y z v d n) :
    D.Intertwines (F ⋙ G) x z (fun i => v (F.obj i) * u i) (d*c) (m ≫ n) where
  actionHom f := by rw [mul_assoc,h.actionHom,← mul_assoc,k.actionHom,mul_assoc]; rfl
  vertexLetter i w := by rw [SuperAlgebra.comp_apply,h.vertexLetter,k.vertexLetter,EvenEnd.mul_m]; rfl
  edge e := by
    rw [post_comp, h.edge, EvenEnd.post_pull, k.path, ← EvenEnd.pull_mul, EvenEnd.rate_mul]
    rfl

lemma ext {x' : X.E → P} {n : D.graphAlgebra X ⟶ D.graphAlgebra Y}
    (k : D.Intertwines F x' y u c n) :
    m = n :=
  D.graphAlgebra_ext X (fun i w => (h.vertexLetter i w).trans (k.vertexLetter i w).symm)
    (fun e => (h.edge e).trans (k.edge e).symm)

end Intertwines

lemma intertwines_changeBasis (x y : X.E → P) (u : X.V → D.EvenEnd) (c : ℂ)
    (h : ∀ {i j : X.V} (f : i ⟶ j),
      u j * D.actionHom (X.pathProduct x f) = D.actionHom (X.pathProduct y f) * u i) :
    D.Intertwines (𝟭 X.V) x y u c (D.changeBasis X u c) where
  actionHom := h
  vertexLetter := D.changeBasis_vertexLetter X u c
  edge e := by rw [Functor.id_map,pathValue_edge,changeBasis_edgeValue]

lemma intertwines_auto (x : X.E → P) (z : GradingTorus) :
    D.Intertwines (𝟭 X.V) ((X.holonomySpace S).ν z x) x (fun _ => D.scale z)
      (character z (-step)) ((D.graphAlgebra X).auto z) := by
  rw [← scale_changeBasis]
  refine D.intertwines_changeBasis _ _ _ _ (fun f => ?_)
  have e : X.pathProduct ((X.holonomySpace S).ν z x) f = S.ν z (X.pathProduct x f) :=
    X.pathProduct_map (S.ν z) x f
  rw [e, D.actionHom_scale]

lemma intertwines_weightAction (x : X.E → P) :
    D.Intertwines (𝟭 X.V) x x (fun _ => D.weightEnd) 1 (D.weightAction X) :=
  D.intertwines_changeBasis _ _ _ _ fun _ => D.actionHom_weightEnd _

lemma intertwines_gaugeMap (x : X.E → P) (g : X.V → P) :
    D.Intertwines (𝟭 X.V) x ((X.holonomySpace S).act g x) (D.actionHom ∘ g) 1 (D.gaugeMap X g) := by
  refine D.intertwines_changeBasis _ _ _ _ (fun f => ?_)
  rw [X.pathProduct_act, Function.comp_apply, Function.comp_apply, ← map_mul, ← map_mul,
      inv_mul_cancel_right]

variable (F : X.V ⥤ Y.V)

/-- Pull along a groupoid functor. -/
def inducedMap (y : Y.E → P) : D.graphAlgebra X ⟶ D.graphAlgebra Y :=
  D.lift X (fun i => D.vertexMap Y (F.obj i))
    (fun e => D.pathValue y (F.map (X.edge e)))

lemma inducedMap_vertexLetter (y i v) :
    D.inducedMap F y (D.vertexLetter X i v) = D.vertexLetter Y (F.obj i) v := by
  rw [inducedMap, lift_vertexLetter, vertexMap_vertexGenerator]

lemma inducedMap_edgeValue (y e) :
    post D.desuspend (D.inducedMap F y) (D.edgeValue X e) =
      D.pathValue y (F.map (X.edge e)) := by
  rw [inducedMap, lift_edgeValue]

lemma intertwines_inducedMap (y) :
    D.Intertwines F (PresentedGroupoid.pullback S F y) y (fun _ => 1) 1 (D.inducedMap F y) where
  actionHom f := by rw [one_mul,mul_one,PresentedGroupoid.pathProduct_pullback]
  vertexLetter i v := D.inducedMap_vertexLetter F y i v
  edge e := by rw [inducedMap_edgeValue,EvenEnd.rate_one,EvenEnd.pull_one]

lemma inducedMap_poly (a) :
    IsPolynomial (Y.holonomySpace S).O (fun y => D.inducedMap F y a) :=
  D.graphAlgebra_poly X (D.inducedMap F)
    (fun i v => by simp only [inducedMap_vertexLetter]; exact IsPolynomial.const _)
    (fun e => by simp only [inducedMap_edgeValue]; exact D.pathValue_family _) a

lemma inducedMap_id (x : X.E → P) : D.inducedMap (𝟭 X.V) x = 𝟙 _ := by
  refine D.graphAlgebra_ext X ?_ ?_
  · intro i v; rw [inducedMap_vertexLetter, SuperAlgebra.id_apply, Functor.id_obj]
  · intro e; rw [inducedMap_edgeValue, post_id, Functor.id_map, pathValue_edge]

lemma inducedMap_comp (G : Y.V ⥤ Z.V) (z : Z.E → P) :
    D.inducedMap (F ⋙ G) z =
      D.inducedMap F (PresentedGroupoid.pullback S G z) ≫ D.inducedMap G z := by
  have h :=
    (D.intertwines_inducedMap F (PresentedGroupoid.pullback S G z)).comp
      (D.intertwines_inducedMap G z)
  simp only [mul_one] at h
  exact (D.intertwines_inducedMap (F ⋙ G) z).ext h

private lemma inducedMap_square {x : X.E → P} {y y' : Y.E → P}
    {u : Y.V → D.EvenEnd} {c : ℂ}
    {m : D.graphAlgebra X ⟶ D.graphAlgebra X} {n : D.graphAlgebra Y ⟶ D.graphAlgebra Y}
    (k : D.Intertwines (𝟭 Y.V) y y' u c n)
    (h : D.Intertwines (𝟭 X.V) x (PresentedGroupoid.pullback S F y') (u ∘ F.obj) c m) :
    D.inducedMap F y ≫ n = m ≫ D.inducedMap F y' := by
  have a := (D.intertwines_inducedMap F y).comp k
  have b := h.comp (D.intertwines_inducedMap F y')
  simp only [mul_one, Functor.comp_id] at a
  simp only [one_mul, Functor.id_comp] at b
  exact a.ext b

lemma inducedMap_auto (y : Y.E → P) (z : GradingTorus) :
    D.inducedMap F ((Y.holonomySpace S).ν z y) ≫ (D.graphAlgebra Y).auto z =
      (D.graphAlgebra X).auto z ≫ D.inducedMap F y :=
  D.inducedMap_square F (D.intertwines_auto y z)
    (D.intertwines_auto (PresentedGroupoid.pullback S F y) z)

lemma inducedMap_weightAction (y : Y.E → P) :
    D.inducedMap F y ≫ D.weightAction Y = D.weightAction X ≫ D.inducedMap F y :=
  D.inducedMap_square F (D.intertwines_weightAction y)
    (D.intertwines_weightAction (PresentedGroupoid.pullback S F y))

lemma inducedMap_gaugeMap (y : Y.E → P) (g : Y.V → P) :
    D.inducedMap F y ≫ D.gaugeMap Y g =
      D.gaugeMap X (g ∘ F.obj) ≫ D.inducedMap F ((Y.holonomySpace S).act g y) := by
  refine D.inducedMap_square F (x := PresentedGroupoid.pullback S F y)
    (D.intertwines_gaugeMap y g) ?_
  rw [(PresentedGroupoid.pullback S F).act g y]
  exact D.intertwines_gaugeMap (PresentedGroupoid.pullback S F y) (g ∘ F.obj)

/-- Path compatibility under changes of endpoints. -/
lemma pathValue_retag (x : X.E → P) {i j i' j' : X.V} (ei : i = i') (ej : j = j')
    (f : i' ⟶ j') :
    D.pathValue x (eqToHom ei ≫ f ≫ eqToHom ej.symm) = D.pathValue x f := by
  subst i'
  subst j'
  simp

lemma inducedMap_preservesGenerators (y : Y.E → P)
    (φ : X.E → Y.E) (h : PreservesGenerators F φ) (e : X.E) (a) :
    D.inducedMap F y (D.edgeMap X e a) = D.edgeMap Y (φ e) a := by
  have p := D.inducedMap_edgeValue F y e
  rw [h.map, D.pathValue_retag y (h.src e) (h.tgt e), pathValue_edge] at p
  exact DFunLike.congr_fun (congrArg Point.hom p) a

end CoefficientModule

end

end OAI.CategoryTheory.GroupoidCoefficients
