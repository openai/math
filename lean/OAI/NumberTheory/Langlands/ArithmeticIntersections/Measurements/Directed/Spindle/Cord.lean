module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.Node.Stack
public import OAI.NumberTheory.Langlands.TFun.Tie.TFunTie
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac
variable {I : Type} {c : Clock I}
open Arith
variable {C : Ac.{0}} [Tensor C] {R : I → Arith} {S : Arith}
variable {J : Ribbon C} {G : ∀ i, TFun C (R i).B} {p : Passage c.U R S}


set_option backward.isDefEq.respectTransparency.types false in
/-- Leafwise line for normalized arrays and their images in Passage. -/
structure Cord (J : Ribbon C) (G : ∀ i, TFun C (R i).B) (p : Passage c.U R S)
    (X : I → C) (x : I → ℝ) (A : S.B) where
  stack : I → C
  tie : ∀ i, J.Tie (X i) (x i) (stack i)
  model : ∀ i, (R i).B
  tether : ∀ i, (G i).Tie (stack i) (model i)
  bridge : Bridge p model A

namespace Cord
variable {X Y Z W : I → C} {x y z w : I → ℝ} {A B D E : S.B}
  (a : Cord J G p X x A) (b : Cord J G p Y y B)
  (d : Cord J G p Z z D) (e : Cord J G p W w E)

def unit : Cord J G p (fun _ ↦ tUnit C) 0 (tUnit S.B) where
  stack _ := tUnit C
  tie _ := .unit J
  model i := tUnit (R i).B
  tether _ := .unit _
  bridge := p.unit

def pair : Cord J G p (fun i ↦ X i ⊗ₒ Y i) (x+y) (A ⊗ₒ B) where
  stack i := a.stack i ⊗ₒ b.stack i
  tie i := (a.tie i).pair (b.tie i)
  model i := a.model i ⊗ₒ b.model i
  tether i := (a.tether i).pair (b.tether i)
  bridge := a.bridge.tensor b.bridge


def send (f : Arr X Y) : Mor A B :=
  a.bridge.mor b.bridge
    (fun i ↦ (a.tether i).nor (b.tether i) ((a.tie i).nor (b.tie i) (f i)))

theorem cong {f g : Arr X Y} (h : ∀ᶠ i in c.U.f, f i = g i) :
    a.send b f = a.send b g :=
  a.bridge.mor_congr b.bridge (h.mono fun i e ↦ by rw [e])

theorem id : a.send a (fun _ ↦ aid _) = aid _ := by
  unfold send
  refine Eq.trans ?_ a.bridge.mor_aid
  apply congrArg
  funext i
  rw [Ribbon.Tie.nor_aid, TFun.Tie.nor_aid]; rfl

theorem add (f g : Arr X Y) : a.send b (f+g) = a.send b f + a.send b g := by
  unfold send
  erw [← a.bridge.mor_add]
  apply congrArg
  funext i
  rw [Pi.add_apply, Ribbon.Tie.nor_add, TFun.Tie.nor_add]
  rfl

theorem seq (h : x = y) (f : Arr X Y) (g : Arr Y Z) :
    a.send d (fun i ↦ f i ≫ₐ g i) = a.send b f ≫ₐ b.send d g := by
  unfold send
  erw [← a.bridge.mor_seq]
  apply congrArg
  funext i
  rw [Ribbon.Tie.nor_seq _ (b.tie i) _ (.inl (congrFun h i)),
    TFun.Tie.nor_seq _ (b.tether i)]
  rfl


theorem tensor (h : x = z) (f : Arr X Z) (g : Arr Y W) :
    (a.pair b).send (d.pair e) (fun i ↦ f i ⊗ₐ g i) = a.send d f ⊗ₐ b.send e g := by
  unfold send
  erw [← a.bridge.mor_tMap]
  apply congrArg
  funext i
  simp only [pair, Ribbon.Tie.nor_pair _ _ _ _ (.inl (congrFun h i)), TFun.Tie.nor_pair]
  rfl

theorem assoc : ((a.pair b).pair d).send (a.pair (b.pair d)) (fun _ ↦ (tAssoc ..).hom) =
    (tAssoc ..).hom := by
  refine Eq.trans ?_ (a.bridge.mor_tAssoc b.bridge d.bridge)
  simp only [send, pair, Ribbon.Tie.nor_assoc, TFun.Tie.nor_assoc]
  rfl

theorem braid : (a.pair b).send (b.pair a) (fun _ ↦ (tBraid ..).hom) = (tBraid ..).hom := by
  refine Eq.trans ?_ (a.bridge.mor_tBraid b.bridge)
  simp only [send, pair, Ribbon.Tie.nor_braid, TFun.Tie.nor_braid]
  rfl

theorem lunit : (unit.pair a).send a (fun _ ↦ (tLUnit _).hom) = (tLUnit _).hom := by
  refine Eq.trans ?_ a.bridge.mor_tLUnit
  simp only [send, pair, unit, Ribbon.Tie.nor_lunit, TFun.Tie.nor_lunit]
  rfl

theorem runit : (a.pair unit).send a (fun _ ↦ (tRUnit _).hom) = (tRUnit _).hom := by
  refine Eq.trans ?_ a.bridge.mor_tRUnit
  simp only [send, pair, unit, Ribbon.Tie.nor_runit, TFun.Tie.nor_runit]
  rfl

end Cord

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
