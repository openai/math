module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstTape
public import OAI.NumberTheory.Langlands.AR.Stationary
public import OAI.NumberTheory.Langlands.WireLens

/-! # Shelf: dictionary between predicate charge language and arithmetic

Given the entropy world, an arithmetic, and a way of placing alphabet
wires in it. Identify cuts, window subobjects, and their operations,
including degree and specialization. We use emitter variance in this
specification; primal (predicate) variance is by taking opposite.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf

open EN ALab

variable {o : OrdFrame} {D : Ac.{0}} [Abel D] [Measured D]

abbrev Reading (G : Geo o.kit) (F : AF o.plan.rows D) :=
  ∀ {A} (w : o.plan.Wire A), Sb (F w.row) → State G A.lab

structure Accurate {G : Geo o.kit} {F : AF o.plan.rows D}
    (r : Reading G F) (a b : ℝ) (cond : ∀ A : ALab o.kit, State G A.lab → Prop) : Prop where
  range {A} (w : o.plan.Wire A) : Set.range (r w) = {x | cond A x}
  emits {A} (w : o.plan.Wire A) (x y) : Emits A (r w x) (r w y) ↔ y ≤ x
  size {A} (w : o.plan.Wire A) (x) :
    lon (r w x) = (len D).sb x + a * rate G A.lab
  bot {A} (w : o.plan.Wire A) : r w ⊥ = anchor G _ a
  top {A} (w : o.plan.Wire A) : r w ⊤ = anchor G _ b
  length {A} (w : o.plan.Wire A) : len D (F w.row) = (b-a) * rate G A.lab
  tensor {A B} (w : o.plan.Wire A) (v : o.plan.Wire B) (x y) :
    r (w.prod v) (F.prodSb x y) = tens (r w x) (r v y)
  emit {A B} (w : o.plan.Wire A) (v : o.plan.Wire B) (f : Approx o.plan.N A B) (x y) :
    Emit B f.toMap (r w x) (r v y) ↔ (F.map (w.dual v f)).push y ≤ x
  gate {A B} (w : o.plan.Wire A) (v : o.plan.Wire B) (e : ApproxGate o.plan.N A B) (x) :
    push e.gate (r w x) = r v ((F.map (w.dual v e.fwd)).pull x)

def Predicate {G : Geo o.kit} (a b : ℝ) (A : ALab o.kit) (x : State G A.lab) : Prop :=
  Caps A x a b ∧ Emits A x x

variable {I : Type} {n : I → ℝ} {W : World o.kit I} {R : AR n} {feed : AF o.plan.rows R.C}

structure Shelf (W : World o.kit I) (R : AR n) (feed : AF o.plan.rows R.C) where
  face : Reading W.gen (feed.seq R.gen)
  page (v : I) (a b : ℝ) : Reading (W.loc v) ((feed.seq (R.win v)).seq (Win.eval _ a b))

structure Shelf.Valid (B : Shelf W R feed) (s : R.Stationary) : Prop where
  face : Accurate B.face 0 1 IsCut
  page (v : I) (a b : ℝ) : Accurate (B.page v a b) a (max a b) (Predicate a (max a b))
  flat (X) : R.d (feed X) ⊤ = 0
  height {A} (w : o.plan.Wire A) (x) :
    W.height (B.face w x) = -R.d _ x
  sp {A} (w : o.plan.Wire A) (v : I) (a b : ℝ) (x) :
    warm (W.sun v (dilate (b-a) (B.face w x))) a = B.page v a b w (R.sp v x a b)
  tick {A} (w : o.plan.Wire A) (v : I) (a b t : ℝ) (x) :
    warm (B.page v a b w x) t = B.page v (a+t) (b+t) w ((s.clock v _).move t x)
  change {A} (w : o.plan.Wire A) (v : I) {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) (x y) :
    Emits A (B.page v c d w y) (B.page v a b w x) ↔
     ((R.win v (feed w.row)).ch a b c d).push x ≤ y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Wharf
