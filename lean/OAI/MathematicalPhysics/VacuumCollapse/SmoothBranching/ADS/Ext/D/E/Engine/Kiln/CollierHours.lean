module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticBlitRail

/-!
# Hours on the active market

Calculus for the aperture transactions of `Trade`. This organizes
multilinearity and the other purely structural conditions they obey,
aside from their actual support on the frequency market. Of particular
note: `Shine` is the *slow* dependence when a tag varies; in the
manuscript this is an application of the integer shear argument of F.D7.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra
open Place Aurora
open scoped ZoomCalc.Tablet
variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom] {b : Book}

namespace Collier

/-! ## Linearity

Linearity conditions at the restricted domains that occur naturally
in transactions. `queue` will be a joint liftability condition.
-/

structure Desk (A : Type) where
  legal : A → Prop
  queue : (T : Tablet) → (T → A) → Prop
  sum : (T : Tablet) → (T → A) → A

structure Line {A B : Type} [Add A] [Add B] [SMul KC A] [SMul KC B]
    (X : Desk A) (Y : Desk B) (f : A → B) : Prop where
  add {x x'} : X.legal x → X.legal x' → f (x + x') = f x + f x'
  smul {x} : X.legal x → ∀ c : KC, f (c • x) = c • f x
  tab (T : Tablet) {x : T → A} : (∀ i, X.legal (x i)) → X.queue T x →
    f (X.sum T x) = Y.sum T (fun i => f (x i))

abbrev launch (b : Book) (j : ℕ) : Desk Spark where
  legal := Tender b j
  queue _ x := Lifts (Function.uncurry x)
  sum T x z := ∫ᶻ i, x i z ∂tabZ T

abbrev debt (o : Office b) (n : Node b.page) (s : Session o.a) : Desk IOU where
  legal := Draft o.toJar n s
  queue _ x := Lifts (Function.uncurry x)
  sum T x z := ∫ᶻ i, x i z ∂tabZ T

abbrev packet (m : Menu) (p : Packet m → Prop) : Desk (Packet m) where
  legal := p
  queue _ := LiftsPacket
  sum _ := packetSum

variable (o : Office b) (u u' : Packet b.page) (n : Node b.page) (s : Session o.a)
  (t : Tags b)

abbrev lodging (o : Office b) (n : Node b.page) :=
  packet b.page (Cabin o (.wage n.date.val true))

open Trade

/-- Linearity in each slot (vanishing dependence on the missing slot
for a fresh output). `Line` itself only concerns the equations;
compatibility of the outputs is considered elsewhere. -/
structure Roster : Prop where
  ws (e) {f : Part → Spark} : (∀ i, Tender b n.date.val (f i)) → ∀ k,
    Line (launch b n.date.val) (lodging o n)
      (fun x => WS o u n s t e (Function.update f k x))
  wm (e) {f : Part → Spark} : (∀ i, Tender b n.date.val (f i)) → ∀ {h k}, h ≠ k →
    Line (launch b n.date.val) (debt o n s)
      (fun x => WM o u n s t e (Function.update f k x) h)
  skip (e) {f : Part → Spark} {x} : (∀ i, Tender b n.date.val (f i)) → Tender b n.date.val x →
    ∀ k, WM o u n s t e (Function.update f k x) k = WM o u n s t e f k
  ks (i) {d} : Draft o.toJar n s d →
    Line (launch b n.date.val) (lodging o n) (KS o u n s t i d)
  ksDebt (i) {f} : Tender b n.date.val f →
    Line (debt o n s) (lodging o n) (fun d => KS o u n s t i d f)
  dm (i) : Line (debt o n s) (debt o n s) (DM o u n s t i)

/-! ## Bounds -/

structure Ample {A : Type} [Prices A] [Sub A] (p r : ℝ) (x y : A) : Prop where
  left : Price p x
  right : Price p y
  gap : Price (p + r) (x - y)

structure Scale (r : ℝ) : Prop where
  w (e) {f : Part → Spark} : (∀ i, Tender b n.date.val (f i)) → Price 0 f →
    Ample (-b.tiny) r (WS o u n s t e f) (WS o u' n s t e f) ∧
      Ample (-b.tiny) r (WM o u n s t e f) (WM o u' n s t e f)
  k (i) {q d} : Draft o.toJar n s d → Price q d →
    Ample (q - b.tiny) r (DM o u n s t i d) (DM o u' n s t i d) ∧
    ∀ {f}, Tender b n.date.val f → Price 0 f →
      Ample (q - b.tiny) r (KS o u n s t i d f) (KS o u' n s t i d f)

/-! ## Joint liftability and slow dependence -/

structure Window (T : Tablet) (s : T → Session o.a) (t : T → Tags b) : Prop where
  w (e) {f : T → Part → Spark} : (∀ y i, Tender b n.date.val (f y i)) →
    (∀ i, Lifts (Function.uncurry (fun y => f y i))) →
    LiftsPacket (fun y => WS o u n (s y) (t y) e (f y)) ∧
      ∀ h, Lifts (Function.uncurry (fun y => WM o u n (s y) (t y) e (f y) h))
  k (i) {d : T → IOU} : (∀ y, Draft o.toJar n (s y) (d y)) → Lifts (Function.uncurry d) →
    Lifts (Function.uncurry (fun y => DM o u n (s y) (t y) i (d y))) ∧
      ∀ {f : T → Spark}, (∀ y, Tender b n.date.val (f y)) → Lifts (Function.uncurry f) →
      LiftsPacket (fun y => KS o u n (s y) (t y) i (d y) (f y))

structure Shine (t : b.cup.set → Tags b) : Prop where
  w (e) {f : b.cup.set → Part → Spark} : (∀ y i, Tender b n.date.val (f y i)) →
    (∀ i z α, Delicious (fun y => f y i z α)) →
    (∀ a z μ ν, Delicious (fun y => WS o u n s (t y) e (f y) a z μ ν)) ∧
    (∀ h z α, Delicious (fun y => WM o u n s (t y) e (f y) h z α))
  k (i) {d : b.cup.set → IOU} : (∀ y, Draft o.toJar n s (d y)) →
    (∀ z α, Delicious (fun y => d y z α)) →
    (∀ z α, Delicious (fun y => DM o u n s (t y) i (d y) z α)) ∧
    ∀ {f : b.cup.set → Spark}, (∀ y, Tender b n.date.val (f y)) →
      (∀ z α, Delicious (fun y => f y z α)) →
      ∀ a z μ ν, Delicious (fun y => KS o u n s (t y) i (d y) (f y) a z μ ν)

end Collier

open Collier in
/-- Structural laws on transactions. -/
structure Hours (o : Office b) : Prop where
  shift {u} {n : Node b.page} {s} : Incumbent o n.date.val u → Admitted o.toJar n s →
    ∀ t, Roster o u n s t
  scale {u u'} {n : Node b.page} {r s} : Incumbent o n.date.val u → Incumbent o n.date.val u' →
    Price r (u - u') → Admitted o.toJar n s → ∀ t, Scale o u u' n s t r
  window {u} {n : Node b.page} (T : Tablet) {s : T → Session o.a} {t} : Incumbent o n.date.val u →
    (∀ y, Admitted o.toJar n (s y)) → Lifts s → Lifts t → Window o u n T s t
  shine {u} {n : Node b.page} {s} : Incumbent o n.date.val u → Admitted o.toJar n s →
    ∀ t k, Shine o u n s (fun y => Function.update t k y)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln
