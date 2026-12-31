module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk.Layout

/-!
# Predicates-as-arrows specification

All by formulas (source and target each).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk

open Function EN Digit
variable {o : OrdFrame} {p : Nat.Primes}

universe u v

structure Logic (o : OrdFrame) (p : Nat.Primes) where
  P (A : Block o p) : Type u
  sub {A : Block o p} : P A → P A → Prop
  fee {A : Block o p} : P A → ℝ
  ref (A) : ℝ → P A
  shift {A : Block o p} : ℝ → P A → P A
  box {A B : Block o p} : P A → P B → P (A.prod B)
  sec {A X B : Block o p} : Jig A X B → P X → P A
  proj {A X B : Block o p} : Jig A X B → P X → P B

namespace Logic
variable (L : Logic o p)
  {A B C : Block o p}

structure Pair (A : Block o p) where
  num : L.P A
  den : L.P A

def window (A) (a b : ℝ) : L.Pair A := ⟨L.ref A a,L.ref A b⟩
def move (t : ℝ) (X : L.Pair A) : L.Pair A := ⟨L.shift t X.num, L.shift t X.den⟩
def len (X : L.Pair A) := L.fee X.den - L.fee X.num
def Ok (X : L.Pair A) := L.sub X.den X.num

def Same (x y : L.P A) := L.sub x y ∧ L.sub y x
abbrev Rel (A B : Block o p) := L.P (A.prod B)

/-- Graph from X to Y. (Require both Ok separately.) -/
structure Graph (X : L.Pair A) (Y : L.Pair B) (r : L.Rel A B) : Prop where
  low : L.sub (L.box X.den Y.den) r
  high : L.sub r (L.box X.num Y.num)
  total : L.Same (L.proj (first A B) r) X.num
  single : L.Same (L.sec (first A B) r) Y.den

def send (X : L.Pair A) (Y : L.Pair B) (f : Line A B) : L.Rel A B :=
  L.sec (test f) (L.box (L.box X.num Y.num) Y.den)

def canonical (X Y : L.Pair A) := L.send X Y (fun _ => AddMonoidHom.id _)
def unitG (X : L.Pair A) := L.canonical X X
def zeroG (X : L.Pair A) (Y : L.Pair B) := L.box X.num Y.den

def compG (r : L.Rel A B) (s : L.Rel B C) : L.Rel A C :=
  L.proj (stepOut A B C) (L.sec (stepIn A B C) (L.box r s))

def addG (r s : L.Rel A B) : L.Rel A B :=
  L.proj (addOut A B) (L.sec (addIn A B) (L.box r s))

def ExactG (r : L.Rel A B) (s : L.Rel B C) :=
  L.Same (L.proj (second A B) r) (L.sec (second B C) s)

structure Reader (R : Logic o p) where
  map {A : Block o p} : L.P A → R.P A

variable {L} {R : Logic o p} (m : L.Reader R)

namespace Reader

def obj (X : L.Pair A) : R.Pair A := ⟨m.map X.num, m.map X.den⟩

/-- Exact additive functor on subquotients in graph formulas.
Here the target has literal representative
equality. Stating also what to do on non-strict inclusions and all
coordinate changes between intervals by homomorphisms. -/
structure Exact : Prop where
  sub {A : Block o p} {x y : L.P A} : L.sub x y → R.sub (m.map x) (m.map y)
  same {A : Block o p} {x y : L.P A} : L.Same x y → m.map x = m.map y
  ok {A : Block o p} {X : L.Pair A} : L.Ok X → R.Ok (m.obj X)
  len {A : Block o p} (X : L.Pair A) : R.len (m.obj X) = L.len X
  graph {A B : Block o p} {X : L.Pair A} {Y : L.Pair B} {r} :
    L.Graph X Y r → R.Graph (m.obj X) (m.obj Y) (m.map r)
  unit {A : Block o p} (X : L.Pair A) : m.map (L.unitG X) = R.unitG (m.obj X)
  zero {A B : Block o p} (X : L.Pair A) (Y : L.Pair B) :
    m.map (L.zeroG X Y) = R.zeroG (m.obj X) (m.obj Y)
  comp {A B C : Block o p} (r : L.Rel A B) (s : L.Rel B C) :
    m.map (L.compG r s) = R.compG (m.map r) (m.map s)
  add {A B : Block o p} (r s : L.Rel A B) :
    m.map (L.addG r s) = R.addG (m.map r) (m.map s)
  exact {A B C : Block o p} {r : L.Rel A B} {s : L.Rel B C} :
    L.ExactG r s → R.ExactG (m.map r) (m.map s)
  send {A B : Block o p} (X : L.Pair A) (Y : L.Pair B) (f) :
    m.map (L.send X Y f) = R.send (m.obj X) (m.obj Y) f
  canonical {A : Block o p} (X Y : L.Pair A) :
    m.map (L.canonical X Y) = R.canonical (m.obj X) (m.obj Y)
  window (A : Block o p) (a b) : m.obj (L.window A a b) = R.window A a b
  move {A : Block o p} (t) (X : L.Pair A) : m.obj (L.move t X) = R.move t (m.obj X)
  shift {A : Block o p} (t) (x : L.P A) : m.map (L.shift t x) = R.shift t (m.map x)

structure Tests : Prop where
  sub {A : Block o p} {x y : L.P A} : L.sub x y → R.sub (m.map x) (m.map y)
  same {A : Block o p} {x y : R.P A} : R.Same x y → x = y
  fee {A : Block o p} (x : L.P A) : R.fee (m.map x) = L.fee x
  ref (A : Block o p) (t) : m.map (L.ref A t) = R.ref A t
  shift {A : Block o p} (t) (x : L.P A) : m.map (L.shift t x) = R.shift t (m.map x)
  box {A B : Block o p} (x : L.P A) (y : L.P B) :
    m.map (L.box x y) = R.box (m.map x) (m.map y)
  sec {A X B : Block o p} (f : Jig A X B) (x : L.P X) :
    m.map (L.sec f x) = R.sec f (m.map x)
  proj {A X B : Block o p} (f : Jig A X B) (x : L.P X) :
    m.map (L.proj f x) = R.proj f (m.map x)

theorem Tests.pass {m : L.Reader R} (h : Tests m) : Exact m := by
  have eq {A : Block o p} {x y : L.P A} (e : L.Same x y) : R.Same (m.map x) (m.map y) :=
    ⟨h.sub e.1,h.sub e.2⟩
  have send' {A B : Block o p} (X : L.Pair A) (Y : L.Pair B) (f) :
      m.map (L.send X Y f) = R.send (m.obj X) (m.obj Y) f := by
    rw [send,send,h.sec,h.box,h.box]
    rfl
  exact {
    sub := h.sub
    same := fun e => h.same (eq e)
    ok := h.sub
    len := by intros; simp only [Logic.len,obj,h.fee]
    graph := by
      intro A B X Y r g
      have l := h.sub g.low
      have u := h.sub g.high
      rw [h.box] at l u
      exact ⟨l,u, by rw [← h.proj]; exact eq g.total, by rw [← h.sec]; exact eq g.single⟩
    unit := fun X => send' X X _
    zero := fun X Y => h.box X.num Y.den
    comp := by intros; rw [compG,compG,h.proj,h.sec,h.box]
    add := by intros; rw [addG,addG,h.proj,h.sec,h.box]
    exact := by
      intro _ _ _ _ _ e
      rw [ExactG, ← h.proj, ← h.sec]
      exact eq e
    send := send'
    canonical := fun X Y => send' X Y _
    window := by intros; simp only [obj,window,h.ref]
    move := by intros; simp only [obj,move,h.shift]
    shift := h.shift
  }

end Reader
end Logic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.GraphDesk
