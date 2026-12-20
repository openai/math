module

public import OAI.NumberTheory.BSD.C02.Studio.Paint
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open Filter Topology

universe u

variable {I : Type u} {K S : Type} [Field K] {a : Atmos I K} {C D : Catalog S}

structure Bilateral (L : Panel a C) (R : Panel a D) where
  q {w r A} : ℝ → L.T w A → R.T r A → EReal
  Mild {r A} : R.T r A → Prop
  leftMild {w A} : L.T w A → Prop

namespace Bilateral

variable {L : Panel a C} {R : Panel a D} (B : Bilateral L R)
section
variable {A : Row I} {w : Rack C} {r : Rack D}

def op : Bilateral R L where
  q j y x := B.q j x y
  Mild := B.leftMild
  leftMild := B.Mild

def Q (j : ℝ) (x : L.T w A) (y : R.T r A) : ENNReal :=
  ((B.q j x y) / (j : EReal)).exp

def P (j : ℝ) (x : L.T w A) (y : R.T r A) : ENNReal :=
  ENNReal.ofReal (Row.wt a.U A) * B.Q j x y

def Qr (j : ℝ) (x : L.T w A) (y : R.T r A) : ℝ := (B.Q j x y).toReal

def charge (j : ℝ) (x : L.T w A) (y : R.T r A) : ℝ := (B.q j x y).toReal

def exposure (j : ℝ) (x : L.T w A) (y : R.T r A) : ℝ :=
  j * (B.Qr j x y - 1)

@[simp] theorem op_op : B.op.op = B := rfl
theorem op_q (j : ℝ) (y : R.T r A) (x : L.T w A) :
    B.op.q j y x = B.q j x y := rfl
theorem op_Q (j : ℝ) (y : R.T r A) (x : L.T w A) :
    B.op.Q j y x = B.Q j x y := rfl
theorem op_P (j : ℝ) (y : R.T r A) (x : L.T w A) :
    B.op.P j y x = B.P j x y := rfl
theorem op_Qr (j : ℝ) (y : R.T r A) (x : L.T w A) :
    B.op.Qr j y x = B.Qr j x y := rfl
theorem op_charge (j : ℝ) (y : R.T r A) (x : L.T w A) :
    B.op.charge j y x = B.charge j x y := rfl
theorem op_exposure (j : ℝ) (y : R.T r A) (x : L.T w A) :
    B.op.exposure j y x = B.exposure j x y := rfl

/-- Finite upper bound at each separation against the opposite origin. -/
def Proper (y : R.T r A) : Prop :=
  ∀ j : ℝ, 0 < j → B.q j (L.o 1 A) y ≠ ⊤

structure Pair (x : L.T 1 A) (y : R.T 1 A) : Prop where
  left : B.op.Proper x
  right : B.Proper y
  q_zero (j : ℝ) : 0 < j → B.q j x y = 0

theorem Pair.op {B : Bilateral L R} {x : L.T 1 A} {y : R.T 1 A}
    (h : B.Pair x y) : B.op.Pair y x := ⟨h.right, h.left, h.q_zero⟩

/-- Value (for `Good` tensors; no specification otherwise). -/
def v (y : R.T r A) : ℝ :=
  limsup (fun j => B.exposure j (L.o 1 A) y) atTop

def Speed (y : R.T r A) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in atTop, j * (B.exposure j (L.o 1 A) y - B.v y) ≤ C

structure Good (y : R.T r A) : Prop where
  mild : B.Mild y
  proper : B.Proper y
  lower : ∃ C : ℝ, ∀ᶠ j in atTop, C ≤ B.exposure j (L.o 1 A) y

structure Safe (y : R.T r A) : Prop where
  mild : B.Mild y
  lower : ∃ x z, B.Pair x z ∧ R.pad r z ≤ y
  upper : ∃ z, B.Proper z ∧ y ≤ R.pad r z

structure Gen (y : R.T r A) : Prop extends B.Safe y where
  speed : B.Speed y

structure Aligned (x : L.T w A) (y : R.T r A) : Prop where
  left : B.op.Gen x
  right : B.Gen y
  q_zero (j : ℝ) : 0 < j → B.q j x y = 0

theorem Aligned.op {B : Bilateral L R} {x : L.T w A} {y : R.T r A}
    (h : B.Aligned x y) : B.op.Aligned y x := ⟨h.right, h.left, h.q_zero⟩

@[implicit_reducible]
def paint : Paint R where
  Gen := B.Gen
  Good := B.Good
  v := B.v

end

variable [CharZero K] [a.Air]

/-- Right-sided laws. -/
structure Right : Prop where
  mild_one {A} (y : R.T 1 A) : B.Mild y
  mild_o (r A) : B.Mild (R.o r A)
  mild_post {A A' r} (m : Mat a A' A) {y : R.T r A} :
    B.Mild y → B.Mild (R.post m y)
  mild_via {r r' A} (e : Rack.Iso r r') {y : R.T r A} :
    B.Mild y → B.Mild (R.via e y)
  mild_ten {r A r' A'} {y : R.T r A} {y' : R.T r' A'} :
    B.Mild y → B.Mild y' → B.Mild (R.ten y y')
  mild_sum {r A A'} {y : R.T r A} {y' : R.T r A'} :
    B.Mild y → B.Mild y' → B.Mild (R.sum y y')

  mono {j : ℝ} {A w r} (hj : 0 < j) (x : L.T w A) {y y' : R.T r A} :
    y ≤ y' → B.q j x y ≤ B.q j x y'
  bot {j : ℝ} {A w} (hj : 0 < j) (x : L.T w A) (r) :
    B.q j x (⊥ : R.T r A) = ⊥
  shift {j : ℝ} {A w r} (hj : 0 < j) (x : L.T w A) (y : R.T r A) (t : ℝ) :
    B.q j x (R.shift y t) = B.q j x y + (t : EReal)
  via {j : ℝ} {A w r r'} (hj : 0 < j) (e : Rack.Iso r r') (x : L.T w A) (y : R.T r A) :
    B.q j x (R.via e y) = B.q j x y
  grade {j : ℝ} {A A' w r} (hj : 0 < j) (m : Row.Match a.U A A')
    (x : L.T w A) (x' : L.T w A') {y : R.T r A} {y' : R.T r (A+A')} :
    R.post (Mat.inl a A A') y ≤ y' →
    B.P j x y + B.P j x' (R.post (Mat.snd a A A') y') ≤ B.P j (L.sum x x') y'

  post {j : ℝ} {A A' w r} (hj : 0 < j) (e : Row.Match a.U A A')
    (m : Mat a A A') (x : L.T w A) (y : R.T r A') :
    B.P j x (R.post m y) = B.P j (L.post m.transpose x) y

/-- Price axioms for the valuation construction. The two limits involving
the marking distance enter only through regularity. -/
class Sound : Prop where
  right : B.Right
  left : B.op.Right
  origin {j : ℝ} (hj : 0 < j) (w r A) :
    B.q j (L.o w A) (R.o r A) = 0
  ten {j : ℝ} {w r A w' r' A'} (hj : 0 < j)
    (x : L.T w A) (x' : L.T w' A') (y : R.T r A) (y' : R.T r' A') :
    (B.q j x y ≠ ⊤ ∨ B.q j x' y' ≠ ⊥) →
    (B.q j x y ≠ ⊥ ∨ B.q j x' y' ≠ ⊤) →
    B.q j (L.ten x x') (R.ten y y') = B.q j x y + B.q j x' y'
  sum {j : ℝ} {w r A A'} (hj : 0 < j)
    (m : Row.Match a.U A A')
    (x : L.T w A) (x' : L.T w A') (y : R.T r A) (y' : R.T r A') :
    B.P j (L.sum x x') (R.sum y y') = B.P j x y + B.P j x' y'
  regular {w r A} {x : L.T w A} {y : R.T r A} :
    B.op.Mild x → B.Mild y →
    ∀ {j : ℝ}, 0 < j → ∀ {c : ℝ}, B.q j x y < (c : EReal) →
    ∀ᶠ k in atTop, B.q k x y < (c : EReal)

  anti {j k : ℝ} {A} (hj : 0 < j) (hle : j ≤ k)
    (x : L.T 1 A) (y : R.T 1 A) :
    B.q k x y ≤ B.q j x y
  /-- It suffices to supply the upper-finiteness consequence
  of midpoint comparison. -/
  cross {A} (x : L.T 1 A) (y : R.T 1 A) :
    B.op.Proper x → B.Proper y → ∀ j : ℝ, 0 < j → B.q j x y ≠ ⊤

instance [B.Sound] : B.op.Sound where
  right := Sound.left
  left := Sound.right (B := B)
  origin hj r w A := Sound.origin (B := B) hj w r A
  ten hj y y' x x' := Sound.ten (B := B) hj x x' y y'
  sum hj m y y' x x' := Sound.sum (B := B) hj m x x' y y'
  regular hy hx := Sound.regular (B := B) hx hy
  anti hj hle y x := Sound.anti (B := B) hj hle x y
  cross y x hy hx := Sound.cross (B := B) x y hx hy

theorem right [B.Sound] : B.Right := Sound.right

theorem left [B.Sound] : B.op.Right := Sound.left

end Bilateral
end OAI.NumberTheory.BSD.C02
