module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss.Climate
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum

namespace Press

open Gauss
open scoped Classical

universe u v
variable {d L : Type} [Fintype d] [Fintype L]
variable {R : Type v} [Ring R] [Algebra ℚ R] {pos : L → Point d}


structure Slot where
  α : Type
  [fin : Fintype α]

attribute [instance] Slot.fin

instance : CoeSort Slot Type := ⟨Slot.α⟩

abbrev slot (I : Type) [Fintype I] : Slot := ⟨I⟩

abbrev Grid (L : Type) := L → Slot

namespace Grid

abbrev ix (A : Grid L) := (l : L) → A l

abbrev fmt (A : Grid L) (pos : L → Point d) : Format (Point d) A.ix := Format.pi pos

abbrev pair (A B : Grid L) : Grid L := fun l => slot (A l × B l)

variable {A B : Grid L}

abbrev fst (x : (A.pair B).ix) : A.ix := fun l => (x l).1

abbrev snd (x : (A.pair B).ix) : B.ix := fun l => (x l).2

abbrev map (f : ∀ l, A l → B l) (x : A.ix) : B.ix := fun l => f l (x l)

end Grid

/-- A normalized price for `I` copies. We map `I` algebra elements via a
multilinear, multiplicative map into a new algebra `G`; think of the
external product of operators. The value on `G`-arrays must obey some
local action rules, a binary sum bound with *uniform* constant, and
multiplicativity for products with scalar arrays. -/
structure Power (R : Type v) [Ring R] [Algebra ℚ R] (pos : L → Point d)
    (p : SVal d) (K : ℝ) (I : Type) where
  G : Type v
  [ring : Ring G]
  [alg : Algebra ℚ G]
  π : MultilinearMap ℚ (fun _ : I => R) G
  π_mul : ∀ a b, π (fun i => a i * b i) = π a * π b
  π_one : π (fun _ => 1) = 1
  val (A : Grid L) : (A.ix → G) → ℝ
  zero (A) : val A 0 = 0
  nonneg (A) (X) : 0 ≤ val A X
  add (A) (X Y) : val A (X + Y) ≤ K * max (val A X) (val A Y)
  pull (A B : Grid L) (f : ∀ l, A l → B l) (X) :
    val A (fun x => X (Grid.map f x)) ≤ val B X
  push (A B : Grid L) (f : ∀ l, A l → B l) (X) :
    val B (fun y => ∑ x, if Grid.map f x = y then X x else 0) ≤ val A X
  left (A : Grid L) (l) (h : pos l = 0) (w : A l → G) (X) :
    val A (fun x => w (x l) * X x) ≤ val A X
  right (A : Grid L) (l) (h : pos l = e) (w : A l → G) (X) :
    val A (fun x => X x * w (x l)) ≤ val A X
  smul (A : Grid L) (l) (w : A l → ℚ) (X) :
    val A (fun x => w (x l) • X x) ≤ val A X
  scalar (A : Grid L) (Y : A.ix → ℚ) :
    val A (fun x => Y x • (1 : G)) = p (A.fmt pos) Y
  external (A B : Grid L) (X) (Y : B.ix → ℚ) :
    val (A.pair B) (fun x => Y (Grid.snd x) • X (Grid.fst x)) =
      val A X * p (B.fmt pos) Y

attribute [instance] Power.ring Power.alg

variable {p : SVal d} {K : ℝ} {I J : Type}

def Power.eval (w : Power R pos p K I) (A : Grid L) (X : A.ix → I → R) : ℝ :=
  w.val A (fun x => w.π (X x))

def Power.Concat (w : Power R pos p K I) (v : Power R pos p K J)
    (u : Power R pos p K (I ⊕ J)) : Prop :=
  ∀ (A B : Grid L) (X Y),
    u.eval (A.pair B) (fun x => Sum.elim (X (Grid.fst x)) (Y (Grid.snd x))) =
      w.eval A X * v.eval B Y

/-- `Engine` fixes a geometric functional and uniform binary constant and
supplies a class of powers closed under concatenation. -/
structure Engine (R : Type v) [Ring R] [Algebra ℚ R] (pos : L → Point d) where
  p : SVal d
  geom : Climate p
  K : ℝ
  one_le : 1 ≤ K
  ok {I : Type} : Power R pos p K I → Prop
  unit : ∃ w : Power R pos p K Unit, ok w
  concat {I J : Type} (w : Power R pos p K I) (v : Power R pos p K J) :
    ok w → ok v → ∃ u, ok u ∧ w.Concat v u

abbrev Engine.Wt (E : Engine R pos) (I : Type) := Power R pos E.p E.K I

structure Ready (d : Type) [Fintype d] (R : Type v) [Ring R] [Algebra ℚ R] where
  engine {L : Type} [Fintype L] (pos : L → Point d) : Engine R pos

omit [Fintype d] in section
namespace Grid

def zip (A B : Grid L) : (A.pair B).ix ≃ A.ix × B.ix where
  toFun x := (fst x, snd x)
  invFun y l := (y.1 l, y.2 l)
  left_inv _ := rfl
  right_inv _ := rfl

theorem zip_agrees {A B : Grid L} {s x y} :
    ((A.pair B).fmt pos).agrees s x y ↔
      ((A.fmt pos).prod (B.fmt pos)).agrees s (zip A B x) (zip A B y) := by
  simp only [fmt, Format.pi_agrees, Format.prod_agrees]
  exact ⟨fun h => ⟨fun l e => congrArg Prod.fst (h l e), fun l e => congrArg Prod.snd (h l e)⟩,
    fun h l e => Prod.ext (h.1 l e) (h.2 l e)⟩

theorem map_morph {A B : Grid L} (f : ∀ l, A l → B l) :
    (A.fmt pos).Morph (B.fmt pos) (map f) :=
  fun h => Format.pi_agrees.mpr fun l e => congrArg (f l) (Format.pi_agrees.mp h l e)

theorem pair_scalar (hp : Scalar p) (A B : Grid L) (X : A.ix → ℚ) (Y : B.ix → ℚ) :
    p ((A.pair B).fmt pos) (fun x => X (fst x) * Y (snd x)) =
      p (A.fmt pos) X * p (B.fmt pos) Y := by
  rw [← hp.mul]
  exact hp.reindex_of_eq (zip A B) zip_agrees (by intros; rfl)

end Grid
end

end Press
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Spectrum
