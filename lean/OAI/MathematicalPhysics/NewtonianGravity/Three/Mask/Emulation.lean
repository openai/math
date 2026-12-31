module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Program

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
open NC Filter

variable {K d : ℕ} {A ι : Type}

/-! ## Role arithmetic -/

structure Rotor where
  /-- Number of roles. -/
  q : ℕ
  /-- H₋. -/
  hop : ℕ

namespace Rotor
variable (R : Rotor)

/-- H₊. -/
def jump : ℕ := R.hop + 1

structure OK : Prop where
  pos : 0 < R.hop
  lt : R.jump < R.q

def up (a : ℕ) : ℕ := (a + R.jump) % R.q

def down (b : ℕ) : ℕ := (b + (R.q - R.hop)) % R.q

def crossesUp (a : ℕ) : Bool := decide (R.q ≤ a + R.jump)

def crossesDown (b : ℕ) : Bool := decide (b < R.hop)

end Rotor

/-! ## Individual stages -/

/-- One stage (forward shift, backward shift or format change). -/
structure Stage (d : ℕ) (A : Type) where
  prog : Program d A
  /-- Designated emission time (arbitrary for format change). -/
  hit : ℕ
  /-- At child entry state, entry role, local stage time: parent memory. -/
  snap : State → ℕ → ℕ → ℕ

namespace Stage
variable (S : Stage d A)

abbrev len : ℕ := S.prog.len

abbrev start (x : State) (a : ℕ) : ℕ := S.snap x a 0

abbrev stop (x : State) (a : ℕ) : ℕ := S.snap x a S.len

section
variable (M : Mealy K A) (m q : ℕ) (blank : A) (cross : ℕ → Bool) (out : State → A)

/-- The snapshots give a correct run with `out` emitted on crossings.
`M` is the child machine; `m` is the parent segment width. -/
structure Correct : Prop where
  ok : S.prog.OK (K * m)
  hit_lt : S.hit < S.len
  size : ∀ ⦃x⦄, M.Valid x → ∀ ⦃a⦄, a < q →
    ∀ ⦃i⦄, i ≤ S.len → (S.snap x a i).size ≤ K * m
  next : ∀ ⦃x⦄, M.Valid x → ∀ ⦃a⦄, a < q → ∀ ⦃i⦄, i < S.len →
    (S.prog.pulse blank i).fwd (S.snap x a i) = S.snap x a (i + 1)
  cmd : ∀ ⦃x⦄, M.Valid x → ∀ ⦃a⦄, a < q → ∀ ⦃i⦄, i < S.len →
    (S.prog.pulse blank i).cmd (S.snap x a i) =
      if cross a = true ∧ i = S.hit then out x else blank

/-- Equality of local counts, by a permutation within the population.
`T` is the privacy threshold on segment sets. -/
def Counts (T : ℕ) : Prop :=
  ∀ i, i < S.len → ∀ s : Finset (Fin K), s.card ≤ T →
    ∀ b : Bool, ∀ x y, M.Valid x → M.Valid y → (b = true → out x = out y) →
      ∃ σ : Equiv.Perm {a // a < q ∧ cross a = b},
        ∀ a, Agrees m s (S.snap x a.val i) (S.snap y (σ a).val i)

/-- At fixed role and child pointer, a single segment has small support. -/
def Locality (cost : ℕ) : Prop :=
  ∀ i, i < S.len → ∀ a, a < q → ∀ p, p < M.len → ∀ j : Fin K,
    ∃ s : Finset (Fin K), s.card ≤ cost ∧ ∀ ⦃x y : ℕ⦄, x.size ≤ M.cap → y.size ≤ M.cap →
      Agrees M.width s x y → Agrees m {j} (S.snap (p, x) a i) (S.snap (p, y) a i)

structure OK (T cost : ℕ) : Prop extends S.Correct M m q blank cross out where
  counts : S.Counts M m q cross out T
  locality : S.Locality M m q cost

end

/-- Cheap indexing, including snapshots. Off valid inputs any convenient
extension of `snap` will do. -/
structure Easy [Finite A] (C : Ctx ι) (S : ι → Stage d A) : Prop where
  prog : Program.Easy C (fun i => (S i).prog)
  hit : Runs .nc C (fun i => (S i).hit)
  snap : ∀ {ι' : Type} {D : Ctx ι'} {p}, Ext C D p →
    ∀ {x a t}, Runs .nc D x → Runs .nc D a → Runs .nc D t →
      Runs .nc D (fun i => (S (p i)).snap (x i) (a i) (t i))

end Stage

/-! ## Connecting the stages -/

/-- Which stage. -/
inductive Leg
  | plus | toMinus | minus | toPlus
  deriving DecidableEq

namespace Leg

def all : List Leg := [plus, toMinus, minus, toPlus]

theorem mem_all (k : Leg) : k ∈ all := by cases k <;> decide

instance : Fintype Leg := Fintype.ofList all mem_all

instance : Encode Leg := .finite

/-- Crossing predicate by entry role. -/
def cross (R : Rotor) : Leg → ℕ → Bool
  | plus => R.crossesUp
  | minus => R.crossesDown
  | _ => fun _ => false

/-- Command in case of crossing (`rev` gives nominal inverse). -/
def out (M : Mealy K A) (blank : A) (rev : A → A) : Leg → State → A
  | plus => M.emit
  | minus => fun x => rev (M.emit (M.back x))
  | _ => fun _ => blank

end Leg

structure Emulation (d : ℕ) (A : Type) where
  rotor : Rotor
  stage : Leg → Stage d A

namespace Emulation
variable (E : Emulation d A)

structure OK (M : Mealy K A) (m : ℕ) (blank : A) (rev : A → A) (T cost : ℕ) : Prop where
  rotor : E.rotor.OK
  stage : ∀ k, (E.stage k).OK M m E.rotor.q blank
    (k.cross E.rotor) (k.out M blank rev) T cost
  plus : ∀ ⦃x⦄, M.Valid x → ∀ ⦃a⦄, a < E.rotor.q →
    (E.stage .plus).stop x a =
      (E.stage .toMinus).start (if E.rotor.crossesUp a then M.step x else x) (E.rotor.up a)
  toMinus : ∀ ⦃x⦄, M.Valid x → ∀ ⦃a⦄, a < E.rotor.q →
    (E.stage .toMinus).stop x a = (E.stage .minus).start x a
  minus : ∀ ⦃x⦄, M.Valid x → ∀ ⦃a⦄, a < E.rotor.q →
    (E.stage .minus).stop x a =
      (E.stage .toPlus).start (if E.rotor.crossesDown a then M.back x else x) (E.rotor.down a)
  toPlus : ∀ ⦃x⦄, M.Valid x → ∀ ⦃a⦄, a < E.rotor.q →
    (E.stage .toPlus).stop x a = (E.stage .plus).start x a

structure Easy [Finite A] (C : Ctx ι) (E : ι → Emulation d A) : Prop where
  q : Runs .nc C (fun i => (E i).rotor.q)
  hop : Runs .nc C (fun i => (E i).rotor.hop)
  stage : ∀ k, Stage.Easy C (fun i => (E i).stage k)

end Emulation

/-! ## Existence contract -/

/-- Gate arity sufficient for the construction. -/
def arity (A : Type) : ℕ := max 12 (Nat.card A).size

/-- Absolute constant bounding the memory expansion and role cost. -/
def stretch : ℕ := 10000

/-- Locality cost per segment given child dependency bound D. -/
def depCost (D : ℕ) : ℕ := 100 * (D + 1)

/-- Constraints on sizes and child input to one layer of the compiler.
`K`: number of segments. `T`: privacy threshold. `m`: parent width. -/
structure EmulationInput [Encode A] (C : Ctx ι) (d T D : ℕ) (M : ι → Mealy K A)
    (m : ι → ℕ) : Prop where
  tends : Tendsto C.n C.l atTop
  arity_le : arity A ≤ d
  segments : 100 * (T + 1) ≤ K
  easy : Mealy.Easy C M
  wide : Tendsto (fun i => (M i).width) C.l atTop
  ok : ∀ᶠ i in C.l, (M i).OK D
  fits : ∀ᶠ i in C.l, (M i).len.size ≤ (M i).width
  room : ∀ᶠ i in C.l, stretch * (M i).width ≤ m i
  width : Runs .nc C m
  small : C.Poly m

/-- Contract for the mask construction.
In asymptotic use K is taken very large, T proportional to √K,
and segment widths proportional to n/K. Thus:
* the quasipolynomial pointer always fits;
* the memory expansion constraint is mild;
* total role-bit cost is at most of order n/√K;
* the locality cost is constant when child dependencies are sparse,
  as needed for iteration. -/
def EmulationTheorem : Prop :=
  ∀ {ι A : Type} [Finite A] [Encode A] {K : ℕ} {C : Ctx ι} {d T D : ℕ}
    {M : ι → Mealy K A} {m : ι → ℕ}, EmulationInput C d T D M m →
    ∀ (blank : A) (rev : A → A),
      ∃ E : ι → Emulation d A, Emulation.Easy C E ∧ ∀ᶠ i in C.l,
        (E i).OK (M i) (m i) blank rev T (depCost D) ∧
        (E i).rotor.q.size ≤ stretch * (T + 1) * (M i).width

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
