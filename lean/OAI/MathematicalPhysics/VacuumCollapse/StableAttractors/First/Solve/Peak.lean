module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.SolveCoat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Galerkin
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel

/-!
# Common context for [V] C2–4

Through the solver we have a base point `x` and an anchor `a` (sets
cap projection and gauge). For the reduced equation `T`, using right
multiplier `M` (`route`), we solve:

* Linear: `T'(x) M f = w` (Assembly).
* Nonlinear: `T(z + M f) = 0` for a nearby source `z` (Solver).

Here `x` and `z` are cells, `f` and `w` residuals (symmetric matrix
fields). `Peak` is the setup through high frequencies; `Stage` includes
also low frequencies and level-zero coercivity. This file collects the
central hypotheses and solver-output properties.

* Standard variables: `n` (reference regularity level), `v` (vacuum
  flag), `I` (finite list of levels for testing), `m` (high residual
  level, safely below `n`, for solving). In C4 there's also a very
  high level, possibly much larger than `n`.
* Period (`k`) and all PDE data can vary along sequences.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve

set_option autoImplicit false

@[expose] public section
noncomputable section

open Red
open scoped FastGear Matrix.Norms.Elementwise

/-! ## Operators

In `Coat`, cut off homogeneous symbols `b`, `lift` and `S` at low
frequency: `pole`, `tail`, `key` respectively. `ia` is imaginary
unit × (time/radius) × `pole`. -/

namespace Coat

def cut (z : Loc) : ℝ := 1 - DSS.bump (len z.2)

def pole (p : Coat) (z : Loc) : ℝ := cut z * p.b z

def ia (p : Coat) (z : Loc) : ℂ :=
  Complex.I * ((z.1 0 / len z.1 * p.pole z : ℝ) : ℂ)

def tail (p : Coat) (z : Loc) : Staff := cut z • p.lift z

def key (p : Coat) (s : ℝ) (z : Loc) : ℝ := cut z * p.S s z + (1 - cut z)

def high (p : Coat) (f : Met) : Met := DSS.op p.ia f + op p.tail f

end Coat

/-- Linear extension of `Coat.high`; valid at crests on `Has` at level 20 (`Crest.spec`). -/
def High (k : ℕ) (p : Coat) : Met →ₗ[ℝ] Met :=
  Hamel.extend p.high (Has k 20)

abbrev LiftOp := Met →ₗ[ℝ] Frame

/-- Right multiplier: high part from coat `p` (pure metric); low part
from lift `L` (discard auxiliary brightness). -/
def route (k : ℕ) (p : Coat) (L : LiftOp) : Met →ₗ[ℝ] Cell :=
  (High k p).prod 0 + (LinearMap.fst ..).comp L

lemma route_eq (k : ℕ) (p : Coat) (L : LiftOp) (f : Met) :
    route k p L f = (High k p f, 0) + (L f).cell := rfl

/-- Extended linearizations. At valid setups, agree with `dT` and `dfill`
on admissible inputs (`linT_eq`, `linFill_eq`); linear on arbitrary inputs. -/
def linT (k : ℕ) (v : Bool) (a : Anchor) (x : Cell) : Cell →ₗ[ℝ] Met :=
  Hamel.extend (dT a.ref x) (Input 20 k v a.e)

def linFill (k : ℕ) (v : Bool) (a : Anchor) (x : Cell) : Cell →ₗ[ℝ] Frame :=
  Hamel.extend (dfill a.ref x) (Input 20 k v a.e)

/-- The linear operator after right multiplication. -/
def opLin (k : ℕ) (v : Bool) (a : Anchor) (x : Cell) (p : Coat) (L : LiftOp) :
    Met →ₗ[ℝ] Met :=
  (linT k v a x).comp (route k p L)

/-! ## Setting the stage -/

/-- Recenter a symbol by dilating just its position argument. -/
def rebase {E : Type} (t : ℝ) (f : Loc → E) : Loc → E :=
  fun z => f (t • z.1, z.2)

def PhaseCv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (Loc → E)) (f₀ : Loc → E) : Prop :=
  ∀ z₀ ∈ phase, ∀ z : ℋ Loc, Cv z z₀ → CvJet ⊤ f z f₀ z₀

/-- A pointed profile seen through the classical topology on compacta
of the punctured spaces. `pole`, `tail`, `key` fields pertain
to the homogeneous symbols (before cutting). -/
structure View (I : Set ℝ) (b g : ℋ Met) (p : ℋ Coat) (t : ℋ ℝ)
    (b₀ g₀ : Met) (p₀ : Coat) : Prop where
  bg : Frost 10 (Gear.scale t b) b₀
  met : Frost 10 (Gear.scale t g) g₀
  pole : PhaseCv (rebase t p.b) p₀.b
  tail : PhaseCv (rebase t p.lift) p₀.lift
  key (s) : s ∈ I → PhaseCv (rebase t (p.S s)) (p₀.S s)

structure Keys (I : Set ℝ) : Prop where
  fin : I.Finite
  zero : 0 ∈ I
  nn {s : ℝ} : s ∈ I → 0 ≤ s

/-- Symbol upper bounds and strict margins are encoded by requiring good
limits at all position probes. -/
structure Crest (I : Set ℝ) (k : ℋ ℕ) (b g : ℋ Met) (p : ℋ Coat) : Prop extends Keys I where
  style : Ev (Coat.Style false k I p)
  probe (x : ℋ (X 4)) (hx : Ev (x ≠ 0)) :
    ∃ (t : ℋ ℝ) (x₀ : X 4), Ev (0 < t) ∧ x₀ ≠ 0 ∧ Cv (t⁻¹ • x) x₀ ∧
      ∃ b₀ g₀ p₀, Temp b₀ ∧ Temp g₀ ∧ View I b g p t b₀ g₀ p₀ ∧
        ∃ e k₀, Coat.Good e k₀ I b₀ g₀ p₀

/-- Reduction hypotheses at the base point. Also bounded high
norms (uniformly local) of cell and filled frame. -/
structure Camp (n : ℕ) (v : Bool) (k : ℋ ℕ) (a : ℋ Anchor) (x : ℋ Cell) : Prop
    extends Fleet n k v a x where
  bound : Gear.Bounded k n x
  filled : Gear.Bounded k n (fill a.ref x)

/-- Reduction and high-frequency hypotheses. See `Peak.edge_leak`
for coercivity modulo lower norm. -/
structure Peak (n : ℕ) (v : Bool) (I : Set ℝ) (k : ℋ ℕ) (a : ℋ Anchor)
    (x : ℋ Cell) (p : ℋ Coat) : Prop
    extends Camp n v k a x, Crest I k a.g x.g p where
  altitude : 200 ≤ n

/-- Admissible low lift, smoothing (cf. `Lift.Cost`). Only its
cell part is used for the right multiplier. -/
def Load (n : ℕ) (v : Bool) (k : ℋ ℕ) (e : ℋ ℝ) (L : ℋ LiftOp) : Prop :=
  ∀ f : ℋ Met, Ev (Gear.Has k 0 f) →
    Ev ((L f).Allowed v e) ∧ Gear.O k n (L f) (Mn k 0 f)

/-- Core solver hypotheses: a peak with admissible low lift yielding
coercivity at level zero. -/
structure Stage (n : ℕ) (v : Bool) (I : Set ℝ) (k : ℋ ℕ) (a : ℋ Anchor)
    (x : ℋ Cell) (p : ℋ Coat) (L : ℋ LiftOp) : Prop extends Peak n v I k a x p where
  low : Load n v k a.e L
  strong0 : ∃ c : ℝ, 0 < c ∧ Ev (Loud k 0 id (opLin k v a x p L) c)

/-- Scale equivariance for stationary solvers (cf. `Lift.Equi`).
Base cell itself to be assumed CSS separately. -/
structure Still (I : Set ℝ) (k : ℋ ℕ) (a : ℋ Anchor) (p : ℋ Coat) (L : ℋ LiftOp) : Prop where
  css : Ev (Gear.CSS a.g)
  high : Ev (Coat.Style true k I p)
  low : Ev (∀ f, Gear.Has k 0 f → ∀ t, 0 < t → L (Gear.scale t f) = Gear.scale t (L f))

/-- An active solving level. -/
structure Active (n : ℕ) (I : Set ℝ) (m : ℕ) : Prop where
  lo : 100 ≤ m
  hi : m + 50 ≤ n
  key : (m : ℝ) ∈ I

/-- Size of a homogeneous symbol, measured locally on compact phase sets. -/
def PhaseSize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℋ (Loc → E)) (d : ℋ ℝ) : Prop :=
  ∀ z₀ ∈ phase, ∀ z : ℋ Loc, Cv z z₀ → ordinary.Sym ⊤ p z (fun _ => 1) d

/-- Size after scaling at arbitrary positions. -/
def Light {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℋ (Loc → E)) (d : ℋ ℝ) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ≠ 0) → ∃ (t : ℋ ℝ) (x₀ : X 4),
    Ev (0 < t) ∧ x₀ ≠ 0 ∧ Cv (t⁻¹ • x) x₀ ∧ PhaseSize (rebase t p) d

/-- Control of multiplier change by a distance `d`. As in `View`,
measure high symbols before cutting; no need to control tests here. -/
structure Shift (j : ℕ) (k : ℋ ℕ) (p : ℋ Coat) (L : ℋ LiftOp)
    (p' : ℋ Coat) (L' : ℋ LiftOp) (d : ℋ ℝ) : Prop where
  nn : Ev (0 ≤ d)
  pole : Light (p'.b - p.b) d
  tail : Light (p'.lift - p.lift) d
  low (f : ℋ Met) : Ev (Gear.Has k 0 f) →
    Gear.O k j (L' f - L f) (d * Mn k 0 f)

/-- Control changing the cap anchor, in two regimes:
* cap defect small
* anchor difference already subleading (vacuum application) -/
structure Drift (k : ℋ ℕ) (s : ℕ) (a a' : ℋ Anchor) (x : ℋ Cell) (d : ℋ ℝ) : Prop where
  cone : Ev (a.e = a'.e ∧ a.d = a'.d)
  small :
    (Gear.UO k (fuel s) (a'.g - a.g) d ∧ Gear.o k s (x.S - cap a.ref x) 1) ∨
    (Gear.Uo k (fuel s) (a'.g - a.g) d ∧ Gear.O k s (x.S - cap a.ref x) 1)

/-! ## Solver outputs -/

/-- Successful nonlinear correction from the source `z`, producing
a solution cell `c`. -/
structure Shot (n : ℕ) (v : Bool) (I : Set ℝ) (k : ℋ ℕ) (m : ℕ)
    (a : ℋ Anchor) (x z : ℋ Cell) (p : ℋ Coat) (L : ℋ LiftOp) (c : ℋ Cell) : Prop
    extends Stage n v I k a x p L where
  camp : Camp m v k a c
  close : Gear.o k (m + 1) (c - x) 1
  close_fill : Gear.o k m (fill a.ref c - fill a.ref x) 1
  solves : Ev (T a.ref c = 0)
  via : ∃ f : ℋ Met, Gear.o k m f 1 ∧ Ev (Has k m f) ∧ Ev (c = z + route k p L f)

/-- Linear lifting output for target `w` at `m`: frame variation
after linearized filling. -/
structure Passage (v : Bool) (I : Set ℝ) (k m : ℕ) (a : Anchor) (x : Cell)
    (w : Met) (C : ℝ) (u : Frame) : Prop where
  allowed : u.Allowed v a.e
  bound (j : ℕ) : j ≤ m → (j : ℝ) ∈ I →
    Gear.Bd k j u (C * Mn k j w) ∧
    Gear.Bd k (j + 1) u.g (C * Mn k j w)
  response : (fill a.ref x).response a.g u = (w, 0)
  conserved : T a.ref x = 0 → D x.g w = 0 → (fill a.ref x).derr u = (w, 0)

end
end

public section
namespace Budget
open scoped Price

/-- Pay a (usually trivial) regularity price. `¤` and `¤[hs]` are short for
`by price only` and `by price only [hs]`; optional `¤{ids}` or `¤{ids}[hs]` to unfold first. -/
scoped syntax:max "¤" (noWs "{" ident+ "}")? (noWs "[" term,* "]")? : term

macro_rules
  | `(¤{$ids*} $[[$hs,*]]?) => `(by unfold $ids*; price only $[[$hs,*]]?)
  | `(¤ $[[$hs,*]]?) => `(by price only $[[$hs,*]]?)

end Budget

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve
