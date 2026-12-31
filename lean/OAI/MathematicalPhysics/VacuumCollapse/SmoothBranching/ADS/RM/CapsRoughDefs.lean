module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughHPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseDefs

/-!
# Two-lane operator calculus

This file sets up three classes on infinite matrices of spectral coefficients
on the Einstein cylinder, in a nonstandard regime (all standard orders
available, estimates up to costs in a budget):

* `Shift`, operator norm on all Sobolev shifts;
* `Rough`, defined also testing iterated commutators with vector fields tangent
  to the wall, and with scalar functions;
* `Smooth`, defined using full Sobolev spaces and similarly testing all
  vector fields.

`Rough` is a category-like calculus with two "lanes" — a full Sobolev lane F
and a temporal Sobolev lane T — and operators may go from either lane to either
lane. This is used especially with `Paired`, a device quantifying agreement
of a rough operator with two smooth "continuations" on respective sides of
the wall. See ADS for the ideas.

There are also domains `Full` and `Conorm` of signals with respectively full
or wall-conormal regularity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra

variable {I J : Type}

/-! ## Vector fields and wall tangency -/

section
variable [Period]

/-- The vector field, as a first-order differential operator. -/
def diffOp (v : ESU → V 4) : COp I I :=
  ∑ i : Fin 4, scalarOp (fun p => (v p i : ℂ)) ⊚ frameOp i

theorem diffOp_def (v : ESU → V 4) :
    diffOp (I := I) v = ∑ i : Fin 4, scalarOp (fun p => (v p i : ℂ)) ⊚ frameOp i := rfl

attribute [irreducible] diffOp

/-- The Hermitian momentum operator associated to a vector field. -/
def momOp (v : ESU → V 4) : COp I I :=
  (-Complex.I / 2) • (diffOp v - (diffOp v)†)

/-- The "clock" scalar, oscillating once around the cylinder.
The radius factor keeps commutator estimates informative even for
infinite radius. -/
def clockFn (forward : Bool) (p : ESU) : ℂ :=
  Period.rad * tchar (if forward then 1 else -1) p.1

end

/-- Wall tangency of a vector field (pointwise). -/
def IsTangent (v : ESU → V 4) : Prop :=
  ∀ p : ESU, ESU.z p = 0 →
    ∑ i, v p i * Ederiv i ESU.z p = 0

/-- A fixed finite alphabet generating the module of wall-tangent fields:
time derivative, z times spatial frame derivatives, and
`E_i(z) E_j − E_j(z) E_i`. -/
inductive Omega where
  | time
  | wall (i : Fin 3)
  | cross (i j : Fin 3)
  deriving DecidableEq, Fintype

def omegaV : Omega → ESU → V 4
  | .time => fun _ a => if a = 0 then 1 else 0
  | .wall i => fun p a => if a = i.succ then ESU.z p else 0
  | .cross i j => fun p a =>
    (if a = j.succ then Ederiv i.succ ESU.z p else 0) -
    (if a = i.succ then Ederiv j.succ ESU.z p else 0)

/-- The Hermitian generators testing conormal regularity. -/
def omegaOp [Period] (i : Omega) : COp I I := momOp (omegaV i)

/-- Product of operators, right-associated, outermost first. -/
def wordsOp : List (COp I I) → COp I I
  | [] => 1
  | X :: l => X ⊚ wordsOp l

@[simp] theorem wordsOp_nil : wordsOp (I := I) [] = 1 := rfl
@[simp] theorem wordsOp_cons (X : COp I I) (l) : wordsOp (X :: l) = X ⊚ wordsOp l := rfl

attribute [irreducible] wordsOp

/-! ## Sides -/

/-- True = plus, false = minus. Choice on the wall doesn't affect operator estimates. -/
def onSide (s : Bool) (p : ESU) : Prop := if s then 0 ≤ ESU.z p else ESU.z p < 0

open Classical in
/-- The scalar multiplier by the wall function to a power, cut to one side. -/
def sidePower [Period] (s : Bool) (j : ℕ) : COp I I :=
  scalarOp (fun p => if onSide s p then (ESU.z p : ℂ) ^ j else 0)

/-! ## Lanes -/

set_option backward.isDefEq.respectTransparency.types false in
/-- Which regularity scale: full or temporal. -/
inductive Lane where
  | F
  | T
  deriving DecidableEq, Fintype

def Lane.wt [Period] : Lane → ℝ → Wt (CIdx × I)
  | .F => full
  | .T => temp

@[simp] theorem Lane.wt_F [Period] : F.wt (I := I) = full := rfl
@[simp] theorem Lane.wt_T [Period] : T.wt (I := I) = temp := rfl

variable [HPeriod]

/-- Full regularity, without bounds. -/
def Full (x : Hy (CField I)) : Prop := ∀ s : ℝ, Ev (Fits (full s) x)

/-- Conormal regularity, without bounds. The generators have row-finite
matrices so this tests genuine distributional derivatives. -/
def Conorm (x : Hy (CField I)) : Prop :=
  ∀ l : List Omega, Ev (Fits 1 (wordsOp (l.map omegaOp) x))

def Lane.dom : Lane → Hy (CField I) → Prop
  | .F => Full
  | .T => Conorm

@[simp] theorem Lane.dom_F : F.dom (I := I) = Full := rfl
@[simp] theorem Lane.dom_T : T.dom (I := I) = Conorm := rfl

/-- Conormal regularity, with estimates through k derivatives. -/
structure MotifOver (k : ℕ) (b : Budget) (A : Hy ℝ) (x : Hy (CField I)) : Prop where
  conorm : Conorm x
  bound (l : List Omega) : l.length ≤ k →
    OBall b 1 (wordsOp (l.map omegaOp) x) A

/-- Width control with respect to a family of operators: estimates to
all orders. Generally used on separate regularity classes (`Conorm`,
`Full`) where all operations are well-defined. -/
def Width {α : Type*} (b : Budget) (A : Hy ℝ)
    (D : [UIdx] → α → COp I I) (x : Hy (CField I)) : Prop :=
  ∀ l : List α, OBall b 1 (wordsOp (l.map D) x) A

/-- Estimates with cost A as an operator of order m from lane i to lane j. -/
structure Shift (b : Budget) (A : Hy ℝ) (m : ℝ)
    (i j : Lane) (X : Hy (COp I J)) : Prop where
  bound (s : ℝ) : OMB b (i.wt (s + m)) (j.wt s) X A

/-! ## Derivations -/

/-- Smooth coefficient at cost A: sup estimates to all orders. -/
structure Coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Budget) (A : Hy ℝ) (f : Hy (ESU → E)) : Prop where
  per : Ev (Per f)
  cm (k : ℕ) : Ev (Cm ESU k f)
  bound (l : List (Fin 4)) (p : Hy ESU) : ‖Ederivs l f p‖ ≲[b] A

/-- A test operator (nonstandard). -/
inductive Probe where
  | vector (v : Hy (ESU → V 4))
  | scalar (f : Hy (ESU → ℂ))
  | clock (forward : Bool)

namespace Probe

/-- Gain in symbolic order when testing with this operator. -/
def gain : Probe → ℝ
  | .vector _ => 0
  | .scalar _ | .clock _ => 1

def Valid (tangent : Bool) (b : Budget) : Probe → Prop
  | .vector v => Coeff b 1 v ∧ (tangent → Ev (IsTangent v))
  | .scalar f => Coeff b 1 f
  | .clock _ => True

variable [UIdx]

def op : Probe → COp I I
  | .vector v => momOp v
  | .scalar f => scalarOp f
  | .clock forward => scalarOp (clockFn forward)

/-- Testing by commutator. -/
def ad (g : Probe) (X : COp I J) : COp I J := g.op ⊚ X - X ⊚ g.op

end Probe

section
variable [UIdx]

/-- Iterated commutator, outermost probe first. -/
def adWord : List Probe → COp I J → COp I J
  | [], X => X
  | g :: l, X => g.ad (adWord l X)

@[simp] theorem adWord_nil (X : COp I J) : adWord [] X = X := rfl

@[simp] theorem adWord_cons (g l) (X : COp I J) :
    adWord (g :: l) X = g.ad (adWord l X) := rfl

attribute [irreducible] adWord
end

def gainWord (l : List Probe) : ℝ := (l.map Probe.gain).sum

/-- Beals-type condition with two lanes and two derivative tests.
Use `tangent = false` only on F→F. The commutator condition is
tested also at larger budgets, making the definition monotone. -/
structure Adic (tangent : Bool) (b : Budget) (A : Hy ℝ) (m : ℝ)
    (i j : Lane) (X : Hy (COp I J)) : Prop where
  test {c : Budget} (h : b ≤ c) (l : List Probe)
    (hl : ∀ g ∈ l, Probe.Valid tangent c g) :
    Shift c A (m - gainWord l) i j (adWord l X)

/-- Shift estimates also tested after iterated commutators with momenta
of wall-tangent vector fields, and with scalar multipliers (gaining an
order for each of the latter).

In particular this tests *all* wall-tangent fields with controlled
coefficients. On the temporal lane it could be hard to get estimates
for a general such field just from commutators with a fixed generating
set: one could encounter a term preserving order in temporal derivatives
but composed with an unbounded spatial derivative. -/
def Rough (b : Budget) (A : Hy ℝ) (m : ℝ) (i j : Lane) (X : Hy (COp I J)) : Prop :=
  Adic true b A m i j X

/-- Like `Rough` on the full lane, testing all vector fields. -/
def Smooth (b : Budget) (A : Hy ℝ) (m : ℝ) (X : Hy (COp I J)) : Prop :=
  Adic false b A m .F .F X

/-! ## Paired completions -/

/-- Opposite-side error ideal at order m:

* a rough remainder of order m,
* plus finitely many compositions of rough operators through a wall
  power on the opposite side; these are allowed order m+l if the power
  is l, i.e., each wall factor buys one order.

The idea is to gain from spatial locality on the near side while still
having algebraic closure properties.
-/
inductive OppErr (s : Bool) (b : Budget) (A : Hy ℝ) (m : ℝ)
    (i j : Lane) : Hy (COp I J) → Prop where
  | remainder {X : Hy (COp I J)} (h : Rough b A m i j X) : OppErr s b (@A) m i j X
  | power {K : Type} [Fintype K] {Y : Hy (COp K J)} {Z : Hy (COp I K)}
      {B C : Hy ℝ} {u v : ℝ} (l : ℕ)
      (hy : Rough b B u .T j Y) (hz : Rough b C v i .T Z)
      (hm : u + v ≤ m + l) (hA : B * C ≲[b] A) :
      OppErr s b (@A) m i j (Y ⊚ sidePower (!s) l ⊚ Z)
  | add {X Y : Hy (COp I J)} (h : OppErr s b (@A) m i j X) (g : OppErr s b (@A) m i j Y) :
      OppErr s b (@A) m i j (X + Y)
  | congr {X Y : Hy (COp I J)} (h : OppErr s b (@A) m i j X) (e : Ev (X = Y)) :
      OppErr s b (@A) m i j Y

/-- Rough operator tagged with two smooth completions, matched through k
orders on their respective sides. -/
structure Paired (b : Budget) (A : Hy ℝ) (m : ℝ) (i j : Lane)
    (k : ℕ) (X : Hy (COp I J)) (Y : Hy (Bool → COp I J)) : Prop where
  rough : Rough b A m i j X
  rough_side (s) : Rough b A m i j (Y s)
  smooth (s) : Smooth b A m (Y s)
  opposite (s) : OppErr s b A (m - k) i j (X - Y s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
