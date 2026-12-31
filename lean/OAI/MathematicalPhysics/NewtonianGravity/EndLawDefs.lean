module

public import OAI.MathematicalPhysics.NewtonianGravity.Level
public import Mathlib.Basic.Real.Sign
public import OAI.MathematicalPhysics.NewtonianGravity.MainDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Recedes
public import OAI.MathematicalPhysics.NewtonianGravity.Four.Experiment
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Basic

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

variable {N d : ℕ}

namespace Level

/-- Positive scale normalizing energy to its sign. -/
def energyFactor (E : ℝ) := if E = 0 then 1 else √|E|

/-- Last coordinate vector: +1 in the plane, e₃ in space. -/
def north (d : ℕ) : Biv d :=
  WithLp.toLp _ fun i => if i.val + 1 = bivDim d then 1 else 0

/-- Normalized level of centered data. -/
def normal : Level d → Level d
  | .energy E => .energy (Real.sign E)
  | .joint E J =>
    if ‖J‖ = 0 then .joint (Real.sign E) 0
    else .joint (E * ‖J‖ ^ 2) (north d)
  | _ => .centered

/-- Similarity factor; length multiplies by its square and time by its cube. -/
def factor : Level d → ℝ
  | .energy E => energyFactor E
  | .joint E J => if ‖J‖ = 0 then energyFactor E else ‖J‖⁻¹
  | _ => 1

/-- Alternate level for testing positivity of invariant events.
On lab energy/joint levels, drop the angular constraint and normalize the energy. -/
def alt : Level d → Level d
  | .lab => .lab
  | .labEnergy E | .labJoint E _ => .labEnergy (Real.sign E)
  | .centered => .centered
  | .energy E => (.energy E : Level d).normal
  | .joint E J => (.joint E J : Level d).normal

end Level

namespace Four

/-- Choice of axes for normalized launches. Only for prescribed centered
energy or centered joints is there a change of frame; reflections allowed.
`R` is required to send the scaled centered level to `l.normal`. -/
structure Normalization (l : Level d) where
  R : V d ≃ₗᵢ[ℝ] V d
  axes : l.isLab ∨ l = .centered → R = 1
  level : ¬ l.isLab → (l.scale l.factor).rotate R.toContinuousLinearEquiv.toContinuousLinearMap =
    l.normal

/-- The centered and normalized state. On any `l`, this state and its own
lifetimes encode what is meant by normalized coordinates and clock. -/
def Normalization.state {l : Level d} (A : Normalization l) (m : Mass (Fin N))
    (x : Phase (Fin N) d) : Phase (Fin N) d :=
  rotatePhase A.R.toContinuousLinearEquiv.toContinuousLinearMap
    (similarity l.factor (m.centralPhase x))

/-- Flatten positions (or velocities). -/
def flattenConfig (q : Config (Fin N) d) (k : Fin (N*d)) : ℝ :=
  let idx := finProdFinEquiv.symm k
  q idx.1 idx.2

/-- The launch oracle consisting of `B` and the specified positions
and velocities. We reuse the tuple encoding of the mass oracle:
binary codes via `realCode` (integer part and fractional bits, using
terminating expansions at dyadics).

In the lifetime results these positions and velocities are centered,
and, on a prescribed centered level, in normalized units/axes; we
also consider the **full lab launch** in unrestricted phase space. -/
def launchOracle (B : Oracle) (z : Phase (Fin N) d) : Oracle :=
  ojoin B (ojoin
    (massOracle (flattenConfig z.1))
    (massOracle (flattenConfig z.2)))

/-- Solovay reducibility relative to `o`. We ask for a rational-to-rational
procedure with a promise on its input (no requirement that it diverge
on other inputs). As usual the constant can be rounded to a natural. -/
def SolLE (o : Oracle) (a b : ℝ) : Prop :=
  ∃ (K : ℕ) (f : {q : ℚ // q < b} → ℚ), Comp o f ∧
    ∀ q, (f q : ℝ) < a ∧ a - f q ≤ K * (b - q.val)

/-- Solovay equivalence relative to `o`. -/
def Sol (o : Oracle) (a b : ℝ) : Prop := SolLE o a b ∧ SolLE o b a

/-- Membership oracle for a set of naturals. -/
def bits (s : ℕ → Prop) : Oracle := fun n => (ans (s n)).toNat

/-- `o ⊕ A` and `o ⊕ C` are Turing equivalent. -/
def SameDegree (o A C : Oracle) : Prop :=
  Comp (ojoin o A) C ∧ Comp (ojoin o C) A

/-- Degree prescription, typically for a lifetime `t`. -/
def Deg (o : Oracle) (t : ℝ) (C : Oracle) : Prop :=
  SameDegree o (realCode t) C

/-- `C` has c.e. degree over `o`. -/
def Ce (o C : Oracle) : Prop :=
  ∃ s : ℕ → Prop, Comp o s ∧ SameDegree o (bits s) C

open Filter Set MeasureTheory

/-- Digits separated from cuts as in (11.4). -/
def SpacedBits (x : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ i : ℤ,
    ((2:ℝ)^(2*k))⁻¹ ≤ |x - i / (2:ℝ)^k|

/-- With input `z = Z+2`, can produce `u` by rational affine operations before/after
passing to one stream of bits. For one stream the separation condition can be
dropped (taking the binary fraction doesn't change `x ∈ (0,1)`). -/
def FromJoint (z u : ℝ) : Prop :=
  ∃ (a b : ℚ) (x : ℝ), x = a * (z - 2) + b ∧ x ∈ Ioo (0:ℝ) 1 ∧
    ∃ (m h : ℕ), h < m ∧ (m = 1 ∨ SpacedBits x) ∧
      ∃ (c d : ℚ), u = c * fraction (fun k => binary x (m*k+h)) + d

/-- `FromJoint` on a prescribed centered joint. -/
def Conserved (l : Level d) (u : ℝ) : Prop :=
  ∃ E J, l = .joint E J ∧ FromJoint (centeredInput E J) u

/-!
## End types

Whose lower and upper powers are studied in Paper IV.
`Kind.interior` is the strict interior from the table "ranges" in §1
(reusing the Paper I definitions).
-/

inductive Kind
  | expl
  | super
  deriving DecidableEq

namespace Kind

/-- Strict finite interior. -/
def interior : Kind → ℕ → ℕ → Set ℝ
  | .expl => One.explInterior
  | .super => One.superInterior

/-- Elementary lower bound on powers. -/
def floor : Kind → ℝ
  | .expl => 0
  | .super => 1

/-- Jump offset. -/
def kappa : Kind → ℕ
  | .expl => 2
  | .super => 1

variable {k : Kind}

lemma floor_nonneg (k : Kind) : 0 ≤ k.floor := by
  cases k with
  | expl => exact le_rfl
  | super => exact zero_le_one

lemma interior_isOpen : IsOpen (k.interior N d) := by
  cases k <;> dsimp only [interior, One.explInterior, One.superInterior] <;> split_ifs <;>
    first | exact isOpen_Ioo | exact isOpen_Ioi | exact isOpen_empty

lemma interior_ordConnected : (k.interior N d).OrdConnected := by
  cases k <;> dsimp only [interior, One.explInterior, One.superInterior] <;> split_ifs <;>
    first | exact ordConnected_Ioo | exact ordConnected_Ioi | exact ordConnected_empty

lemma floor_lt {x : ℝ} (hx : x ∈ k.interior N d) : k.floor < x := by
  cases k <;> dsimp only [interior, One.explInterior, One.superInterior] at hx <;>
    split_ifs at hx
  · exact hx.elim
  · exact lt_trans (show (0:ℝ) < 3 by norm_num) hx
  · exact hx
  · exact hx.elim
  · exact hx.1
  · exact hx

lemma interior_pos {x : ℝ} (hx : x ∈ k.interior N d) : 0 < x :=
  k.floor_nonneg.trans_lt (floor_lt hx)

/-- Actual anomalous end of type `k`. -/
def Has (k : Kind) (m : Mass (Fin N)) (s : Side) (x : Phase (Fin N) d) : Prop :=
  match k with
  | .super => m.Super s x
  | .expl => m.Explosive s x

section
variable {m : Mass (Fin N)} {s : Side} {x : Phase (Fin N) d}

lemma Has.ordinary (h : k.Has m s x) : x ∈ ordinary := by
  cases k <;> exact h.1

lemma Has.anomalous (h : k.Has m s x) : m.Anomalous s x := by
  cases k
  · exact .inr h
  · exact .inl h

lemma measurableSet_has (k : Kind) :
    MeasurableSet {x : Phase (Fin N) d | k.Has m s x} := by
  cases k
  · exact m.measurableSet_explosive s
  · exact m.measurableSet_super s

end

def Powers (k : Kind) (u v : EReal)
    (m : Mass (Fin N)) (s : Side) (x : Phase (Fin N) d) : Prop :=
  k.Has m s x ∧ m.lowerPower s x = u ∧ m.upperPower s x = v

def Allowed (k : Kind) (N d : ℕ) (u : EReal) : Prop :=
  (∃ x ∈ k.interior N d, u = x) ∨ (6 ≤ N ∧ u = ⊤)

def Range (k : Kind) (N d : ℕ) (u v : EReal) : Prop :=
  k.Allowed N d u ∧ k.Allowed N d v ∧ u ≤ v

/-- The §10 cut conditions. `Comp o (lower u)` means lower semicomputable in `o`,
and likewise for upper. -/
def PowerCuts (k : Kind) (B : Oracle) (u v : EReal) : Prop :=
  (u ≠ ⊤ → Comp (if k = .expl ∧ v = ⊤ then jump (jump B) else jump B) (lower u)) ∧
  (v ≠ ⊤ → Comp (jump B) (upper v))

/-- Slope for given interior power (as in Paper I). -/
def gammaSlope : Kind → ℝ → ℝ
  | .super => fun x => -(1 / (3 * x - 2))
  | .expl => fun x => 1 / (3 * x + 2)

end Kind

/-! ## Lifetime degree criterion -/

/-- The §12 conditions for lifetime degree `C` with prescribed powers. -/
def DegreeCuts (B C : Oracle) (u v : EReal) : Prop :=
  if v = ⊤ then
    Ce B C ∧ (u ≠ ⊤ → Comp (jump (ojoin B C)) (lower u))
  else
    Comp B C ∧ Kind.expl.PowerCuts B u v

/-- Launch oracle in normalized coordinates (`X` in the text). -/
def Normalization.X {l : Level d} (A : Normalization l) (m : Mass (Fin N))
    (x : Phase (Fin N) d) : Oracle :=
  launchOracle (volumeOracle m l) (A.state m x)

/-- Lifetime in normalized units, for a finite end. -/
def Normalization.T {l : Level d} (A : Normalization l) (m : Mass (Fin N))
    (s : Side) (x : Phase (Fin N) d) : ℝ :=
  ((m.vf d).life s (A.state m x)).toReal

/-! ## Goal laws -/

inductive GoalLaw
  | normal
  | powers (k : Kind) (u v : EReal)
  | comparable (k : Kind) (γ : ℝ)
  | exp
  | sol (α : ℝ)
  | degree (u v : EReal) (C : Oracle)

namespace GoalLaw

def Feasible (p : GoalLaw) (m : Mass (Fin N)) (l : Level d) : Prop :=
  let B := volumeOracle m l
  match p with
  | .normal => True
  | .powers k u v => k.Range N d u v ∧ k.PowerCuts B u v
  | .comparable k γ => γ ∈ k.interior N d ∧
      (One.Light γ ∨ Conserved l γ ∨ Conserved l (k.gammaSlope γ))
  | .exp => 6 ≤ N
  | .sol α => 6 ≤ N ∧ Comp B (lower α)
  | .degree u v C => 6 ≤ N ∧ Kind.expl.Range N d u v ∧ DegreeCuts B C u v

def Wants (p : GoalLaw) (m : Mass (Fin N)) (s : Side) (x : Phase (Fin N) d)
    (X : Oracle) (T : ℝ) : Prop :=
  match p with
  | .normal => m.Normal s x
  | .powers k u v => k.Powers u v m s x
  | .comparable k γ => k.Has m s x ∧ (One.Law.finite γ γ).Holds m s x
  | .exp => m.Super s x ∧ One.Law.exp.Holds m s x
  | .sol α => Kind.expl.Powers ⊤ ⊤ m s x ∧ Sol X T α
  | .degree u v C => Kind.expl.Powers u v m s x ∧ Deg X T C

/-- Note two scales: physical for dynamics, normalized units and axes for
computational observations (`A`). -/
def Holds (p : GoalLaw) (m : Mass (Fin N)) {l : Level d}
    (A : Normalization l) (s : Side) (x : Phase (Fin N) d) : Prop :=
  p.Wants m s x (A.X m x) (A.T m s x)

end GoalLaw

/-- Necessity in §§10,12. -/
structure Necessity (m : Mass (Fin N)) (l : Level d) (A : Normalization l) : Prop where
  powers {k : Kind} {u v s} :
    0 < m.vol l {x | k.Powers u v m s x} → k.PowerCuts (volumeOracle m l) u v
  sol {α : ℝ} {s} :
    0 < m.vol l {x | m.Explosive s x ∧ Sol (A.X m x) (A.T m s x) α} →
      Comp (volumeOracle m l) (lower α)
  degree {u v C s} :
    0 < m.vol l {x | (GoalLaw.degree u v C).Holds m A s x} →
      DegreeCuts (volumeOracle m l) C u v

/-- Attaining prescription, window, line. The window is for the physical
lifetime; only applied to finite lifetimes. -/
def Attains (p : GoalLaw) (W : Set ℝ) (m : Mass (Fin N)) {l : Level d}
    (A : Normalization l) (s : Side) (x : Phase (Fin N) d) : Prop :=
  p.Holds m A s x ∧
  ((m.vf d).life s x ≠ ⊤ → ((m.vf d).life s x).toReal ∈ W) ∧
  (p ≠ .normal → m.HasLine s x)

structure FeasibilityAt (m : Mass (Fin N)) (l : Level d) (A : Normalization l) : Prop
    extends Necessity m l A where
  measurable (p : GoalLaw) (s : Side) : MeasurableSet {x | p.Holds m A s x}
  measurable_attains (p : GoalLaw) (s : Side) {W : Set ℝ} (h : MeasurableSet W) :
    MeasurableSet {x | Attains p W m A s x}
  sufficient (p : Side → GoalLaw) (W : Side → Set ℝ)
    (hp : ∀ s, (p s).Feasible m l)
    (hw : ∀ s, W s ⊆ Ioi 0 ∧ MeasurableSet (W s) ∧ 0 < volume (W s)) :
    m.vol l {x | ∀ s, Attains (p s) (W s) m A s x} = ⊤

/-- The theorem uses at least five bodies, with the extra restrictions
for some laws (see `GoalLaw.Feasible`). -/
def Feasibility : Prop :=
  ∀ {N d : ℕ} {m : Mass (Fin N)} (_ : Setup m d) (_ : 5 ≤ N)
    (l : Level d) (A : Normalization l), FeasibilityAt m l A

end Four
end OAI.MathematicalPhysics.NewtonianGravity
