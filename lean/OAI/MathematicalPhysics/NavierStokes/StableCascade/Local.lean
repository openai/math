module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Wire
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Site
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Topology.MetricSpace.Ultra.Basic


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade

/-! ## Single-scale requirements (the actual slots) -/

/-- w + 1 interfaces; nodes 0 through m. All port inputs and outputs relative
to reference, as in GP (so prehistory uses zeros). Player disturbances, measurements, etc.
are represented by arbitrary controls. Node messages in L (regular),
O (singular), D (rate); packet in B. -/
structure SlotShape (w m : ℕ) (C : Type) where
  L : Fin (m + 1) → Type
  O : Fin (m + 1) → Type
  D : Fin (m + 1) → Type
  B : Type
  [normL : ∀ i, SeminormedAddCommGroup (L i)]
  [spaceL : ∀ i, NormedSpace ℝ (L i)]
  [normO : ∀ i, SeminormedAddCommGroup (O i)]
  [spaceO : ∀ i, NormedSpace ℝ (O i)]
  [normD : ∀ i, SeminormedAddCommGroup (D i)]
  [spaceD : ∀ i, NormedSpace ℝ (D i)]
  [normB : SeminormedAddCommGroup B]
  [spaceB : NormedSpace ℝ B]
  blank : C

namespace SlotShape

/-! Message coordinates and timestamps. -/

/-- Which message? Interface (younger age) and node. -/
inductive Label (w m : ℕ)
  | packet
  | rate (a : Fin (w + 1)) (i : Fin (m + 1))
  | reg  (a : Fin (w + 1)) (i : Fin (m + 1))
  | sing (a : Fin (w + 1)) (i : Fin (m + 1))
  deriving Fintype

variable {w m : ℕ}

/-- Age of sender; packet at start of age one (thus due based on age zero). -/
def Label.src : Label w m → Fin (w + 1 + 1)
  | .packet => 1
  | .rate a _ | .sing a _ => a.castSucc
  | .reg a _ => a.succ

/-- Age of receiver. -/
def Label.dst : Label w m → Fin (w + 1 + 1)
  | .packet => 0
  | .rate a _ | .sing a _ => a.succ
  | .reg a _ => a.castSucc

/-- Sweep order in one year. First packet. Then node by node:
rate up (young sender first), regular down, singular up, then controls.
The message stamp is common to sender and receiver. -/
abbrev Stamp := ℕ ×ₗ ℕ ×ₗ ℕ

abbrev mark (i p q : ℕ) : Stamp := toLex (i, toLex (p, q))
abbrev issueAt := mark 0 0 0
abbrev rateAt (a i : ℕ) := mark i 1 a
abbrev regAt (w a i : ℕ) := mark i 2 (w + 1 - a)
abbrev singAt (a i : ℕ) := mark i 3 a
abbrev ctrlAt (i : ℕ) := mark i 4 0

/-- In the formulas above, `a` is age of sender. -/
def Label.at : Label w m → Stamp
  | .packet => issueAt
  | .rate a i => rateAt a i
  | .reg a i => regAt w (a.val + 1) i
  | .sing a i => singAt a i

abbrev moment (a : ℕ) (r : Stamp) : ℕ ×ₗ Stamp := toLex (a, r)

attribute [instance] normL normO normD normB spaceL spaceO spaceD spaceB

variable {C : Type} (s : SlotShape w m C)

abbrev Z := ZPort w (∀ i, s.L i) (∀ i, s.O i × s.D i) s.B

/-- Slot input (controls indexed age, then node), or epoch record
(controls indexed node, then age). -/
abbrev Row := s.Z × (ℕ → ℕ → C)

def padded : s.Row := (0, fun _ _ => s.blank)

def Fiber : Label w m → Type
  | .packet => s.B
  | .rate _ i => s.D i
  | .reg _ i => s.L i
  | .sing _ i => s.O i

def read : (l : Label w m) → s.Z → s.Fiber l
  | .packet, z => z.b
  | .rate a i, z => (z.j a i).2
  | .reg a i, z => z.k a i
  | .sing a i, z => (z.j a i).1

/-- Slot inputs agree strictly before a given age and stamp. -/
structure Agree (a : ℕ) (r : Stamp) (x y : s.Row) : Prop where
  msg (l : Label w m) : moment l.dst l.at < moment a r → s.read l x.1 = s.read l y.1
  ctrl (b i : ℕ) : moment b (ctrlAt i) < moment a r → x.2 b i = y.2 b i

variable {s}

lemma Agree.mono {x y : s.Row} {a b r t} (h : s.Agree a r x y)
    (le : moment b t ≤ moment a r) : s.Agree b t x y :=
  ⟨fun l h' => h.msg l (h'.trans_le le), fun c i h' => h.ctrl c i (h'.trans_le le)⟩

end SlotShape

/-- The single-slot machine. -/
structure RawSlot (w m : ℕ) (C : Type) extends SlotShape w m C where
  supply : toSlotShape.Row → toSlotShape.Z

namespace RawSlot

open SlotShape

variable {w m : ℕ} {C : Type} (s : RawSlot w m C)

/-- Can supply each message based on earlier inputs only.
E.g., regular is sent knowing incoming rate and regular (if applicable)
but not depending on incoming singular at that node. -/
def Causal : Prop :=
  ∀ l x y, s.Agree (Label.src l) l.at x y → s.read l (s.supply x) = s.read l (s.supply y)

/-- Start of the real experiment is at age a; earlier years are padded.
If starting at birth, the packet is the issue of a padded slot, *not*
necessarily zero (one can allow small defects). -/
def Launch (x : s.Row) (a : ℕ) : Prop :=
  if a = 0 then x.1.b = (s.supply s.padded).b
  else s.Agree a issueAt x s.padded

/-- Physical checks for one slot.
`d x a i` is its display given input row x, at age a and node i;
required to depend only on the inputs through that node (not its control).
This last causality must hold globally, not just at the input radius. -/
structure Legal (p : GeoBudget) (ρ : ℝ) (d : s.Row → ℕ → ℕ → Site C) : Prop where
  width : p.w = w
  mesh : p.K = m
  causal (x y : s.Row) : ∀ a ≤ w + 1, ∀ i ≤ m,
    s.Agree a (ctrlAt i) x y → d x a i = d y a i
  year (x : s.Row) : ‖x.1‖ ≤ ρ → ∀ a ≤ w + 1, Year p a (d x a) (x.2 a)
  survives (x : s.Row) : ‖x.1‖ ≤ ρ → ∀ a < w + 1,
    (d x a m).Survives (d x (a + 1) 0)
  preload (x : s.Row) : ‖x.1‖ ≤ ρ → ∀ a ≤ w + 1,
    s.Launch x a → (d x a 0).Preloaded p
  adjacent (x y : s.Row) : ‖x.1‖ ≤ ρ → ‖y.1‖ ≤ ρ →
    ∀ (a : Fin (w + 1)) (i : Fin (m + 1)),
      y.1.k a i = (s.supply x).k a i → x.1.j a i = (s.supply y).j a i →
        Site.Adjacent p (d x (a.val + 1) i.val) (d y a.val i.val)
  issues (x y : s.Row) : ‖x.1‖ ≤ ρ → ‖y.1‖ ≤ ρ →
    y.1.b = (s.supply x).b → (d x 0 m).Issues (d y 0 0)

end RawSlot

/-! ## Asymptotic stability tests -/

open Analysis.AsymptoticField
open Real (exp)

/-- Family indexed by the scale; fixed age window. -/
structure SlotFamily (w : ℕ) where
  m : ℕ → ℕ
  C : ℕ → Type
  slot (i : ℕ) : RawSlot w (m i) (C i)

namespace SlotFamily

abbrev Ports {w : ℕ} (F : SlotFamily w) := ∀ i, (F.slot i).Z

variable [Scale] {w : ℕ} {K J B : Type}
  [NormedAddCommGroup K] [NormedAddCommGroup J] [NormedAddCommGroup B]

/-- Encoding ports in the model alphabets with Col sizes. Isometric,
not necessarily surjective. Compatible with port assembly operations. -/
structure Encoding (F : SlotFamily w) (seen : F.Ports → ZPort w K J B → Prop) : Prop where
  ball {x : F.Ports} {a} : (Ev i, ‖x i‖ ≤ scalePower a i) → ∃ X, seen x X ∧ ‖X‖ ≤ exp a
  zero : seen (fun _ => 0) 0
  iso {x y X Y} : seen x X → seen y Y → ∀ a,
    ‖X - Y‖ ≤ exp a ↔ (fun i => x i - y i) ≼ scalePower a
  take (a : Fin (w + 1 + 1)) {x : Fin (w + 1 + 1) → F.Ports} {X : Fin (w + 1 + 1) → ZPort w K J B} :
    (∀ b, seen (x b) (X b)) →
    seen (fun i => ZPort.take a (fun b => x b i)) (ZPort.take a X)
  give {x : Fin (w + 1 + 1) → F.Ports} {X : Fin (w + 1 + 1) → ZPort w K J B} :
    (∀ b, seen (x b) (X b)) →
    seen (fun i => ZPort.give (fun b => x b i)) (ZPort.give X)

/-- `S`: model linearization of single-slot supplies. Needs stability
once assembled. Taylor accuracy tested directly on player inputs,
at the port radius (negative power, exponent `-r`). -/
structure Calibration (F : SlotFamily w) (seen : F.Ports → ZPort w K J B → Prop)
    (S : ZPort w K J B → ZPort w K J B) (r : ℝ) : Prop where
  encoding : Encoding F seen
  pos : 0 < r
  zero : S 0 = 0
  coercive : ZPort.Coercive S (exp (r / 20))
  taylor : ∀ x : ∀ i, (F.slot i).Row, (Ev i, ‖(x i).1‖ ≤ scalePower (-r) i) →
    ∀ X, seen (fun i => (x i).1) X →
      ∃ Y, seen (fun i => (F.slot i).supply (x i)) Y ∧ ‖Y - S X‖ ≤ exp (-8 * r / 5)

end SlotFamily

/-- Synthesis payload. `N` is an outer budget depending on the
number of derivatives in the tests; we ask for some choice of
orders, parameters and programs accommodating it. -/
def SoloSlot (N : ℕ → ℕ) : Prop :=
  ∃ (_ : Scale) (w : ℕ) (K J B : Type)
    (_ : NormedAddCommGroup K) (_ : NormedAddCommGroup J) (_ : NormedAddCommGroup B)
    (_ : IsUltrametricDist (ZPort w K J B))
    (F : SlotFamily w) (seen : F.Ports → ZPort w K J B → Prop)
    (S : ZPort w K J B → ZPort w K J B) (r : ℝ),
    F.Calibration seen S r ∧
    Ev i, (F.slot i).Causal ∧ ∃ (p : GeoBudget) (_ : p.P ^ N p.k ≤ p.J),
      ∃ d, (F.slot i).Legal p (scalePower (-r) i) d

/-- For budgets in range of our exponents, achieve the synthesis criterion. -/
class Success [p : Params] : Prop where
  solo (N : ℕ → ℕ) : N (PhysicalCascade.m + 8) ≤ p.K 950 → SoloSlot N

/-! ## Recursion common to nested sweeps -/

/-- Fill rows consulting strictly earlier rows (and using blanks otherwise).

Used for player-internal solves, constructing paths on ports, and
feedback controls for a whole play. -/
theorem exists_fill {ι X : Type} {r : ι → ι → Prop} [DecidableRel r]
    (wf : WellFounded r) (blank : X) (g : (ι → X) → ι → X) :
    ∃ f : ι → X, ∀ i, f i = g (fun j => if r j i then f j else blank) i := by
  refine ⟨wf.fix fun i prev => g (fun j => if h : r j i then prev j h else blank) i, fun i => ?_⟩
  rw [WellFounded.fix_eq]
  rfl

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
