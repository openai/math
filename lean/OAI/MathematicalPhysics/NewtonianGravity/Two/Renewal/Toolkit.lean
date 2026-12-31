module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal.Perm
public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickBasic
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Hamilton
import Mathlib.Tactic.DeriveFintype

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal

/-! ## Fields and variations -/

section Read
variable {E F : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def euler (x : E) : E := (1 / 2 : ℝ) • x

/-- Reading a vector field through a placement. Intended where the inverse
is differentiable. -/
def readField (f : E ≃ F) : (F → F) →ₗ[ℝ] E → E where
  toFun p x := fderiv ℝ (⇑f.symm) (f x) (p (f x))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

theorem readField_apply (f : E ≃ F) (p : F → F) (x : E) :
    readField f p x = fderiv ℝ (⇑f.symm) (f x) (p (f x)) := rfl
end Read

variable {d : ℕ}

/-- Ratio based on the two-form, not length (e.g., a scale-`r` map has ratio `r²`). -/
abbrev Ratio (f : PC d ≃ PC d) (a : ℝ) := IsChart (std d) (std d) f a

/-- Packet placements. Only their jets matter in cancellation; having the charts
as actual words is convenient in realizing them. -/
structure Layout (d : ℕ) where
  n : ℕ
  h : Fin n → Word d
  distinct : Function.Injective (fun b => (h b).act 0)

/-- A signed unit of elementary work **in chamber units**.
We use a fixed dyadic step instead of one shrinking with the radix. This is viable
because the generators at this step can synthesize arbitrarily fine dyadic motions
with controlled prefixes. -/
@[ext]
structure Tick (d : ℕ) where
  gen : Gen d
  sign : Bool
deriving DecidableEq, Fintype

namespace Tick

def time (x : Tick d) : ℝ := if x.sign then 1/4 else -(1/4)

def step (x : Tick d) : Gen d × ℝ := (x.gen, x.time)

def equiv (x : Tick d) : PC d ≃ PC d := Word.equiv [x.step]

theorem equiv_apply (x : Tick d) (z : PC d) :
    x.equiv z = x.gen.step x.time z := rfl

theorem run_eq_word (l : List (Tick d)) :
    run equiv l = Word.equiv (l.map step) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, run_cons, ih]; exact Equiv.ext (fun _ => rfl)

/-- Positive quarter translation in a position coordinate. -/
def Q (i : Fin d) : Tick d := ⟨.p i, true⟩

/-- Positive quarter translation in a momentum coordinate. -/
def P (i : Fin d) : Tick d := ⟨.q i, false⟩

theorem Q_apply (i : Fin d) (z : PC d) : (Q i).equiv z = z + (1/4 : ℝ) • eQ i := rfl

theorem P_apply (i : Fin d) (z : PC d) : (P i).equiv z = z + (1/4 : ℝ) • eP i := by
  change z + (-(1/4) : ℝ) • (-eP i) = _
  rw [neg_smul_neg]

/-- Right variation of a tick path, linear in the tuple of error fields. -/
def variation : List (Tick d) → (Tick d → PC d → PC d) →ₗ[ℝ] PC d → PC d
  | [] => 0
  | x :: l => LinearMap.proj x + (readField x.equiv).comp (variation l)

@[simp] theorem variation_nil (F : Tick d → PC d → PC d) : variation [] F = 0 := rfl

@[simp] theorem variation_cons (x : Tick d) (l : List (Tick d)) (F : Tick d → PC d → PC d) :
    variation (x :: l) F = F x + readField x.equiv (variation l F) := rfl

end Tick

/-! ## Laws -/

open Symp Filter

local notation "Placement" => PC d ≃ PC d
local notation "VF" => PC d → PC d

/-- The polynomial sample of a right variation at a site. -/
structure Sample (k : ℕ) (Y : VF) (z : PC d) : Prop where
  poly : IsPoly k Y
  ham : IsHam (std d) Y
  small : CBound k Y z 1

/-- Chart with ratio bounded from below. -/
def AtLeast (M : ℝ) (f : Placement) : Prop :=
  ∃ a, Ratio f a ∧ (M ^ 2)⁻¹ ≤ a

/-! ## The packet law -/

/-- Ideal placement for a role, in data units. -/
def Layout.model (l : Layout d) (N : ℝ) (b : Fin l.n) (z : PC d) : PC d :=
  (N ^ 4) • (l.h b).act ((N ^ 4)⁻¹ • z)

def Layout.Close (l : Layout d) (k : ℕ) (N δ : ℝ) (frame : Placement)
    (b : Fin l.n) (f : Placement) (x : PC d) : Prop :=
  CBound (k + 1) (fun z => f z - l.model N b (frame z)) x δ

/-- Shrinking affine placement of a packet. -/
structure Shrunk (N M R : ℝ) (A : Placement) : Prop where
  chart : AtLeast M A
  center : ‖A 0‖ ≤ R
  affine : ∃ L : PC d →L[ℝ] PC d, ‖L‖ ≤ (N ^ 7)⁻¹ ∧ ∀ z, A z = A 0 + L z

/-- The packet estimate for a field `Y` with scale rate `χ`. After a common
affine transport, the readings through the packet's roles sum to just the scale
contributions (in jets, within tolerance). For Hamiltonian fields, use `χ = 0`.

`frame` allows evaluating e.g. at the output data of a transfer rather than the input. -/
def PacketLaw (k : ℕ) (N M R δ ε : ℝ) (L : Bool → Layout d) (Y : VF) (χ : ℝ) : Prop :=
  ∀ (p : Bool) {x : PC d} {frame : Placement}, Ratio frame 1 → CBound (k + 1) frame x R →
  ∀ (f : Fin (L p).n → Placement), (∀ b, Ratio (f b) 1) →
    (∀ b, (L p).Close k N δ frame b (f b) x) →
    ∀ {A}, Shrunk N M R A →
    CBound k (∑ b, (readField ((f b).trans A) Y - χ • readField frame euler)) x ε

/-! ## The exposure law -/

def Virtual (bits : ℕ) (a : Gen d × ℝ) : Prop :=
  |a.2| ≤ 1 ∧ DyadAt bits a.2

/-- The reading before a constituent of a tick:
a placement from chamber input of the tick to parent units.
`z` is the common sampling site for this constituent, across the uses to compare. -/
structure Constituent (N M : ℝ) (C : Placement) (z : PC d) : Prop where
  poly : IsPoly 2 C
  chart : AtLeast M C
  small : CBound 2 (fun v => C v - z) 0 (N ^ 3)⁻¹

/-- Chamber-unit tick errors assembled from constituent readings. -/
def HasSource (k : ℕ) (N M R : ℝ) (F : Tick d → VF) : Prop :=
  ∀ t, ∃ l : List (VF), (l.length : ℝ) ≤ M ∧ F t = l.sum ∧
    ∀ u ∈ l, ∃ z C p, ‖z‖ ≤ R ∧ Constituent N M C z ∧ Sample k p z ∧ u = readField C p

/-- Nominal path through a chamber, with small arguments at virtual step boundaries.
`ψ` sends data (in the original frame) to chamber units at the start. -/
structure Exposed (k bits : ℕ) (N : ℝ) (w : Word d) (ψ : Placement) (x : PC d) : Prop where
  virtual : ∀ a ∈ w, Virtual bits a
  small (v : Word d) : v <+: w → CBound (k + 1) (ψ.trans v.equiv) x N⁻¹

/-- Properties of the two layouts and virtual-step compiler.
`δ` is allowed inaccuracy in packet placement, `ε` is cancellation tolerance. -/
structure Encodes (k bits : ℕ) (N M R δ ε : ℝ) (i : Fin d)
    (L : Bool → Layout d) (compile : Gen d × ℝ → List (Tick d)) : Prop where
  short {a} : Virtual bits a → ((compile a).length : ℝ) ≤ N
  endpoint {w : Word d} :
    (∀ a ∈ w, Virtual bits a) → run Tick.equiv (w.flatMap compile) = w.equiv
  /-- At intermediate positions during the compiled path we only bound by `N`, not
  by its reciprocal. Even so the constituent readings are in very small neighborhoods. -/
  excursion {w ψ x} : Exposed k bits N w ψ x →
    ∀ {l}, l <+: w.flatMap compile →
    CBound (k + 1) (ψ.trans (run Tick.equiv l)) x N ∧
    ∀ {C z}, Constituent N M C z →
      CBound (k + 1) (fun v => C (run Tick.equiv l (ψ v)) - z) x (N ^ 2)⁻¹
  packet {Y z} : Sample k Y z → ‖z‖ ≤ R →
    PacketLaw k N M R δ ε L Y 0
  /-- The chamber response to a fixed tuple of tick errors `F`, on **any**
  exposed path, is (up to tolerance) an endpoint difference: read Y at the final
  and initial placements, and subtract. -/
  exposure {F} : HasSource k N M R F →
    ∃ (Y : VF) (χ : ℝ),
      PacketLaw k N M R δ ε L Y χ ∧
      (∀ u v, F (Tick.Q i) = (fun _ => u) → F (Tick.P i) = (fun _ => v) →
        χ = 4 * (u.1 i + v.2 i)) ∧
      ∀ {w ψ x}, Exposed k bits N w ψ x → AtLeast M ψ → (w.length : ℝ) ≤ M →
        CBound k (readField ψ (Tick.variation (w.flatMap compile) F) -
          (readField (ψ.trans w.equiv) Y - readField ψ Y)) x ε

/-- Packet cancellation and compensated steps at large dyadic scales.
`N` grows more slowly than the radix `M`; here extraneous scale requirements
are left to the implementation. -/
def Toolkit : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → ∀ (k D C : ℕ), 1 ≤ C → ∀ i : Fin d,
  ∃ L : Bool → Layout d, 2 ≤ (L false).n ∧ (L true).n = (L false).n + 1 ∧
    ∀ R : ℝ, 1 ≤ R → ∀ᶠ n : ℕ in atTop,
      let N : ℝ := ((16 ^ n : ℕ) : ℝ)
      let M := N ^ (3 * C)
      ∃ compile, Encodes k (n ^ 2) N M R (M ^ (D + 30))⁻¹ (M ^ D)⁻¹ i L compile

end OAI.MathematicalPhysics.NewtonianGravity.Two.Renewal
