module

public import Mathlib.Data.ZMod.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Tests

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

/-- Coefficients of the cycle. -/
structure Dyn (n : ℕ) where
  A : ZMod n → ℝ
  t : ZMod n → ℝ
  c : ℝ
  b : ℝ

def diag (x : ℝ) : Q := WithLp.toLp 2 (fun _ => x)

def sqs (x : Q) : Q := WithLp.toLp 2 (fun i => x i ^ 2)

theorem ext₂ {x y : Q} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y :=
  PiLp.ext (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩)

@[simp] theorem diag_apply (x : ℝ) (i : Fin 2) : diag x i = x := rfl

@[simp] theorem sqs_apply (x : Q) (i : Fin 2) : sqs x i = x i ^ 2 := rfl

/-- Interchange of the two positions. -/
def swap : Q ≃ Q where
  toFun x := !₂[x 1, x 0]
  invFun x := !₂[x 1, x 0]
  left_inv _ := ext₂ rfl rfl
  right_inv _ := ext₂ rfl rfl

@[simp] theorem swap_zero_idx (x : Q) : swap x 0 = x 1 := rfl
@[simp] theorem swap_one_idx (x : Q) : swap x 1 = x 0 := rfl
@[simp] theorem swap_symm : swap.symm = swap := rfl
@[simp] theorem swap_swap (x : Q) : swap (swap x) = x := ext₂ rfl rfl

/-- Momentum translation `(x,p) ↦ (x,p+f(x))`. -/
def kick (f : Q → Q) : P4 ≃ P4 :=
  (Equiv.refl Q).prodShear (fun x => Equiv.addRight (f x))

theorem kick_apply (f : Q → Q) (z : P4) : kick f z = (z.1, z.2 + f z.1) := rfl
theorem kick_symm_apply (f : Q → Q) (z : P4) : (kick f).symm z = (z.1, z.2 - f z.1) := rfl

/-- Keep or negate momentum (`true` negates). -/
def orient (rev : Bool) : P4 ≃ P4 :=
  if rev then (Equiv.refl Q).prodCongr (Equiv.neg Q) else Equiv.refl P4

/-- Interchange of phase-space factors. -/
def swapPhase : P4 ≃ P4 := swap.prodCongr swap

/-- Signed cast. -/
def sign (rev : Bool) {R : Type*} [AddGroupWithOne R] (k : ℕ) : R :=
  if rev then -(k : R) else k

variable {n : ℕ}

/-- Index of edge starting at i. -/
def edge (rev : Bool) (i : ZMod n) : ZMod n :=
  if rev then i-1 else i

namespace Dyn

variable (D : Dyn n)

/-- Nonzero link weights. -/
def Good : Prop := ∀ i, D.t i ≠ 0

/-- Gradient of the site action. -/
def grad (i : ZMod n) (x : Q) : Q :=
  sqs x - diag (D.A i) + D.c • (x - swap x) + D.b • swap x

def half (i : ZMod n) (x : Q) : Q := (1/2 : ℝ) • D.grad i x

def wt (i : ZMod n) : ℝ := if D.t i = 0 then 1 else D.t i

theorem wt_ne (i : ZMod n) : D.wt i ≠ 0 := by unfold wt; split <;> first | exact one_ne_zero | assumption

theorem wt_eq (h : D.Good) (i : ZMod n) : D.wt i = D.t i := ite_eq_right (h i)

/-- Mixed derivative `B=(t,0;b,t)` of link action `xᵀ B y`. -/
def mix (i : ZMod n) : Q ≃ Q where
  toFun x := !₂[D.wt i * x 0, D.wt i * x 1 + D.b * x 0]
  invFun y := !₂[(D.wt i)⁻¹ * y 0, (D.wt i)⁻¹ * (y 1 - D.b * ((D.wt i)⁻¹ * y 0))]
  left_inv x := by
    have h := inv_mul_cancel_left₀ (D.wt_ne i)
    refine ext₂ (h _) ?_
    change (D.wt i)⁻¹ * (D.wt i * x 1 + D.b * x 0 - D.b * ((D.wt i)⁻¹ * (D.wt i * x 0))) = _
    rw [h, add_sub_cancel_right, h]
  right_inv y := by
    have h := mul_inv_cancel_left₀ (D.wt_ne i)
    refine ext₂ (h _) ?_
    change D.wt i * ((D.wt i)⁻¹ * _) + D.b * ((D.wt i)⁻¹ * y 0) = _
    rw [h, sub_add_cancel]

def mixT (i : ZMod n) : Q ≃ Q :=
  (swap.trans (D.mix i)).trans swap

/-- Bilinear link step between post-kick and pre-kick gauges. -/
def turn (i : ZMod n) : P4 ≃ P4 :=
  (Equiv.prodComm Q Q).trans
    ((D.mix i).symm.prodCongr ((D.mixT i).trans (Equiv.neg Q)))

/-- One step from station i to i+1, cut halfway through each site kick.
(Irreducible to limit unfolding costs in compositions.) -/
irreducible_def step (i : ZMod n) : P4 ≃ P4 :=
  ((kick (D.half i)).symm.trans (D.turn i)).trans (kick (D.half (i+1))).symm

/-- Switch to arrival gauge, `p ↦ ±p + grad/2`. -/
def arrive (rev : Bool) (i : ZMod n) : P4 ≃ P4 :=
  (orient rev).trans (kick (D.half i))

/-- Go one step, forward or backward. -/
def hop (rev : Bool) (i : ZMod n) : P4 ≃ P4 :=
  if rev then (D.step (i - 1)).symm else D.step i

/-- Go k steps starting at station i. -/
def walk (rev : Bool) (i : ZMod n) : ℕ → (P4 ≃ P4)
  | 0 => Equiv.refl _
  | k+1 => (walk rev i k).trans (D.hop rev (i + sign rev k))

/-- One full cycle. -/
def full : P4 ≃ P4 := D.walk false 0 n

/-- Canonical identification of station i with a chart in phase-zero space. -/
def enter (i : ZMod n) : P4 ≃ P4 := (D.walk false 0 i.val).symm

end Dyn

/-- The initial staggered pair, synchronous pair, mirrored two-station cycle,
or unrestricted (free) cycle. -/
inductive Mode
  | stagger
  | sync
  | mirror
  | free
  deriving DecidableEq

/-- Scalar parameters: sites and links (some may be unused). -/
abbrev Par0 (n : ℕ) := (ZMod n → ℝ) × (ZMod n → ℝ)

/-- Parameters including coupling (last). -/
abbrev Par (n : ℕ) := Par0 n × ℝ

/-- Uniform, uncoupled Hénon data. -/
def base (n : ℕ) (A : ℝ) : Par n := ((fun _ => A, fun _ => 1), 0)

/-- Model family. Site constants common in the mirror case;
single-station initial modes have link one; staggered coupling b vs. synchronous c. -/
def Mode.dyn (m : Mode) (p : Par n) : Dyn n where
  A := fun i => p.1.1 (if m = .mirror then 0 else i)
  t := fun i => if m = .stagger ∨ m = .sync then 1 else p.1.2 i
  c := if m = .stagger then 0 else p.2
  b := if m = .stagger then p.2 else 0

/-- Arrows of the cascade. -/
inductive Arrow : Mode → ℕ → Mode → ℕ → Prop
  | stagger : Arrow .stagger 1 .sync 1
  | sync : Arrow .sync 1 .mirror 2
  | mirror : Arrow .mirror 2 .free 2
  | free (n : ℕ) (hn : 2 ≤ n) : Arrow .free n .free (n+1)

def stagger (A b : ℝ) : Dyn 1 := Mode.stagger.dyn ((fun _ => A, fun _ => 1), b)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

/-!
## Interfaces at the ends of the scalar cascade

`SynthSpec` is a realization task in an unrestricted two-copy Hénon cycle,
with access to a large square.

`StaggeredSpec` is a realization task in a single staggered pair,
with access to a particular large rectangle.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage

open Symp Filter

variable {n : ℕ}

/-- Exponential bounds on coefficients, starting at the seed. -/
def Dyn.Light (D : Dyn n) (M : ℝ) (rev : Bool) (seed : ZMod n) : Prop :=
  |D.c| < M ∧ ∀ k : ℕ,
    let i := seed + sign rev k
    let t := D.t (edge rev i)
    let b := M ^ (k+1)
    |D.A i| < b ∧ |t| < b ∧ |t⁻¹| < b

/-- Express in relative units on a large square (both coordinates centered at
`s * W`). -/
def square (s W : ℝ) (z : P4) : P4 :=
  (W⁻¹ • z.1 - diag s, (W^2)⁻¹ • z.2)

/-- The access test in negative square coordinates. -/
def Reach (G : GateTest 2) (ε : ℝ) (D : Dyn n) (C : PC 2 ≃ P4)
    (rev : Bool) (l : ℕ) (W : ℝ) : Prop :=
  Hits G.D ε hitTol (square (-1) W ∘ D.arrive rev (sign rev l) ∘
    D.walk rev 0 l ∘ C ∘ G.box rev)

/-- Arbitrary gate realizations with negative high squares and not-too-heavy coefficients. -/
def SynthSpec : Prop :=
  ∀ (G : GateTest 2) (k : ℕ) (ε : ℝ), 0 < ε → Metric.closedBall 0 ε ⊆ G.A →
    ∀ M₀ : ℝ, 1 < M₀ →
      ∃ (n : ℕ) (D : Dyn n) (C : PC 2 ≃ P4) (M H : ℝ),
        2 ≤ n ∧ D.Good ∧ D.b = 0 ∧
        G.Return k ε (canon Q) D.full C ∧
        M₀ < M ∧ M^100 < H ∧
        ∀ rev : Bool, ∃ l : ℕ,
          D.Light M rev (sign rev l) ∧
          ∀ W ∈ Set.Icc (H / M^2) (H * M^2), Reach G ε D C rev l W

/-- Express in relative units on a large rectangle for staggered stage. -/
def rectangle (u : ℝ) (z : P4) : P4 :=
  (!₂[z.1 0 / u^2 + 1, (z.1 1 / u^3 + 1) / Real.sqrt 2],
    (u^2 * Real.sqrt u)⁻¹ • z.2)

/-- As above, swapping factors in reverse direction. -/
def recDir (rev : Bool) (u : ℝ) (z : P4) : P4 :=
  rectangle u (if rev then swapPhase z else z)

/-- Arbitrary gate realizations with high rectangles in a staggered pair. -/
def StaggeredSpec : Prop :=
  ∀ (G : GateTest 2) (k : ℕ) (ε : ℝ), 0 < ε → Metric.closedBall 0 ε ⊆ G.A →
    ∀ δ : ℝ, 0 < δ →
      ∃ A₀ : ℝ, ∀ᶠ u in atTop,
        ∃ (A b : ℝ) (C : PC 2 ≃ P4),
          let D := stagger A b
          |A-A₀| + |b| < 1/u ∧
          G.Return k ε (canon Q) D.full C ∧
          ∀ rev : Bool, ∃ l : ℕ, 0 < l ∧
            Hits G.D ε δ (recDir rev u ∘ D.arrive rev 0 ∘
              D.walk rev 0 l ∘ C ∘ G.box rev)

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage
