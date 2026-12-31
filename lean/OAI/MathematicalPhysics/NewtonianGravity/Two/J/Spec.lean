module

public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PhysicalDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PlanarSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.J
open Filter Triple Euler
open scoped Topology ContDiff

variable (S : Station)

/-- Physical passage in direction `s`. -/
def Outward (s : Side) {P : Type*} [TopologicalSpace P]
    (l : Filter P) (x y : P → RPt 2) : Prop :=
  match s with
  | .past => FlowsAlong l (fun _ => S.m) (fun _ => S.h) y x
  | .future => FlowsAlong l (fun _ => S.m) (fun _ => S.h) x y

/-- In inner units (spin one, energy zero), any cut farther out reached by the
state in question, on this end, has cut coordinates of norm less than `ε`. -/
def Stays (o : PFrame) (s : Side) (ε ρ : ℝ) (x : W) : Prop :=
  ∀ ⦃ρ' : ℝ⦄, ρ < ρ' → ∀ ⦃y : W⦄, o.On ρ' 0 1 y → ∀ ⦃δ : Pair⦄,
    Hop o.m 0 (o.slice s ρ 0 (1, x)) (o.slice s ρ' 0 (1, y)) δ →
    0 < s.time δ.1 → ‖y‖ < ε

/-- A germ matching a late (large `ρ`) Euler cut to seam. Coordinates on the
germ are a reference state near `z` for the cut and a prescribed binding near zero.

For all sufficiently large indices `n`, at spin `σ n`, the cut state is
given by `A n`, matched to a seam port given by `P n`. Its center is power-small. In the inner
limit the cut state (given by `G`) agrees with the reference state if the latter
stays in the small patch. -/
structure Tail (o : PFrame) (σ : ℕ → ℝ) (s : Side) (ε ρ : ℝ) (z : W)
    (G : W → W) (A : ℕ → W × ℝ → W) (P : ℕ → W × ℝ → Port 2) : Prop where
  fix : ∀ ⦃x⦄, ‖x‖ < ε → Stays o s ε ρ x → G x = x
  conv : CConv ∞ atTop (z, 0) A (fun x => G x.1)
  port : ∃ d : ℕ, 0 < d ∧ ∀ᶠ t in atTop ×ˢ 𝓝 (z, (0 : ℝ)),
    ContDiffAt ℝ ∞ (P t.1) t.2 ∧
    o.On (σ t.1 * ρ) S.h (σ t.1) (A t.1 t.2) ∧
    S.main.safe 2 S.m S.h (σ t.1, P t.1 t.2) ∧
    (P t.1 t.2).2.1 = t.2.2 ∧ ‖(P t.1 t.2).1‖ ^ d ≤ σ t.1
  passage : Outward S s (atTop ×ˢ 𝓝 (z, (0 : ℝ)))
    (fun t => o.slice s (σ t.1 * ρ) S.h (σ t.1, A t.1 t.2))
    (fun t => S.main.shore 2 s S.m S.h (σ t.1, P t.1 t.2))

def Late (o : PFrame) (σ : ℕ → ℝ) : Prop :=
  ∃ ε > 0, ∃ᶠ ρ in atTop, ∀ s z, ‖z‖ < ε → ∃ G A P, Tail S o σ s ε ρ z G A P

/-- A join between two surface germs on the seam. It converges smoothly to
their product; eventually it is a genuine passage at spin `σ n`, with
control of tangent cost from past to future. -/
structure Join (σ : ℕ → ℝ) (x : Pair) (f : Pair → Port 2) (y : Pair) (g : Pair → Port 2)
    (X Y : ℕ → Pair × Pair → Port 2) : Prop where
  left : CConv ∞ atTop (x, y) X (fun p => f p.1)
  right : CConv ∞ atTop (x, y) Y (fun p => g p.2)
  path : PortPath S.main S.main (fun _ => S.m) (fun _ => S.h)
    (fun t => σ t.1) (fun t => X t.1 t.2) (fun t => Y t.1 t.2)
    (atTop ×ˢ 𝓝 (x, y))
  cost : ∃ b : ℕ, ∀ᶠ t in atTop ×ˢ 𝓝 (x, y), ∀ v,
    σ t.1 ^ b * ‖fderiv ℝ (Y t.1) t.2 v‖ ≤ ‖fderiv ℝ (X t.1) t.2 v‖

structure Fountain (σ : ℕ → ℝ) where
  Emit : Side → Pair → (Pair → Port 2) → Prop

  safe {s x f} : Emit s x f → S.main.safe 2 S.m S.h (0, f x)
  smooth {s x f} : Emit s x f → ContDiffAt ℝ ∞ f x
  inj {s x f} : Emit s x f → Function.Injective (fderiv ℝ f x)
  lag {s x f} : Emit s x f → ∀ u v,
    portForm 2 (fderiv ℝ f x u) (fderiv ℝ f x v) = 0

  eventually {s x f} : Emit s x f → ∀ᶠ y in 𝓝 x, Emit s y f
  congr {s x f g} : Emit s x f → g =ᶠ[𝓝 x] f → Emit s x g
  comp {s x f} {p : Pair → Pair} : Emit s (p x) f →
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y) → Function.Injective (fderiv ℝ p x) →
    Emit s x (f ∘ p)
  push {s x f} {g : Pair → Port 2} : Emit s x f →
    (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) → S.main.safe 2 S.m S.h (0, g x) →
    Outward S s (𝓝 x)
      (fun y => S.main.shore 2 s S.m S.h (0, f y))
      (fun y => S.main.shore 2 s S.m S.h (0, g y)) →
    Emit s x g

  join {x f y g} : Emit .past x f → Emit .future y g → ∃ X Y, Join S σ x f y g X Y
  cone (s) {w : Pair} (P : Pair → Prop) {ε : ℝ} : w ≠ 0 →
    (∀ᶠ z in 𝓝 w, ∀ t : ℝ, 0 < t → P (t • z)) → 0 < ε →
    ∃ x f, Emit s x f ∧ (f x).1 ≠ 0 ∧ ‖(f x).1‖ < ε ∧ P (f x).1 ∧
    (f x).2.1 = 0 ∧
    ∃ a : ℝ, ∃ p : ℝ → Pair, p a = x ∧
      (∀ᶠ t in 𝓝 a, ContDiffAt ℝ ∞ p t) ∧ OddZero (fun t => (f (p t)).2.1) a

end OAI.MathematicalPhysics.NewtonianGravity.Two.J
