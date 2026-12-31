module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.CoreKit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

/-!
# Pointwise geometry for pulse placement

See Mj2, Ml2, Mo1, Xh1, Ap.

We test at all echo lifts (the tests are designed to be invariant under
simultaneous dilation). `B` is a geometry budget, macroscopic relative to
pulse scales. Separation margins in the strong array, by contrast, are
polynomial. Adjacency does not have to be supplied as an extra datum: we
test for a null relation within one such margin.

On both halves we use the future velocity to specify sky directions in
a vertex frame. In particular a past flight directed along the reference
axis travels in the negative spatial direction.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Rig
open SmoothBranching.EAlg Set SmoothBranching.Cyl SmoothBranching.Bichar
open scoped Matrix Matrix.Norms.Elementwise

/-- Frame and location tests at a representative site. -/
structure Ready (cap B : ℝ) (g : Fabric) (v : Vertex) : Prop
    extends Vertex.Good (met g) v where
  lat : Cyl.lat v.x ≤ cap - 2 / B
  rad : SmoothBranching.rad v.x ∈ Icc B⁻¹ B
  length : v.L ∈ Icc B⁻¹ B
  frame : ‖v.E‖ ≤ B

/-- Relative neighborhood. -/
def Around (δ : ℝ) (x y : V 4) : Prop := ‖y - x‖ ≤ δ * rad x

namespace Kit

def Spaced (d : Kit) (δ : ℝ) : Prop :=
  ∀ i, d.has i → ∀ j, d.has j → i ≠ j →
    δ * rad (d.vertex i).x ≤ ‖(d.vertex j).x - (d.vertex i).x‖

/-- Sky sectors for testing strong placement. -/
def sectors (_ : ℕ) (h : Half) : Set (V 3) :=
  match h with
  | .past => univ
  | .future => {n | min (rad (n - axis)) (rad (n + axis)) ≤ 0.01}

def beams (d : Kit) (i : ℕ) (_ : Half) : Set (V 3) := (d.beam i).area

def Launch (d : Kit) (B : ℝ) (A : ℕ → Half → Set (V 3))
    (i : Lift) (h : Half) (x : V 4) (p : V 3) : Prop :=
  d.has i ∧ Flight.Launch B (d.vertex i) (A i.1 h) x p

/-- Cone ingredients for regular, injective charts. Use `f = g` here
for strong placements, `f` the comparison metric for weak. -/
structure Cones (d : Kit) (S : ℕ) (B : ℝ) (A : ℕ → Half → Set (V 3)) : Prop where
  ready : ∀ i ∈ d.slots, Ready d.cap B d.f (d.v i)
  cone : ∀ i h x p, d.Launch B A i h x p →
    Flight.Cone d.mid B (Flight.rate S) (met d.f) h x p
  unique : ∀ i j h x p y p', d.Launch B A i h x p → d.Launch B A j h y p' →
    Flight.Unique d.mid B (met d.f) h x p y p'

/-! ## Strong array -/

def clearance (b : ℝ) : ℝ := b ^ (10^6 : ℕ)

def Groups (d : Kit) (B b : ℝ) : Prop :=
  ∃ N : ℕ, (N : ℝ) ≤ B ∧ ∃ κ : ℕ → ℕ, (∀ i ∈ d.slots, κ i < N) ∧
    ∀ i ∈ d.slots, ∀ j ∈ d.slots, i ≠ j → κ i = κ j →
      (d.v i).x 0 ≤ (d.v j).x 0 → Around B⁻¹ (d.v i).x (d.v j).x →
      ∀ x, Around (clearance b) (d.v i).x x →
        ∀ y, Around (clearance b) (d.v j).x y →
          (Lor.ofSlice (met d.g)).Chron X x y

def Adjacent (d : Kit) (b : ℝ) (i j : Lift) : Prop :=
  d.has i ∧ d.has j ∧ i ≠ j ∧
  ∃ x, Around (clearance b) (d.vertex i).x x ∧
    ∃ p q, Through (met d.g) X (x 0) (sp x,p) q ∧
      Around (clearance b) (d.vertex j).x (Flight.pos (met d.g) x p q)

def Aim (d : Kit) (B b r : ℝ) (i j : Lift) : Prop :=
  let v := d.vertex i
  let w := d.vertex j
  Around (B * b) v.x w.x ∧
  ∃ h : Half, clearance b * rad v.x ≤ h.sign * (w.x 0 - v.x 0) ∧
    ∃ n, rad n = 1 ∧ rad (n - axis) ≤ 0.001 ∧ (h ≠ d.quiet i.1 → n = axis) ∧
      Through (met d.g) X (v.x 0) (sp v.x, sp (v.k n)) (w.x 0) ∧
      Around (r / clearance b) w.x (Flight.pos (met d.g) v.x (sp (v.k n)) (w.x 0))

/-- Count per unit log-scale, used in imposing the potential charges of Mq1. -/
def Sparse (d : Kit) (B₀ b : ℝ) : Prop :=
  ∀ a, ∀ s : Finset Lift, (∀ i ∈ s, d.has i ∧ ell (d.vertex i).x ∈ Icc a (a+1)) →
    (s.card : ℝ) ≤ B₀ / b

structure StrongTests (d : Kit) (S : ℕ) (B b r ρ : ℝ) : Prop
    extends Cones d S B sectors where
  count : (d.slots.card : ℝ) ≤ B / b
  cavity : ∀ i ∈ d.slots, (d.v i).x ∈ Rig.cavity ρ
  clock : ∀ i ∈ d.slots, d.Y (d.v i).x = (d.v i).L • ((d.v i).E *ᵥ tx 1 0)
  spaced : d.Spaced (clearance b)
  groups : d.Groups B b
  aim : ∀ i j, d.Adjacent b i j → d.Aim B b r i j
  degree : ∀ i (s : Finset Lift), (∀ j ∈ s, d.Adjacent b i j) → (s.card : ℝ) ≤ B

/-! ## Weak array -/

def Agree (d : Kit) (B : ℝ) (x : V 4) : Prop :=
  ∀ y, Around B⁻¹ x y → d.f y = d.g y

def MaskGood (d : Kit) (B : ℝ) : Prop :=
  ∀ x ∈ X, d.mask x ≠ 0 → d.Agree B x ∧ ∀ i, d.big i → ¬Around B⁻¹ (d.vertex i).x x

def redLift (d : Kit) (n : ℤ) : V 4 := dy (n * d.period) d.red.x

/-- The focus (reading) packet needs flight growth and clearance, not lens tests.
For self-clearance on long flights we allow an exponential loss. -/
def FocusGood (d : Kit) (S : ℕ) (B : ℝ) (c : Flash) : Prop :=
  ∀ p : V 3, rad p * rad d.red.x = 1 →
    ‖dir p - dir (sp (d.red.k (dir c.ξ)))‖ ≤ B⁻¹ →
    ∀ h, Flight.Good d.mid B (Flight.rate S) (met d.g) h d.red.x p ∧
      ∀ q, Flight.Segment d.mid (met d.g) h d.red.x p q →
        let y := Flight.pos (met d.g) d.red.x p q
        (∀ i, d.has i → ¬Around B⁻¹ (d.vertex i).x y) ∧
        ∀ n ≠ 0, rad (d.redLift n) ≤
          Flight.cost B (Flight.rate S) d.red.x q * ‖y - d.redLift n‖

structure WeakTests (d : Kit) (S : ℕ) (B : ℝ) : Prop
    extends Cones d S B d.beams where
  spaced : d.Spaced B⁻¹
  site : ∀ i ∈ d.slots, d.Agree B (d.v i).x
  clear : ∀ i h x p, d.Launch B d.beams i h x p →
    ∀ q, Flight.Segment d.mid (met d.f) h x p q →
      let y := Flight.pos (met d.f) x p q
      d.Agree B y ∧ ∀ j, d.has j → i ≠ j → ¬Around B⁻¹ (d.vertex j).x y
  mask : d.MaskGood B
  redReady : d.cap < 1 → Ready d.cap B d.g d.red
  focus1 : d.cap < 1 → d.FocusGood S B d.flash1
  focus2 : d.cap < 1 → d.FocusGood S B d.flash2

end Kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
