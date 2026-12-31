module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoords

/-!
# Tube parametrix, exterior application API

[V] N4.1, L3. Ordinary hypotheses for a uniform retarded estimate. One
arbitrarily long (finite) slab [0,T]. C² solutions supported in a ball
of radius R∈[1,2]. The equation P is the Einstein linearization at a
WKB background, with delayed feedback allowed away from the tubes.
We compare with Q, where the *local* potential is replaced by the
potential of the regular reference. Need retarded estimates for Q
even with a slowly backward-decaying exponential time weight.

All losses in the inputs use an auxiliary H, eventually a small power
of k. `size k` (like k^(-1/20)) just needs to win many powers of H.
Tubes provided using the **reference** optical coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train

set_option autoImplicit false

open ER Wave Set MeasureTheory

def size (k : ℝ) : ℝ := k ^ (-(1/20 : ℝ))

structure Jets {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (f : E → F) (x : E) (C : ℝ) : Prop where
  smooth : CAt r f x
  bound (w : List ι) : w.length ≤ r → ‖pds w f x‖ ≤ C

/-- Derivative bounds for coordinate maps (no bound on the value). -/
structure MapJets (f : X 4 → X 4) (x : X 4) (H : ℝ) : Prop where
  smooth : CAt 5 f x
  bound (w : List (Fin 4)) : w ≠ [] → w.length ≤ 5 → ‖pds w f x‖ ≤ H

structure Safe (g : Ten ℝ) (H : ℝ) : Prop where
  temporal : Temporal (unpack g)
  inv : ‖invTen g‖ ≤ H
  normer : |normalizer g| ≤ H

/-- Tube coordinates. First label is the reference optical phase. -/
structure Tube where
  lo : X 4
  hi : X 4
  param : X 4 → X 4
  coord : X 4 → X 4

namespace Tube
variable (p : Tube)

def box : Set (X 4) := Icc p.lo p.hi
def image : Set (X 4) := p.param '' p.box
def lab (i : Fin 3) (x : X 4) : ℝ := p.coord x i.succ

def margin (x : X 4) (δ : ℝ) : Prop :=
  ∀ i : Fin 3, p.lab i x ∈ Icc (p.lo i.succ + δ) (p.hi i.succ - δ)

structure Maps (H : ℝ) : Prop where
  width (i) : p.lo i < p.hi i
  length : p.hi 0 - p.lo 0 ≤ H
  param : ∀ z ∈ p.box, MapJets p.param z H
  coord : ∀ x ∈ p.image, MapJets p.coord x H
  time : ∀ z ∈ p.box, p.param z 0 = z 0
  left : LeftInvOn p.coord p.param p.box

structure Optical (H : ℝ) (b : TenF) : Prop extends p.Maps H where
  ref : ∀ x ∈ p.image, Jets 5 b x H
  safe : ∀ x ∈ p.image, Safe (b x) H
  null : ∀ x ∈ p.image, ∀ i,
    (tensor b x).inv.bil (grad4 (p.lab 0) x) (grad4 (p.lab i) x) = 0

end Tube

/-- Circle fields in one tube. -/
structure Packet extends Tube where
  slow : TenF
  φ : X 4 → ℝ
  V : X 4 × ℝ → Ten ℝ

namespace Packet
variable (p : Packet)

def wave (k δ : ℝ) : TenF := fun x => p.slow x + k⁻¹ • p.V (x, k * p.φ x + δ)

def eik (x : X 4) : ℝ := (tensor p.slow x).inv.bil (grad4 p.φ x) (grad4 p.φ x)

/-- Infinitesimal phase translation (scaled by k). -/
def B (k : ℝ) : TenF := fun x => pd (Sum.inr ()) p.V (x, k * p.φ x)

/-- Assumptions on the WKB form. The image-wide hypotheses only
involve the packet and the reference. -/
structure Models (k H : ℝ) (b g : TenF) (s : Frozen) (D : Set (X 4)) : Prop where
  optical : p.Optical H b
  slow : ∀ x ∈ p.image, Jets 5 (p.slow - b) x (size k)
  phase : ∀ x ∈ p.image, Jets 5 (p.φ - p.lab 0) x (size k)
  small : ∀ x ∈ D ∩ p.image, ∀ θ, Jets 3 p.V (x, θ) (size k)
  sides : ∀ x ∈ D ∩ p.image, ¬ p.margin x H⁻¹ → ∀ θ, p.V (x, θ) = 0
  eik : ∀ x ∈ D ∩ p.image, |p.eik x| ≤ k⁻¹
  exact : ∀ x ∈ D ∩ p.image, ∀ w : List (Fin 4), w.length ≤ 2 →
    pds w g x = pds w (p.wave k 0) x
  /-- By differentiating the circle residual. -/
  resid : ∀ x ∈ D ∩ p.image, ‖s.linF g (p.B k) x‖ ≤ size k

structure Enters (H R : ℝ) : Prop where
  outside : ∀ x ∈ p.image, x 0 = p.lo 0 → R < Cyl.rad x
  inward : ∀ z ∈ p.box, Cyl.rad (p.param z) = R →
    pd 0 (Cyl.rad ∘ p.param) z ≤ -H⁻¹
  /-- Packet stopped (inside the full tube) near terminal time. -/
  ends : ∃ r < p.hi 0, ∀ x ∈ p.image, r ≤ x 0 → ∀ θ, p.V (x, θ) = 0

end Packet

def slab (T : ℝ) : Set (X 4) := {x | x 0 ∈ Icc 0 T}

def cylinder (R T : ℝ) : Set (X 4) := slab T ∩ Cyl.tube R

structure Candidate (R T : ℝ) (u : TenF) : Prop where
  reg : COn 2 u (slab T)
  support : ∀ x ∈ slab T, R < Cyl.rad x → u x = 0
  data : ∀ x, x 0 = 0 → u x = 0 ∧ pd 0 u x = 0

def first (u : TenF) := jet u (pd 0 u)

def princ (g u : TenF) : TenF := fun x =>
  pd 0 (pd 0 u) x - (wp (g x)).acc u x

/-- Spacetime L² on the cylinder with an exponential weight normalized
to 1 on the terminal slice. -/
def normWT {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R T H : ℝ) (f : X 4 → E) : ℝ :=
  norm2 (volume.restrict (cylinder R T))
    fun x => Real.exp ((x 0 - T)/H) • f x

/-- Comparison estimate and retarded solvability for a system Q. -/
structure Control (R T H : ℝ) (g : TenF) (Q : TenF → TenF) : Prop where
  solve : ∀ f : TenF, ContDiff ℝ (⊤ : ℕ∞) f → tsupport f ⊆ interior (cylinder R T) →
    ∃ u, Candidate R T u ∧ EqOn (Q u) f (cylinder R T)
  estimate : ∀ u, Candidate R T u →
    normWT R T H (first u) + normWT R T H (princ g u) ≤ H * normWT R T H (Q u)
  trace : ∀ u, Candidate R T u → ∀ t ∈ Ioc 0 T,
    n2 (slice (first u) t) ≤ H * normWT R t H (Q u)

/-- RHS potential action. -/
def pot (s : Frozen) (g : TenF) (u : TenF) : TenF := fun x i =>
  ∑ j, (s.eWave g x).low none i j * u x j

def comparison (P : TenF → TenF) (b g : TenF) (r s : Frozen) (u : TenF) : TenF :=
  P u + pot s g u - pot r b u

/-- Conditions for the supported problem. Reference b has settings r.
Actual operator P is linear on classical candidates; we only ask it
to have the local linearization formula on inputs supported in the union
of the tubes. -/
structure Supported (k H R T : ℝ) (b g : TenF) (r s : Frozen) (P : TenF → TenF)
    (ps : Finset Packet) : Prop where
  radius : R ∈ Icc 1 2
  time : 0 < T
  ref : ∀ x ∈ cylinder R T, Jets 2 b x H ∧ Safe (b x) H
  settings : ContinuousOn r.data (cylinder R T) ∧ ContinuousOn s.data (cylinder R T)
  small : ∀ x ∈ cylinder R T,
    ‖r.data x‖ ≤ H ∧ ‖s.data x - r.data x‖ ≤ size k
  reg : COn 2 g (cylinder R T)
  buffer : ∀ x ∈ cylinder (R+100/k) T, Jets 1 g x H ∧ Safe (g x) H
  tubes : ∀ p ∈ ps, p.Models k H b g s (cylinder R T) ∧ p.Enters H R
  disjoint : Set.PairwiseDisjoint (ps : Set Packet) (fun p => p.image)
  outside : ∀ x ∈ cylinder R T, (∀ p ∈ ps, x ∉ p.image) → Jets 2 (g-b) x (size k)
  continuous : ∀ u, Candidate R T u → ContinuousOn (P u) (cylinder R T)
  sub : ∀ u v, Candidate R T u → Candidate R T v →
    EqOn (P (u-v)) (P u - P v) (cylinder R T)
  smul : ∀ u, Candidate R T u → ∀ c : ℝ,
    EqOn (P (c • u)) (c • P u) (cylinder R T)
  packet : ∀ u, Candidate R T u →
    (∀ x ∈ cylinder R T, u x ≠ 0 → ∃ p ∈ ps, x ∈ p.image) →
    EqOn (P u) (s.linF g u) (cylinder R T)
  control : Control R T H g (comparison P b g r s)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train
