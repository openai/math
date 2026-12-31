module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Transmit.Defs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive

open Filter Set Stage Transmit
open scoped Topology

/-- Independent site indices. -/
abbrev Sites (M : Mode) (N : ℕ) := {i : ZMod N // M ≠ .mirror ∨ i = 0}

/-- Contact data for one arrow. -/
structure Contacts (m : Mode) (n : ℕ) (M : Mode) (N : ℕ) where
  A : ℝ
  S : Saddle (Par n) Q
  q : Q
  g : ℝ
  h : ℝ
  phase : ZMod N → ZMod n
  v : ZMod N → Bool → Par n → Q → Q
  a : ZMod N → Bool → ℝ

namespace Contacts

variable {m M : Mode} {n N : ℕ} (D : Contacts m n M N)

def station (i : ZMod N) (rev : Bool) : Station (Par n) Q where
  g p := (m.dyn p).enter (D.phase i)
  v := D.v i rev

def gap (i : ZMod N) (p : Par n) (x : Q) : Q :=
  D.v i false p x - D.v i true p x

/-- Values at reference position in uncoupled family. -/
def displacements (p : Par0 n) (i : Sites M N) : ℝ :=
  D.gap i (p, 0) D.q 0

variable [NeZero n]

/-- Crossings near the contact with another opposite branch. -/
def Crosses (i : ZMod N) (rev : Bool) (x : Q) : Prop :=
  ∃ C : Connector (Par n) Q,
    Transverse D.S C ∧ C.q = x ∧ (if rev then C.un else C.st) = D.station i rev

/-- Connector realizes transmission factor t (symmetric positive
required for first two arrows). -/
structure Loop (C : Connector (Par n) Q) (t : ℝ) : Prop where
  transverse : Transverse D.S C
  factor : beta D.S C = t • 1
  chart : C.g = fun _ => Equiv.refl _
  center : swap C.q = C.q
  momentum : swap (C.stable D.S.p0 C.q) = C.stable D.S.p0 C.q
  symmetric (hm : M ≠ .free) : C.stable D.S.p0 C.q = 0
  ne : t ≠ 0
  pos (hm : M ≠ .free) : 0 < t

def factors : Set ℝ :=
  {x | ∃ C t, ∃ k : ℤ, D.Loop C t ∧ x = (D.S.r ^ 2) ^ k * t}

/-- Branches high on negative side, in arrival gauges.
For stable (unstable) branch arrive in backward (forward) time. -/
def High : Prop :=
  ∃ (H : Bool → Station (Par n) Q) (p : ℝ → ℝ),
    (∀ rev, (H rev).g = fun _ => Equiv.refl _) ∧
    (∀ rev, ∀ x : Q, (∀ i, x i < -4) →
      Branch D.S rev (H rev) x ∧
      let v := (H rev).v D.S.p0 x
      ∀ i, ((m.dyn D.S.p0).arrive (!rev) 0 (x, v)).2 i = p (x i)) ∧
    ∀ x, x < -4 → DifferentiableAt ℝ p x ∧
      |p x| ≤ 4 * Real.sqrt (-x) ∧
      |deriv p x| ≤ 2 / Real.sqrt (-x)

variable [NeZero N]

/-- Contacts as needed, with amplitude derivatives given by negative scalar
matrices and common positive quadratic gap coefficient. Coupling turns on the
off-diagonal gap slope with nonzero derivative h. -/
structure Good : Prop where
  valid : Valid D.S
  block : D.S.d D.S.p0 = D.S.r • 1
  p0_eq : D.S.p0 = base n D.A
  f_eq : D.S.f = fun p => (m.dyn p).full
  branch (i rev) : Branch D.S rev (D.station i rev) D.q
  center : swap D.q = D.q
  momentum (i rev) : swap (D.v i rev D.S.p0 D.q) = D.v i rev D.S.p0 D.q
  symmetric (hm : M ≠ .free) (i rev) : D.v i rev D.S.p0 D.q = 0
  same (hm : M ≠ .free) (i) : D.station i = D.station 0
  same_a (hm : M ≠ .free) (i) : D.a i = D.a 0
  value (i) : D.gap i D.S.p0 D.q = 0
  slope (i) : fderiv ℝ (D.gap i D.S.p0) D.q = 0
  quadratic (i d) : fderiv ℝ (fderiv ℝ (D.gap i D.S.p0)) D.q d d = (2*D.g) • sqs d
  coupling (i) : fderiv ℝ (fun p => fderiv ℝ (D.gap i p) D.q) D.S.p0
      (0, 1) (!₂[0, 1]) 0 = D.h
  amp_slope (i rev) : ampD D.S rev (D.station i rev) D.S.p0 D.q = D.a i rev • 1
  g_pos : 0 < D.g
  h_ne : D.h ≠ 0
  a_neg (i rev) : D.a i rev < 0
  rank : Function.Surjective (fderiv ℝ D.displacements D.S.p0.1)
  dense {y : ℝ} (hy : y ≠ 0) (hp : M ≠ .free → 0 < y) : y ∈ closure D.factors
  crossings (i rev) {s : ℝ} (hs : s ≠ 0) :
    ∃ᶠ ε in 𝓝[>] (0 : ℝ), D.Crosses i rev (D.q + diag (ε*s))
  high : D.High

end Contacts

/-- Supply of the contacts for all arrows in the Hénon cascade. -/
def DriveSpec : Prop :=
  ∀ {m n M N} [NeZero n] [NeZero N], Arrow m n M N → ∃ D : Contacts m n M N, D.Good

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Drive
