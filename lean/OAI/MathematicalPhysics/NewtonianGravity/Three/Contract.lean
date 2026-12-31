module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Site
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Physical
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab.Depth
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.WingsSpec

/-!
# Lab contract

## Isolated and physical column at terminal

Additions to the public terminal-site specification. As in CKb:
* We use two systems of readings that are well conditioned in root units.
  We need that for parameters fixed at their reference values.
* More generally we have analytic estimates with power loss on the whole
  patch, and a slot implementing the wing up to its final apocenter cut.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSite

open Two Final Filter

variable {D : Dim} (t : TerminalSite D) (a : Access D.d) (n : ℕ)

def wingMove : Move D.d :=
  ⟨t.wing a n, a.out, t.start a n '' t.patch a⟩

def wingOut (z : Loc D.d) : Loc D.d × ℝ × ℝ :=
  let A := t.wing a n
  (A.eval z, A.clock (epochPrim _) z, A.yaw (epochPrim _) z)

/-- Pass from (u,X) to (Y,X). -/
def rootUnits (z : PC D.d) : PC D.d :=
  (t.τ n ^ 3 • z.1, z.2)

def axisRead (i : Fin D.d) (x : Loc D.d) : HyperLabel D.d :=
  ((t.read a n x).1.1, (t.rootUnits n x.2).1 i)

/-- Bi-Lipschitz in root units on patch at reference parameters. -/
def Conditioned (C : ℝ) (f : Loc D.d → HyperLabel D.d) : Prop :=
  ∀ x ∈ t.patch a, x.1 = t.plant.p → ∀ y ∈ t.patch a, y.1 = t.plant.p →
    let d := dist (t.rootUnits n x.2) (t.rootUnits n y.2)
    dist (f x) (f y) ≤ C * d ∧ d ≤ C * dist (f x) (f y)

structure WingSpec (I : D.Idx) (k : Knobs) (W : ℕ → Crossing D) : Prop where
  slot : ∃ r, SlotSpec k (0.00001 * k.A) I W
    (fun _ => epochCrossing I a.chart.cut) (t.wingMove a) r
  image : ∃ J : Set (Loc D.d), IsCompact J ∧ J ⊆ a.chart.source ∧
    ∀ᶠ n in atTop, ∀ x ∈ t.patch a, (t.wing a n).eval (t.start a n x) ∈ J
  est : ∀ᶠ n in atTop, ∀ x ∈ t.patch a, ABound (scaleL n ^ (-0.00001 * k.A))
    (t.wingOut a n) (t.start a n x) (scaleL n ^ (0.00001 * k.A))
  label : ∃ C : ℝ, ∀ᶠ n in atTop, t.Conditioned a n C (fun x => (t.read a n x).1)
  axis (i) (h : a.Axis t.plant i) : ∃ C : ℝ, ∀ᶠ n in atTop,
    t.Conditioned a n C (t.axisRead a n i)

end OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSite

end

/-! Terminal site on a lab -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSite

open Two Final

/-- Compatibility of terminal site and lab. -/
structure LabSpec {D : Dim} (t : TerminalSite D) (S : Setup D) (k : Knobs)
    {A : CB.Alphabet D.d} {E : CB.Engine A} {l : Lab E} (p : Lab.Physical D l) : Prop where
  site : t.Spec S k
  band : t.band = l.band
  ref : t.plant.p = l.ref
  scale : t.τ = l.τ
  leg (out : Side) (z : PC D.d) :
    (t.leg out).word.act z = (z.1 + (E.score.origin (l.term out) - l.band out), z.2)
  wing : ∀ a : Access D.d, a.Valid t.plant → t.WingSpec a S.idx k p.W

end OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSite

/-!
## Working laboratory theorem

Choose an alphabet so the instructions of a header engine can be
installed on an isolated triple, with all laboratory calls and wings.
This includes realization for use in the many-body environment. It is
possible to fix the engine even before choosing accuracy exponents.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two.Final Filter

/-- Additional control on the installation. -/
structure TerminalSite.Certified {D : Dim} (t : TerminalSite D) (k : Knobs) (radix : ℕ)
    (ε : ℝ) : Prop where
  radix_eq : t.plant.radix = radix
  spin_lt : t.j < ε
  error_lt : t.plant.error < ε
  nested : t.plant.Nested
  sensitive : ∃ N c : ℕ, 10 ≤ N ∧ k.thru < k.b * N ∧
    t.plant.Valid 12 N c ∧ t.plant.Sensitive 12 N
  depth : Lab.DepthLaw t.plant k t.depth

namespace Lab

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}

structure Works (S : Setup D) (k : Knobs) (M : ℕ) (speeds : Set ℝ)
    (l : Lab E) (p : Physical D l) (t : TerminalSite D) : Prop where
  good : p.Good S k M
  site : t.LabSpec S k p
  valid : ∃ ℓ N c : ℕ, 4 ≤ ℓ ∧ 4 ≤ N ∧ t.plant.Valid ℓ N c
  fast : t.plant.Fast
  rich : ∃ ε, Match.Rich t.plant speeds ε

def Contract : Prop :=
  ∃ radix : ℕ → ℕ, Tendsto radix atTop atTop ∧
  ∀ (D : Dim) (bands : ℕ), ∃ A : CB.Alphabet D.d, A.bands = bands ∧
    ∀ E : CB.Engine A, E.Spec →
      ∀ᶠ k in hierarchy, ∀ᶠ j in atTop, ∀ (S : Setup D) (M : ℕ) (speeds : Set ℝ),
        IsCompact speeds → speeds ⊆ Set.Ioi 0 → ∀ ε, 0 < ε →
        ∃ l : Lab E, ∃ p t, Works S k M speeds l p t ∧ t.Certified k (radix j) ε

end Lab
end OAI.MathematicalPhysics.NewtonianGravity.Three
