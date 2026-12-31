module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.X.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Permit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Top.Backing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays

/-!
# Moving scalars: specification

`Warranty`: a literal coefficient action on tiny levels,
for the predicates tested in analytic recovery.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Capstone.Motion

open Studio Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  (R : Rates K) (S : Finset (Place ℚ)) (d : Desk K)
  {D : Cadre K} {dye : D.Pigment}
  (B : Braid D dye) (T : TanShift D.E)

variable (K) in
/-- Algebra of eligible functions of time and color. -/
structure Palette where
  A : Subalgebra ℝ (TimeGroup K → ℝ)
  cont {f} : f ∈ A → Continuous f
  lipschitz {f} (h : f ∈ A) {c} {g : ℝ → ℝ} : LipschitzWith c g → g ∘ f ∈ A
  reverse {f} : f ∈ A → (fun z => f z⁻¹) ∈ A
  entry {J : Type} [Fintype J] [DecidableEq J] {Y : K → Matrix J J ℝ}
    (act : Action Y) (permit : Permit Y S) (i j : J) :
    (fun z => withTime Y z i j) ∈ A

/-- Scalar port as for a 1-component coefficient.
Representation data here are immaterial: using only port, not tests. -/
abbrev scalar : Orchestra K T.target :=
  d.orchestra B T (⟨R, S, fun _ => 0⟩ : Echo.Radar K Unit)

abbrev Packet (x : ℕ) :=
  ∀ k, Unit → B.Plot T (d.page x k)

abbrev port (v : X.Level) (x : ℕ) : ACloud T.target (Packet d B T x) :=
  ((X.music (scalar R S d B T) v).tune x)

/-- Real linearity on the port at each tiny level. -/
def Works (x : ℕ) (P : Palette K S) {W : Type} [AddCommGroup W] [Module P.A W]
    (read : Packet d B T x → W) : Prop :=
  ∀ v : X.Level, v.tiny →
    let C := port R S d B T v x
    (∀ u ∈ C.tame, ∀ w ∈ C.tame, read (u + w) = read u + read w) ∧
    ∀ c u, read (C.action c u).val = algebraMap ℝ P.A c • read u.val

/-- For one labelled equation: a common scalar target and maps.
Targets are algebraic (no topology). For tiny-level vectors,
the equation holds exactly when, in that target, the x reading
equals the coefficient matrix times the y reading. -/
def Movement (x y : ℕ) (l : Label K) (P : Palette K S) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module P.A W)
    (readX : Packet d B T x → W) (readY : Packet d B T y → W),
    (∀ f g : P.A, (∀ z, 0 < l.e z → f.val z = g.val z) → ∀ w : W, f • w = g • w) ∧
    Works R S d B T x P readX ∧ Works R S d B T y P readY ∧
    ∀ {J : Type} [Fintype J] [DecidableEq J] {Y : K → Matrix J J ℝ}
      (act : Action Y) (permit : Permit Y S) (v : X.Level), v.tiny →
      let M (i j) : P.A := ⟨_,P.entry act permit i j⟩
      let O := d.orchestra B T ⟨R, S, withTime Y⟩
      ∀ u ∈ ((X.music O v).tune x).tame,
      ∀ w ∈ ((X.music O v).tune y).tame,
        O.Eqn x y l u w ↔
          ∀ i, readX (fun k _ => u k i) = ∑ j, M i j • readY (fun k _ => w k j)

def Warranty (dye : D.Pigment) : Prop :=
  ∀ S, ∃ P : Palette K S, ∀ d : Desk K, d.Plays D S →
    ∀ (B : Braid D dye) T x y, x ≠ y → ∀ l : Label K, l.Valid → Movement R S d B T x y l P

/-- The claim at backed sites. -/
def Claim : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {R : Rates K} {D : Cadre K} {dye : D.Pigment}, Top.Backing R dye → Warranty R dye
