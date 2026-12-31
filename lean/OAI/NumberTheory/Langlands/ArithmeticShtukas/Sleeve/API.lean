module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bracket
public import OAI.NumberTheory.Langlands.Cuts.Coh
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Roll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal.ReseedAPI

/-! Sleeve theorem for numerical vertical descent, P5. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open ArithmeticGeometry.Langlands

open CategoryTheory
open LatticeModifications.Sweep UpperHalfPlane Filter

/-- Slot, port, period controls, discrepancy. -/
structure Shelf where
  X : Slot.RatSlot
  port : Port X
  roll : port.Roll
  loom : Loom (X.P I)
  y : X.Act → ℝ
  charge : IsCharge y

abbrev Shelf.Act (A : Shelf) := A.X.Act
abbrev Shelf.P (A : Shelf) := A.X.P I

/-- Uniform parameters over the finite sequence of steps. `C n` may
depend on the label. `M` bounds the discrepancy in the last output. -/
structure Plan where
  mesh : Mesh
  G : Grid
  C : ℕ → ℝ
  C_one (n) : 1 ≤ C n
  M : ℝ
  M_one : 1 ≤ M
  c : ℝ
  c_ge : 16 ≤ c

abbrev Plan.N (p : Plan) := p.G.d + 5

variable {p : Plan} {A B Z : Shelf} {n : ℕ}

/-- Common bounds on any acceleration, at label `n`, tolerance `η`. -/
structure Transfers (n : ℕ) (η : ℝ) (A B : Shelf) (S : A.Act ⥤ B.Act) : Prop where
  exact : TriCat.Exact S
  sends : A.P.Sends B.P S (sway n - sway (n + 1))
  drift (X : A.Act) : |B.y (S.obj X) - A.y X| ≤ η * A.P.mass X
  passes : A.loom.Passes B.loom S

structure Prep (A B : Shelf) where
  a : Bow A.Act
  S : A.Act ⥤ B.Act
  D : ℝ

open Detect.Signal (Quick Loss)

structure Prep.Ready (r : Prep A B) (p : Plan) (η : ℝ) (k : ℕ) : Prop where
  quick : Quick A.P r.a η p.c k A.y
  loss : Loss A.P r.a.T η
  passive : A.P.Sends A.P r.a.A 0
  move (X : A.Act) : ‖A.P.Z (r.a.T.obj X) - A.P.Z X‖ ≤ η * A.P.mass X
  passesA : A.loom.Passes A.loom r.a.A
  passesT : A.loom.Passes A.loom r.a.T
  transfer : Transfers p.N η A B r.S
  launch : Launch p.G p.N B.port (p.C p.N) r.D r.S
    (fun f X => miss A.P f (r.a.β.app X))

/-- Regular step with input shelf `A`, widened shelf `Z`, output shelf
`B`, and a supply of coefficients (for each mesh index). -/
structure Step (p : Plan) (n : ℕ) (A Z B : Shelf) where
  θ : A.Act ⥤ Z.Act
  S : Z.Act ⥤ B.Act
  L : Z.X.Coef ⥤ B.Act
  β : Z.X.Γ (p.G.label n) ⋙ L ⟶ S
  D : ℝ
  accepts : ℕ → Z.X.Coef → Prop

/-- Properties of a widening, at gap index `n`. -/
structure Widens (G : Grid) (n : ℕ) (A Z : Shelf) (θ : A.Act ⥤ Z.Act) : Prop where
  display : A.P.Display Z.P θ
  preserves (X : A.Act) : Z.y (θ.obj X) = A.y X
  passes : A.loom.Passes Z.loom θ
  track ⦃e h X⦄ : OnTrack G A.port n 0 e h X → OnTrack G Z.port n 0 e h (θ.obj X)

/-- Cover with the actual cohomology in degree zero. -/
structure Splits {C : TriCat.{0}} (Q : Price C) {M Y : C} (f : M ⟶ Y) : Prop where
  pure : Q.Icc 0 0 M
  iso : (Q.Hmap (-1/2) f).IsIso

namespace Step

/-- Step meets tolerance `η`, and can be used on inputs tight to bound `k`.
Tightness, cost and coverage only required eventually. -/
structure Ready (s : Step p n A Z B) (η : ℝ) (k : ℕ) : Prop where
  widen : Widens p.G (n + 1) A Z s.θ
  transfer : Transfers n η Z B s.S
  advance : Advance p.G n Z.port B.port (p.C n) s.D η s.β
  mass : ∃ D : ℝ, ∀ᶠ j in p.mesh.along, ∀ M, s.accepts j M →
    Z.X.Q.mass M ≤ D * (p.mesh.d j : ℝ)
  tight : ∃ l, ∀ᶠ j in p.mesh.along, ∀ M, s.accepts j M →
    B.loom.Tight (p.mesh.d j) l (s.L.obj M)
  low : ∀ j M, s.accepts j M → B.P.Low (3 / 5) (s.L.obj M)
  cover : ∀ᶠ j in p.mesh.along,
    ∀ X, A.loom.Tight (p.mesh.d j) k X →
    ∃ M, s.accepts j M ∧
      ∃ q : M ⟶ (Z.X.Γ (p.G.label n)).obj (s.θ.obj X), Splits Z.X.Q q

/-- Cell reading vanishes. -/
def Quiet (s : Step p n A Z B) : Prop :=
  ∀ j M, s.accepts j M → B.y (s.L.obj M) = 0

end Step

/-- Negligible late readings: at the last two steps, cut records of
the indicated map must be small. The upper and lower estimate may use
different floors in [.67,.99]. Uniform in the coefficient map. -/
def Late {Z' B' : Shelf} (s : Step p 1 A Z B) (t : Step p 0 B Z' B') : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in p.mesh.along,
    ∀ M, s.accepts j M → ∀ N, t.accepts j N →
    ∀ q : N ⟶ (Z'.X.Γ (p.G.label 0)).obj (t.θ.obj (s.L.obj M)),
      Safe B'.P B'.y (ε * (p.mesh.d j : ℝ)) (t.L.map q ≫ t.β.app _)

/-- Availability of a step, after which `R` can be achieved. -/
def Next (p : Plan) (n : ℕ) (R : Shelf → Prop) (A : Shelf) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k →
    ∃ Z B, ∃ s : Step p n A Z B, s.Ready η k ∧ s.Quiet ∧ R B

/-- Availability of the last pair, with sequential tolerances and input
bounds. -/
def Last (p : Plan) (A : Shelf) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k →
    ∃ Z B, ∃ s : Step p 1 A Z B, s.Ready η k ∧
      ∀ η' : ℝ, 0 < η' → ∀ k' : ℕ, 0 < k' →
        ∃ Z' B', ∃ t : Step p 0 B Z' B', t.Ready η' k' ∧ Late s t ∧
        (∀ X, |B'.y X| ≤ p.M * B'.P.mass X)

/-- Availability from gap `n+2` down (so index `0` means last pair only). -/
def CanRun (p : Plan) : ℕ → Shelf → Prop
  | 0 => Last p
  | n + 1 => Next p (n + 2) (CanRun p n)

def Calendar (p : Plan) (A : Shelf) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k →
    ∃ B, ∃ r : Prep A B, r.Ready p η k ∧ CanRun p (p.G.d + 3) B

/-- Uniform reading improvement. Unit bound on `A` is part of preparation
(`Quick`). -/
def SleeveAPI : Prop :=
  ∀ (p : Plan) (A : Shelf), A.loom.Layers p.mesh A.y → Calendar p A →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ X, |A.y X| ≤ r * A.P.mass X

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
