module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.API

/-! Approximate calendar. Reseeding estimates may use an auxiliary charge. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open CategoryTheory
open LatticeModifications.Sweep
open Detect.Signal (Quick Loss)

variable {A B : Shelf}

structure Prep.Approx (r : Prep A B) (p : Plan) (η : ℝ) (k : ℕ) : Prop where
  quick : ∃ g, Quick A.P r.a η p.c k g ∧
    ∀ X, |A.y X - g X| ≤ η * A.P.mass X
  loss : Loss A.P r.a.T η
  passive : A.P.Sends A.P r.a.A 0
  move (X : A.Act) : ‖A.P.Z (r.a.T.obj X) - A.P.Z X‖ ≤ η * A.P.mass X
  passesA : A.loom.Passes A.loom r.a.A
  passesT : A.loom.Passes A.loom r.a.T
  transfer : Transfers p.N η A B r.S
  launch : Launch p.G p.N B.port (p.C p.N) r.D r.S
    (fun f X => miss A.P f (r.a.β.app X))

def ApproxCalendar (p : Plan) (A : Shelf) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ k : ℕ, 0 < k →
    ∃ B, ∃ r : Prep A B, r.Approx p η k ∧ CanRun p (p.G.d + 3) B

def ApproxAPI : Prop :=
  ∀ (p : Plan) (A : Shelf), A.loom.Layers p.mesh A.y → ApproxCalendar p A →
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ X, |A.y X| ≤ r * A.P.mass X

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
