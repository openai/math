module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CvList

/-!
# Classical norms, seams and limits
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Torus
open scoped Topology

variable {ι : Type} [Fintype ι]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform bound through order k on W, with ambient regularity. -/
structure JetsBd (k : ℕ∞) (f : X 4 → E) (W : Set (X 4)) (C : ℝ) : Prop where
  smooth : COn k f W
  bound : ∀ (w : List (Fin 4)), (w.length : ℕ∞) ≤ k → ∀ x ∈ W, ‖pds w f x‖ ≤ C

/-- Seam jets through order k match. -/
def JetsSeam (k : ℕ∞) (D : Set (X 3)) (t u : ℝ) (f : X 4 → E) : Prop :=
  ∀ w : List (Fin 4), (w.length : ℕ∞) ≤ k → ∀ x ∈ D,
    pds w f (X.cons t x) = pds w f (X.cons u x)

/-- Convergence through order k on (fixed) W, tested on convergent points. -/
def JetsCv (k : ℕ∞) (W : Set (X 4)) (f : ℋ (X 4 → E)) (g : X 4 → E) : Prop :=
  ∀ x : ℋ (X 4), Ev (x ∈ W) → ∀ y ∈ W, Cv x y → CvJet k f x g y

/-- Regularity and boundary condition, not necessarily solving anything. -/
structure CylReg (k : ℕ∞) (bc : Boundary) (D : Set (X 3)) (t u : ℝ)
    (f : X 4 → E) : Prop where
  smooth : COn k f (cyl D t u)
  supported : bc = .supp → ∀ x ∈ cyl Dᶜ t u, f x = 0

end

/-- Smooth convergence of coefficients, with varying channels matched in order. -/
structure BlockCv (k : ℕ∞) (W : Set (X 4)) (b : ℋ (LinearBlock ι)) (b₀ : LinearBlock ι) :
    Prop where
  eqn : JetsCv k W b.eqn b₀.eqn
  channels : CvList (fun (f : ℋ (LF ι)) (g : LF ι) =>
      JetsCv k W f.sensor g.sensor ∧ JetsCv k W f.act g.act)
    b.channels b₀.channels

/-- Coefficients and actuators have matching seam jets. Sensors, used with
compact support in the open block, will not contribute to the join calculation in
any significant way (by strict delay, actuators paired to nonzero sensors will
have *zero* seam jets). -/
structure LinearBlock.Seam (b : LinearBlock ι) (k : ℕ∞) (D : Set (X 3)) (t u : ℝ) : Prop where
  eqn : JetsSeam k D t u b.eqn
  act : ∀ f ∈ b.channels, JetsSeam k D t u f.act

/-- Two blocks agree over W. -/
structure BlockMatch (W : Set (X 4)) (a b : LinearBlock ι) : Prop where
  eqn : EqOn a.eqn b.eqn W
  channels : List.Forall₂ (fun (f g : LF ι) => f.sensor = g.sensor ∧ EqOn f.act g.act W)
    a.channels b.channels

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def MultiplierSeam (z : ℂ) (D : Set (X 3)) (t u : ℝ) (h j : X 4 → E) : Prop :=
  ∀ x ∈ D,
    h (X.cons u x) = z.re • h (X.cons t x) - z.im • j (X.cons t x) ∧
    j (X.cons u x) = z.im • h (X.cons t x) + z.re • j (X.cons t x)

/-- A complex Floquet solution (real and imaginary parts). -/
structure ClassicalMode (P : (X 4 → E) → X 4 → E)
    (k : ℕ∞) (bc : Boundary) (D : Set (X 3)) (t u : ℝ) (z : ℂ)
    (h j : X 4 → E) : Prop where
  re : ClassicalSol P k bc D t u h
  im : ClassicalSol P k bc D t u j
  seam : MultiplierSeam z D t u h j
  vel : MultiplierSeam z D t u (pd 0 h) (pd 0 j)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
