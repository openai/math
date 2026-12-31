module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Isotropic Sobolev gauges for a chamber

A convenient way to implement H^s on the period quotient is to
rewind and use an ordinary 4-torus. *Smooth* fields, not elements in
the completion, suffice for testing the main linear estimates. For the
nonlinear argument we do use completeness of this gauge (at high s).

Normalization needn't give an isometry: losses polynomial in P and
the multiplier (and inverses) are OK.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PRS.Outward.Exact

open Micro Ground Ultra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Periodic shape gauge. The subscript R is for its use on real
coefficients (as opposed to the twisted gauge below). -/
def shapeR (P : ℝ) (s : ℕ) : Gauge (Ground E) :=
  (torGauge (n := 4) (sob s)).pull (fun u x => u (P * x 0) (sp x))

/-- Twist shape gauge, for multiplier z. -/
def shape [NormedSpace ℂ E] (P : ℝ) (z : ℂ) (s : ℕ) : Gauge (Ground E) :=
  (shapeR P s).pull (fun u t x => Complex.exp (-↑(t / P) * Complex.log z) • u t x)

theorem shapeR_valid {P : ℝ} {s : ℕ} : (shapeR (E := E) P s).Valid := by
  unfold shapeR
  exact (torGauge_valid _).pull (fun _ _ => rfl) (fun _ _ => rfl)

theorem shape_valid [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {P : ℝ} {z : ℂ} {s : ℕ} :
    (shape (E := E) P z s).Valid := by
  unfold shape
  exact shapeR_valid.pull
    (fun _ _ => funext fun _ => funext fun _ => smul_add ..)
    (fun _ _ => funext fun _ => funext fun _ => smul_comm ..)

theorem shapeR_lower {P : ℝ} {s t : ℕ} {u : Ground E} {r : ℝ}
    (hu : shapeR P s u r) (ht : t ≤ s) : shapeR P t u r := by
  refine TorBall.wmono hu (fun i => Real.rpow_le_rpow_of_exponent_le ?_ (by exact_mod_cast ht))
  rw [brk, Real.one_le_sqrt]
  exact le_add_of_nonneg_right (by positivity)

theorem shape_lower [NormedSpace ℂ E] {P : ℝ} {z : ℂ} {s t : ℕ} {u : Ground E} {r : ℝ}
    (hu : shape P z s u r) (ht : t ≤ s) : shape P z t u r := by
  dsimp only [shape, Gauge.pull] at *
  exact shapeR_lower hu ht

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {P : ℝ} {z : ℂ} {s : ℕ} {u : Ground E} {r : ℝ}

@[simp]
theorem shape_one [NormedSpace ℂ E] : shape (E := E) P 1 s = shapeR P s := by
  ext v a
  simp [shape, Gauge.pull]

theorem shapeR_clm (hu : shapeR P s u r) (L : E →L[ℝ] F) :
    shapeR P s (fun t x => L (u t x)) (‖L‖ * r) := by
  dsimp only [shapeR, Gauge.pull] at *
  exact TorBall.clm hu L

theorem shape_clm [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (hu : shape P z s u r) (L : E →L[ℂ] F) :
    shape P z s (fun t x => L (u t x)) (‖L‖ * r) := by
  dsimp only [shape, Gauge.pull] at *
  simpa using shapeR_clm hu (L.restrictScalars ℝ)

end

theorem shapeR_evValid {P : Hy ℝ} {s : Hy ℕ} : EvValid (shapeR (E := E) P s) :=
  Ev.of_forall shapeR_valid

theorem shape_evValid [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {P : Hy ℝ} {z : Hy ℂ} {s : Hy ℕ} :
    EvValid (shape (E := E) P z s) :=
  Ev.of_forall shape_valid

variable {R : Hy ℝ → Hy ℝ → Prop} {B : Budget} {P : Hy ℝ} {z : Hy ℂ}
    {u : Hy (Ground E)} {A : Hy ℝ} {s t : ℕ}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shapeR_lower (hu : GBound R (shapeR P s) u A)
    (ht : t ≤ s) : GBound R (shapeR P t) u A :=
  hu.map (.of_forall fun _ h => Exact.shapeR_lower h ht)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shape_lower [NormedSpace ℂ E]
    (hu : GBound R (shape P z s) u A)
    (ht : t ≤ s) : GBound R (shape P z t) u A :=
  hu.map (.of_forall fun _ h => Exact.shape_lower h ht)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shapeR_clm [GRel R B]
    (hu : GBound R (shapeR P s) u A) (L : E →L[ℝ] F) :
    GBound R (shapeR P s) (fun t x => L (u t x)) A := by
  obtain ⟨a, h, h'⟩ := hu
  exact ⟨‖L‖ * a, h.mono fun h => Exact.shapeR_clm h L,
    GRel.pre (B.of_bound (.const_mul _ .rfl)) h'⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.shape_clm [GRel R B]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (hu : GBound R (shape P z s) u A) (L : E →L[ℂ] F) :
    GBound R (shape P z s) (fun t x => L (u t x)) A := by
  obtain ⟨a, h, h'⟩ := hu
  exact ⟨‖L‖ * a, h.mono fun h => Exact.shape_clm h L,
    GRel.pre (B.of_bound (.const_mul _ .rfl)) h'⟩

end PRS.Outward.Exact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
