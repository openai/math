module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareWind

/-!
# Analytic families for emission

In a calculation (e.g., solving in a station chamber) we can carry a whole finite
list of analytic parameters. The *key* includes the sky of the chamber calculation,
and an arbitrary number of additional passive parameters. For instance: a label
angle that we can use to identify interactions; a slider for interpolating between
settings of controls.

Here we collect conventions for the fields used in ADS demit. A line is a spacetime
matrix field for each key. We will work with lines with a width, i.e. joint analytic
dependence, usually on all spacetime and for **all** keys.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

open Studio

variable [Zoom]

abbrev Lens (τ : Type) := Fin 3 ⊕ τ
abbrev Key (τ : Type) := Lens τ → K

abbrev Line (τ : Type) := Key τ → MF
abbrev Bench (τ : Type) := Seat Unit (Lens τ)
abbrev Cloth (σ τ : Type) := Tape σ Unit (Lens τ)

variable {τ : Type}

def sky (k : Key τ) : Sky := k ∘ Sum.inl
def pass (k : Key τ) : τ → K := k ∘ Sum.inr
def key (p : τ → K) (a : Sky) : Key τ := Sum.elim a p
def lens (b : Bench τ) : Sky := sky b.2

@[simp] theorem sky_key (p : τ → K) (a : Sky) : sky (key p a) = a := rfl
@[simp] theorem pass_key (p : τ → K) (a : Sky) : pass (key p a) = p := rfl
@[simp] theorem key_eta (k : Key τ) : key (pass k) (sky k) = k :=
  funext fun i => by cases i <;> rfl

def Symm (f : Line τ) : Prop := ∀ k x, (f k x).IsSymm
def Taped {σ : Type} (P : Cloth σ τ) (d : MI σ) (f : Line τ) : Prop :=
  OnTape P d (fun b => f b.2)

variable [Request] [Design] [Forecast] in
/-- Fresh work: supported in the working region. -/
def Fresh (p : Frame) (f : Line τ) : Prop :=
  ∀ k, Function.support (f k) ⊆ p.work

variable [Finite τ]

theorem lens_mild : Mild (lens (τ := τ)) := by
  classical
  intro _ i
  refine ⟨0, fun j => if j = Sum.inl i then 1 else 0, fun j => ?_, fun k => ?_⟩
  · beta_reduce
    split
    · exact Price.one
    · exact Price.zero
  · change k (Sum.inl i) = _
    simp

def Width (w : ℝ) (f : Line τ) : Prop := UniformZ w (Function.uncurry f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict
