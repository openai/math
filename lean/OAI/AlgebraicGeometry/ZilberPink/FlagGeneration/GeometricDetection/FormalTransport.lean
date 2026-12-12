module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Framed
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TransportLaws
public import Mathlib.RingTheory.PowerSeries.Derivative
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Laurent filtrations from transport along a formal arc
-/

open Matrix PowerSeries
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags

open scoped LaurentSeries Polynomial

variable {K C : Type} [Field K] [Field C] {n : Type}
variable {Y : Type*}

/-- Underlying single rational function agreeing with formal data `f`
and specialized data `b y`, at parameter `z y`. -/
def RationalSpecialization (σ : K →+* C) (z : Y → C) (f : K⟦X⟧) (b : Y → C) : Prop :=
  ∃ p q : K[X],
    q.eval 0 ≠ 0 ∧ (q : K⟦X⟧) * f = p ∧
    ∀ y, q.eval₂ σ (z y) ≠ 0 ∧ q.eval₂ σ (z y) * b y = p.eval₂ σ (z y)

def SpecializesOn (σ : K →+* C) (S : Set C) (f : K⟦X⟧) (b : C → C) : Prop :=
  RationalSpecialization σ (fun y : S => y.1) f (fun y => b y.1)

/-- Formal arc data. `ω` means connection evaluated on ∂s. -/
structure FormalTransport (K : Type) [Field K] (n : Type) where
  ω : Matrix n n K⟦X⟧
  G : Matrix n n K⟦X⟧
  e : n → ℤ

namespace FormalTransport

variable [DecidableEq n] [Fintype n] (W : FormalTransport K n)

def Ready := IsUnit W.G

/-- Transport along the arc (oriented to center). -/
def P : Matrix n n K⟦X⟧ :=
  Classical.epsilon fun p => p.map constantCoeff = 1 ∧ p.map (derivative (R := K)) = p * W.ω

/-- Regular-series matrix realizing the arc flag. -/
def M : Matrix n n K⟦X⟧ := W.P * W.G

/-- Formal arc flag. -/
def F : ModuleFlag K⸨X⸩ n := framed (W.M.map (algebraMap _ _)) W.e

variable [CharZero K]

lemma init_ode :
    W.P.map constantCoeff = 1 ∧ W.P.map (derivative (R := K)) = W.P * W.ω :=
  Classical.epsilon_spec (IVP.solve W.ω 1).exists

lemma init : W.P.map constantCoeff = 1 := W.init_ode.1
lemma ode : W.P.map (derivative (R := K)) = W.P * W.ω := W.init_ode.2

lemma unit_P : IsUnit W.P := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det]
  rw [← isUnit_iff_isUnit_det, RingHom.mapMatrix_apply, W.init]
  exact isUnit_one

lemma init_M : W.M.map constantCoeff = W.G.map constantCoeff := by
  rw [M, Matrix.map_mul, W.init, one_mul]

variable {W}

omit [CharZero K] in
lemma Ready.unit (h : W.Ready) : IsUnit W.G := h

lemma Ready.unit_M (h : W.Ready) : IsUnit W.M := W.unit_P.mul h.unit

lemma Ready.sp (h : W.Ready) :
    W.F.sp = framed (W.G.map constantCoeff) W.e := by
  rw [← W.init_M]
  exact ModuleFlag.sp_framed h.unit_M.unit _

lemma Ready.good (h : W.Ready) : W.F.Good :=
  ModuleFlag.frame_good (h.unit_M.map ((algebraMap K⟦X⟧ K⸨X⸩).mapMatrix)) W.e
