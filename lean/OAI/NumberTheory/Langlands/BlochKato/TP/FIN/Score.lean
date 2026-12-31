module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.RawTest
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rack
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
## External conclusions for Rack and RawTest

`Bound` is an upper bound (with columns bonus) on the scaled length
of the raw test output.

`Detect` says triviality of the transferred Rack is equivalent to
vanishing rate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN

open Filter
open scoped ENNReal Topology

variable {A : Point} {V E : Type} {x y : E → V}

/-- Length (force action via Module instance; useful for defeq performance). -/
abbrev modLen (A : Point) (X : Type) [AddCommGroup X] [Module A.R X] : ℝ≥0∞ :=
  A.length X

variable {I : Type} {u : Ultrafilter I} {s : I → ℝ≥0∞} {κ : I → Cardinal.{0}}

def RawTest.size (D : RawTest A.R x y)
    (P : Point.Transfer (fun _ => A) u s κ) (k : I → ℕ) : ℝ≥0∞ :=
  modLen P.target (P.submodule fun i => D.goal (k i))

lemma RawTest.tendsto_size (D : RawTest A.R x y)
    (P : Point.Transfer (fun _ => A) u s κ) (k : I → ℕ) :
    Tendsto (fun i => s i * modLen A (D.goal (k i))) u (𝓝 (D.size P k)) :=
  P.tendsto_submodule_length _

def RawTest.Bound (D : RawTest A.R x y) (p : ℕ) (rate : ℝ) (r : ℕ) : Prop :=
  ∀ {I : Type} {u : Ultrafilter I} {s : I → ℝ≥0∞} {κ : I → Cardinal.{0}}
    (P : Point.Transfer (fun _ => A) u s κ) (k : I → ℕ),
    Tendsto k u atTop →
    Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1) →
    D.size P k + r ≤ ENNReal.ofReal rate

def Rack.Detect (D : ℕ → Rack A.R x y) (p : ℕ) (rate : ℝ) : Prop :=
  ∀ {I : Type} {u : Ultrafilter I} {s : I → ℝ≥0∞} {κ : I → Cardinal.{0}}
    (P : Point.Transfer (fun _ => A) u s κ) (k : I → ℕ),
    Tendsto k u atTop →
    Tendsto (fun i => s i * ENNReal.ofReal (k i * Real.log p)) u (𝓝 1) →
    ((P.rack fun i => D (k i)).Trivial ↔ rate = 0)

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN
