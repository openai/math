module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Modular.ModularCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.JCore

/-! # Proximal iteration, core definitions

At each fixed radius, take the W center of the current field’s values on
the boundary of each disk and mix it with the input value at the center of
that disk. Iterate to a fixed point, then let the radius tend to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Modular
open scoped UpperHalfPlane

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

/-- Time-step. -/
def time : ℝ := 1 / 10000

lemma time_pos : 0 < time := by unfold time; norm_num

def coeff : ℝ := 2 * time

lemma coeff_pos : 0 < coeff := mul_pos (by norm_num) time_pos

namespace Heat

/-- Standard disk coordinate, rescaled to pseudohyperbolic radius r. -/
def pane (r : ℝ) (p : ℍ) (z : ℂ) : ℍ :=
  chart (p.re + p.im * (Complex.I * ((1 + r*z)/(1 - r*z))))

def rho (r : ℝ) : ℝ := r^2 / time

def delta (r : ℝ) : ℝ := rho r / (1 + rho r)

/-- W circle center. -/
def disk (r : ℝ) (f : ℍ → X) (p : ℍ) : X :=
  W.center (f ∘ pane r p)

/-- Operator (a strict contraction on bounded-distance fields). -/
def update (r : ℝ) (f g : ℍ → X) (p : ℍ) : X :=
  mix (delta r) (disk r g p) (f p)

/-- Fixed point. -/
def sweep (r : ℝ) (f : ℍ → X) (p : ℍ) : X :=
  letI : Nonempty X := ⟨f p⟩
  limUnder atTop (fun n : ℕ ↦ (update r f)^[n] f p)

/-- Proximal point. -/
def step (f : ℍ → X) (p : ℍ) : X :=
  letI : Nonempty X := ⟨f p⟩
  limUnder (𝓝[>] 0) (fun r ↦ sweep r f p)

end Heat

/-- `prox T` is T iterations of the proximal step. -/
def prox (T : ℕ) (f : ℍ → X) : ℍ → X :=
  Heat.step^[T] f

@[simp] lemma prox_zero (f : ℍ → X) : prox 0 f = f := rfl

lemma prox_add (T S : ℕ) (f : ℍ → X) :
    prox (T+S) f = prox T (prox S f) := Function.iterate_add_apply ..

lemma prox_succ (T : ℕ) (f : ℍ → X) :
    prox (T+1) f = Heat.step (prox T f) := by rw [Nat.add_comm, prox_add]; rfl

/-- A Lipschitz field for which the universal proximal iteration succeeds.
In particular applies to bounded finite-period Lipschitz fields. -/
structure Cool (f : ℍ → X) : Prop where
  lipschitz : ∃ L, LipschitzWith L f
  converges (T : ℕ) (p : ℍ) :
    Tendsto (fun r ↦ Heat.sweep r (prox T f) p) (𝓝[>] 0) (𝓝 (prox (T+1) f p))

end Modular
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
