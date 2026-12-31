module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Short
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale

/-!
# Interior stability on the calendar

Here we formulate the result ensuring `Plant.Stable`, using formal
impulse responses in the prototype construction.

* The analytic work up to logarithmic durations is through `Short.API`.
* Stability over much longer durations is obtained via substitution
  of the impulse responses, which offloads the mid-frequency dynamics
  to the same prototype construction.
* Via the nonlinear theorem `PlantAPI` this allows infinite duration
  control of exact solutions launched sufficiently close.
* The formal impulse solver is asked to respond to a type-1 force pulse.
  We actually phrase this as an estimate on nonlinear changes to the
  prototype; sufficiently small finite differences suffice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Long

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

open PDE Ultra CPU
open Param (YY)

local notation "X" => V 4
local notation "Y" => V 3
local notation "Z" => V 10
local notation "Field" => X → Z

section
variable [Clock]

/-! ## Germ-side hypothesis -/

section

/-- Nonlinear impulse response tests in a local window model.

`u` is the prototype; `A` the actual acceleration operator.
All times in this definition are absolute.
-/
def Drivable (u : Hy Field) (A : Hy ((Field) → Field)) : Prop :=
  ∀ [Scale] (t : Hy ℝ), Alive t →
  ∀ (g : Hy Field),
    Ev (ContDiff ℝ ∞ g) →
    Ev (∀ x, g x ≠ 0 → |x 0 - t| ≤ Real.sqrt L) →
    (∃ B : Hy ℕ, Std YY B ∧ ∀ k : Hy ℕ, Std YY k →
      Ev (∀ x, jnorm k g x ≤ (hh^(B+k))⁻¹)) →

    ∀ j N : Hy ℕ, Std YY j → Std YY N →
    ∃ n : Hy ℕ, Std YY n ∧ Ev (N ≤ n) ∧
    ∃ v : Hy Field, ∀ x : Hy X, (x 0 - t ≲[powb] 1) → Ev (rad (sp x) ≤ 0.132) →
      Ev (ContDiffAt ℝ ∞ v x ∧ jnorm j (v-u) x ≤ hh^(3*n)) ∧
      (jnorm j (A v - hh^(4*n) • g) x ≺[powb] 1) ∧
      (∀ c : Hy ℝ, Std YY c → Ev (0 < c) →
        Ev (x 0 - t ≤ -c*L ∨ L^4 ≤ x 0 - t) →
        jnorm j (v-u) x ≺[powb] 1)

end

/-! ## Torus-side hypotheses -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Matching of the torus plant residual with the actual acceleration on
a cycle. u is the prototype used for centering. -/
def Agrees (s : Plant P) (i : ℕ) (u : Field) (A : (Field) → Field) (r : ℝ) : Prop :=
  let R := {x : X | x 0 ∈ s.I ∧ rad (sp x) < 0.1312}
  let absTime := fun x : X => x + tx (i*s.T) 0
  ∀ v w,
    s.Small r 0 w →
    (∀ x ∈ R, ContDiffAt ℝ ∞ v (absTime x) ∧ w x = (v-u) (absTime x)) →
    ∀ x ∈ R, s.W.resid (s.param i 0 w) w x = -(A v) (absTime x)

/-- Block look-back. -/
def back (b : ℕ) (h : ℝ) : ℕ :=
  b - ⌊(Short.span h)^5⌋₊

/-- Auxiliary hypotheses on the abstract clock at the ends. -/
structure Ends : Prop where
  early : ¬Late 0
  late : ∃ t : Hy ℝ, Ev (Param.Y ≤ yr t)
  anti : Ev (Antitone hc)
  tends : Ev (Tendsto hc atTop (𝓝 0))

/-- Related prototypes (e.g., final extra smoothing). -/
def Close (u v : Hy Field) : Prop :=
  ∀ [Scale] (x : Hy X), Alive (x 0) → Ev (rad (sp x) ≤ 0.132) →
    Ev (ContDiffAt ℝ ∞ u x ∧ ContDiffAt ℝ ∞ v x) ∧
    ∀ k : Hy ℕ, Std YY k → jnorm k (u-v) x ≺[powb] 1

/-- Tests independent of the plant's cutoff, order and small parameter. -/
structure Tests (s : Hy (Plant P)) (f : Hy (Short.Frame P))
    (v : Hy Field) (A : Hy ((Field) → Field)) : Prop where
  hardware : Std YY s.toHardware
  frame : Std YY f
  valid : Ev (Short.Valid s.toHardware f)
  coeff [Scale] (i : Hy ℕ) : Alive (i*s.T) →
    ∀ M : Hy ℕ, Std YY M → Ev (Short.Coeff s f i hh M)
  seam (i : Hy ℕ) : Late (i*s.T) →
    Ev (EqOn (fun x => s.base i (x + tx s.T 0))
      (s.base (i+1)) (slab (Ioo (-s.o) s.o)))
  residual [Scale] (i : Hy ℕ) : Alive (i*s.T) →
    ∀ (k : Hy ℕ), Std YY k → ∀ (x : Hy X), Ev (x ∈ slab s.I) →
      jnorm k (s.defect i) x ≺[powb] 1
  sensor (i : Hy ℕ) : Late (i*s.T) → ∀ (k : Hy ℕ), Std YY k →
    ∃ r C : Hy ℝ, Std YY r ∧ Std YY C ∧
      Ev (0 < r ∧ 0 < C ∧ s.ParamRegular r i ∧ s.ReadingEst r k C i ∧
        Agrees s i v A r)
  geometry (η : Hy ℝ) : Std YY η → Ev (η ∈ Ioc 0 1) →
    ∃ Q : Hy ℝ, Std YY Q ∧ Ev (0 < Q) ∧ ∀ a b : Hy ℕ,
      Ev (Param.Y ≤ yr (b*s.T)) → Ev (a ∈ Icc (back b (hc (b*s.T))) b) →
      Ev (Short.Geometry s f a b (hc (b*s.T)) η Q)

def installed (H : Hy (Hardware P)) (p : Hy (Program P)) (χ : Hy (Y → ℝ))
    (j d : Hy ℕ) : Hy (Plant P) :=
  H.plant p χ j fun i => hc (i*H.T)^d

end

/-- Stability theorem in the ultrapower. -/
class API : Prop where
  stable [Clock] [ClockOK] (ends : Ends)
      {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      (H : Hy (Hardware P)) (p : Hy (Program P)) (f : Hy (Short.Frame P))
      (u v : Hy Field) (A : Hy ((Field) → Field))
      (close : Close u v) (drive : Drivable u A)
      (tests : Tests (H.plant p 0 0 0) f v A)
      (m : Hy ℕ) (hm : Std YY m) :
    ∃ (χ : Hy (Y → ℝ)) (j : Hy ℕ), Std YY χ ∧ Std YY j ∧
      Ev (Short.Cutoff χ ∧ m ≤ j) ∧
      ∀ k : Hy ℕ, Std YY k → ∃ d : Hy ℕ, Std YY d ∧ Ev (k ≤ d) ∧
        let s : Hy (Plant P) := installed H p χ j d
        Ev (s.Sound → s.Stable)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Long
