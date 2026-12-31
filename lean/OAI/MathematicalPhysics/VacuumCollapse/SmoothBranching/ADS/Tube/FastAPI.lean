module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectPastTubeWardLines
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileHarmonic

/-!
# The fast polarization solver

Transporting a pure-charge hard mode, including transverse
dispersion. Here is the lemma we prove for a linear model equation
(for tube continuation, ADS).

The input and output are fields, before multiplying by the fast
oscillation. Input: a kinetic cokernel residual (two complex components).
Output: an update of the potential, in TT polarization. For the
estimates we assume the residual has a certain form:

* Roughly, a certain polarized amplitude A (plus first complementary
  correction) would give that residual in the linearized equation,
  up to allowed errors. The cokernel kills the principal symbol; the
  operator we specify is essentially the contribution of the **slow**
  differentiation. Treat the rectified rays as exact and count speed
  differences etc. among the errors.
* Errors are allowed size 0 (hence, think: subpower); for an improved
  estimate we require better at late times.

We need this as a *preconditioner* (the linear update). Thus we don't
demand that it solve even the model equation exactly. We want it to
return something close to A, in the improved case when also A is
pure TT-polarized with zero initial data. And we want it to be
injective modulo negligible errors, in order to use for fixed points.

See `Seam` for the setup, `Ward.Lines` for symbol fields, `Profile.Harmonic`
for complex extensions (`playC`, `rotC`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra CEFE
open scoped ContDiff FastInstances FastInstances.Normed Fleet

namespace Fast

abbrev Signal := CX (V 2)

/-- Slow linear kinetic operator (potential to kinetic row), without the
principal symbol contribution of the fast oscillation. -/
def slowR [Load] (a : Fld Pot) : Fld (Tri HP) :=
  let l y := kinetic (refSol y).e (a y)
  fun x => d₂ (parts l x) + Hℓ (refSol x).U (l x)

def slow [Load] (a : Fld (CX Pot)) : Fld (CX (Tri HP)) :=
  fun x => (slowR (fun y => (a y).1) x, slowR (fun y => (a y).2) x)

variable [Setup]

section
variable [UIdx] [Load]

/-- After one complement correction. -/
def correct (k : Charge) (A : Fld (CX Pot)) : Fld (CX Pot) :=
  fun x => A x + w^2 • rotC (playC (Lines.cmpH k x) (slow A x))

/-- Predicted cokernel residual. -/
def predict (k : Charge) (A : Fld (CX Pot)) : Fld Signal :=
  fun x => playC (Lines.cok k x) (slow (correct k A) x)

/-- Exactly TT on the slab. -/
def PureTT (k : Charge) (A : Fld (CX Pot)) : Prop :=
  ∀ x ∈ slab, playC (Lines.tt k x) (A x) = A x

end

section
variable [Pick]

/-- The input t is modeled by A. -/
structure Model (s : Bool) (k : Hy Charge) (t : HF Signal) (A : HF (CX Pot)) : Prop where
  single : Ev (Single s k)
  band : Ev (Band k)
  input : Mild (Speck q s) t
  input_past : Ev (past.EqOn t 0)
  amp : Speck q s 0 A
  polar : Ev (∀ x ∈ slab, Lines.Polar s x (A x).1 ∧ Lines.Polar s x (A x).2)
  error (x : Hy (V 4)) : Ev (x ∈ slab) → Size 0 (t x - predict k A x)

/-- The additional conditions for the improved estimate. -/
structure Boost (k : Hy Charge) (t : HF Signal) (A : HF (CX Pot)) : Prop where
  polarized : Ev (PureTT k A)
  init : Ev (∀ x : V 4, x 0 = firstTime → A x = 0)
  late (x : Hy (V 4)) :
    Ev (x ∈ slab ∧ separated ≤ x 0) → Size (b/10) (t x - predict k A x)

/-- Conclusions about the output u for input t. -/
structure Effect (s : Bool) (k : Hy Charge) (t : HF Signal) (A u : HF (CX Pot)) : Prop where
  profile : Speck q s 0 u
  polarized : Ev (PureTT k u)
  on_past : Ev (past.EqOn u 0)
  reflects : Ghost (Spot slab 1) u → Ghost (Spot slab 1) t
  gain (hb : Boost k t A) : Speck q s (b/100) (u - A)

end

abbrev Solver := Hy (Par → Charge → Fld Signal →ₗ[ℝ] Fld (CX Pot))

structure Works (row : Solver) : Prop where
  family : Ev (∀ k (t : Par → Fld Signal), Family t → Family (fun p => row p k (t p)))
  reality : Ev (∀ p k (t : Fld Signal), row p (-k) (conjC ∘ t) = conjC ∘ row p k t)
  silent : Ev (∀ p k, ¬(Band k ∧ ∃ s, Single s k) → row p k = 0)
  estimates [Pick] {s : Bool} {k : Hy Charge} {t : HF Signal} {A : HF (CX Pot)}
      (h : Model s k t A) :
    Effect s k t A (row param k t)

end Fast

/-- Fast polarization lemma. -/
class FastAPI : Prop where
  solve [Setup] [Ready] : ∃ row, Fast.Works row

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
