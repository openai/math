module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Dock

/-!
# What it means to be recovered by slicing

A single cut in each register. Tensor by neutral register to adjust
scale. Along the limit passage:
 * generic levels pass through the bridge at all continuity cuts;
 * locally, after upper clipping, the restricted points pass in every
   window containing the range, lower tail vanishing in the metric.

We allow any family of score pairs over that same slicing.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith Filter
open scoped Ac _root_.Topology

variable {R S : Arith}

def Crop.cut {X : Row R.B} (c : Crop X) (z : X.bdl.Cut) : c.out.bdl.Cut :=
  ((c.row.bdl.map X.bdl c.i).pull z).tensor (⊤ : c.tensor.bdl.Cut)

variable [R.Full] [S.Full] [LMS.CompletionTheory.{0}]
  {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S}
  {A : I → Row R.B} {Y : S.Bundle}

/-- Signed version of Climbs, from a to b. -/
structure Settles {v : R.Place} {w : S.Place}
    (br : PlaceBridge p (fun _ => v) w) (q : Bridge p (fun i => (A i).bdl) Y)
    (a b : ℝ) (z : ∀ i, v.system (A i)) (x : w.Lat Y) : Prop where
  dry : Tendsto (fun i => dist (z i) (z i ⊔ shift 0 a)) U.f (𝓝 0)
  win : ∃ y : ∀ i, Sb (v.reduce a b (A i).bdl.obj),
    (∀ i, (v.grow a b (A i).bdl (y i)).pt = z i ⊔ shift 0 a) ∧
    w.grow a b Y (br.win q a b y) = x

variable (c : ∀ i, Crop (A i)) (q : Bridge p (fun i => (c i).out.bdl) Y)

/-- Generic recovery at continuity cuts. -/
def Recovered (f : ∀ i, Score (A i).bdl.Cut) (g : Score Y.Cut) : Prop :=
  ∀ t : ℝ, g.gt t = g.ge t →
    q.Cut (fun i => (c i).cut ((f i).ge t)) (g.ge t)

/-- Specialization is recovered by restricting the given points, above
any cutoff bounding it. In application, `z` is the specialized
Gaussian lift. -/
def Seen {v : R.Place} {w : S.Place}
    (br : PlaceBridge p (fun _ => v) w)
    (z : ∀ i, v.system (A i)) (g : Score Y.Cut) : Prop :=
  ∀ [w.canSpec.Good] ⦃a b : ℝ⦄, a ≤ b → g.InRange a b →
    Settles br q a b (fun i => (c i).cap v (z i) b)
      ((w.canSpec.prism Y).send g)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
