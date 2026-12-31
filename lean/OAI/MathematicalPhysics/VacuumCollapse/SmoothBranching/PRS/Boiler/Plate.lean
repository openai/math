module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Pan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorDefs

/-!
# Quantitative regularity through shocks

Fields are in the outward convention. The reference, exact and smoothed
raw fields are all controlled at level one, through all ordinary orders;
the actual coefficients and the projected principal matrix can have much
larger polynomial costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Set Filter House Ultra Storm
open Render (VField)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Bill (B : Budget) (p : Hy ℕ) (f : Hy (V 4 → E)) : Prop where
  clear (k : ℕ) : Ev (Clear k p f)
  class' (k : ℕ) : Ev ((Ground.curry f).Class k univ)
  jets (k : ℕ) (x : Hy (V 4)) : jnorm k f x ≲[B] 1
  iso (k : ℕ) : Ground.curry f ≲g[B, Ground.Iso k univ] 1

structure Fraction (B : Budget) (f : Hy (V 4 → E)) : Prop where
  jets (k : ℕ) (x : Hy (V 4)) : jnorm k f x ≺[B] 1
  iso (k : ℕ) : Ground.curry f ≺₀g[B, Ground.Iso k univ] 1

structure Plate (B : Budget) (p : Hy ℕ) (g : Hy Fabric) (d : Hy VField) : Prop where
  pan (b : Bool) (k : ℕ) : Ev (Pan k p b g d)
  u (b : Bool) : Bill B p (torU b g)
  a (b : Bool) : Bill B p (aof b g)
  pde (b : Bool) : Bill B p (Pof b g d)
  c (b : Bool) : Bill B p (Cof b g d)
  x (b : Bool) : Bill B p (Xof b g d)

structure Fit (B : Budget) (g : Hy Fabric) (d : Hy VField)
    (g' : Hy Fabric) (d' : Hy VField) : Prop where
  u (b : Bool) : Fraction B (torU b g - torU b g')
  a (b : Bool) : Fraction B (aof b g - aof b g')
  pde (b : Bool) : Fraction B (Pof b g d - Pof b g' d')
  c (b : Bool) : Fraction B (Cof b g d - Cof b g' d')
  x (b : Bool) : Fraction B (Xof b g d - Xof b g' d')

/-- Assumptions on a comparison principal matrix in the chamber. -/
structure Patch (D : Desk) (b : Bool) (R : Hy (V 4 → ℝ))
    (A : Hy (V 4 → Mat 4 4)) : Prop where
  clear : Ev (∀ x, rad (sp x) ≤ 0.137 →
    GoodA (A x) ∧ ContDiffAt ℝ ∞ A x ∧ A (x + tx D.P 0) = A x)
  jets (j : ℕ) (x : Hy (V 4)) (hx : Ev (rad (sp x) ≤ 0.137)) :
    jnorm j A x ≲[Budget.poly 0 D.K] 1
  close (x : Hy (V 4)) (hx : Ev (rad (sp x) ≤ 0.137)) :
    ‖A x - aof b D.base x‖ ≺[Budget.subpow 0 D.K] 1
  weighted (x : Hy (V 4)) (hx : Ev (rad (sp x) ≤ 0.137)) :
    R x * ‖grad A x - grad (aof b D.base) x‖ ≺[Budget.subpow 0 D.K] 1

def pad : Apron 0.136 0.137 :=
  Classical.choice (Apron.nonempty (by norm_num) (by norm_num))

def expand (g : Fabric) (b : Bool) (A : V 4 → Mat 4 4) : V 4 → Mat 4 4 :=
  aof b g + pad.extend fun x t => t • (A x - aof b g x)

lemma expand_near (g : Fabric) (b : Bool) (A : V 4 → Mat 4 4)
    {x : V 4} (hx : rad (sp x) ≤ 0.136) :
    expand g b A =ᶠ[𝓝 x] A := by
  unfold expand
  refine ((EventuallyEq.refl ..).add (pad.near _ hx)).trans ?_
  filter_upwards with y
  simp

def drift (b : Bool) (g : Fabric) (d : VField) :=
  (toDiv (Ground.curry (Pof b g d))).b

/-- Comparison wave (PRS III.G). We needn't preserve the potential. -/
def q (b : Bool) (g : Fabric) (d : VField) (A : V 4 → Mat 4 4) : DivLC SymIx where
  a := Ground.curry A
  b := drift b g d
  c := 0

structure Pantry (D : Desk) : Prop where
  raw : Plate (Budget.level 1) D.p D.raw D.dRaw
  exact : Plate (Budget.level 1) D.p D.exact D.d
  base : Plate (Budget.level 1) D.p D.base D.d
  exact_near : Fit (Budget.level 1) D.exact D.d D.raw D.dRaw
  base_near : Fit (Budget.level 1) D.base D.d D.raw D.dRaw
  pan (b : Bool) : Ev (Pan ∞ D.p b D.base D.d)
  drift_clear (b : Bool) : Ev (Clear ∞ D.p (drift b D.base D.d).uncurry)
  drift_bill (b : Bool) : Bill (Budget.level 1) D.p (drift b D.base D.d).uncurry
  gust {R} {G : Hy Fabric} : D.WeightOK R → D.Gust G R →
    Plate (Budget.poly 0 D.K) D.p G D.d
  fit {R} {G H : Hy Fabric} : D.WeightOK R → D.Gust G R → D.Gust H R →
    CdNegl D.K (G - H) → Fit (Budget.poly 0 D.K) G D.d H D.d

class PlateAPI : Prop where
  pantry {D : Desk} : D.RawOK → Pantry D

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler
