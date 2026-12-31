module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Plot

/-!
# Blending: interpolation relation for polynomial parameter families

For V K focused-wave recursion when the input data depend polynomially
on auxiliary parameters. To solve at the next order (cap), solve on a
finite unisolvent set of nodes. Values at arbitrary parameters are then
obtained with interpolation weights. We use an abstract version `Blend`
to show all operations respect interpolation, even though the solution
procedures themselves may involve arbitrary choices.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

/-- A blending scheme. `level t` constrains an array at tick t across the
interpolation nodes, e.g., the array is values of a degree-bounded polynomial.
At cap, all arrays are allowed. `wt` are the interpolation weights for one
output point. -/
structure Blend (ι : Type) [Fintype ι] where
  cap : Tick
  pos : 0 < cap
  wt : ι → ℝ
  sum_wt : ∑ i, wt i = 1
  level : Tick → Submodule ℝ (ι → ℝ)
  const : ∀ t (a : ℝ), (fun _ => a) ∈ level t
  mono : Monotone level
  eq : ∀ {f}, f ∈ level 0 → ∀ i j, f i = f j
  level_cap : level cap = ⊤
  mul : ∀ {x y z}, Tick.Mix x y z → z ≤ cap →
    ∀ {f g}, f ∈ level x → g ∈ level y → f * g ∈ level z ∧
      (∑ i, wt i * (f i * g i)) = (∑ i, wt i * f i) * (∑ i, wt i * g i)

namespace Blend
variable {ι : Type} [Fintype ι] (B : Blend ι)

section
variable (z : Tick) {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Vector-valued array is of the specified level. -/
def Has (t : Tick) (f : ι → E) : Prop :=
  ∀ L : E →ₗ[ℝ] ℝ, (fun i => L (f i)) ∈ B.level t

/-- Interpolated value. -/
def avg (f : ι → E) : E := ∑ i, B.wt i • f i

/-- Relate an array to its interpolated value. -/
structure Rel (t : Tick) (f : ι → E) (a : E) : Prop where
  has : B.Has t f
  eq : B.avg f = a

open Rows

/-- Series interpolation through a tick. Use with `z ≤ B.cap`. -/
def RowsTo (f : ι → Rows E) (a : Rows E) : Prop :=
  ∀ j : Tone, j.tick ≤ z →
    B.Rel j.tick (fun i => coef j (f i)) (coef j a)

/-- Series interpolation through cap. -/
def RowsRel (f : ι → Rows E) (a : Rows E) : Prop :=
  B.RowsTo B.cap f a

end

/-- Taylor interpolation through a tick. Use with `z ≤ B.cap`. -/
structure Dials (z : Tick) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → ℝ × ℝ → E) (a : ℝ × ℝ → E) : Prop where
  reg : ∀ i, CAt ⊤ (f i) 0
  center : CAt ⊤ a 0
  rel : ∀ t ≤ z, B.Rel t (fun i => plotCoeff t (f i)) (plotCoeff t a)

end Blend

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
