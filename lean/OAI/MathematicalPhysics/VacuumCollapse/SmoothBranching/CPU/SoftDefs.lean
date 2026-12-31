module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbDefs

/-!
# Some common types for both sides of replay

We are solving the germ equation (Vc). This is the stage on a
calendar after calendar controls have been designed. There are
two main fields:

* one with estimates through many derivatives (the **soft** field);
* one costing more but with lesser derivative control,
  the high-frequency field.

In the assembly (Cl4) we are going to splice at exponent `b` and
compare the two using another splice on the overlap. In particular,
the high-frequency waves must have written, long ago, what we need to
see on the soft side now. That was arranged by the controls!
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Param

/-- Chamber field on ten components. -/
abbrev Fld := V 4 → EAlg.Ten ℝ
abbrev CFld := V 4 → EAlg.Ten ℂ

/-- Frequency exponent measured in the window scale.
By adding one, we collect all bounded frequencies (and all with
subpower growth) at exponent zero. -/
def Freq [Scale] {E : Type} [Norm E] (k : Hy E) (r : Hy ℝ) : Prop :=
  Std YY r ∧ ‖k‖ + 1 ≐[sub] hh ^ (-r)

/-- Within the duration of log-time estimates. -/
def NearTime [Scale] (t u : Hy ℝ) : Prop :=
  u - t ≲[Budget.level YY] L

/-- Many derivatives, available on station fields. -/
@[upar_def] def health : Hy ℕ := S - 1000

/-- Slightly fewer for some of the comparisons. -/
@[upar_def] def healthLo : Hy ℕ := health - 1000 * A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cost lower bound at a frequency. -/
def Pays [Scale] (f : Hy (V 4 → E)) (x k : Hy (V 4)) (a : Hy ℝ) : Prop :=
  ∀ d : Hy ℝ, Std YY d → FoundR 0 f x k d → Ev (a ≤ d)

section

variable [Clock]

/-- Jet bound on a window at t. -/
def WindowJet [Scale] (t : Hy ℝ) (k : Hy ℕ) (p a : Hy ℝ)
    (f : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), InCh x → NearTime t (x 0) → Jet k p a f x

/-- Jet bound over the chamber. -/
def DiskJet (k : Hy ℕ) (p a : Hy ℝ) (f : Hy (V 4 → E)) : Prop :=
  Scaled (∀ x : Hy (V 4), InCh x → Jet k p a f x)

/-- Forcing ball at cost `a`. -/
def Force (a : Hy ℝ) (R : Hy Fld) : Prop :=
  Ch b a R ∧ DiskJet (S+1000) 0 a R

/-- Splice soft and high fields. -/
def pickup : Hy (Fld → Fld → Fld) := fun Bs H =>
  H + low b (Bs - H)

end

/-- The low solver's switched field, here as a function of the
forcing input R. -/
class Servo where
  sw : Hy (Fld → Fld)

/-- Final prototype (germ solver). -/
class Prototype where
  solve : Hy (Fld → Fld)

export Servo (sw)
export Prototype (solve)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
