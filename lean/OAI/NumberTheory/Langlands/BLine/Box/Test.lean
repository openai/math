module

public import OAI.NumberTheory.Langlands.BLine.Harm
public import OAI.NumberTheory.Langlands.JensenTest.Test

/-!
A box test is a Jensen test on its classical points which sees all
weakly subharmonic inequalities, with shifts the restrictions of
harmonic functions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BLine.Box

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- Classical points of a box. -/
abbrev Sample (b : Box K) := {z : K // pt z ∈ b.set}

/-- A Jensen mean test. -/
structure Test (b : Box K) extends JensenTest b.Sample where
  mem_h (f : b.Sample → ℝ) :
    f ∈ h ↔ ∃ g : K → ℝ, HarmOn b.set g ∧ f = fun z : b.Sample => g z
  good {f : K → ℝ} :
    WPSHOn b.set f → f center ≤ source (fun z : b.Sample => f z)

abbrev Test.test {b : Box K} (T : b.Test) : JensenTest b.Sample := T.toJensenTest

end OAI.NumberTheory.Langlands.BLine.Box
