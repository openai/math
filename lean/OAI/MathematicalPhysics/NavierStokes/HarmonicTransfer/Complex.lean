module

public import OAI.Analysis.AsymptoticField.ComplexVector
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
public import OAI.Analysis.AsymptoticField.JetTactic

/-!
# Complex modes and their real parts

Vector-valued complex profiles used in the aperture argument.
The modes have complex entries; spatial derivatives (in real
directions) use the ordinary Col calculus. Here are a few rules
for it and the linear map for taking real part. Also used outside Bore for reading real coefficients.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore

open Analysis.AsymptoticField Set

variable [Scale]

abbrev CV := Fin 3 → 𝓒

/-- Complex directional derivative of a spatial mode. -/
def der (f : AsymptoticVector3 → CV) (x : AsymptoticVector3) (h : CV) : CV :=
  ∑ j, h j • dirDerivWithin univ (asymptoticUnitVec j) f x

def re : CV →L[𝓡] AsymptoticVector3 := .pi fun i => cre.comp (.proj i)

variable {M N : ℝ}

section
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
variable [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
variable {x v : Z} {P S : Set Z}

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_cVec
    {f : Z → AsymptoticVector3} (hf : JetBound P f x M) :
    JetBound P (fun z => cVec (f z)) x M :=
  .pi hf.nonneg fun i => (hf.apply i).ofReal

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CDAt.b_cVec
    {f : Z → AsymptoticVector3} {d} (hf : HasRegularDerivAlongAt x v f d) :
    HasRegularDerivAlongAt x v (fun z => cVec (f z)) (cVec d) :=
  .pi fun i => (hf.apply i).ofReal

variable {f : Z → CV} {d : CV} {a : Z → 𝓒}

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_re
    (hf : JetBound P f x M) :
    JetBound P (fun z => re (f z)) x M :=
  .pi hf.nonneg fun i => (hf.apply i).cre

@[scoped fun_prop]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_star
    (hf : RegularOn f S) :
    RegularOn (fun z => star (f z)) S :=
  .pi fun i => (hf.apply i).star

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_star
    (hf : JetBound P f x M) :
    JetBound P (fun z => star (f z)) x M :=
  .pi hf.nonneg fun i => (hf.apply i).star

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CDAt.b_star
    (hf : HasRegularDerivAlongAt x v f d) :
    HasRegularDerivAlongAt x v (fun z => star (f z)) (star d) :=
  .pi fun i => (hf.apply i).star

@[scoped fun_prop]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.RegOn.b_mul
    (ha : RegularOn a S)
    (hf : RegularOn f S) : RegularOn (fun z => a z • f z) S :=
  .pi fun i => ha.mul (hf.apply i)

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CJet.b_mul
    (ha : JetBound P a x M)
    (hf : JetBound P f x N) : JetBound P (fun z => a z • f z) x (M * N) :=
  .pi (mul_nonneg ha.nonneg hf.nonneg) fun i => ha.mul (hf.apply i)

@[scoped jet_rule]
theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.CDAt.b_mul
    {b d} (ha : HasRegularDerivAlongAt x v a b)
    (hf : HasRegularDerivAlongAt x v f d) :
    HasRegularDerivAlongAt x v (fun z => a z • f z) (b • f x + a x • d) :=
  .pi fun i => ha.mul (hf.apply i)

end

@[scoped simp]
theorem re_star (v) : re (star v) = re v := funext fun _ => cre_star _

@[scoped simp]
theorem re_smul_cVec (x : 𝓒) (v) : re (x • cVec v) = cre x • v := by
  funext i
  change cre (x * (v i : 𝓒)) = _
  simp [cre_mul]


theorem cVec_re_of_star {v : CV} (h : star v = v) : cVec (re v) = v := by
  exact funext fun i => ofReal_cre (congrFun h i)

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
