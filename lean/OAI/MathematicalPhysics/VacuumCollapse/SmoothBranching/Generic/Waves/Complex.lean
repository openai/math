module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.BurstCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Real and complex probe waves

The incoming construction uses real profiles and complex oscillations.
The real wave equation is passed through any real linear functional
on the complex values, in particular to the cosine/sine channels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Filter WJ CVec
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F)

def jetLinear (j : Jet1 E) : Jet1 F := (L j.1, L ∘ j.2)

def jetLinear2 (j : Jet2 E) : Jet2 F := (jetLinear L j.1, fun a b => L (j.2 a b))

lemma j1_linear {f : V 4 → E} {x} (h : DifferentiableAt ℝ f x) :
    j1 (L ∘ f) x = jetLinear L (j1 f x) :=
  Prod.ext rfl (funext fun _ => pd_clm_comp L h)

lemma j2_linear {f : V 4 → E} {x} (h : ContDiffAt ℝ 2 f x) :
    j2 (L ∘ f) x = jetLinear2 L (j2 f x) :=
  Prod.ext (j1_linear L (h.differentiableAt (by decide)))
    (funext fun i => funext fun j => pds_clm_comp (l := [i,j]) L h)

lemma crossJet_linear (ξ : Cov) (j : Jet1 E) :
    jetLinear2 L (crossJet ξ j) = crossJet ξ (jetLinear L j) := by
  simp [crossJet, jetLinear2, jetLinear, modGrad, Function.comp_def]
  rfl

def fanout {ι : Type*} [Fintype ι] :
    (ι → E) →L[ℝ] (ι → F) :=
  ContinuousLinearMap.pi fun i => L.comp (ContinuousLinearMap.proj i)

end

variable {ι : Type*} [Fintype ι]

namespace ChangeScalar

variable (E F : Type*) [NormedRing E] [NormedAlgebra ℝ E]
    [NormedRing F] [NormedAlgebra ℝ F]

def over (l : LC ι ℝ) : LC ι E :=
  (l.a, fun i => (l.b i).map (algebraMap ℝ E), l.c.map (algebraMap ℝ E))

variable {E F}

lemma vec (L : E →L[ℝ] F) (m : Matrix ι ι ℝ) (v : ι → E) :
    fanout L (m.map (algebraMap ℝ E) *ᵥ v) = m.map (algebraMap ℝ F) *ᵥ fanout L v := by
  funext i
  change L (∑ j, (algebraMap ℝ E (m i j)) * v j) = ∑ j, (algebraMap ℝ F (m i j)) * L (v j)
  simp_rw [← Algebra.smul_def, map_sum, map_smul]

lemma resid (L : E →L[ℝ] F) (l : LC ι ℝ) (j : Jet2 (ι → E)) :
    fanout L ((over E l).resid j) = (over F l).resid (jetLinear2 (fanout L) j) := by
  simp only [LC.resid, LC.lower, boxJet, map_neg, map_add, map_sum, map_smul,
    over, LC.a, LC.b, LC.c, vec]
  rfl

lemma trans (L : E →L[ℝ] F) (l : LC ι ℝ) (ξ : Cov) (j : Jet1 (ι → E)) :
    fanout L ((over E l).transport ξ j) = (over F l).transport ξ (jetLinear (fanout L) j) := by
  rw [LC.transport, LC.transport, resid, crossJet_linear]

end ChangeScalar

section Window
variable (L : ℂ →L[ℝ] ℝ)

lemma resid_window (l : LC ι ℝ) (j : Jet2 (ι → ℂ)) :
    fanout L (l.toComplex.resid j) = l.resid (jetLinear2 (fanout L) j) :=
  ChangeScalar.resid L l j

lemma transport_window (l : LC ι ℝ) (ξ : Cov) (j : Jet1 (ι → ℂ)) :
    fanout L (l.toComplex.transport ξ j) = l.transport ξ (jetLinear (fanout L) j) :=
  ChangeScalar.trans L l ξ j

lemma emit_window (l : V 4 → LC ι ℝ) {f : V 4 → ι → ℂ} {x}
    (h : ContDiffAt ℝ 2 f x) :
    fanout L (emit l f x) = (l x).resid (j2 (fanout L ∘ f) x) := by
  rw [j2_linear _ h, emit, resid_window]

end Window

section Projections
variable (l : V 4 → LC ι ℝ) {f : V 4 → ι → ℂ} {x : V 4}

lemma reV_emit (h : ContDiffAt ℝ 2 f x) :
    reV (emit l f x) = (l x).resid (j2 (reV ∘ f) x) :=
  emit_window Complex.reCLM l h

lemma imV_emit (h : ContDiffAt ℝ 2 f x) :
    imV (emit l f x) = (l x).resid (j2 (imV ∘ f) x) :=
  emit_window Complex.imCLM l h

lemma ofRealV_emit {u : V 4 → ι → ℝ} (h : ContDiffAt ℝ 2 u x) :
    ofRealV ((l x).resid (j2 u x)) = emit l (ofRealV ∘ u) x := by
  change _ = emit l (fanout Complex.ofRealCLM ∘ u) x
  rw [emit, j2_linear _ h]
  exact ChangeScalar.resid Complex.ofRealCLM (l x) (j2 u x)

lemma emit_comm (L : ℂ →L[ℝ] ℂ) (h : ContDiffAt ℝ 2 f x) :
    fanout L (emit l f x) = emit l (fanout L ∘ f) x := by
  rw [emit, emit, j2_linear _ h]
  exact ChangeScalar.resid L (l x) (j2 f x)

lemma star_emit (h : ContDiffAt ℝ 2 f x) :
    star (emit l f x) = emit l (star f) x :=
  emit_comm l Complex.conjCLE.toContinuousLinearMap h

end Projections

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves
