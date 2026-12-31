module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import Mathlib.Analysis.Calculus.ContDiff.Operations

-- internal

/-!
# Superposition for the linearized frozen equation

Over ℝ; no invertibility assumptions. Regularity in the perturbations
is needed for additivity (of the input jets), but not homogeneity.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen

set_option autoImplicit false

open Filter Topology

variable (s : Frozen) (g : TenF) {x : X 4} {u v : TenF}

lemma linF_apply_add (hu : CAt 2 u x) (hv : CAt 2 v x) :
    s.linF g (u + v) x = s.linF g u x + s.linF g v x := /-impl-/ by
  unfold linF varF
  rw [input_add _ hu hv, (Inp.linF_linear ..).map_add]

lemma linF_apply_sub (hu : CAt 2 u x) (hv : CAt 2 v x) :
    s.linF g (u - v) x = s.linF g u x - s.linF g v x := /-impl-/ by
  have : CAt 2 (u - v) x := hu.sub hv
  rw [eq_sub_iff_add_eq, ← linF_apply_add _ _ this hv, sub_add_cancel]

lemma linF_smul (c : ℝ) (u : TenF) : s.linF g (c • u) = c • s.linF g u := /-impl-/ by
  funext x
  simp only [linF, varF, input_smul, Pi.smul_apply]
  exact (Inp.linF_linear ..).map_smul ..

lemma linF_zero : s.linF g 0 = 0 := /-impl-/ by
  simpa using s.linF_smul g 0 0

lemma linF_zero_here (hu : u =ᶠ[𝓝 x] 0) : s.linF g u x = 0 := /-impl-/ by
  rw [linF_congr_at .rfl rfl hu, linF_zero, Pi.zero_apply]

/-- Split setting from metric in the jet. No regularity is needed. -/
lemma input_split (s : Frozen) (h : TenF) :
    s.input h = (0 : Frozen).input h + s.input 0 := /-impl-/ by
  funext x i
  cases i <;> simp [input, Inp.mk, grad4_zero, hes4_zero, data_zero]

lemma varF_lin (d s : Frozen) (g v : TenF) (y : X 4) :
    d.varF g s v y = d.linF g v y + d.varF g s 0 y := /-impl-/ by
  unfold linF varF
  rw [s.input_split v, Pi.add_apply, (Inp.linF_linear ..).map_add]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen
