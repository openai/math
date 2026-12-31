module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import Mathlib.Analysis.Complex.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Tag
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build.Base

-- internal

/-!
# Elliptic cutoff operators (Beam.1)

`Pel.W` divides, `Pel.S` cuts. Both componentwise. We absorb the defect
of division in the driver, so leading elliptic division suffices.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel

set_option autoImplicit false

/-- Kernel action on relative coordinates.
The matrix argument gives the principal coefficients at the point of evaluation.
(The differential operator's leading part is `∑ Qᵢⱼ ∂ᵢ∂ⱼ`.)
-/
def core [Epoch] [Cur] : Pel → Mat 4 → (X 4 → ℂ) →ₗ[ℂ] ℂ := /-impl-/
  fun T q => ∑ n ∈ Build.grid, Build.slice T (Build.level (n+1)) q

@[expose] section

variable [Epoch] [Cur] (T : Pel) (Q : X 4 → Mat 4) (μ : X 4 → ℝ)

/-- Scalar operator, with activation mask `μ`. -/
def op : (X 4 → ℂ) →ₗ[ℂ] (X 4 → ℂ) where
  toFun u x := μ x • T.core (Q x) (fun w => u (x + w))
  map_add' u v := by
    funext x
    change μ x • T.core (Q x) ((fun w => u (x + w)) + (fun w => v (x + w))) = _
    rw [map_add, smul_add]; rfl
  map_smul' c u := by
    funext x
    change μ x • T.core (Q x) (c • (fun w => u (x + w))) = _
    rw [map_smul, smul_comm]; rfl

theorem op_apply (u : X 4 → ℂ) (x : X 4) :
    T.op Q μ u x = μ x • T.core (Q x) (fun w => u (x + w)) := rfl

variable {ι : Type*}

/-- Componentwise operator, e.g. for tensor fields. -/
def pi : (X 4 → ι → ℂ) →ₗ[ℂ] (X 4 → ι → ℂ) where
  toFun u x i := T.op Q μ (fun y => u y i) x
  map_add' u v := by
    funext x i
    change T.op Q μ ((fun y => u y i) + (fun y => v y i)) x = _
    rw [map_add]; rfl
  map_smul' c u := by
    funext x i
    change T.op Q μ (c • (fun y => u y i)) x = _
    rw [map_smul]; rfl

theorem pi_apply (u : X 4 → ι → ℂ) (x : X 4) (i : ι) :
    T.pi Q μ u x i = T.op Q μ (fun y => u y i) x := rfl

end
@[expose] section

variable [Epoch]

/-- Good geometry and coefficients on a view (weights allowed).

* Use caps at least `r`; this leaves room to preserve the cap despite
  some frequency spreading from the variable cutoff.
* View and weight must be stable out to `K^(-r)` (in powers), more
  than enough to localize the kernel. We state wavefront and moving
  plot estimates for `r = 1.04*z`, so the reach of their tests too
  is within range. -/
structure Ready (r : ℝ) (d : View K (X 4)) (Q : ℋ (X 4 → Mat 4)) (μ : ℋ (X 4 → ℝ)) : Prop where
  lo : 1.04 * z ≤ r
  hi : r ≤ e / 2
  ball {x y : ℋ (X 4)} (_ : d.has x) (_ : K.Bd (-r) (y - x)) :
    d.has y ∧ K.g.Dom (d.w y) (d.w x)
  principal : d.bare.Band 0 z 0 Q
  mask : d.bare.Band 0 z 0 μ

/-- Chart usable in moving plot estimates near `p`. Quantitative inverse
function estimates will be derived from just these tests. -/
structure Chart (F : ℋ (X 4 → X 4)) (p : ℋ (X 4)) : Prop where
  drift (y : ℋ (X 4)) (_ : K.Bd (-z) (y - p)) :
    K.g.Drift ⊤ F y (fun _ => K.val ^ z) (K.val ^ (-z))
  det : K.Lo 0 (jac F p).det

/-- Principal differential operator (`Q` arbitrary, not necessarily symmetric). -/
def top {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : X 4 → Mat 4) (v : X 4 → V) : X 4 → V :=
  fun x => ∑ i, ∑ j, Q x i j • pd i (pd j v) x

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel
