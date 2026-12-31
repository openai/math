module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# Moving points with specified value and derivative
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Filter Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The curve `f` passes through `x` at time `t`, with derivative `dx`. -/
structure Run (t : ℝ) (f : ℝ → E) (x dx : E) : Prop where
  eq : f t = x
  der : HasDerivAt f dx t

namespace Run
open Extensions
variable {t : ℝ} {f : ℝ → E} {x dx : E} {g : ℝ → F} {y dy : F}

theorem tend (h : Run t f x dx) : Tendsto f (𝓝 t) (𝓝 x) :=
  h.eq ▸ h.der.continuousAt

theorem here (h : HasDerivAt f dx t) : Run t f (f t) dx := ⟨rfl, h⟩

theorem const (x : E) : Run t (fun _ => x) x 0 := here (hasDerivAt_const ..)

theorem line (x dx : E) : Run 0 (fun r => x + r • dx) x dx :=
  ⟨by simp, hasDerivAt_affine ..⟩

theorem cong (h : Run t f x dx) {f' : ℝ → E} (e : f =ᶠ[𝓝 t] f') : Run t f' x dx :=
  ⟨e.eq_of_nhds.symm.trans h.eq, h.der.congr_of_eventuallyEq e.symm⟩

theorem pair (h : Run t f x dx) (k : Run t g y dy) :
    Run t (fun r => (f r, g r)) (x, y) (dx, dy) :=
  ⟨Prod.ext h.eq k.eq, h.der.prodMk k.der⟩

@[elab_without_expected_type]
theorem map (h : Run t f x dx) {v : E → F} (hv : DifferentiableAt ℝ v x) :
    Run t (fun r => v (f r)) (v x) (fderiv ℝ v x dx) :=
  ⟨congrArg v h.eq, hv.along_path h.der h.eq⟩

theorem clm (h : Run t f x dx) (A : E →L[ℝ] F) :
    Run t (fun r => A (f r)) (A x) (A dx) :=
  ⟨congrArg _ h.eq, A.hasFDerivAt.comp_hasDerivAt t h.der⟩

theorem add (h : Run t f x dx) {f' : ℝ → E} {x' dx' : E} (k : Run t f' x' dx') :
    Run t (fun r => f r + f' r) (x + x') (dx + dx') :=
  ⟨by rw [h.eq, k.eq], h.der.add k.der⟩

theorem sub (h : Run t f x dx) {f' : ℝ → E} {x' dx' : E} (k : Run t f' x' dx') :
    Run t (fun r => f r - f' r) (x - x') (dx - dx') :=
  ⟨by rw [h.eq, k.eq], h.der.sub k.der⟩

theorem mul {a b : ℝ → ℝ} {x y dx dy : ℝ}
    (h : Run t a x dx) (k : Run t b y dy) :
    Run t (fun r => a r * b r) (x*y) (dx*y + x*dy) := by
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, k⟩ := k
  exact ⟨rfl, h.mul k⟩

theorem eval {ι : Type} [Fintype ι] {f : ℝ → ι → E} {x dx : ι → E}
    (h : Run t f x dx) (i : ι) :
    Run t (fun r => f r i) (x i) (dx i) :=
  ⟨congrFun h.eq i, hasDerivAt_pi.mp h.der i⟩

theorem cons {n : ℕ} {f : ℝ → ℝ} {a da} (h : Run t f a da)
    {g : ℝ → X n} {x dx} (k : Run t g x dx) :
    Run t (fun u => X.cons (f u) (g u)) (X.cons a x) (X.cons da dx) :=
  ⟨by rw [h.eq, k.eq], h.der.xcons k.der⟩

theorem tail {n : ℕ} {f : ℝ → X (n+1)} {x dx : X (n+1)}
    (h : Run t f x dx) :
    Run t (fun r => X.tail (f r)) (X.tail x) (X.tail dx) :=
  ⟨congrArg _ h.eq, h.der.xtail⟩

theorem clmApply {f : ℝ → E →L[ℝ] F} {a da : E →L[ℝ] F} {g : ℝ → E}
    (hf : Run t f a da) (hg : Run t g x dx) :
    Run t (fun r => f r (g r)) (a x) (da x + a dx) := by
  obtain ⟨rfl, hf⟩ := hf
  obtain ⟨rfl, hg⟩ := hg
  exact ⟨rfl, hf.clm_apply hg⟩

/-- When the map is linear in its first argument. -/
@[elab_without_expected_type]
theorem act (h : Run t f x dx) (k : Run t g y dy) {v : E → F → G}
    (hv : DifferentiableAt ℝ (Function.uncurry v) (x, y))
    (hl : ∀ r : ℝ, v (x + r • dx) y = v x y + r • v dx y) :
    Run t (fun r => v (f r) (g r)) (v x y)
      (v dx y + fderiv ℝ (v x) y dy) := by
  have d := ((line x dx).pair (const y)).map hv
  have e := d.der.unique
    ((line (v x y) (v dx y)).der.congr_of_eventuallyEq (Eventually.of_forall hl))
  have s := (h.pair k).map hv
  rw [show (dx, dy) = (dx, 0)+(0, dy) by simp, map_add, e, ← fderiv_right hv] at s
  exact s

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
