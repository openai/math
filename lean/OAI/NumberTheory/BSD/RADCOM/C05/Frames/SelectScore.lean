module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Finish

/-!

# Test penalties

The finite-sample constraints; their expected infinitesimal cost.

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

variable {l : ℕ}

namespace Fast
variable {X E F G : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem cont_bilin (B : E →ₗ[ℝ] F →ₗ[ℝ] G)
    {x : X → E} {y : X → F} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun u => B (x u) (y u)) :=
  (((LinearMap.toContinuousLinearMap.toLinearMap.comp B)
    |>.continuous_of_finiteDimensional).comp hx).clm_apply hy

theorem cont_quad (q : QuadraticMap ℝ E G) : Continuous (fun x => q x) := by
  simpa only [associated_self] using cont_bilin q.associated continuous_id' continuous_id'

end Fast

attribute [local fun_prop] Fast.cont_quad Fast.cont_bilin

abbrev Test (l : ℕ) := Bool × Bool × Mesh (Param l) × Mesh (Param l)

section

variable {A : Arena κ} {m : ℕ}

namespace Shape
variable (p : Shape A m)

/-- Push columns to original domain. -/
def send (w : Col m l) : Col A.r l := (fun a => p.x (w.1 a), fun b => p.y (w.2 b))

theorem eval_send (w : Col m l) (s) :
    eval (p.send w) s = p.L (eval w s) := by
  simp [eval, L_apply, send]

@[fun_prop] theorem cont_err (i j) :
    Continuous (fun z : Param m × Param m => p.err i j z.1 z.2) := by
  simp only [err_formula]
  fun_prop

end Shape

namespace Plan
variable (p : Plan A m)

def cost (α : ℝ) (q : Test l) (w : Col m l) : ℝ :=
  let (i,j,x,y) := q
  let s := onMesh x
  let t := onMesh y
  |p.err i j (eval w s) (eval w t)| +
    |p.errorCov α w i j s t| + p.off i (eval w s) ^ 2

theorem cost_nn (α) (q : Test l) (w) : 0 ≤ p.cost α q w := by
  rcases q with ⟨_,_,_,_⟩
  simp only [cost]
  positivity

theorem cost_send (α) (q : Test l) (w) :
    (Plan.init A p.h).cost α q (p.send w) = p.cost α q w := by
  rcases q with ⟨_,_,_,_⟩
  simp only [cost, errorCov, p.toShape.eval_send]
  rfl

@[fun_prop] theorem cont_H (i j) :
    Continuous (fun z : Param m × Param m => p.H i j z.1 z.2) := by
  unfold H
  fun_prop

variable [A.Valid]

@[fun_prop] theorem ple_cost (α) (q : Test l) :
    Pleasant (p.cost α q) := by
  rcases q with ⟨_,_,_,_⟩
  unfold cost
  dsimp only [errorCov, off]
  fun_prop

@[fun_prop] theorem cont_cost (α) (q : Test l) :
    Continuous (p.cost α q) := by
  rcases q with ⟨_,_,_,_⟩
  unfold cost
  dsimp only [errorCov, off]
  fun_prop

theorem eval_off (i) (s : Param l) :
    avg (gauss _) (fun w => p.off i (eval w s) ^ 2) = (p.sizeAt s).residual i := by
  simpa only [p.dist_center, off] using p.eval_residual i s

theorem eval_E (s : Param l) :
    avg (gauss _) (fun w => A.env (p.L (eval w s))) = (p.sizeAt s).E :=
  avg_eval s (fun z => A.env (p.L z))

theorem eval_err (hs : A.Sound) (i j) (s t : Param l) :
    avg (gauss _) (fun w => |p.err i j (eval w s) (eval w t)|) ≤
      (p.sizeAt (s.1,t.2)).E + (p.sizeAt (t.1,s.2)).E := by
  rw [← p.eval_E, ← p.eval_E, ← avg_add]
  exact amono _ fun w => p.sound hs i j (eval w s) (eval w t)

end Plan
end

variable {A : ℕ → Arena κ} {u : Line} {m : ℕ → ℕ}
  {p : Plans A m} {α : ℝ}

namespace Ready
variable [∀ n, (A n).Valid] (h : Ready u p)
include h

theorem err (i j) (s t : Param l) :
    u.g (fun n => avg (gauss _) (fun w => |(p n).err i j (eval w s) (eval w t)|)) ≺ 1 := by
  have he (v : Param l) : u.g (fun n => ((p n).sizeAt v).E) ≺ 1 :=
    h.resize_E (rad_nn _) (rad_nn _)
  apply u.small (fun _ => ann _ fun _ => abs_nonneg _)
  gtrop u [h.sound.mono (fun n hs => (p n).eval_err hs i j s t),
    he (s.1,t.2), he (t.1,s.2)]

theorem cost (q : Test l) :
    u.g (fun n => avg (gauss _) ((p n).cost (p.alpha u) q)) ≺ 1 := by
  rcases q with ⟨i,j,a,b⟩
  have ho : u.g (fun n => ((p n).sizeAt (onMesh a)).residual i) ≺ 1 :=
    h.resize_residual _ _ i
  unfold Plan.cost
  gtrop u [h.err i j (onMesh a) (onMesh b), h.cov i j (onMesh a) (onMesh b), ho]
    with [Plan.errorCov, avg_pull, Plan.eval_off]

end Ready

theorem Pass.of_cost {w : FramesOn m l}
    (he : ∀ a b, u.g (fun n => ‖(p n).entry (w n) a b‖) ≼ 1)
    (hc : ∀ q, u.g (fun n => (p n).cost α q (w n)) ≺ 1) :
    Pass u p α w where
  entry := he
  meshErr i j a b := by gtrop u [hc (i,j,a,b)] with [Plan.cost]
  meshCov i j a b := by gtrop u [hc (i,j,a,b)] with [Plan.cost]
  meshOff i a := by gtrop u [hc (i,i,a,a)] with [Plan.cost]

end OAI.NumberTheory.BSD.RADCOM.Frames
