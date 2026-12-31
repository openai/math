module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords

/-! # Wave principal part

Shared notation in finite coordinates. Use `grad` for the array of first partials of a
field (a covector for scalar fields, not raised to a vector). In `wavePrincipal a u`,
`a` has **upper** indices (in particular use the *inverse* of a metric); `u` can be
vector-valued.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def grad (u : V n → E) (x : V n) (i : Fin n) : E :=
  pd i u x

def wavePrincipal (a : Mat n n) (u : V n → E) (x : V n) : E :=
  ∑ i, ∑ j, a i j • pd i (pd j u) x

open Filter
open scoped Topology

theorem grad_congr {u v : V n → E} {x : V n} (h : u =ᶠ[𝓝 x] v) :
    grad u x = grad v x := by
  funext i
  unfold grad pd
  rw [h.fderiv_eq]

theorem wavePrincipal_congr (a : Mat n n) {u v : V n → E} {x : V n} (h : u =ᶠ[𝓝 x] v) :
    wavePrincipal a u x = wavePrincipal a v x := by
  have hj (j) : pd j u =ᶠ[𝓝 x] pd j v := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact congrFun (grad_congr hy) j
  have hij (i j) : pd i (pd j u) x = pd i (pd j v) x :=
    congrFun (grad_congr (hj j)) i
  simp only [wavePrincipal, hij]

theorem grad_translate (u : V n → E) (c x : V n) :
    grad (fun y => u (y + c)) x = grad u (x + c) := by
  funext i
  unfold grad pd
  rw [fderiv_comp_add_right]

theorem wavePrincipal_translate (a : Mat n n) (u : V n → E) (c x : V n) :
    wavePrincipal a (fun y => u (y + c)) x = wavePrincipal a u (x + c) := by
  have hj (j) : pd j (fun y => u (y + c)) = fun y => pd j u (y + c) :=
    funext fun y => congrFun (grad_translate u c y) j
  have hij (i j) : pd i (pd j (fun y => u (y + c))) x = pd i (pd j u) (x + c) := by
    rw [hj]
    exact congrFun (grad_translate (pd j u) c x) i
  simp only [wavePrincipal, hij]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
