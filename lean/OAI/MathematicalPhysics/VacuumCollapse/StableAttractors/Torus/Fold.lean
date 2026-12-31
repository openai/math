module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Choosing representatives on the torus

The half-open cube gives unique representatives. `Fold.rep` takes the
representative, `Fold.space` does it in the spatial variables only. We
also see that the latter gives honest local translations after composing
with a function constant in a collar.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold

set_option autoImplicit false

open Filter
open scoped Topology Real

variable {d : ℕ}

/-- Winding back into the cube. -/
def wind (x : X d) : Z d := Classical.epsilon fun k => x + step k ∈ cube d

/-- Fold into the half-open cube. -/
def rep (x : X d) : X d := x + step (wind x)

theorem rep_mem (x : X d) : rep x ∈ cube d :=
  Classical.epsilon_spec (existsUnique_cube x).exists

theorem wind_eq {x : X d} {k : Z d} (h : x + step k ∈ cube d) : wind x = k :=
  (existsUnique_cube x).unique (rep_mem x) h

theorem rep_of_mem {x : X d} (hx : x ∈ cube d) : rep x = x := by
  rw [rep, eq_zero_of_step_mem_cube hx (rep_mem x), step_zero, add_zero]

theorem per_rep : Per (rep (d := d)) := by
  intro x k
  have h : wind x = k + wind (x + step k) := wind_eq (by
    rw [step_add, ← add_assoc]; exact rep_mem _)
  rw [rep, rep, add_assoc, ← step_add, ← h]

theorem rep_or {δ : ℝ} {x : X d} (hx : ‖x‖ ≤ π+δ) :
    rep x = x ∨ ‖rep x‖ ∈ Set.Icc (π-δ) π ∧ ‖x‖ ∈ Set.Icc π (π+δ) := by
  by_cases h : wind x = 0
  · left; simp [rep, h]
  have hs := norm_le_of_mem_cube (rep_mem x)
  have ha : 2*π ≤ ‖rep x‖ + ‖x‖ := by
    apply le_trans _ (norm_sub_le ..)
    rw [rep, add_sub_cancel_left]
    exact norm_step_ge h
  exact .inr ⟨⟨by linarith, hs⟩, by linarith, hx⟩

theorem comp_rep_eq {E : Type*} {f : X d → E} {c : E} {δ : ℝ}
    (hδ : 0 < δ) (hf : ∀ y, ‖y‖ ∈ Set.Icc (π-δ) (π+δ) → f y = c)
    {x : X d} (hx : ‖x‖ ≤ π+δ) : f (rep x) = f x := by
  rcases rep_or hx with he | ⟨⟨lo, hi⟩, hx', _⟩
  · rw [he]
  exact (hf _ ⟨lo, hi.trans (le_add_of_nonneg_right hδ.le)⟩).trans
    (hf _ ⟨(sub_le_self _ hδ.le).trans hx', hx⟩).symm

/-- Apply `rep` to the spatial variables. -/
def space (x : X (d+1)) : X (d+1) := x + X.cons 0 (step (wind x.tail))

theorem space_head (x : X (d+1)) : space x 0 = x 0 := by simp [space]
theorem space_tail (x : X (d+1)) : (space x).tail = rep x.tail := by simp [space, rep]

theorem space_mem (x : X (d+1)) : (space x).tail ∈ cube d := by
  rw [space_tail]; exact rep_mem _

theorem space_norm (x : X (d+1)) : ‖(space x).tail‖ ≤ π :=
  norm_le_of_mem_cube (space_mem x)

theorem space_cons (t : ℝ) (x : X d) : space (X.cons t x) = X.cons t (rep x) := by
  apply X.ext_tail <;> simp [space_tail, space_head]

theorem space_step (x : X (d+1)) (k : Z d) :
    space (x + X.cons 0 (step k)) = space x := by
  apply X.ext_tail
  · simp [space_head]
  · rw [space_tail, space_tail, X.tail_add, X.tail_cons, per_rep]

theorem space_add_time (x : X (d+1)) (t : ℝ) :
    space (x + X.cons t 0) = space x + X.cons t 0 := by
  apply X.ext_tail <;> simp [space_tail, space_head]

variable {x : X (d+1)}

theorem space_of_mem (hx : x.tail ∈ cube d) : space x = x :=
  X.ext_tail (space_head x) ((space_tail x).trans (rep_of_mem hx))

theorem space_eq_of_mem {k : Z d} (hx : (x + X.cons 0 (step k)).tail ∈ cube d) :
    space x = x + X.cons 0 (step k) :=
  (space_step x k).symm.trans (space_of_mem hx)

variable {E : Type*} {f : X (d+1) → E} {c : E} {δ : ℝ}
  (hδ : 0 < δ) (hf : ∀ y, ‖y.tail‖ ∈ Set.Icc (π-δ) (π+δ) → f y = c)
include hδ hf

theorem comp_space_eq (hx : ‖x.tail‖ ≤ π+δ) :
    f (space x) = f x := by
  rw [← X.cons_tail x, space_cons]
  exact comp_rep_eq (f := fun y => f (X.cons _ y)) hδ
    (fun y hy => hf _ (by rwa [X.tail_cons])) hx

theorem comp_space_germ (hx : ‖x.tail‖ ≤ π) :
    f ∘ space =ᶠ[𝓝 x] f :=
  (X.continuous_tail.norm.continuousAt.eventually
    (ge_mem_nhds (hx.trans_lt (lt_add_of_pos_right _ hδ)))).mono fun _ => comp_space_eq hδ hf

theorem comp_space_near (x : X (d+1)) :
    f ∘ space =ᶠ[𝓝 x] fun y => f (y + X.cons 0 (step (wind x.tail))) := by
  have h : Tendsto (· + X.cons 0 (step (wind x.tail))) (𝓝 x) (𝓝 (space x)) :=
    (continuous_id'.add continuous_const).continuousAt
  simpa only [Function.comp_def, space_step] using
    (comp_space_germ hδ hf (space_norm x)).comp_tendsto h

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.Fold
