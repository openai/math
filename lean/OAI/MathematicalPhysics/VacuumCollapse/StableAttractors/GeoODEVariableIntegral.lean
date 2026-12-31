module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral

/-!
# Variable-endpoint interval integrals

Allowing endpoints to move and assuming
regularity also in the integration variable.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set

variable {P E F : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ∞} {p : P} {x : E}

/-- Variable-endpoint integral, by pulling the interval back to `[0,1]`. -/
lemma joint_intervalIntegral' {f : P → E → ℝ → F} {a b : P → E → ℝ}
    (ha : Joint k a p x) (hb : Joint k b p x)
    (hf : ∀ z ∈ uIcc (a p x) (b p x),
      Joint k (fun t (y : E × ℝ) => f t y.1 y.2) p (x, z)) :
    Joint k (fun t y => ∫ v in a t y..b t y, f t y v) p x := /-impl-/ by
  let arg (t : P) (v : ℝ) (y : E) := (b t y - a t y) * v + a t y
  have e (t y) :
      (∫ v in a t y..b t y, f t y v)
        = (b t y - a t y) • (∫ v in (0:ℝ)..1, f t y (arg t v y)) := by
    unfold arg
    rw [intervalIntegral.smul_integral_comp_mul_add,
      mul_zero, zero_add, mul_one, sub_add_cancel]
  simp only [e]
  refine (hb.sub ha).smul (joint_intervalIntegral
    (f := fun t v y => f t y (arg t v y)) (fun v hv => ?_))
  have ha' := ha.param' (q := (p, v)) (g := Prod.fst) continuous_fst
  have hb' := hb.param' (q := (p, v)) (g := Prod.fst) continuous_fst
  have mem : arg p v x ∈ uIcc (a p x) (b p x) := by
    rw [uIcc_of_le zero_le_one] at hv
    unfold arg
    rw [mul_comm, ← AffineMap.lineMap_apply_ring', ← segment_eq_uIcc]
    exact lineMap_mem_segment _ _ _ hv
  exact ((hf _ mem).param' (q := (p, v)) (g := Prod.fst) continuous_fst).comp
    (f := fun (z : P × ℝ) y => (y, arg z.1 z.2 y)) (g := fun (z : P × ℝ) a => f z.1 a.1 a.2)
    (joint_id.prodMk (((hb'.sub ha').mul (joint_const_space
      (.of_forall fun _ => continuousAt_snd))).add ha'))

lemma contDiffAt_intervalIntegral' {f g : E → ℝ} {c : E × ℝ → F}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x)
    (hc : ∀ r ∈ uIcc (f x) (g x), ContDiffAt ℝ k c (x, r)) :
    ContDiffAt ℝ k (fun y => ∫ r in f y..g y, c (y, r)) x := /-impl-/
  (joint_intervalIntegral' (p := ()) (f := fun _ y r => c (y, r))
    (joint_const_param hf) (joint_const_param hg)
    (fun r hr => joint_const_param (hc r hr))).contDiffAt

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
