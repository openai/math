module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Differentiation and moments on profiles

We use vector-valued Schwartz functions of three real variables, with
zero-index coordinate longitudinal. Having `N` moments is expressed
constructively, as having an order-`N` primitive in this coordinate,
again Schwartz. This implies vanishing of the first `N` longitudinal
Fourier jets. On such inputs we give exact calculus including actions
of the normal monomials (`Mono.act`) and words (`WOp.act`).

For the commutation rule with coordinate multiplication (`Mono.diff_X1`),
including for negative derivative powers, first use Euler operators:
`Dp_euler` for the ordinary powers, then `Mono.diff_euler` by presenting
the input as a sufficiently high derivative; then cancel a derivative.

For performance, `open scoped FastInstances Weyl.Fast` can help.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SchwartzMap FastInstances

-- Instance shortcuts mainly for elaboration with CLMs on Schwartz spaces.

namespace Fast

variable (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

@[reducible] scoped instance (priority := 1002) : AddCommMonoid 𝓢(E, F) := by infer_instance
@[reducible] scoped instance (priority := 1002) : Module ℝ 𝓢(E, F) := by infer_instance
@[reducible] scoped instance (priority := 1002) : SMul ℝ 𝓢(E, F) := by infer_instance
scoped instance (priority := 1002) : ContinuousAdd 𝓢(E, F) := by infer_instance

end Fast

open scoped Fast

abbrev Profile (n : Type) [Fintype n] := 𝓢(V 3, n → ℝ)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Coordinate generators -/

def D1 (i : Fin 3) : 𝓢(V 3, E) →L[ℝ] 𝓢(V 3, E) :=
  LineDeriv.lineDerivOpCLM ℝ _ (Pi.single i 1 : V 3)

theorem D1_apply (i : Fin 3) (f : 𝓢(V 3, E)) (x) :
    D1 i f x = fderiv ℝ f x (Pi.single i 1) :=
  SchwartzMap.lineDerivOp_apply_eq_fderiv (Pi.single i 1 : V 3) f x

def X1 (i : Fin 3) : 𝓢(V 3, E) →L[ℝ] 𝓢(V 3, E) :=
  SchwartzMap.smulLeftCLM E (fun x : V 3 => x i)

@[simp] theorem X1_apply (i : Fin 3) (f : 𝓢(V 3, E)) (x) :
    X1 i f x = x i • f x :=
  SchwartzMap.smulLeftCLM_apply_apply
    (ContinuousLinearMap.proj i : V 3 →L[ℝ] ℝ).hasTemperateGrowth ..

theorem D1_X1 (i j : Fin 3) (f : 𝓢(V 3, E)) :
    D1 i (X1 j f) = X1 j (D1 i f) + (if i = j then (1 : ℝ) else 0) • f := by
  let L : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hx : ⇑(X1 j f) = (⇑L) • (⇑f) := funext (X1_apply j f)
  ext x
  rw [D1_apply, hx, fderiv_smul L.differentiableAt f.differentiableAt, L.fderiv]
  simp [D1_apply, L, Pi.single_apply, eq_comm]
  split <;> rfl

theorem X1_comm (i j : Fin 3) : Commute (X1 (E := E) i) (X1 j) := by
  unfold Commute SemiconjBy
  ext f x
  simp only [mul_apply_eq_comp, X1_apply]
  exact smul_comm ..

private theorem D1_D1 (i j : Fin 3) (f : 𝓢(V 3, E)) (x) :
    D1 i (D1 j f) x = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((f.smooth 2).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  rw [D1_apply, funext (D1_apply j f), fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem D1_comm (i j : Fin 3) : Commute (D1 (E := E) i) (D1 j) := by
  unfold Commute SemiconjBy
  ext f x
  simp only [mul_apply_eq_comp, D1_D1]
  exact (f.contDiffAt 2).isSymmSndFDerivAt (by simp) _ _

namespace Multi

section
variable {G : Type} [Monoid G] (g : Fin 3 → G)

def op (u : Multi) : G := (g 0 ^ u 0 * g 1 ^ u 1) * g 2 ^ u 2

theorem op_add (hc : ∀ i j, Commute (g i) (g j)) (u v : Multi) :
    op g (u + v) = op g u * op g v := by
  simp only [op, Pi.add_apply, pow_add]
  rw [((hc 0 1).pow_pow _ _).mul_mul_mul_comm]
  exact (((hc 0 2).pow_pow _ _).mul_left ((hc 1 2).pow_pow _ _)).mul_mul_mul_comm _ _

theorem op_zero : op g 0 = 1 := by simp [op]
theorem op_unit (i : Fin 3) : op g (Pi.single i 1) = g i := by
  fin_cases i <;> simp [op]
end

def eval (u : Multi) (x : V 3) : ℝ := ∏ i, x i ^ u i
@[simp] theorem eval_zero (x) : eval 0 x = 1 := by simp [eval]
@[simp] theorem eval_add (u v : Multi) (x) : eval (u + v) x = u.eval x * v.eval x := by
  simp [eval, pow_add, Finset.prod_mul_distrib]
@[simp] theorem eval_single (i : Fin 3) (n : ℕ) (x) :
    eval (Pi.single i n) x = x i ^ n := by
  simp [eval, Pi.single_apply, pow_ite]

end Multi

def Dp (u : Multi) : 𝓢(V 3, E) →L[ℝ] 𝓢(V 3, E) := Multi.op D1 u

@[simp] theorem Dp_zero (f : 𝓢(V 3, E)) : Dp 0 f = f := by simp [Dp, Multi.op_zero]

@[simp] theorem Dp_unit (i : Fin 3) : Dp (E := E) (Pi.single i 1) = D1 i := Multi.op_unit _ _

theorem Dp_add (u v : Multi) (f : 𝓢(V 3, E)) :
    Dp (u + v) f = Dp u (Dp v f) := by
  rw [Dp, Multi.op_add _ D1_comm]
  rfl

def Xp (u : Multi) : 𝓢(V 3, E) →L[ℝ] 𝓢(V 3, E) := Multi.op X1 u

@[simp] theorem Xp_zero (f : 𝓢(V 3, E)) : Xp 0 f = f := by simp [Xp, Multi.op_zero]

@[simp] theorem Xp_unit (i : Fin 3) : Xp (E := E) (Pi.single i 1) = X1 i := Multi.op_unit _ _

theorem Xp_add (u v : Multi) (f : 𝓢(V 3, E)) :
    Xp (u + v) f = Xp u (Xp v f) := by
  rw [Xp, Multi.op_add _ X1_comm]
  rfl

@[simp] theorem Xp_apply (u : Multi) (f : 𝓢(V 3, E)) (x) :
    Xp u f x = u.eval x • f x := by
  induction u using Multi.induction with
  | zero => simp
  | step u i ih =>
    rw [add_comm, Xp_add, Xp_unit]
    simp [ih, mul_smul]

open SchwartzMap (postcompCLM)

theorem D1_post (i) (L : E →L[ℝ] F) (f : 𝓢(V 3, E)) :
    D1 i (postcompCLM L f) = postcompCLM L (D1 i f) := by
  ext x
  rw [D1_apply, SchwartzMap.postcompCLM_apply, D1_apply]
  have hf := L.hasFDerivAt.comp x (f.hasFDerivAt x)
  exact congrArg (fun A : V 3 →L[ℝ] F => A (Pi.single i 1)) hf.fderiv

theorem Dp_post (u : Multi) (L : E →L[ℝ] F) (f : 𝓢(V 3, E)) :
    Dp u (postcompCLM L f) = postcompCLM L (Dp u f) := by
  induction u using Multi.induction with
  | zero => simp
  | step u i ih => rw [add_comm, Dp_add, Dp_add, Dp_unit, ih, D1_post, Dp_unit]

theorem Xp_post (u : Multi) (L : E →L[ℝ] F) (f : 𝓢(V 3, E)) :
    Xp u (postcompCLM L f) = postcompCLM L (Xp u f) := by
  ext
  simp [SchwartzMap.postcompCLM_apply]

theorem X1_post (i) (L : E →L[ℝ] F) (f : 𝓢(V 3, E)) :
    X1 i (postcompCLM L f) = postcompCLM L (X1 i f) := by
  rw [← Xp_unit, Xp_post, Xp_unit]

theorem Dp_comm (u v : Multi) (f : 𝓢(V 3, E)) :
    Dp u (Dp v f) = Dp v (Dp u f) := by rw [← Dp_add, ← Dp_add, add_comm]

theorem D1_Dp (i) (u : Multi) (f : 𝓢(V 3, E)) :
    D1 i (Dp u f) = Dp u (D1 i f) := by rw [← Dp_unit, Dp_comm]

theorem Dp_euler (u : Multi) (i) (f : 𝓢(V 3, E)) :
    Dp u (D1 i (X1 i f)) =
      D1 i (X1 i (Dp u f)) + (u i : ℝ) • Dp u f := by
  induction u using Multi.induction with
  | zero => simp
  | step u j ih =>
    have hc (g : 𝓢(V 3, E)) : D1 j (D1 i g) = D1 i (D1 j g) := by
      simpa using D1_Dp j (Pi.single i 1) g
    rw [add_comm, Dp_add, Dp_add, Dp_unit, ih, map_add, map_smul, hc, D1_X1, map_add]
    obtain rfl | hne := eq_or_ne j i
    · simp [add_smul, add_assoc]
    · simp [hne, Ne.symm hne]

open Filter Topology

theorem ray_zero (f : 𝓢(V 3, E)) (x : V 3) {v : V 3} (hv : ‖v‖ = 1) :
    Tendsto (fun t : ℝ => f (x + t • v)) atTop (𝓝 0) := by
  apply f.tendsto_cocompact.comp
  apply Tendsto.mono_right _ Metric.cobounded_le_cocompact
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (f := fun t : ℝ => t + -‖x‖) ?_ (tendsto_atTop_add_const_right _ _ tendsto_id)
  intro t
  have h := norm_sub_le (x + t • v) x
  rw [add_sub_cancel_left, norm_smul, hv, mul_one] at h
  exact sub_le_iff_le_add.mpr ((le_abs_self t).trans h)

theorem ray_deriv (f : 𝓢(V 3, E)) (x : V 3) (i : Fin 3) (s t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • (s • (Pi.single i 1 : V 3))))
      (s • D1 i f (x + t • (s • (Pi.single i 1 : V 3)))) t := by
  rw [D1_apply, ← map_smul]
  apply HasFDerivAt.comp_hasDerivAt t (f.hasFDerivAt _)
  simpa using ((hasDerivAt_id' t).smul_const (s • (Pi.single i 1 : V 3))).const_add x

theorem D1_injective (i : Fin 3) : Function.Injective (D1 (E := E) i) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro f hf
  ext x
  let e : V 3 := Pi.single i 1
  let g (t : ℝ) := f (x + t • e)
  have hd (t : ℝ) : HasDerivAt g 0 t := by simpa [g, e, hf] using ray_deriv f x i 1 t
  have hc (t : ℝ) : g t = f x := by
    rw [is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0]
    simp [g]
  have ht : Tendsto g atTop (𝓝 0) := ray_zero _ _ (by simp [e, Pi.norm_single])
  rw [funext hc] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem Dp_injective (u : Multi) : Function.Injective (Dp (E := E) u) := by
  induction u using Multi.induction with
  | zero => intro f g; simp
  | step u i ih =>
    intro f g h
    rw [Dp_add, Dp_add, Dp_unit] at h
    exact D1_injective i (ih h)

/-! ### Longitudinal derivatives and primitives -/

variable {M N : ℕ} {f g : 𝓢(V 3, E)}

def Dv (N : ℕ) : 𝓢(V 3, E) →L[ℝ] 𝓢(V 3, E) := Dp (Pi.single 0 N)

@[simp] theorem Dv_zero (f : 𝓢(V 3, E)) : Dv 0 f = f := by simp [Dv]
@[simp] theorem Dv_one : Dv (E := E) 1 = D1 0 := Dp_unit 0

theorem Dv_add (N M) (f : 𝓢(V 3, E)) : Dv (N + M) f = Dv N (Dv M f) := by
  rw [Dv, Pi.single_add, Dp_add]
  rfl

theorem Dv_injective (N) : Function.Injective (Dv (E := E) N) := Dp_injective _

def moments (N : ℕ) : Submodule ℝ 𝓢(V 3, E) := LinearMap.range (Dv N).toLinearMap

def Mom (N : ℕ) (f : 𝓢(V 3, E)) : Prop := ∃ p, Dv N p = f

@[simp] theorem mem_moments : f ∈ moments N ↔ Mom N f := Iff.rfl

@[simp] theorem mom_Dv (N) (p : 𝓢(V 3, E)) : Mom N (Dv N p) := ⟨p, rfl⟩
@[simp] theorem mom_none (f : 𝓢(V 3, E)) : Mom 0 f := ⟨f, Dv_zero f⟩

theorem Mom.mono (h : Mom N f) (hM : M ≤ N) : Mom M f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨p, rfl⟩ := h
  rw [Dv_add]; exact mom_Dv ..

@[simp] theorem mom_zero (N) : Mom N (0 : 𝓢(V 3, E)) := (moments N).zero_mem

theorem Mom.add (h : Mom N f) (g' : Mom N g) : Mom N (f + g) := (moments N).add_mem h g'
theorem Mom.sub (h : Mom N f) (g' : Mom N g) : Mom N (f - g) := (moments N).sub_mem h g'
theorem Mom.neg (h : Mom N f) : Mom N (-f) := (moments N).neg_mem h
theorem Mom.smul (h : Mom N f) (c : ℝ) : Mom N (c • f) := (moments N).smul_mem c h

theorem mom_sum {ι : Type*} {s : Finset ι} {p : ι → 𝓢(V 3, E)}
    (h : ∀ i ∈ s, Mom N (p i)) : Mom N (∑ i ∈ s, p i) := (moments N).sum_mem h

theorem Mom.post (h : Mom N f) (L : E →L[ℝ] F) : Mom N (postcompCLM L f) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨postcompCLM L p, Dp_post _ L p⟩

theorem Mom.dp (h : Mom N f) (u) : Mom N (Dp u f) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨Dp u p, Dp_comm _ u p⟩

theorem Mom.d1 (h : Mom N f) (i) : Mom N (D1 i f) := by rw [← Dp_unit]; exact h.dp _

theorem Mom.dv (h : Mom N f) (M) : Mom (M + N) (Dv M f) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨p, Dv_add ..⟩

theorem Mom.x1 (h : Mom (N + 1) f) (i) : Mom N (X1 i f) := by
  induction N generalizing f with
  | zero => exact mom_none _
  | succ N ih =>
    rw [add_comm] at h
    obtain ⟨p, rfl⟩ := h
    rw [Dv_add, Dv_one, eq_sub_of_add_eq (D1_X1 0 i (Dv _ p)).symm]
    refine Mom.sub ?_ ((mom_Dv ..).smul _)
    simpa [add_comm 1 N] using (ih (mom_Dv (N + 1) p)).dv 1

theorem Mom.xp (u : Multi) (h : Mom (N + u.size) f) : Mom N (Xp u f) := by
  induction u using Multi.induction generalizing N with
  | zero => simpa using h
  | step u i ih =>
    rw [add_comm, Xp_add, Xp_unit]
    rw [Multi.size_add, Multi.size_single] at h
    exact (ih (N := N + 1) (h.mono (by omega))).x1 i

/-- An arbitrary linear left inverse; only used on `Mom N`. -/
def primitive (N : ℕ) : 𝓢(V 3, E) →ₗ[ℝ] 𝓢(V 3, E) :=
  ((Dv N).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Dv_injective N))).choose

@[simp] theorem primitive_Dv (N) (f : 𝓢(V 3, E)) : primitive N (Dv N f) = f :=
  LinearMap.congr_fun ((Dv N).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Dv_injective N))).choose_spec f

@[simp] theorem primitive_zero (f : 𝓢(V 3, E)) : primitive 0 f = f := by
  simpa only [Dv_zero] using primitive_Dv 0 f

theorem Mom.dv_primitive (h : Mom N f) : Dv N (primitive N f) = f := by
  obtain ⟨p, rfl⟩ := h
  rw [primitive_Dv]

theorem Mom.prim (h : Mom (M + N) f) : Mom N (primitive M f) := by
  obtain ⟨p, rfl⟩ := h
  rw [Dv_add, primitive_Dv]
  exact mom_Dv ..

/-! ### Signed derivative action -/

namespace Mono
variable {r s : Mono}

def diff (r : Mono) : 𝓢(V 3, E) →ₗ[ℝ] 𝓢(V 3, E) :=
  (Dp (r.shift r.need)).toLinearMap.comp (primitive r.need)

theorem diff_def (r : Mono) (f : 𝓢(V 3, E)) :
    r.diff f = Dp (r.shift r.need) (primitive r.need f) := rfl

theorem diff_Dv (hr : r.need ≤ N) (f : 𝓢(V 3, E)) :
    r.diff (Dv N f) = Dp (r.shift N) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [diff_def]
  rw [Dv_add, primitive_Dv, shift_more le_rfl, Dp_add]
  rfl

theorem mom_diff (r : Mono) (h : Mom (r.need + N) f) : Mom N (r.diff f) := by
  rw [diff_def]
  exact h.prim.dp _

theorem D1_diff (h : Mom r.need f) (i) : D1 i (r.diff f) = r.diff (D1 i f) := by
  obtain ⟨p, rfl⟩ := h
  have he : D1 i (Dv r.need p) = Dv r.need (D1 i p) := D1_Dp ..
  rw [he, diff_Dv le_rfl, diff_Dv le_rfl, D1_Dp]

theorem diff_post (h : Mom r.need f) (L : E →L[ℝ] F) :
    r.diff (postcompCLM L f) = postcompCLM L (r.diff f) := by
  obtain ⟨p, rfl⟩ := h
  have he : postcompCLM L (Dv r.need p) = Dv r.need (postcompCLM L p) := (Dp_post ..).symm
  rw [he, diff_Dv le_rfl, diff_Dv le_rfl, Dp_post]

theorem diff_add (h : Mom (r.need + s.need) f) :
    (r + s).diff f = r.diff (s.diff f) := by
  obtain ⟨p, rfl⟩ := h
  rw [diff_Dv (r.need_add s), shift_add le_rfl le_rfl, Dp_add, add_comm r.need, Dv_add,
    diff_Dv le_rfl]
  have he : Dp (s.shift s.need) (Dv r.need p) = Dv r.need (Dp _ p) := Dp_comm ..
  rw [he, diff_Dv le_rfl]

theorem diff_euler (h : Mom r.need f) (i) :
    r.diff (D1 i (X1 i f)) = D1 i (X1 i (r.diff f)) + (r.d i : ℝ) • r.diff f := by
  obtain ⟨p, rfl⟩ := h
  let k : ℕ := (Pi.single 0 r.need : Multi) i
  have he : Dv r.need (D1 i (X1 i p)) =
      D1 i (X1 i (Dv r.need p)) + (k : ℝ) • Dv r.need p := Dp_euler ..
  rw [eq_sub_of_add_eq he.symm, map_sub, map_smul, diff_Dv le_rfl, diff_Dv le_rfl, Dp_euler]
  have hk : (r.shift r.need i : ℝ) = r.d i + (k : ℝ) := by
    have hz : (r.shift r.need i : ℤ) = r.d i + (k : ℤ) := by
      rw [shift_cast le_rfl]
      simp [k, Pi.single_apply]
    exact_mod_cast hz
  rw [hk, add_smul, ← add_assoc, add_sub_cancel_right]

/-- For nonnegative derivative exponents, this is the ordinary derivative. -/
theorem diff_nat (v : Multi) (h : ∀ i, r.d i = v i) (f : 𝓢(V 3, E)) :
    r.diff f = Dp v f := by
  have h0 : r.need ≤ 0 := by simp [need, h]
  have hv : r.shift 0 = v := by funext i; simp [shift, h]
  simpa [hv] using diff_Dv h0 f

@[simp] theorem diff_D (i) (f : 𝓢(V 3, E)) : (D i).diff f = D1 i f := by
  rw [← Dp_unit]; apply diff_nat; simp [Pi.single_apply]

theorem D1_diff_lower (i) (hi : i = 0 ∨ r.d i ≠ 0)
    (h : Mom (r.need + 1) f) : D1 i ((r.lower i).diff f) = r.diff f := by
  have he : D i + r.lower i = r := by
    apply Mono.ext
    · simp
    · rw [d_add, d_lower hi, d_D, add_sub_cancel]
  have hd : (D i).need = 0 := by
    simp [need, Pi.single_apply]
    split <;> simp
  have hm : Mom ((D i).need + (r.lower i).need) f := h.mono (by
    rw [hd, zero_add]
    simp only [need, d_lower hi, Pi.sub_apply, Pi.single_apply]
    split <;> omega)
  rw [← diff_D, ← diff_add hm, he]

theorem diff_X1 (i) (h : Mom (r.need + 1) f) :
    r.diff (X1 i f) = X1 i (r.diff f) + (r.d i : ℝ) • (r.lower i).diff f := by
  apply D1_injective i
  rw [D1_diff (h.x1 i), diff_euler (h.mono (Nat.le_succ _)), map_add, map_smul]
  by_cases hz : r.d i = 0
  · simp [hz]
  · rw [D1_diff_lower i (.inr hz) h]

/-! ### Monomial action -/

def act (r : Mono) : 𝓢(V 3, E) →ₗ[ℝ] 𝓢(V 3, E) :=
  (Xp r.p).toLinearMap.comp r.diff

theorem act_def (r : Mono) (f : 𝓢(V 3, E)) : r.act f = Xp r.p (r.diff f) := rfl

theorem act_Dv (hr : r.need ≤ N) (f : 𝓢(V 3, E)) :
    r.act (Dv N f) = Xp r.p (Dp (r.shift N) f) := by
  rw [act_def, diff_Dv hr]

theorem mom_act (r : Mono) (h : Mom (r.depth + N) f) : Mom N (r.act f) :=
  Mom.xp r.p (mom_diff r (h.mono (by have := r.need_size_le; omega)))

theorem act_post (h : Mom r.need f) (L : E →L[ℝ] F) :
    r.act (postcompCLM L f) = postcompCLM L (r.act f) := by
  rw [act_def, diff_post h, Xp_post]
  rfl

@[simp] theorem act_poly (u) (f : 𝓢(V 3, E)) : (poly u).act f = Xp u f := by
  rw [act_def, diff_nat 0 (by simp), Dp_zero, p_poly]

@[simp] theorem act_zero (f : 𝓢(V 3, E)) : act 0 f = f := (act_poly 0 f).trans (Xp_zero f)

@[simp] theorem act_X (i) (f : 𝓢(V 3, E)) : (X i).act f = X1 i f := by
  rw [X, act_poly, Xp_unit]

@[simp] theorem act_D (i) (f : 𝓢(V 3, E)) : (D i).act f = D1 i f := by
  rw [act_def, diff_D, p_D, Xp_zero]

@[simp] theorem act_deriv (v) (f : 𝓢(V 3, E)) : (deriv v).act f = Dp v f := by
  rw [act_def, diff_nat v (fun _ => rfl), p_deriv, Xp_zero]

@[simp] theorem act_long_nat (N : ℕ) (f : 𝓢(V 3, E)) :
    (long (N : ℤ)).act f = Dv N f := by
  rw [act_def, p_long, Xp_zero]
  apply diff_nat
  simp [Pi.single_apply]

@[simp] theorem act_long_neg (N : ℕ) (f : 𝓢(V 3, E)) :
    (long (-(N : ℤ))).act f = primitive N f := by
  let r := long (-(N : ℤ))
  have hn : r.need = N := by simp [r, need]
  have hz : r.shift N = 0 := by funext i; simp [r, shift, Pi.single_apply]; split <;> simp
  rw [act_def, p_long, Xp_zero]
  rw [diff_def]
  change Dp (r.shift r.need) (primitive r.need f) = _
  rw [hn, hz, Dp_zero]

theorem diff_congr (h : r.d = s.d) : r.diff (E := E) = s.diff := by
  unfold diff shift need
  rw [h]

theorem act_add_poly (r : Mono) (u) (f : 𝓢(V 3, E)) :
    (r + poly u).act f = Xp u (r.act f) := by
  rw [act_def, act_def, diff_congr (show (r + poly u).d = r.d by simp),
    p_add, p_poly, add_comm, Xp_add]

theorem act_add_X (r : Mono) (i) (f : 𝓢(V 3, E)) :
    (r + X i).act f = X1 i (r.act f) := by
  rw [X, act_add_poly, Xp_unit]

theorem act_X1 (i) (h : Mom (r.need + 1) f) :
    r.act (X1 i f) =
      (r + X i).act f + (r.d i : ℝ) • (r.lower i).act f := by
  rw [act_def, diff_X1 i h, map_add, map_smul]
  have he : (r + X i).d = r.d := by simp
  rw [act_def, diff_congr he, p_add, p_X, Xp_add, Xp_unit]
  rfl

theorem act_add_right (hs : s.p = 0) (h : Mom (r.need + s.need) f) :
    (r + s).act f = r.act (s.act f) := by
  rw [act_def, p_add, hs, add_zero, diff_add h, act_def, act_def, hs, Xp_zero]

end Mono

/-! ### Matrix and word action -/

variable {l m n : Type} [Fintype l] [Fintype m] [Fintype n]

open Classical in
def matrixCL (A : Matrix m n ℝ) : (n → ℝ) →L[ℝ] (m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

def mat (A : Matrix m n ℝ) : Profile n →L[ℝ] Profile m :=
  postcompCLM (matrixCL A)

@[simp] theorem mat_apply (A : Matrix m n ℝ) (f : Profile n) (x) :
    mat A f x = A.mulVec (f x) := rfl

theorem mat_add (A B : Matrix m n ℝ) (f : Profile n) :
    mat (A + B) f = mat A f + mat B f := by
  ext x : 1
  simp [Matrix.add_mulVec]

theorem mat_smul (c : ℝ) (A : Matrix m n ℝ) (f : Profile n) :
    mat (c • A) f = c • mat A f := by
  ext x : 1
  simp [Matrix.smul_mulVec]

theorem mat_mul (A : Matrix l m ℝ) (B : Matrix m n ℝ) (f : Profile n) :
    mat (A * B) f = mat A (mat B f) := by
  ext x : 1
  simp

@[simp] theorem mat_one [DecidableEq n] (f : Profile n) : mat 1 f = f := by
  ext x : 1
  simp

theorem Mom.mat {f : Profile n} (h : Mom N f) (A : Matrix m n ℝ) : Mom N (mat A f) := h.post _

theorem Mono.act_mat {f : Profile n} {r : Mono} (h : Mom r.need f) (A : Matrix m n ℝ) :
    r.act (mat A f) = mat A (r.act f) := Mono.act_post h _

theorem X1_mat (i) (A : Matrix m n ℝ) (f : Profile n) :
    X1 i (mat A f) = mat A (X1 i f) := X1_post ..

namespace WOp

/-- Bilinear word action; chosen extension, used at adequate moments. -/
def actₗ : WOp m n →ₗ[ℝ] Profile n →ₗ[ℝ] Profile m :=
  lsum fun r =>
  { toFun := fun A => (mat A).toLinearMap.comp r.act
    map_add' A B := LinearMap.ext fun f => mat_add A B (r.act f)
    map_smul' c A := LinearMap.ext fun f => mat_smul c A (r.act f) }

def act (W : WOp m n) : Profile n →ₗ[ℝ] Profile m := actₗ W

@[simp] theorem act_single (r) (A : Matrix m n ℝ) (f : Profile n) :
    (single r A).act f = mat A (r.act f) := by
  rw [act, actₗ, lsum_single]
  rfl

variable (W U : WOp m n)

@[simp] theorem actₗ_apply : actₗ W = W.act := rfl

@[simp] theorem act_zero : (0 : WOp m n).act = 0 := map_zero actₗ
@[simp] theorem act_add : (W + U).act = W.act + U.act := map_add actₗ W U
@[simp] theorem act_sub : (W - U).act = W.act - U.act := map_sub actₗ W U
@[simp] theorem act_neg : (-W).act = -W.act := map_neg actₗ W
@[simp] theorem act_smul (c : ℝ) : (c • W).act = c • W.act := map_smul actₗ c W

@[simp] theorem act_sum {ι : Type*} (s : Finset ι) (A : ι → WOp m n) :
    (∑ i ∈ s, A i).act = ∑ i ∈ s, (A i).act := map_sum actₗ A s

theorem act_eq_sum (f : Profile n) :
    W.act f = ∑ r ∈ W.support, mat (W.coeff r) (r.act f) := by
  conv => lhs; rw [← W.sum_support, act_sum, LinearMap.sum_apply]
  simp only [act_single]

theorem act_eq_sum_box (f : Profile n) (h : W.depth ≤ N) :
    W.act f = ∑ r ∈ Mono.box N, mat (W.coeff r) (r.act f) := by
  conv => lhs; rw [← sum_box h, act_sum, LinearMap.sum_apply]
  simp only [act_single]

theorem mom_act {f : Profile n} (h : Mom (W.depth + N) f) : Mom N (W.act f) := by
  rw [act_eq_sum]
  exact mom_sum fun r hr => (r.mom_act (h.mono (Nat.add_le_add_right
    (le_depth (mem_support.mp hr)) _))).mat _

end WOp

attribute [irreducible] Xp Dp primitive Mono.diff Mono.act WOp.act

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl
