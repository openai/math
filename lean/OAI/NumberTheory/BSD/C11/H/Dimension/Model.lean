module

public import OAI.NumberTheory.BSD.C11.H.Dimension.Gram
public import OAI.NumberTheory.BSD.C11.H.Dimension.Multi
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Quaternionic Gram models

Finite-dimensional factorization. A nonnegative quadratic on a list of
quaternionic coordinates, invariant by right unit multiplication, is
realized by a quaternionic vector list spanning a model. To see this,
take a maximal isometric copy of a model for the quadratic; its orthogonal
complement has zero length (or we could extend by another quaternionic
line). Use orthogonal projection.

Also defines minors (allowing arbitrary reindexing).
-/

noncomputable section
set_option autoImplicit false
open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C11
variable {ι κ ρ : Type*} {a : ℕ}

namespace Gram

@[expose] public section

variable [Fintype ι] [DecidableEq κ]

def push (f : ι → κ) : (ι → ℍ) →ₗ[ℝ] (κ → ℍ) where
  toFun z := ∑ i, Pi.single (f i) (z i)
  map_add' x y := by simp [Pi.single_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Pi.single_smul, Finset.smul_sum]

theorem push_apply (f : ι → κ) (z) :
    push f z = ∑ i, Pi.single (f i) (z i) := rfl

def minor (q : Gram κ) (f : ι → κ) : Gram ι := q.comp (push f)

theorem minor_apply (q : Gram κ) (f : ι → κ) (z) :
    q.minor f z = q (push f z) := rfl

theorem continuous_minor [Finite κ] (f : ι → κ) : Continuous (fun q : Gram κ => q.minor f) :=
  let L : Gram κ →ₗ[ℝ] Gram ι :=
    { toFun := fun q => q.minor f
      map_add' := fun _ _ => QuadraticMap.ext fun _ => rfl
      map_smul' := fun _ _ => QuadraticMap.ext fun _ => rfl }
  L.continuous_of_finiteDimensional

theorem push_single [DecidableEq ι] (f : ι → κ) (i : ι) (x : ℍ) :
    push f (Pi.single i x) = Pi.single (f i) x := by
  rw [push_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem minor_minor [Fintype κ] [DecidableEq ρ] (q : Gram ρ) (g : κ → ρ) (f : ι → κ) :
    (q.minor g).minor f = q.minor (g ∘ f) := by
  apply QuadraticMap.ext
  intro z
  rw [minor_apply, minor_apply, minor_apply, push_apply f, map_sum, push_apply (_ ∘ _)]
  simp only [push_single, Function.comp_apply]

theorem minor_equiv (q : Gram κ) (e : ι ≃ κ) :
    q.minor e = q.res e := by
  classical
  apply QuadraticMap.ext
  intro z
  rw [minor_apply, res_apply, push_apply]
  apply congrArg q
  funext j
  simp [Finset.sum_apply, Pi.single_apply, ← e.symm_apply_eq]

variable [DecidableEq ι]

theorem minor_inl (q : Gram (ι ⊕ κ)) :
    q.minor Sum.inl = q.left := by
  apply QuadraticMap.ext
  intro z
  rw [minor_apply, left_apply, push_apply]
  apply congrArg q
  funext j
  cases j <;> simp [Finset.sum_apply, Pi.single_apply]

theorem minor_inr (q : Gram (κ ⊕ ι)) :
    q.minor Sum.inr = q.right := by
  apply QuadraticMap.ext
  intro z
  rw [minor_apply, right_apply, push_apply]
  apply congrArg q
  funext j
  cases j <;> simp [Finset.sum_apply, Pi.single_apply]

end
end Gram

namespace Multi

@[expose] public section

variable [Fintype ι] (y : ι → Multi a)

def mix : (ι → ℍ) →ₗ[ℝ] Multi a where
  toFun z := ∑ i, y i ⬝ᵣ z i
  map_add' x z := by simp [rsmul_add, Finset.sum_add_distrib]
  map_smul' c z := by simp [rsmul_smul, Finset.smul_sum]

theorem mix_apply (z) : mix y z = ∑ i, y i ⬝ᵣ z i := rfl

theorem mix_mul (z : ι → ℍ) (b : ℍ) : mix y (fun i => z i * b) = mix y z ⬝ᵣ b := by
  change _ = action.flip b (mix y z)
  simp only [mix_apply, map_sum, LinearMap.flip_apply, action_apply, rsmul_rsmul]

theorem mix_single [DecidableEq ι] (i : ι) (b : ℍ) : mix y (Pi.single i b) = y i ⬝ᵣ b := by
  rw [mix_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem mix_push [DecidableEq ι] [Fintype κ] (f : κ → ι) (z) :
    mix y (Gram.push f z) = mix (y ∘ f) z := by
  rw [Gram.push_apply, map_sum, mix_apply (_ ∘ _)]
  simp only [mix_single, Function.comp_apply]

theorem mix_rot (r : Rot a) (z) : mix (r ∘ y) z = r (mix y z) := by
  simp [mix_apply]

end
end Multi


namespace Gram
open Multi

@[expose] public section

variable [Fintype ι] {q : Gram ι} {y : ι → Multi a}

def Model (q : Gram ι) (y : ι → Multi a) : Prop :=
  ∀ z, q z = ‖mix y z‖^2

theorem closed_model : IsClosed {p : Gram ι × (ι → Multi a) | p.1.Model p.2} := by
  simp only [Model, Set.ofPred_forall]
  refine isClosed_iInter fun z => isClosed_eq ?_ ?_
  · exact Continuous.quad_app (E := ι → ℍ) (F := ℝ) continuous_fst continuous_const
  · simp only [mix_apply]
    fun_prop

theorem Model.rot (h : q.Model y) (r : Rot a) : q.Model (r ∘ y) := by
  intro z
  rw [h, mix_rot, (show ∀ x, ‖r x‖ = ‖x‖ from r.iso.norm_map)]

theorem Model.minor [DecidableEq ι] [Fintype κ] (h : q.Model y) (f : κ → ι) :
    (q.minor f).Model (y ∘ f) := by
  intro z
  rw [minor_apply, h, mix_push]

end

public theorem assoc_formula {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q : QuadraticMap ℝ E ℝ) (x y) :
    q.associated x y = (q (x+y) - q x - q y) / 2 := by
  have d (w) : q.associated w w = q w := QuadraticMap.associated_eq_self_apply ℝ q w
  have s : q.associated y x = q.associated x y := QuadraticMap.associated_isSymm ℝ q y x
  rw [← d (x+y)]
  simp only [map_add, LinearMap.add_apply, d, s]
  ring

private def shift (z : ι → ℍ) (p : ℍ) : ι → ℍ := fun i => z i * p

private structure Central (q : Gram ι) : Prop where
  nonneg (z) : 0 ≤ q z
  norm (z p) : q (shift z p) = ‖p‖^2 * q z

private structure Copy (q : Gram ι) (a : ℕ) where
  u : Multi a →ₗ[ℝ] (ι → ℍ)
  norm (x) : q (u x) = ‖x‖^2
  right (x p) : u (x ⬝ᵣ p) = shift (u x) p

variable {q : Gram ι}

private theorem Central.assoc (h : Central q) (z w p) :
    q.associated (shift z p) (shift w p) = q.associated z w * ‖p‖^2 := by
  rw [assoc_formula, assoc_formula, ← show shift (z+w) p = shift z p + shift w p by
    funext i; exact add_mul ..]
  rw [h.norm, h.norm, h.norm]
  ring

namespace Copy

open InnerProductSpace
variable (c : Copy q a)

private theorem assoc (x y) : q.associated (c.u x) (c.u y) = ⟪x,y⟫ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    assoc_formula, ← map_add, c.norm, c.norm, c.norm]
  simp only [sq]


private def projection (z : ι → ℍ) : Multi a :=
  (toDual ℝ (Multi a)).symm (((q.associated z).comp c.u).toContinuousLinearMap)

private theorem projection_inner (z x) :
    ⟪c.projection z,x⟫ = q.associated z (c.u x) := toDual_symm_apply

private def proj : (ι → ℍ) →ₗ[ℝ] Multi a where
  toFun := c.projection
  map_add' z w := ext_inner_right ℝ fun _ => by
    rw [inner_add_left, projection_inner, projection_inner, projection_inner,
      map_add, LinearMap.add_apply]
  map_smul' r z := ext_inner_right ℝ fun _ => by
    rw [RingHom.id_apply, real_inner_smul_left, projection_inner, projection_inner, map_smul]
    rfl

private theorem proj_inner (z x) :
    ⟪c.proj z,x⟫ = q.associated z (c.u x) := c.projection_inner z x

private theorem proj_u (x) : c.proj (c.u x) = x :=
  ext_inner_right ℝ fun _ => (c.proj_inner ..).trans (c.assoc ..)

private theorem proj_shift (h : Central q) (z p) :
    c.proj (shift z p) = c.proj z ⬝ᵣ p := by
  by_cases hp : p = 0
  · subst p
    rw [show shift z 0 = 0 by funext i; exact mul_zero _, map_zero, rsmul_zero]
  apply ext_inner_right ℝ
  intro x
  rw [← show x ⬝ᵣ p⁻¹ ⬝ᵣ p = x by rw [rsmul_rsmul, inv_mul_cancel₀ hp, rsmul_one]]
  rw [inner_rsmul, proj_inner, proj_inner, c.right, h.assoc]

-- Extend the copy with the quaternionic line of a unit residual vector.

private def tail (x : Multi (a+1)) : Multi a := Multi.mk fun i => x i.succ

private def stepMap (z : ι → ℍ) : Multi (a+1) →ₗ[ℝ] (ι → ℍ) where
  toFun x := shift z (x 0) + c.u (tail x)
  map_add' x y := by
    rw [show tail (x+y) = tail x + tail y from rfl, map_add c.u, Multi.add_apply,
      show shift z (x 0 + y 0) = shift z (x 0) + shift z (y 0) by funext i; exact mul_add ..]
    exact add_add_add_comm ..
  map_smul' r x := by
    rw [show tail (r • x) = r • tail x from rfl, map_smul c.u, Multi.smul_apply, RingHom.id_apply,
      show shift z (r • x 0) = r • shift z (x 0) by funext i; exact mul_smul_comm .., smul_add]

private theorem norm_succ (x : Multi (a+1)) : ‖x‖^2 = ‖x 0‖^2 + ‖tail x‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_eq]
  rw [Fin.sum_univ_succ]
  rfl

private theorem pythagoras {w} (hw : c.proj w = 0) (x) :
    q (w + c.u x) = q w + ‖x‖^2 := by
  have hh := c.proj_inner w x
  rw [assoc_formula, hw, inner_zero_left, c.norm] at hh
  linear_combination -2 * hh

private def step (h : Central q) {z} (hz : c.proj z = 0) (hn : q z = 1) : Copy q (a+1) where
  u := c.stepMap z
  norm x := by
    have : c.proj (shift z (x 0)) = 0 := by rw [proj_shift c h, hz, zero_rsmul]
    exact (c.pythagoras this (tail x)).trans (by rw [h.norm, hn, mul_one, ← norm_succ])
  right x p := by
    change shift z (x 0 * p) + c.u (tail x ⬝ᵣ p) = shift (shift z (x 0) + c.u (tail x)) p
    rw [c.right]
    funext i
    simp only [shift, Pi.add_apply, add_mul, mul_assoc]

private def base (q : Gram ι) : Copy q 0 where
  u := 0
  norm x := by
    rw [show x = 0 from Multi.ext fun i => i.elim0]
    simp
  right _ p := by
    funext i
    exact (zero_mul p).symm

include c in
private theorem bound [Finite ι] : a ≤ Module.finrank ℝ (ι → ℍ) := by
  have hi : Function.Injective c.u := Function.LeftInverse.injective c.proj_u
  apply le_trans _ (LinearMap.finrank_le_finrank_of_injective hi)
  rw [Multi.finrank]
  omega

private theorem formula (h : Central q) (hmax : ¬Nonempty (Copy q (a+1))) (z) :
    q z = ‖c.proj z‖^2 := by
  let w := z - c.u (c.proj z)
  have hw : c.proj w = 0 := by unfold w; rw [map_sub, proj_u, sub_self]
  have hv : q w = 0 := by
    by_contra hn
    let r := (Real.sqrt (q w))⁻¹
    have unit : q (r • w) = 1 := by
      rw [q.map_smul]
      change (r * r) * q w = 1
      rw [← sq]
      unfold r
      rw [inv_pow, Real.sq_sqrt (h.nonneg w), inv_mul_cancel₀ hn]
    exact hmax ⟨c.step h (by rw [map_smul, hw, smul_zero]) unit⟩
  have hg := c.pythagoras hw (c.proj z)
  rw [hv, zero_add, show w + c.u (c.proj z) = z from sub_add_cancel ..] at hg
  exact hg

end Copy

private theorem Central.model [Fintype ι] (h : Central q) :
    ∃ (n : ℕ) (y : ι → Multi n), q.Model y ∧ Function.Surjective (mix y) := by
  classical
  let P n := Nonempty (Copy q n)
  let n := Nat.findGreatest P (Module.finrank ℝ (ι → ℍ))
  obtain ⟨c⟩ : P n := Nat.findGreatest_spec (Nat.zero_le _) ⟨Copy.base q⟩
  have hmax : ¬P (n+1) := by
    rintro ⟨c'⟩
    exact Nat.not_succ_le_self n (Nat.le_findGreatest c'.bound ⟨c'⟩)
  let y (i) := c.proj (Pi.single i 1)
  have hm : mix y = c.proj := by
    apply LinearMap.pi_ext
    intro i b
    rw [mix_single]
    change c.proj _ ⬝ᵣ b = _
    rw [← c.proj_shift h]
    apply congrArg c.proj
    funext j
    simp only [shift, Pi.single_apply]
    split <;> simp
  refine ⟨n, y, fun z => by rw [hm]; exact c.formula h hmax z, ?_⟩
  rw [hm]
  exact fun x => ⟨_, c.proj_u x⟩

end Gram

open Gram

private theorem central {v : Score ι} (hv : IsScore v) : Central v.gram := by
  refine ⟨fun z => hv.nonneg z 1, fun z p => ?_⟩
  by_cases hp : p = 0
  · subst p
    rw [show shift z 0 = 0 by funext i; exact mul_zero _]
    simp
  have hn := norm_ne_zero_iff.mpr hp
  let u := ‖p‖⁻¹ • p
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  have eq : shift z p = ‖p‖ • shift z u := by
    funext i
    exact (congrArg (fun b => z i * b) (smul_inv_smul₀ hn p).symm).trans (mul_smul_comm ..)
  have hh : v.gram (shift z u) = v.gram z := hv.right u hu z 1
  rw [eq, v.gram.map_smul, hh, sq]
  rfl

public theorem IsScore.model [Fintype ι] {v : Score ι} (hv : IsScore v) :
    ∃ (n : ℕ) (y : ι → Multi n), v.gram.Model y ∧ Function.Surjective (Multi.mix y) :=
  (central hv).model

end OAI.NumberTheory.BSD.C11
