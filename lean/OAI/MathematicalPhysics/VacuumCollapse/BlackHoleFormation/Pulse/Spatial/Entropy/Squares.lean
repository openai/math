module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.EntropyAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Squares and coercivity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching
open scoped SmoothBranching.RealArith

open Set Filter Topology
open scoped ContDiff ComplexConjugate SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- A quadratic form dominating the square norm. -/
structure Square (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  bil : E →L[ℝ] E →L[ℝ] ℝ
  comm (v w) : bil v w = bil w v
  bound (v) : ‖v‖^2 ≤ bil v v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Square

variable (s : Square E)

def sq (v : E) := s.bil v v

theorem nonneg (v : E) : 0 ≤ s.sq v := (sq_nonneg _).trans (s.bound v)

private theorem of_inner_equiv {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃L[ℝ] F) : Nonempty (Square E) := by
  let B : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  let C := ‖e.symm.toContinuousLinearMap‖
  refine ⟨C^2 • B.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap, ?_, ?_⟩
  · intro v w
    exact congrArg (C^2 * ·) (real_inner_comm (e w) (e v))
  · intro v
    change ‖v‖^2 ≤ C^2 * inner ℝ (e v) (e v)
    rw [real_inner_self_eq_norm_sq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    exact (congrArg norm (e.symm_apply_apply v)).ge.trans
      (e.symm.toContinuousLinearMap.le_opNorm (e v))

theorem nonempty [FiniteDimensional ℝ E] : Nonempty (Square E) :=
  of_inner_equiv (F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (.ofFinrankEq (by simp))

end Square

theorem vdot_sum (v w : V) : vdot v w = ∑ i, inner ℝ (v i) (w i) :=
  PDE.piEnergy_apply ..

theorem vdot_comm (v w : V) : vdot v w = vdot w v := by
  simp only [vdot_sum]
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm ..

theorem vdot_sq (v : V) : vdot v v = ∑ i, ‖v i‖^2 := by
  simp only [vdot_sum, real_inner_self_eq_norm_sq]

def vsquare : Square V where
  bil := vdot
  comm := vdot_comm
  bound v := by
    rw [vdot_sq, ← Real.le_sqrt (by positivity) (by positivity),
      pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun i => Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

def vsq (v : V) := vdot v v

theorem vsq_nonneg (v : V) : 0 ≤ vsq v := vsquare.nonneg v

theorem skip_apply (k : Fin 5) (v : V) (i : Fin 5) :
    skip k v i = if i = k then 0 else v i := by
  change (if i = k then 0 else (ContinuousLinearMap.proj i : V →L[ℝ] ℂ)) v = _
  split <;> rfl

theorem skip_sym (k : Fin 5) : PDE.IsSym vdot (skip k) := by
  intro v w
  rw [vdot_sum, vdot_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [skip_apply, skip_apply]
  split
  · rw [inner_zero_left, inner_zero_right]
  · rfl

theorem skip_skip (k : Fin 5) (v : V) : skip k (skip k v) = skip k v := by
  funext i
  simp only [skip_apply]
  split <;> rfl

theorem vdot_skip (k : Fin 5) (v : V) :
    vdot v (skip k v) = vsq (skip k v) := by
  rw [vsq, skip_sym k, skip_skip]

theorem skip_le (k : Fin 5) (v : V) : vsq (skip k v) ≤ vsq v := by
  simp only [vsq, vdot_sq]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [skip_apply]
  split
  · rw [norm_zero, zero_pow (by decide)]
    exact sq_nonneg _
  · exact le_rfl

theorem proj_bound (v : V) : vsq v ≤ vsq (Gproj v) + vsq (Tproj v) := by
  simp only [vsq, vdot_sq, Gproj, Tproj, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [skip_apply, skip_apply]
  split
  · subst i
    rw [ite_eq_right (by decide)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

theorem Bproj_apply (v : V) (i : Fin 5) :
    Bproj v i = if i = 4 then v i else 0 := by
  change v i - skip 4 v i = _
  rw [skip_apply]
  split
  · exact sub_zero _
  · exact sub_self _

theorem proj_add (v : V) : Gproj v + Bproj v = v :=
  add_sub_cancel ..

theorem vdot_split (v w : V) :
    vdot v w = vdot (Gproj v) w + vdot v (Bproj w) := by
  have h : PDE.IsSym vdot Gproj := skip_sym 4
  rw [h, ← map_add, proj_add]

theorem Bproj_good (v : V) : Bproj (Gproj v) = 0 :=
  sub_eq_zero.mpr (skip_skip _ _).symm

theorem Bproj_T (v : V) : Bproj (Tproj v) = Bproj v := by
  funext i
  simp only [Bproj_apply, Tproj, skip_apply]
  split
  · subst i; rfl
  · rfl

theorem T_Bproj (v : V) : Tproj (Bproj v) = Bproj v := by
  funext i
  rw [Tproj, skip_apply, Bproj_apply]
  split
  · subst i; rfl
  · rfl

theorem Bproj_B (v : V) : Bproj (Bproj v) = Bproj v := by
  change Bproj (v - Gproj v) = _
  rw [map_sub, Bproj_good, sub_zero]

/-! ## Coercivity -/

/-- Reference quadratic form. -/
def refSq (x : ℝ) (v : V) := vsq (Gproj v) + x * vsq v

/-- Comparable quadratic forms up to the singular edge included. -/
def Coercive (x : ℝ) (m : MatrixV) : Prop :=
  ∀ v, refSq x v ≤ 5 * vdot v (normal x m v) ∧
    vdot v (normal x m v) ≤ 2 * refSq x v

theorem normal_flux (x : ℝ) (m : MatrixV) (v : V) :
    vdot v (normal x m v) = vsq (Gproj v) + x * vdot v (m v) := by
  rw [normal, add_apply, smul_apply, map_add, map_smul, Gproj, vdot_skip]
  rfl

private theorem perturb (m : MatrixV) (hm : ‖vdot‖ * ‖m‖ ≤ 1/20) (v : V) :
    |vdot v (m v)| ≤ 1/20 * vsq v :=
  calc
    _ ≤ ‖vdot‖ * ‖v‖ * ‖m v‖ := vdot.le_opNorm₂ ..
    _ ≤ ‖vdot‖ * ‖v‖ * (‖m‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (m.le_opNorm _) (by positivity)
    _ = ‖vdot‖ * ‖m‖ * ‖v‖^2 := by rw [mul_mul_mul_comm, sq]
    _ ≤ _ := mul_le_mul hm (vsquare.bound _) (sq_nonneg _) (by norm_num)

private theorem coercive_bounds {x y g t v d : ℝ} (hx : x ∈ Icc (0:ℝ) (7/5))
    (hy : y ∈ Icc (0:ℝ) (7/5)) (hg : 0 ≤ g) (ht : 0 ≤ t) (hl : v ≤ g+t) (hu : t ≤ v)
    (hp : |d - (1-y/2)*t| ≤ 1/20 * v) :
    g + x * v ≤ 5 * (g + x * d) ∧ g + x * d ≤ 2 * (g + x * v) := by
  have hv := ht.trans hu
  have l : v/5 - 3/10 * g ≤ d := by rarith [(abs_le.mp hp).1, hy.2 * ht, hl, hv]
  have u : d ≤ 2 * v := by rarith [(abs_le.mp hp).2, hy.1 * ht, hu, hv]
  constructor
  · rarith [hx.1 * l, hx.2 * hg, hg]
  · rarith [hx.1 * u, hg]

theorem coercive {x y : ℝ} {m : MatrixV} (hx : x ∈ Icc (0:ℝ) (7/5))
    (hy : y ∈ Icc (0:ℝ) (7/5))
    (hp : ‖vdot‖ * ‖m - (1-y/2) • Tproj‖ ≤ 1/20) :
    Coercive x m := by
  intro v
  rw [normal_flux]
  have h := perturb _ hp v
  rw [sub_apply, smul_apply, map_sub, map_smul, Tproj, vdot_skip] at h
  exact coercive_bounds hx hy (vsq_nonneg _) (vsq_nonneg _) (proj_bound v) (skip_le 0 v) h

private theorem cancel_aux {z c r : ℝ} (hz : 0 ≤ z) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : z^2 ≤ 5 * (c * z * r)) : z ≤ 5 * c * r := by
  rcases hz.eq_or_lt with he|hp
  · rw [← he]; positivity
  · exact (mul_le_mul_iff_right₀ hp).mp (by rarith [h])

theorem Coercive.inverse {m : MatrixV} (h : Coercive 1 m) (v : V) :
    ‖v‖ ≤ 5 * ‖vdot‖ * ‖normal 1 m v‖ := by
  refine cancel_aux (norm_nonneg v) (norm_nonneg vdot) (norm_nonneg _) ?_
  have he := (h v).1
  rw [refSq, one_mul] at he
  exact le_trans (vsquare.bound v) <| le_trans (le_add_of_nonneg_left (vsq_nonneg _)) <|
    he.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (vdot.le_opNorm₂ ..))
      (by norm_num))

theorem Coercive.speed {m : MatrixV} {x r : ℝ} (h : Coercive x m)
    (hx : 0 ≤ x) (hb : Block m r) : 0 ≤ r * x := by
  let v := Bproj 1
  have hv : 0 < vdot v v :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun he => by
      simpa [v, Bproj_apply] using congrFun he 4)) (vsquare.bound v)
  have g : Gproj v = 0 := by
    simpa only [v, Bproj_B, add_eq_right] using proj_add v
  have a : 0 ≤ refSq x v :=
    add_nonneg (vsq_nonneg _) (mul_nonneg hx (vsq_nonneg _))
  have b := a.trans (h v).1
  rw [vdot_split, g, map_zero, zero_apply, zero_add, normal, add_apply, smul_apply,
    map_add, Bproj_good, map_smul, hb, zero_add, smul_smul, map_smul, smul_eq_mul] at b
  exact nonneg_of_mul_nonneg_left (by rarith [b]) hv

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy
