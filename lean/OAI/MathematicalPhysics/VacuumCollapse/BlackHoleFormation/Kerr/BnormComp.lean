module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.BnormTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Comparison with ordinary norms

Unweighted `jnorm`/`bnorm` comparison on compact `x` ranges,
and estimates with losses of powers of `x` valid to the boundary.
Constants can always be uniform in the (unbounded) time coordinate.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {z : V 4} {k : ℕ} {α : ℝ} {f g : V 4 → E}

section
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem slice {p : E → F → G} {a : E} {b : F}
    (hp : ContDiffAt ℝ k (Function.uncurry p) (a, b)) :
    jnorm k (p a) b ≤ jnorm k (Function.uncurry p) (a, b) := by
  have hL : ‖ContinuousLinearMap.inr ℝ E F‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp [Prod.norm_def]
  have hc : ContDiffAt ℝ k (fun v => (Function.uncurry p) ((a, 0) + v))
      (ContinuousLinearMap.inr ℝ E F b) :=
    ContDiffAt.comp (g := Function.uncurry p) _ (by simpa using hp) (contDiffAt_const.add contDiffAt_id)
  have h := jnorm_comp_clm (ContinuousLinearMap.inr ℝ E F) hc
  rw [max_eq_left hL, jnorm_comp_add_left] at h
  simpa using h

private theorem slice_bound {p : E → F → G} {q : E → F} {s : Set E}
    (hs : IsCompact s) (hq : Continuous q)
    (hp : ∀ a ∈ s, ContDiffAt ℝ k (Function.uncurry p) (a, q a)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ s, jnorm k (p a) (q a) ≤ C := by
  have hc : ContinuousOn (fun a => jnorm k (Function.uncurry p) (a, q a)) s := fun a ha =>
    ((hp a ha).continuousAt_jnorm.comp (f := fun a => (a,q a))
      (continuousAt_id.prodMk hq.continuousAt)).continuousWithinAt
  obtain ⟨C,hC⟩ := (hs.image_of_continuousOn hc).bddAbove
  exact ⟨max 1 C, le_max_left .., fun a ha =>
    (slice (hp a ha)).trans (le_max_of_le_right (hC (mem_image_of_mem _ ha)))⟩

end

/-- Time and radial compactness. -/
theorem isCompact_time_x {t u : Set ℝ} (ht : IsCompact t) (hu : IsCompact u) :
    IsCompact {z : V 4 | z 0 ∈ t ∧ x z ∈ u} := by
  obtain ⟨a,ha⟩ := hu.bddBelow
  refine ((ht.prod (isCompact_rad_le (n := 3) (2-a))).image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset
      ((ht.isClosed.preimage (continuous_apply 0)).inter
        (hu.isClosed.preimage continuous_x)) ?_
  rintro z ⟨h1,h2⟩
  have hb : rad (sp z) ≤ 2-a := by
    rw [← two_sub_x]
    exact sub_le_sub_left (ha h2) _
  exact ⟨(z 0,sp z), ⟨h1,hb⟩, tx_sp z⟩

private def K (b : ℝ) := {z : V 4 | z 0 ∈ ({0} : Set ℝ) ∧ x z ∈ Icc 0 b}

private theorem compact_K (b : ℝ) : IsCompact (K b) :=
  isCompact_time_x isCompact_singleton isCompact_Icc

variable {a b : ℝ}

private theorem at_K (hz : x z ∈ Icc 0 b) :
    ∃ w ∈ K b, ∃ t : ℝ, z = w + tx t 0 := by
  refine ⟨z + tx (-z 0) 0, ⟨by simp, by rwa [x_add_time]⟩, z 0, ?_⟩
  rw [add_assoc, ← tx_add, neg_add_cancel, add_zero, tx_zero_zero, add_zero]

theorem exists_bnorm_le_jnorm (k : ℕ) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : V 4}, x z ∈ Icc 0 b → ∀ {f : V 4 → E}, ContDiffAt ℝ k f z →
      bnorm k f z ≤ C * jnorm k f z := by
  obtain ⟨C,hC,h⟩ := slice_bound (k := k) (compact_K b) continuous_const
    (fun z hz => contDiffAt_uncurry_recenter (hz.2.2.trans_lt hb))
  have hp := one_pos.trans_le hC
  refine ⟨k.factorial * C^k,
    mul_pos (Nat.cast_pos.mpr k.factorial_pos) (pow_pos hp _), ?_⟩
  intro z hz f hf
  obtain ⟨w,hw,t,rfl⟩ := at_K hz
  rw [← bnorm_add_time, ← jnorm_comp_add_right]
  have hc : ContDiffAt ℝ k (fun y => f (y + tx t 0)) (recenter w 0) := by
    rw [recenter_zero]
    exact hf.comp w (contDiffAt_id.add contDiffAt_const)
  refine (jnorm_comp hc (contDiffAt_recenter (hw.2.2.trans_lt hb))).trans ?_
  rw [recenter_zero, mul_right_comm _ (C^k)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) (max_le hC (h w hw)) k)
    (mul_nonneg (Nat.cast_nonneg _) (jnorm_nonneg ..))

private def scaled (z y : V 4) : BCoord :=
  (x z * (y 0 - z 0), x y - x z, x z • (ang y - ang z))

private theorem scaled_eq (hz : x z ≠ 0) :
    scaled z = x z • decenter z := by
  funext y
  exact Prod.ext rfl (Prod.ext (mul_div_cancel₀ _ hz).symm rfl)

private theorem contDiffAt_scaled (hz : x z < 2) :
    ContDiffAt ℝ k (Function.uncurry scaled) (z,z) := by
  have hx := contDiffAt_x (k := k) hz
  have ha := contDiffAt_ang (k := k) hz
  have ht := contDiffAt_apply ℝ ℝ (n := (k:ℕ∞ω)) 0 z
  have hx₁ := hx.comp (z,z) contDiffAt_fst
  exact (hx₁.mul ((ht.comp _ contDiffAt_snd).sub (ht.comp _ contDiffAt_fst))).prodMk
    (((hx.comp _ contDiffAt_snd).sub hx₁).prodMk
      (hx₁.smul ((ha.comp _ contDiffAt_snd).sub (ha.comp _ contDiffAt_fst))))

theorem decenter_add_time (z y : V 4) (t : ℝ) :
    decenter (z + tx t 0) (y + tx t 0) = decenter z y := by
  simp only [decenter, Pi.add_apply, add_sub_add_right_eq_sub, x_add_time, ang_add_time]

theorem exists_jnorm_decenter_bound (k : ℕ) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z}, x z ∈ Ioc 0 b → x z * max 1 (jnorm k (decenter z) z) ≤ C := by
  obtain ⟨C,hC,h⟩ := slice_bound (k := k) (compact_K b) continuous_id
    (fun z hz => contDiffAt_scaled (hz.2.2.trans_lt hb))
  refine ⟨max b C, (one_pos.trans_le hC).trans_le (le_max_right ..), ?_⟩
  intro z hz
  rw [mul_max_of_nonneg _ _ hz.1.le, mul_one]
  refine max_le_max hz.2 ?_
  obtain ⟨w,hw,t,rfl⟩ := at_K (Ioc_subset_Icc_self hz)
  rw [x_add_time] at hz ⊢
  rw [← jnorm_comp_add_right]
  simp only [decenter_add_time]
  have hv : jnorm k (scaled w) w ≤ C := h w hw
  rw [scaled_eq hz.1.ne', jnorm_const_smul _ (contDiffAt_decenter (hz.2.trans_lt hb)),
    Real.norm_eq_abs, abs_of_pos hz.1] at hv
  exact hv

theorem exists_pow_mul_jnorm_le_bnorm (k : ℕ) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z}, x z ∈ Ioc 0 b → ∀ {f : V 4 → E}, ContDiffAt ℝ k f z →
      (x z)^k * jnorm k f z ≤ C * bnorm k f z := by
  obtain ⟨C,hC,h⟩ := exists_jnorm_decenter_bound k hb
  refine ⟨k.factorial * C^k,
    mul_pos (Nat.cast_pos.mpr k.factorial_pos) (pow_pos hC _), ?_⟩
  intro z hz f hf
  have hz' := hz.2.trans_lt hb
  have hc : ContDiffAt ℝ k (f ∘ recenter z) (decenter z z) := by
    rw [decenter_self]
    exact contDiffAt_comp_recenter hz' hf
  have he : (f ∘ recenter z) ∘ decenter z = f :=
    funext fun y => congrArg _ (recenter_decenter hz.1.ne' y)
  have hj := jnorm_comp hc (contDiffAt_decenter hz')
  rw [he, decenter_self] at hj
  refine (mul_le_mul_of_nonneg_left hj (pow_nonneg hz.1.le k)).trans ?_
  rw [mul_left_comm, ← mul_pow, mul_right_comm _ (C^k)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hz.1.le (le_max_of_le_left zero_le_one)) (h hz) k)
    (mul_nonneg (Nat.cast_nonneg _) (jnorm_nonneg ..))

theorem exists_jnorm_le_bnorm (k : ℕ) (ha : 0 < a) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z}, x z ∈ Icc a b → ∀ {f : V 4 → E}, ContDiffAt ℝ k f z →
      jnorm k f z ≤ C * bnorm k f z := by
  obtain ⟨C,hC,h⟩ := exists_pow_mul_jnorm_le_bnorm (E := E) k hb
  have hp := pow_pos ha k
  refine ⟨(a^k)⁻¹*C, mul_pos (inv_pos.mpr hp) hC, ?_⟩
  intro z hz f hf
  rw [mul_assoc, le_inv_mul_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hz.1 k) (jnorm_nonneg ..)).trans
    (h ⟨ha.trans_le hz.1, hz.2⟩ hf)

theorem exists_jnorm_le_bnorm2 (k : ℕ) (α : ℝ) (ha : 0 < a) (hb : b < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z}, x z ∈ Icc a b → ∀ {f : V 4 → E}, ContDiffAt ℝ (k+2) f z →
      jnorm (k+2) f z ≤ C * bnorm2 k α f z := by
  obtain ⟨C,hC,h⟩ := exists_jnorm_le_bnorm (E := V 4 →L[ℝ] V 4 →L[ℝ] E) k ha hb
  have hc : ContinuousOn (fun y : ℝ => (y^α)⁻¹) (Icc a b) := fun y hy => by
    have hp := ha.trans_le hy.1
    exact ((continuousAt_id.rpow_const (Or.inl hp.ne')).inv₀
      (Real.rpow_pos_of_pos hp _).ne').continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  let M := max 1 (C*D)
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨M, one_pos.trans_le hM, ?_⟩
  intro z hz f hf
  have hf' : ContDiffAt ℝ (k+1) (fderiv ℝ f) z := hf.fderiv_right (by rw [add_assoc]; rfl)
  have hp := Real.rpow_pos_of_pos (ha.trans_le hz.1) α
  have hmax : bnorm2 k α f z ≤ M * bnorm2 k α f z :=
    le_mul_of_one_le_left (bnorm2_nonneg ..) hM
  rw [jnorm_succ', jnorm_succ']
  refine max_le ((norm_le_bnorm k _ _).trans (bnorm_le_bnorm2.trans hmax))
    (max_le ((norm_le_bnorm k _ _).trans (bnorm_fderiv_le_bnorm2.trans hmax)) ?_)
  refine (h hz (hf'.fderiv_right le_rfl)).trans ?_
  refine (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hp).mpr last_le_bnorm2) hC.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (le_max_of_le_right (mul_le_mul_of_nonneg_left (hD (mem_image_of_mem _ hz)) hC.le))
    (bnorm2_nonneg ..)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
