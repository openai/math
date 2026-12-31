module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import Mathlib.Algebra.Group.ForwardDiff

/-!
# The cap extension

For correcting an approximate station we have to extend the stress on the required
equation region. We give a fixed linear operator on globally defined fields
that loses **no derivatives** through a prescribed range. Extension is by
finite differences off a graph. In particular this works well even if separately
constructed stationary families happen to coincide on the required region.

We also record `cnorm` estimates for pullback by dilation and, more generally,
by a homogeneous map taking punctured space into punctured space.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

open scoped FastInstances FastInstances.Normed

noncomputable section

open Cyl Set Filter
open scoped Topology ContDiff

namespace CapExtension
section Mirror

variable {E : Type} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! Reflection across a wall by finite differences. -/

def wt (n i : ℕ) : ℝ :=
  (-1)^n * ((-1)^(n-i) * n.choose i)

theorem wt_zero (n : ℕ) : wt n 0 = 1 := by
  simp [wt, ← mul_pow]

def Moments (N k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ j ≤ k, ∑ i ∈ Finset.range (N+1), c i * (i:ℝ)^j = 0

theorem moments_wt (k : ℕ) : Moments (k+1) k (wt (k+1)) := by
  intro j hj
  have h := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (Nat.lt_succ_of_le hj)) (0:ℝ)
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp at h
  simp only [mul_assoc] at h
  simp only [wt, mul_assoc, ← Finset.mul_sum, h, mul_zero]

variable (N : ℕ) (c : ℕ → ℝ) (z : E)

def axis : E × ℝ →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ E ℝ).smulRight z

def step (i : ℕ) : E × ℝ →L[ℝ] E :=
  .fst ℝ E ℝ + (i:ℝ) • axis z

def clip (x : E × ℝ) := (x.1, max x.2 0)

def raw (f : E → F) (x : E × ℝ) :=
  ∑ i ∈ Finset.range (N+1), c i • f (step z i x)

def dc : ℕ → ℝ := fun i => c i * i

variable {N c} {k : ℕ}

lemma Moments.lower (h : Moments N (k+1) c) : Moments N k c :=
  fun j hj => h j (Nat.le_succ_of_le hj)

lemma Moments.down (h : Moments N (k+1) c) : Moments N k (dc c) :=
  fun j hj => by
    simpa only [dc, pow_succ', mul_assoc] using h (j+1) (Nat.succ_le_succ hj)

lemma step_zero {x : E × ℝ} (hx : x.2 = 0) (i) : step z i x = x.1 := by
  simp [step,axis,hx]

lemma raw_zero {x : E × ℝ} (hx : x.2 = 0) (h : Moments N k c) (f : E → F) :
    raw N c z f x = 0 := by
  have h0 : ∑ i ∈ Finset.range (N+1), c i = 0 := by simpa using h 0 k.zero_le
  simp only [raw, step_zero z hx, ← Finset.sum_smul, h0, zero_smul]

variable {z} {f : E → F} {f' : E → E →L[ℝ] F} {x : E × ℝ}

def rawD (N : ℕ) (c : ℕ → ℝ) (z : E) (f' : E → E →L[ℝ] F) (x : E × ℝ) :=
  (raw N c z f' x).comp (.fst ..) + (raw N (dc c) z f' x).comp (axis z)

lemma raw_deriv (hf : ∀ i ∈ Finset.range (N+1),
    HasFDerivAt f (f' (step z i x)) (step z i x)) :
    HasFDerivAt (raw N c z f) (rawD N c z f' x) x := by
  have id : rawD N c z f' x = ∑ i ∈ Finset.range (N+1),
      c i • (f' (step z i x)).comp (step z i) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [rawD, raw, dc, add_apply, ContinuousLinearMap.comp_apply,
      sum_apply, smul_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [step, add_apply, smul_apply, map_add,
      map_smul, smul_add, mul_smul]
  rw [id]
  exact HasFDerivAt.fun_sum
    (fun i hi => ((hf i hi).comp x (step z i).hasFDerivAt).const_smul (c i))

omit [NormedSpace ℝ E] in
lemma clip_lip : LipschitzWith 1 (clip (E := E)) := by
  unfold clip
  simpa using (LipschitzWith.prod_fst (α := E) (β := ℝ)).prodMk
    (LipschitzWith.prod_snd.max (LipschitzWith.const (0 : ℝ)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma clip_eq (hx : 0 ≤ x.2) : clip x = x := by
  rw [clip, max_eq_left hx]

lemma clip_deriv (mom : Moments N (k+1) c)
    (hf : ∀ i ∈ Finset.range (N+1),
      HasFDerivAt f (f' (step z i (clip x))) (step z i (clip x))) :
    HasFDerivAt (raw N c z f ∘ clip) (rawD N c z f' (clip x)) x := by
  have d := raw_deriv (c := c) hf
  rcases lt_or_ge 0 x.2 with h|h
  · rw [clip_eq h.le] at d ⊢
    refine d.congr_of_eventuallyEq ?_
    exact (continuous_snd.continuousAt.eventually (lt_mem_nhds h)).mono fun _ hy =>
      congrArg _ (clip_eq hy.le)
  · have hz : (clip x).2 = 0 := max_eq_right h
    have hd : rawD N c z f' (clip x) = 0 := by
      rw [rawD, raw_zero _ hz mom, raw_zero _ hz mom.down]
      exact zero_add _
    rw [hd, hasFDerivAt_iff_isLittleO] at d ⊢
    apply (d.comp_tendsto clip_lip.continuous.continuousAt).trans_isBigO
    apply Asymptotics.isBigO_iff.mpr
    exact ⟨((1 : NNReal) : ℝ), Eventually.of_forall fun y => (clip_lip (E := E)).norm_sub_le y x⟩

lemma clip_cd (mom : Moments N k c)
    (hf : ∀ i ∈ Finset.range (N+1), ContDiffAt ℝ k f (step z i (clip x))) :
    ContDiffAt ℝ k (raw N c z f ∘ clip) x := by
  have ev : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (N+1), ContDiffAt ℝ k f (step z i (clip y)) := by
    exact (eventually_all_finset _).mpr fun i hi =>
      ((step z i).continuous.comp clip_lip.continuous).continuousAt.eventually
        ((hf i hi).eventually (by simp))
  clear hf
  induction k generalizing F c with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨_, ev, fun y hy => ContinuousAt.continuousWithinAt ?_⟩
    exact tendsto_finsetSum _ fun i hi =>
      tendsto_const_nhds.smul ((hy i hi).continuousAt.tendsto.comp
        ((step z i).continuous.comp clip_lip.continuous).continuousAt)
  | succ k ih =>
    rw [Nat.cast_succ] at *
    rw [contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨rawD N c z (fderiv ℝ f) ∘ clip, ⟨_, ev, fun y hy =>
      clip_deriv mom (fun i hi => ((hy i hi).differentiableAt
        (by simp)).hasFDerivAt)⟩, ?_⟩
    have ev' : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (N+1),
        ContDiffAt ℝ k (fderiv ℝ f) (step z i (clip y)) :=
      ev.mono fun y hy i hi => (hy i hi).fderiv_right le_rfl
    exact ((ih mom.lower ev').clm_comp contDiffAt_const).add
      ((ih mom.down ev').clm_comp contDiffAt_const)

/-- Projection toward the side η>0, using finite reflection differences along z. -/
def mask (n : ℕ) (η : E → ℝ) (z : E) (f : E → F) (x : E) : F :=
  (raw (n+1) (wt (n+1)) z f ∘ clip) (x, η x)

lemma mask_cd {x : E} {η : E → ℝ} {n : ℕ} (hk : k ≤ n)
    (hη : ContDiffAt ℝ k η x)
    (hf : ∀ i ∈ Finset.range (n+1+1), ContDiffAt ℝ k f (step z i (clip (x, η x)))) :
    ContDiffAt ℝ k (mask n η z f) x := by
  have mom : Moments (n+1) k (wt (n+1)) := fun j hj => moments_wt n j (hj.trans hk)
  exact (clip_cd mom hf).comp x (contDiffAt_id.prodMk hη)

end Mirror

def e : V 4 := Pi.single 0 (-1)

lemma rad_e : rad e = 1 := by
  rw [rad_eq_one]; simp [e]

def gap (α : ℝ) (x : V 4) : ℝ :=
  2 / |1 - α| * (x 0 - α * rad x)

variable {α : ℝ} {x : V 4}

lemma gap_zero : gap α 0 = 0 := by simp [gap]

lemma gap_cd {k : ℕ∞ω} (hx : x ≠ 0) : ContDiffAt ℝ k (gap α) x :=
  contDiffAt_const.mul ((contDiff_apply ℝ ℝ 0).contDiffAt.sub
    (contDiffAt_const.mul (contDiffAt_rad hx)))

lemma gap_smul {t : ℝ} (ht : 0 < t) (x : V 4) :
    gap α (t • x) = t * gap α x := by
  simp only [gap, rad_smul, abs_of_pos ht, Pi.smul_apply, smul_eq_mul]
  ring

lemma gap_region (ha : α < 1) : gap α x < 0 ↔ x ∈ region α := by
  by_cases hx : x = 0
  · simp [hx, gap_zero, mem_region]
  · rw [gap, mem_region, and_iff_right hx, lat, div_lt_iff₀ (rad_pos_iff.mpr hx),
      abs_of_pos (sub_pos.mpr ha),
      ← lt_div_iff₀' (div_pos zero_lt_two (sub_pos.mpr ha)), zero_div, sub_neg]

lemma gap_shift (ha : α ∈ Ioo 0 1) {t : ℝ} (ht : 0 ≤ t) (x : V 4) :
    gap α (x + t • e) ≤ gap α x - 2 * t := by
  have h' : rad x - rad (x + t • e) ≤ t := by
    simpa [rad_smul, abs_of_nonneg ht, rad_e] using rad_sub_rad_le x (x + t • e)
  have h : (x + t • e) 0 - α * rad (x + t • e)
      ≤ x 0 - α * rad x - (1 - α) * t := by
    have eq : (x + t • e) 0 = x 0 - t := by simp [e, sub_eq_add_neg]
    rw [eq]; linarith only [mul_le_mul_of_nonneg_left h' ha.1.le]
  have hd := sub_pos.mpr ha.2
  simpa only [gap, abs_of_pos hd, mul_sub, ← mul_assoc, div_mul_cancel₀ _ hd.ne'] using
    mul_le_mul_of_nonneg_left h (div_pos zero_lt_two hd).le

lemma gap_closure (ha : α ∈ Ioo 0 1) (hx : gap α x ≤ 0) :
    x ∈ closure (region α) := by
  have h : Tendsto (fun t : ℝ => x + t • e) (𝓝[>] 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).smul
        (tendsto_const_nhds (x := e)))
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (gap_region ha.2).mp
    ((gap_shift ha ht.le x).trans_lt (sub_neg.mpr (hx.trans_lt (mul_pos zero_lt_two ht))))

def side (α : ℝ) (i : ℕ) (x : V 4) : V 4 :=
  x + ((i : ℝ) * gap α x) • e

lemma side_region (ha : α ∈ Ioo 0 1) (hx : 0 < gap α x) (i : ℕ) :
    side α (i + 1) x ∈ region α := by
  have hge : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
  have h := le_mul_of_one_le_left hx.le hge
  refine (gap_region ha.2).mp ((gap_shift ha (hx.le.trans h) x).trans_lt ?_)
  linarith only [hx, h]

lemma side_ne (ha : α ∈ Ioo 0 1) (hx : x ≠ 0) (i : ℕ) :
    side α i x ≠ 0 := by
  cases i with
  | zero => simpa [side]
  | succ i =>
    rcases lt_trichotomy 0 (gap α x) with h|h|h
    · exact ne_zero_of_mem_region (side_region ha h i)
    · simpa [side, ← h]
    · have hge : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
      have hs := mul_le_mul_of_nonpos_right hge h.le
      rw [one_mul] at hs
      have hu := gap_shift ha (neg_nonneg.mpr (hs.trans h.le)) (side α (i+1) x)
      rw [side, neg_smul, add_neg_cancel_right] at hu
      unfold side
      intro e'
      rw [e', gap_zero] at hu
      linarith only [hu, h, hs]

lemma side_smul (i : ℕ) {t : ℝ} (ht : 0 < t) (x : V 4) :
    side α i (t • x) = t • side α i x := by
  rw [side, side, gap_smul ht, mul_left_comm, mul_smul, smul_add]

lemma side_cd (i : ℕ) {k : ℕ∞ω} :
    IsCd k (side α i) :=
  ⟨by rw [side, gap_zero, mul_zero, zero_smul, add_zero],
    fun hx => contDiffAt_id.add
      ((contDiffAt_const.mul (gap_cd hx)).smul contDiffAt_const)⟩

lemma step_pos (hx : 0 ≤ gap α x) (i : ℕ) :
    step e i (clip (x, gap α x)) = side α i x := by
  rw [clip_eq hx, side, mul_smul]; rfl

lemma step_nonpos (hx : gap α x ≤ 0) (i : ℕ) :
    step e i (clip (x, gap α x)) = x :=
  step_zero e (max_eq_right hx) i

end CapExtension

open CapExtension
open scoped Classical

variable {α : ℝ} {k N : ℕ} {x : V 4} {E : Type*}

section
variable [AddCommGroup E] [Module ℝ E]

/-- Extend a field by finite differences. On the interface (and puncture) uses the
given value. Commutes with dilations as the geometry here is homogeneous. -/
public def extend (α : ℝ) (N : ℕ) : (V 4 → E) →ₗ[ℝ] (V 4 → E) where
  toFun f x := if gap α x ≤ 0 then f x else
    ∑ i ∈ Finset.range (N+1), (-wt (N+1) (i+1)) • f (side α (i+1) x)
  map_add' _ _ := by
    funext x
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    split <;> rfl
  map_smul' c _ := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply]
    split
    · rfl
    · simp only [smul_comm _ c, Finset.smul_sum]

variable (f : V 4 → E)

lemma extend_apply : extend α N f x = if gap α x ≤ 0 then f x else
    ∑ i ∈ Finset.range (N+1), (-wt (N+1) (i+1)) • f (side α (i+1) x) := rfl

public theorem extend_region (ha : α < 1) (hx : x ∈ region α) :
    extend α N f x = f x := by
  rw [extend_apply, ite_eq_left ((gap_region ha).mpr hx).le]

public theorem extend_full (ha : 1 < α) : extend α N f = f := by
  funext x
  have hg : gap α x ≤ 0 := by
    have h : x 0 ≤ rad x := (le_abs_self _).trans
      ((norm_le_pi_norm x 0).trans (norm_le_rad _))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos_of_le (h.trans (le_mul_of_one_le_left (rad_nonneg _) ha.le)))
  rw [extend_apply, ite_eq_left hg]

public theorem extend_at_zero :
    extend α N f 0 = f 0 := by rw [extend_apply, ite_eq_left gap_zero.le]

public theorem cap_sub_extend (ha : α < 1) :
    Cap α (f - extend α N f) :=
  fun _ hx => sub_eq_zero.mpr (extend_region f ha hx).symm

public theorem extend_idem (ha : α ∈ Ioo 0 1) :
    extend α N (extend α N f) = extend α N f := by
  funext x
  rw [extend_apply]
  split
  · rfl
  · rename_i h
    rw [extend_apply f, ite_eq_right h]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg _ (extend_region f ha.2 (side_region ha (lt_of_not_ge h) i))

public theorem extend_dilate {a : ℝ} (ha : 0 < a) :
    extend α N (dilate a f) = dilate a (extend α N f) := by
  funext x
  rw [dilate_apply, extend_apply, extend_apply, gap_smul ha]
  simp only [← le_div_iff₀' ha, zero_div, side_smul _ ha, dilate_apply]

public theorem extend_scroll (j : ℤ) :
    extend α N (scroll j f) = scroll j (extend α N f) :=
  extend_dilate _ (by positivity)

variable {p : ℕ} {f}

public theorem Loops.extended (h : Loops p f) : Loops p (extend α N f) := by
  rw [Loops, ← extend_scroll, h.eq]

public theorem IsCSS.extended (h : IsCSS f) : IsCSS (extend α N f) := by
  intro a ha
  rw [← extend_dilate _ ha, h a ha]

public theorem LoopTwist.extended {z : Circle} {f : Fin 2 → V 4 → E}
    (h : LoopTwist p z f) :
    LoopTwist p z (fun i => extend α N (f i)) :=
  h.map _ fun _ => extend_scroll ..

public theorem extend_continuous [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousConstSMul ℝ E] :
    Continuous (extend α N (E := E)) := by
  apply continuous_pi
  intro x
  simp only [extend_apply]
  split
  · exact continuous_apply x
  · exact continuous_finsetSum _ fun _ _ => (continuous_apply _).const_smul _

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma extend_mask (f : V 4 → E) :
    extend α N f = f - mask N (gap α) e f := by
  funext x
  rw [extend_apply, Pi.sub_apply, mask, Function.comp_apply]
  split
  · rename_i h
    rw [raw_zero _ (show (clip (x, gap α x)).2 = 0 from max_eq_right h)
      (moments_wt N), sub_zero]
  · rename_i h
    have h' := (lt_of_not_ge h).le
    have hs : side α 0 x = x := by simp [side]
    simp only [raw, step_pos h', Finset.sum_range_succ' _ (N+1), wt_zero,
      hs, one_smul, neg_smul, Finset.sum_neg_distrib, sub_add_cancel_right]

public theorem isCd_extend (ha : α ∈ Ioo 0 1) (hk : k ≤ N)
    {f : V 4 → E} (hf : IsCd k f) :
    IsCd k (extend α N f) := by
  refine ⟨(extend_at_zero _).trans hf.at_zero, fun {x} hx => ?_⟩
  rw [extend_mask]
  refine (hf.contDiffAt hx).sub (mask_cd hk (gap_cd hx) (fun i _ => hf.contDiffAt ?_))
  rcases le_total 0 (gap α x) with h|h
  · rw [step_pos h]; exact side_ne ha hx _
  · rw [step_nonpos h]; exact hx

/-! ## Composition with homogeneous maps -/

public theorem isCd_dilate {n : ℕ} {f : V n → E} {k : ℕ∞ω}
    {a : ℝ} (ha : a ≠ 0) (hf : IsCd k f) :
    IsCd k (dilate a f) :=
  ⟨by rw [dilate_apply, smul_zero, hf.at_zero],
   fun hx => (hf.contDiffAt (smul_ne_zero ha hx)).comp _
     (by exact contDiffAt_id.const_smul a)⟩

public theorem cnorm_dilate {n : ℕ} {a : ℝ} (ha : 0 < a) (f : V n → E) (x : V n) :
    cnorm k (dilate a f) x = cnorm k f (a • x) := by
  simp only [cnorm, dilate_apply, rad_smul, abs_of_pos ha, dir_smul ha, mul_smul]

public theorem cdBall_dilate {n : ℕ} {a : ℝ} (ha : 0 < a)
    {f : V n → E} {r : ℝ} (hf : CdBall k f r) :
    CdBall k (dilate a f) r :=
  ⟨isCd_dilate ha.ne' hf.isCd, hf.nonneg,
    fun hx => (cnorm_dilate ha ..).trans_le (hf.bound (smul_ne_zero ha.ne' hx))⟩

public theorem cnorm_comp_homogeneous {m n : ℕ} {g : V m → V n}
    (hg : IsCd k g) (hne : ∀ x, x ≠ 0 → g x ≠ 0)
    (hhom : ∀ a : ℝ, 0 < a → ∀ x, g (a • x) = a • g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V n → E, IsCd k f → ∀ x : V m, x ≠ 0 →
      cnorm k (f ∘ g) x ≤ C * cnorm k f (g x) := by
  let coef (u : V m) := k.factorial * (max 1 (rad (g u))⁻¹)^k * (max 1 (cnorm k g u))^k
  have hc : ContinuousOn coef {u | rad u = 1} := by
    intro u (hu : rad u = 1)
    have hu0 := rad_pos_iff.mp (hu.symm ▸ zero_lt_one)
    have hrad := (continuous_rad.continuousAt.comp (hg.continuousAt hu0)).inv₀
      (rad_pos_iff.mpr (hne u hu0)).ne'
    exact ((continuousAt_const.mul ((continuousAt_const.max hrad).pow _)).mul
      ((continuousAt_const.max (continuousAt_cnorm hu0 (hg.contDiffAt hu0))).pow _)
      ).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_rad_eq 1).bddAbove_image hc
  refine ⟨max C 0, le_max_right .., fun f hf x hx => ?_⟩
  let u := dir x
  have hu := dir_eq_zero.not.mpr hx
  have hu1 : rad u = 1 := rad_dir hx
  have hr := rad_pos_iff.mpr hx
  let f' := dilate (rad x) f
  have hf' : IsCd k f' := isCd_dilate hr.ne' hf
  have dj := jnorm_le_cnorm hf' (hne u hu)
  rw [cnorm_dilate hr, ← hhom _ hr, rad_smul_dir] at dj
  have cj : cnorm k g u = jnorm k g u := by
    simp [cnorm, dir, hu1]
  have he : cnorm k (f ∘ g) x = jnorm k (f' ∘ g) u := by
    simp only [cnorm, Function.comp_def, hhom _ hr, f', dilate_apply, u]
  refine (le_trans ?_ (mul_le_mul_of_nonneg_right
    ((hC (mem_image_of_mem coef hu1)).trans (le_max_left ..)) (cnorm_nonneg ..)))
  rw [he]
  exact (jnorm_comp (hf'.contDiffAt (hne u hu)) (hg.contDiffAt hu)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dj (by positivity))
      (pow_nonneg (zero_le_one.trans (le_max_left ..)) k)).trans_eq (by
        dsimp only [coef]; rw [cj]; ring))

/-! ## The estimate -/

public theorem extend_bound (ha : α ∈ Ioo 0 1) (hk : k ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : V 4 → E, IsCd k f →
      ∀ r : ℝ, 0 ≤ r → (∀ x ∈ region α, cnorm k f x ≤ r) →
        cdGauge k (extend α N f) (C * r) := by
  let a (i : ℕ) := -wt (N+1) (i+1)
  let s := Finset.range (N+1)
  choose C hC h using fun i : ℕ => cnorm_comp_homogeneous (E := E) (k := k)
    (side_cd (i+1)) (fun _ hx => side_ne ha hx _) (fun _ ht => side_smul _ ht)
  let B := ∑ i ∈ s, |a i| * C i
  have hB : 0 ≤ max 1 B := zero_le_one.trans (le_max_left ..)
  refine ⟨_, hB, fun f hf r hr hb =>
    ⟨isCd_extend ha hk hf, mul_nonneg hB hr, fun {x} hx => ?_⟩⟩
  rcases le_or_gt (gap α x) 0 with hg | hg
  · apply le_trans _ (le_mul_of_one_le_left hr (le_max_left ..))
    have := mem_closure_iff_nhdsWithin_neBot.mp (gap_closure ha hg)
    refine le_of_tendsto (continuousAt_cnorm hx
      ((isCd_extend ha hk hf).contDiffAt hx)).continuousWithinAt
      (Filter.eventually_of_mem (self_mem_nhdsWithin (s := region α)) (fun y hy => ?_))
    have he : extend α N f =ᶠ[𝓝 y] f :=
      Filter.eventually_of_mem (isOpen_region.mem_nhds hy)
        fun _ hz => extend_region _ ha.2 hz
    exact (cnorm_congr he).trans_le (hb y hy)
  · have hcd (i : ℕ) : IsCd k (f ∘ side α i) :=
      ⟨by simp [side, gap_zero, hf.at_zero],
       fun hx => (hf.contDiffAt (side_ne ha hx i)).comp _ ((side_cd i).contDiffAt hx)⟩
    have he : extend α N f =ᶠ[𝓝 x] ∑ i ∈ s, a i • (f ∘ side α (i+1)) := by
      filter_upwards [(gap_cd (k := 0) hx).continuousAt.eventually (lt_mem_nhds hg)] with y hy
      rw [extend_apply, ite_eq_right (not_le_of_gt hy), Finset.sum_apply]
      rfl
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) hr)
    dsimp only [B]
    rw [cnorm_congr he, Finset.sum_mul]
    refine (cnorm_sum (fun i _ => (hcd (i+1)).const_smul _) hx).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [cnorm_const_smul _ (hcd _) hx, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h i f hf x hx).trans
      (mul_le_mul_of_nonneg_left (hb _ (side_region ha hg i)) (hC i))) (abs_nonneg _)

public theorem extend_op (ha : α ∈ Ioo 0 1) (hk : k ≤ N) :
    ((cdGauge k).op (cdGauge k)).mem (extend α N (E := E)) := by
  obtain ⟨C, hC, h⟩ := extend_bound (E := E) ha hk
  exact ⟨C, hC, fun f r (hf : CdBall k f r) =>
    h f hf.isCd r hf.nonneg (fun _ hx => hf.bound hx.1)⟩

public theorem extend_zero_iff (ha : α ∈ Ioo 0 1)
    {k : ℕ∞ω} {f : V 4 → E} (hf : IsCd k f) :
    extend α N f = 0 ↔ Cap α f := by
  refine ⟨fun h x hx => by rw [← extend_region (N := N) f ha.2 hx, h]; rfl, fun h => ?_⟩
  obtain ⟨C, _, hb⟩ := extend_bound (E := E) ha (Nat.zero_le N)
  have he := hb f (hf.of_le (by simp)) 0 le_rfl (fun x hx => by rw [cnorm_zero, h x hx, norm_zero])
  rw [mul_zero] at he
  exact cdGauge_separated _ he

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
