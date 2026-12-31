module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley.ManSeeley
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Tactic.ScopedNS

/-!
# Seeley extension estimates

We prove regularity and bounds by using also extensions with
differentiated weights. Thanks to the moments, we need no Taylor
formulas outside the original set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Proof

structure Good (ψ : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ ψ
  far {z} : z < -(1/8) → ψ z = 0
  near {z} : -(1/16) < z → ψ z = ψ 0

lemma good_cutoff : Good cutoff := by
  refine ⟨contDiff_cutoff, fun h => cutoff_far h.le, ?_⟩
  intro z h
  rw [cutoff_near.eq_of_nhds]
  exact Real.smoothTransition.one_of_one_le (by linarith)

def w (m : ℕ) (ψ : ℝ → ℝ) (j : ℕ) (z : ℝ) :=
  coeff j * (-scale j)^m * ψ (scale j ^ 2 * z)

namespace Good

variable {ψ : ℝ → ℝ} (H : Good ψ) {z : ℝ}
include H

lemma dn (hz : -(1/16) < z) : deriv ψ z = 0 := by
  have h : ψ =ᶠ[𝓝 z] fun _ => ψ 0 := (eventually_gt_nhds hz).mono (fun _ => H.near)
  rw [h.deriv_eq, deriv_const]

lemma dz : deriv ψ 0 = 0 := H.dn (by norm_num)

lemma diff : Good (deriv ψ) where
  cd := (contDiff_infty_iff_deriv.mp H.cd).2
  far {z} hz := by
    have h : ψ =ᶠ[𝓝 z] fun _ => 0 := (eventually_lt_nhds hz).mono (fun _ => H.far)
    rw [h.deriv_eq, deriv_const]
  near hz := (H.dn hz).trans H.dz.symm

lemma dw (m j : ℕ) (z : ℝ) : HasDerivAt (w m ψ j) (w (m+2) (deriv ψ) j z) z := by
  have h := (hasDerivAt_id' z).const_mul (scale j ^ 2)
  rw [mul_one] at h
  have g := ((((contDiff_infty_iff_deriv.mp H.cd).1 _).hasDerivAt).comp z h).const_mul
    (coeff j * (-scale j)^m)
  rw [show w (m+2) (deriv ψ) j z = coeff j * (-scale j)^m *
      (deriv ψ (scale j ^ 2 * z) * scale j ^ 2) by rw [w, pow_add]; ring]
  exact g

lemma w_far (m : ℕ) (hz : z < 0) {j : ℕ} (hj : j ∉ nodes z) : w m ψ j z = 0 := by
  have h : scale j ^ 2 * z < -(1/8) :=
    lt_of_not_ge fun h => hj (mem_nodes.mpr ⟨hz, by rwa [mul_neg, neg_le]⟩)
  rw [w, H.far h, mul_zero]

lemma mass (m : ℕ) (hz : 0 ≤ z) : ∑' j, w m ψ j z = ψ 0 := by
  have h := (moment m).mul_right (ψ 0)
  rw [one_mul] at h
  refine (h.congr_fun fun j => ?_).tsum_eq
  rw [w, H.near ((by norm_num : -(1/16:ℝ)<0).trans_le
    (show 0 ≤ scale j ^ 2 * z by positivity))]

lemma bounded (m : ℕ) :
    ∃ C, 1 ≤ C ∧ |ψ 0| ≤ C ∧ ∀ j z, |w m ψ j z| ≤ C / 2 * major j := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (H.cd.continuous.continuousOn (s := Icc (-(1/8)) 0))
  have b : |ψ 0| ≤ B := hB 0 ⟨by norm_num, le_rfl⟩
  have b0 := (abs_nonneg _).trans b
  have hb (z : ℝ) : |ψ z| ≤ B := by
    rcases lt_or_ge z (-(1/8)) with hz | hz
    · rw [H.far hz, abs_zero]; exact b0
    rcases le_or_gt z 0 with hn | hn
    · exact hB z ⟨hz, hn⟩
    · rwa [H.near ((by norm_num : -(1/16:ℝ) < 0).trans hn)]
  let A := ∑' j, |coeff j * (8^m * 2)^j|
  have hA (j) : |coeff j * (-scale j)^m| ≤ A * major j := by
    have h : |coeff j * (8^m * 2)^j| ≤ A :=
      (summable_coeff _).abs.le_tsum j (fun _ _ => abs_nonneg _)
    rw [mul_pow, pow_right_comm (8:ℝ), ← mul_assoc, ← scale, abs_mul,
      abs_of_pos (show (0:ℝ) < 2^j by positivity), abs_mul, abs_pow] at h
    rw [major, one_div, inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), abs_mul, abs_pow, abs_neg]
    exact h
  refine ⟨max (max 1 B) (2*A*B), le_max_of_le_left (le_max_left ..),
    b.trans (le_max_of_le_left (le_max_right ..)), fun j z => ?_⟩
  rw [w, abs_mul]
  calc
    _ ≤ A * major j * B := mul_le_mul (hA j) (hb _) (abs_nonneg _)
      ((abs_nonneg _).trans (hA j))
    _ = 2*A*B / 2 * major j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right ..) (by norm_num)) (major_pos j).le

lemma continuous_mass (m : ℕ) : Continuous fun z => ∑' j, w m ψ j z := by
  obtain ⟨C,_,_,h⟩ := H.bounded m
  refine continuous_iff_continuousAt.mpr fun z =>
    tendsto_tsum_of_dominated_convergence (major_sum.summable.mul_left (C/2))
      (fun j => (H.dw m j z).continuousAt)
      (.of_forall fun z j => h j z)

end Good

/-! ## Function values and continuity -/

variable {ψ : ℝ → ℝ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def L (m : ℕ) (ψ : ℝ → ℝ) (f : E × ℝ → F) (p : E × ℝ) :=
  if 0 ≤ p.2 then ψ 0 • f p
  else ∑ j ∈ nodes p.2, w m ψ j p.2 • f (p.1, sample j p.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma extend_eq (f : E × ℝ → F) : extend f = L 0 cutoff f := by
  ext p
  unfold extend line L
  split
  · rw [cutoff_near.eq_of_nhds, one_smul]
  · simp only [w, pow_zero, mul_one, weight]

variable (H : Good ψ) {s : Set E} {x : E} {z : ℝ} {f : E × ℝ → F}
include H

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma constant (m : ℕ) (f : E × ℝ → F) (c : F) (p : E × ℝ) :
    L m ψ (fun q => f q - c) p = L m ψ f p - (∑' j, w m ψ j p.2) • c := by
  unfold L
  split
  next h => rw [H.mass m h, smul_sub]
  next h =>
    rw [tsum_eq_sum (fun _ => H.w_far m (lt_of_not_ge h))]
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]

lemma value_estimate (m : ℕ) :
    ∃ C, 1 ≤ C ∧ ∀ {E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : E × ℝ → F) (p : E × ℝ),
      ‖L m ψ f p‖ ≤ C * bound (fun t => ‖f (p.1,t)‖) p.2 := by
  obtain ⟨C,hC,h,w⟩ := H.bounded m
  refine ⟨C,hC,?_⟩
  intro E F _ _ f p
  unfold L bound
  split
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  · rw [← mul_div_assoc, ← div_mul_eq_mul_div, Finset.mul_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w j _) (norm_nonneg _)

omit [NormedSpace ℝ E] in
lemma local_neg (m : ℕ) (f : E × ℝ → F) (hz : z < 0) :
    L m ψ f =ᶠ[𝓝 (x,z)]
      fun p => ∑ j ∈ nodes z, w m ψ j p.2 • f (p.1,sample j p.2) := by
  filter_upwards [continuousAt_snd.eventually (eventually_lt_nhds hz),
    continuousAt_snd.eventually (nodes_eventually hz)] with p hp h
  rw [L, ite_eq_right hp.not_ge]
  exact Finset.sum_subset h fun j _ hj => by rw [H.w_far m hp hj, zero_smul]

omit H [NormedSpace ℝ E] in
lemma pos_mono (hz : 0 < z) :
    s ×ˢ Ici 0 ∈ 𝓝[s ×ˢ univ] (x,z) := by
  rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  exact prod_mem_prod self_mem_nhdsWithin (Ici_mem_nhds hz)

omit [NormedSpace ℝ E] in
lemma continuous_L (m : ℕ)
    (h : ∀ t ∈ touch z, ContinuousWithinAt f (s ×ˢ Ici 0) (x,t)) :
    ContinuousWithinAt (L m ψ f) (s ×ˢ univ) (x,z) := by
  rcases lt_or_ge z 0 with hz | hz
  · have he := local_neg H (x := x) m f hz
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_
      (he.filter_mono nhdsWithin_le_nhds) (he.eq_of_nhds)
    refine tendsto_finsetSum _ fun j hj => ?_
    have hf := (h _ (sample_mem hj)).mono_of_mem_nhdsWithin (pos_mono (sample_pos j hz))
    exact Tendsto.smul ((H.dw m j z).continuousAt.tendsto.comp
        continuousAt_snd.continuousWithinAt)
      (hf.comp (s := s ×ˢ univ) (x := (x,z)) (t := s ×ˢ univ) (f := fun p => (p.1,sample j p.2))
        (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousWithinAt
        (fun _ h => ⟨h.1,trivial⟩))
  · obtain ⟨C,hC,hv⟩ := value_estimate H m
    let c := f (x,z)
    have hr : Tendsto (L m ψ (fun p => f p - c)) (𝓝[s ×ˢ univ] (x,z)) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
      have hδ : 0 < ε/2/C := by positivity
      have hh : ∀ t ∈ touch z, ∀ᶠ p in 𝓝[s ×ˢ Ici 0] (x,t), ‖f p - c‖ ≤ ε/2/C := by
        simp only [touch_nonneg hz, mem_singleton_iff, forall_eq] at h ⊢
        exact (Metric.tendsto_nhds.mp h _ hδ).mono fun p hp =>
          (dist_eq_norm (f p) c) ▸ hp.le
      filter_upwards [eventually_touch hh] with p hp
      rw [dist_zero_right]
      refine (hv _ p).trans_lt ((mul_le_mul_of_nonneg_left (bound_le hδ.le hp) hc.le).trans_lt ?_)
      rw [mul_div_cancel₀ _ hc.ne']
      exact half_lt_self hε
    have hm : ContinuousWithinAt (fun p => (∑' j, w m ψ j p.2) • c)
        (s ×ˢ univ) (x,z) :=
      (((H.continuous_mass m).comp continuous_snd).smul continuous_const).continuousWithinAt
    have ht := hr.add hm
    simp only [zero_add, H.mass m hz] at ht
    rw [ContinuousWithinAt, show L m ψ f (x,z) = ψ 0 • c from ite_eq_left hz]
    exact ht.congr' (.of_forall fun p => by rw [constant H, sub_add_cancel])

/-! ## Crossing criterion

For differentiability through the seam, suffice continuous through,
a derivative from the positive side, and a derivative on the open
negative side extending continuously to that derivative at the given
point. Move within the seam then along verticals (we don't require
any convexity of the tangential set).
-/

omit H in
lemma through {g : E × ℝ → (E × ℝ →L[ℝ] F)}
    (cg : ContinuousWithinAt g (s ×ˢ univ) (x,0))
    (h : ∀ᶠ q in 𝓝[s ×ˢ univ] (x,0), ContinuousWithinAt f (s ×ˢ univ) q ∧
      (q.2 < 0 → HasFDerivWithinAt f (g q) (s ×ˢ univ) q))
    (h0 : HasFDerivWithinAt f (g (x,0)) (s ×ˢ Ici 0) (x,0)) :
    HasFDerivWithinAt f (g (x,0)) (s ×ˢ univ) (x,0) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h0 ⊢
  let D := g (x,0)
  let r (p) := f p - f (x,0) - D (p - (x,0))
  intro ε hε
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp (h0 (half_pos hε))
  obtain ⟨η,hη,hη'⟩ :=
    Metric.mem_nhdsWithin_iff.mp (h.and (Metric.tendsto_nhds.mp cg _ (half_pos hε)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hη)]
  rintro ⟨y,z⟩ hy hyδ hyη
  rcases le_or_gt 0 z with hz | hz
  · exact le_trans (hδ' ⟨hyδ,hy.1,hz⟩)
      (mul_le_mul_of_nonneg_right (half_lt_self hε).le (norm_nonneg _))
  have hdist (w : ℝ) (hw : w ∈ Icc z 0) :
      dist (y,w) (x,0) ≤ dist (y,z) (x,0) := by
    simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, abs_of_neg hz,
      abs_of_nonpos hw.2]
    exact max_le_max le_rfl (neg_le_neg hw.1)
  have hz0 := right_mem_Icc.mpr hz.le
  have hbase : ‖r (y,0)‖ ≤ ε/2 * dist (y,z) (x,0) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hdist _ hz0) (half_pos hε).le)
    rw [dist_eq_norm]
    exact hδ' ⟨(hdist _ hz0).trans_lt hyδ,hy.1,mem_Ici.mpr le_rfl⟩
  have stats := fun w hw => hη' (a := (y,w)) ⟨(hdist w hw).trans_lt hyη,hy.1,trivial⟩
  let v := ((0:E), (1:ℝ))
  have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def]
  have hseg : ‖r (y,0) - r (y,z)‖ ≤ ε/2 * (0-z) := by
    refine norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun w => r (y,w))
      (f' := fun w => (g (y,w) - D) v) (b := 0) ?_ ?_ ?_ 0 hz0
    · intro w hw
      have cr : ContinuousWithinAt r (s ×ˢ univ) (y,w) :=
        ((stats _ hw).1.1.sub continuousWithinAt_const).sub
          (D.continuous.comp (continuous_id.sub continuous_const)).continuousWithinAt
      exact cr.comp (f := fun w => (y,w)) (t := s ×ˢ univ)
        (continuous_const.prodMk continuous_id).continuousWithinAt
        (fun _ _ => ⟨hy.1,trivial⟩)
    · intro w hw
      have hf := (stats _ (Ico_subset_Icc_self hw)).1.2 hw.2
      have hr : HasFDerivWithinAt r (g (y,w) - D) (s ×ˢ univ) (y,w) := by
        simp only [r, map_sub]
        exact (hf.sub_const _).sub (D.hasFDerivAt.hasFDerivWithinAt.sub_const _)
      exact hr.comp_hasDerivWithinAt w (f := fun w => (y,w)) (t := s ×ˢ univ)
        (((hasFDerivAt_const (𝕜 := ℝ) y w).prodMk (hasFDerivAt_id w)).hasDerivAt.hasDerivWithinAt)
        (fun _ _ => ⟨hy.1,trivial⟩)
    · intro w hw
      refine ((g (y,w) - D).le_opNorm v).trans ?_
      rw [hv, mul_one, ← dist_eq_norm]
      exact (stats _ (Ico_subset_Icc_self hw)).2.le
  have hdist' : (0-z) ≤ dist (y,z) (x,0) := by
    simp only [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, abs_of_neg hz, zero_sub]
    exact le_max_right ..
  rw [← dist_eq_norm (y,z)]
  calc
    ‖r (y,z)‖ ≤ ‖r (y,0)‖ + ‖r (y,0) - r (y,z)‖ := by
      simpa using norm_sub_le (r (y,0)) (r (y,0) - r (y,z))
    _ ≤ ε * dist (y,z) (x,0) := (add_le_add hbase (hseg.trans
      (mul_le_mul_of_nonneg_left hdist' (half_pos hε).le))).trans (le_of_eq (by ring))

/-! ## Differentiating -/

open ContinuousLinearMap

section
omit H
variable (E F)

def hor : (E × ℝ →L[ℝ] F) →L[ℝ] (E × ℝ →L[ℝ] F) :=
  ((inl ℝ E ℝ).comp (fst ℝ E ℝ)).precomp F

def ver : (E × ℝ →L[ℝ] F) →L[ℝ] (E × ℝ →L[ℝ] F) :=
  ((inr ℝ E ℝ).comp (snd ℝ E ℝ)).precomp F

def dz : F →L[ℝ] (E × ℝ →L[ℝ] F) :=
  smulRightL ℝ _ _ (snd ℝ E ℝ)

lemma hor_norm : ‖hor E F‖ ≤ 1 := by
  refine opNorm_le_bound₂ _ zero_le_one fun g p => ?_
  rw [one_mul]
  refine (g.le_opNorm (p.1,0)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simp [Prod.norm_def]

lemma ver_norm : ‖ver E F‖ ≤ 1 := by
  refine opNorm_le_bound₂ _ zero_le_one fun g p => ?_
  rw [one_mul]
  refine (g.le_opNorm (0,p.2)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simp [Prod.norm_def]

lemma dz_norm : ‖dz E F‖ ≤ 1 := by
  refine opNorm_le_bound₂ _ zero_le_one fun g p => ?_
  change ‖p.2 • g‖ ≤ _
  rw [one_mul, mul_comm, norm_smul]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

end

/-- Derivative candidate for L. Tangential derivatives commute with the extension;
vertical derivative shifting onto f costs one increase of the exponent m,
or landing on the cutoff differentiates it and costs two increases (cutoff
uses scale squared). The latter term has no contribution on nonnegative z. -/
def RHS (m : ℕ) (ψ : ℝ → ℝ) (f : E × ℝ → F) (D : E × ℝ → E × ℝ →L[ℝ] F)
    (p : E × ℝ) :=
  hor E F (L m ψ D p) + ver E F (L (m+1) ψ D p) +
    dz E F (L (m+2) (deriv ψ) f p)

variable {D : E × ℝ → E × ℝ →L[ℝ] F}

lemma deriv_pos (m : ℕ) (hz : 0 ≤ z)
    (h : HasFDerivWithinAt f (D (x,z)) (s ×ˢ Ici 0) (x,z)) :
    HasFDerivWithinAt (L m ψ f) (RHS m ψ f D (x,z)) (s ×ˢ Ici 0) (x,z) := by
  have he : RHS m ψ f D (x,z) = ψ 0 • D (x,z) := by
    simp only [RHS, L, ite_eq_left hz, H.dz, zero_smul, map_zero, add_zero]
    apply ContinuousLinearMap.ext
    intro p
    let g := ψ 0 • D (x,z)
    change g (p.1,0) + g (0,p.2) = g p
    rw [← map_add]
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)
  rw [he]
  exact (h.const_smul (ψ 0)).congr_of_eventuallyEq
    (eventually_mem_nhdsWithin.mono fun p hp =>
      ite_eq_left (show 0 ≤ p.2 from hp.2))
    (ite_eq_left hz)

lemma deriv_neg (m : ℕ) (hz : z < 0)
    (h : ∀ t ∈ touch z, HasFDerivWithinAt f (D (x,t)) (s ×ˢ Ici 0) (x,t)) :
    HasFDerivWithinAt (L m ψ f) (RHS m ψ f D (x,z)) (s ×ˢ univ) (x,z) := by
  have he := local_neg H (x := x) m f hz
  refine HasFDerivWithinAt.congr_of_eventuallyEq ?_
    (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds
  simp only [RHS, L, ite_eq_right hz.not_ge, map_sum, ← Finset.sum_add_distrib]
  refine HasFDerivWithinAt.fun_sum fun j hj => ?_
  let P := (fst ℝ E ℝ).prod ((-scale j) • snd ℝ E ℝ)
  have df := (h _ (sample_mem hj)).mono_of_mem_nhdsWithin (pos_mono (sample_pos j hz))
  have df' := df.comp (x,z) (s := s ×ˢ univ) (t := s ×ˢ univ) (f := P)
    P.hasFDerivAt.hasFDerivWithinAt (fun _ h => ⟨h.1,trivial⟩)
  have dw := (H.dw m j z).hasFDerivAt.comp (x,z) (f := snd ℝ E ℝ)
    (snd ℝ E ℝ).hasFDerivAt
  refine (dw.hasFDerivWithinAt.smul df').congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  let d := D (x,sample j z)
  let c := w (m+2) (deriv ψ) j z
  let v := f (x,sample j z)
  change w m ψ j z • d (P p) + (p.2 * c) • v =
    w m ψ j z • d (p.1,0) + w (m+1) ψ j z • d (0,p.2) + p.2 • c • v
  have hp : P p = (p.1,0) + (-scale j) • ((0:E),p.2) :=
    Prod.ext (by simp [P]) (by simp [P])
  rw [hp, map_add, map_smul, smul_add, smul_smul, smul_smul,
    show w m ψ j z * -scale j = w (m+1) ψ j z by unfold w; rw [pow_succ]; ring]

omit H

/-- Smooth and bounded at a point up to order k. -/
def OK (k : ℕ) (f : E → F) (s : Set E) (x : E) (B : ℝ) : Prop :=
  ContDiffWithinAt ℝ k f s x ∧ jnormWithin k f s x ≤ B

variable {k : ℕ}

namespace OK
variable {g g' : E → F} {B B' : ℝ}

lemma val (h : OK k g s x B) : ‖g x‖ ≤ B :=
  (norm_le_jnormWithin ..).trans h.2

lemma lower (h : OK (k+1) g s x B) : OK k g s x B :=
  ⟨h.1.of_le (by exact_mod_cast Nat.le_succ k), (jnormWithin_mono (Nat.le_succ k)).trans h.2⟩

lemma deriv (h : OK (k+1) g s x B) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) :
    OK k (fderivWithin ℝ g s) s x B :=
  ⟨h.1.fderivWithin_right hs (by simp) hx, (jnormWithin_fderivWithin_le hs hx).trans h.2⟩

lemma add (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : OK k g s x B) (h' : OK k g' s x B') :
    OK k (fun y => g y + g' y) s x (B+B') :=
  ⟨h.1.add h'.1, (jnormWithin_add hs hx h.1 h'.1).trans (add_le_add h.2 h'.2)⟩

lemma clm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : OK k g s x B) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    {T : F →L[ℝ] G} (hT : ‖T‖ ≤ 1) :
    OK k (fun y => T (g y)) s x B :=
  ⟨T.contDiff.comp_contDiffWithinAt h.1,
    (jnormWithin_clm_comp_of_le_one T hs hx h.1 hT).trans h.2⟩

lemma zero (hx : x ∈ s) (hv : ‖g x‖ ≤ B)
    (h : ∀ᶠ y in 𝓝[s] x, ContinuousWithinAt g s y) : OK 0 g s x B :=
  ⟨by
    rw [Nat.cast_zero, contDiffWithinAt_zero hx]
    exact ⟨{y | ContinuousWithinAt g s y}, h,
      fun _ hy => (show ContinuousWithinAt _ _ _ from hy.2).mono inter_subset_left⟩,
   by rwa [jnormWithin_zero]⟩

lemma succ (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hv : ‖g x‖ ≤ B)
    {G : E → E →L[ℝ] F} (h : OK k G s x B') (hb : B' ≤ B)
    (hg : ∀ᶠ y in 𝓝[s] x, HasFDerivWithinAt g (G y) s y) :
    OK (k+1) g s x B := by
  constructor
  · rw [Nat.cast_add, Nat.cast_one,
      contDiffWithinAt_succ_iff_hasFDerivWithinAt (by simp), insert_eq_of_mem hx]
    refine ⟨s ∩ {y | HasFDerivWithinAt g (G y) s y},
      inter_mem self_mem_nhdsWithin hg, by simp, G,
      fun _ hy => HasFDerivWithinAt.mono hy.2 inter_subset_left, h.1.mono inter_subset_left⟩
  · have eq : fderivWithin ℝ g s =ᶠ[𝓝[s] x] G := by
      filter_upwards [self_mem_nhdsWithin,hg] with y hy hd
      exact hd.fderivWithin (hs y hy)
    rw [jnormWithin_succ' hs hx, jnormWithin_congr eq hx]
    exact max_le hv (h.2.trans hb)
end OK

lemma nearby {g : E → F} (h : ContDiffWithinAt ℝ k g s x) :
    ∀ᶠ y in 𝓝[s] x, ContDiffWithinAt ℝ k g s y :=
  (h.eventually (by simp)).filter_mono (nhdsWithin_mono _ (subset_insert ..))

lemma nearby_touch
    (h : ∀ t ∈ touch z, ContDiffWithinAt ℝ k f (s ×ˢ Ici 0) (x,t)) :
    ∀ᶠ p in 𝓝[s ×ˢ univ] (x,z), ∀ t ∈ touch p.2,
      ContDiffWithinAt ℝ k f (s ×ˢ Ici 0) (p.1,t) :=
  eventually_touch (fun t ht => nearby (h t ht))

include H in
lemma derive (m : ℕ)
    (h : ∀ t ∈ touch z, ContDiffWithinAt ℝ (k+1 : ℕ) f (s ×ˢ Ici 0) (x,t))
    (hd : ContDiffWithinAt ℝ k (RHS m ψ f (fderivWithin ℝ f (s ×ˢ Ici 0))) (s ×ˢ univ) (x,z)) :
    ∀ᶠ p in 𝓝[s ×ˢ univ] (x,z), HasFDerivWithinAt (L m ψ f)
      (RHS m ψ f (fderivWithin ℝ f (s ×ˢ Ici 0)) p) (s ×ˢ univ) p := by
  have hk : (↑(k+1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  filter_upwards [nearby hd, nearby_touch h]
  rintro ⟨y,w⟩ hd hf
  rcases lt_or_ge w 0 with hw | hw
  · exact deriv_neg H m hw (fun t ht =>
      ((hf t ht).differentiableWithinAt hk).hasFDerivWithinAt)
  · have ht : w ∈ touch w := touch_nonneg hw ▸ rfl
    have hp := deriv_pos H (D := fderivWithin ℝ f (s ×ˢ Ici 0)) m hw
      ((hf w ht).differentiableWithinAt hk).hasFDerivWithinAt
    rcases hw.eq_or_lt with rfl | hw'
    · refine through hd.continuousWithinAt ?_ hp
      filter_upwards [nearby_touch hf] with p h
      exact ⟨continuous_L H m (fun t ht => (h t ht).continuousWithinAt),
        fun hn => deriv_neg H m hn
          (fun t ht => ((h t ht).differentiableWithinAt hk).hasFDerivWithinAt)⟩
    · exact hp.mono_of_mem_nhdsWithin (pos_mono hw')

/-! ## The induction -/

lemma mono {f g : ℝ → ℝ} (h : ∀ t ∈ touch z, f t ≤ g t) :
    bound f z ≤ bound g z := by
  unfold bound
  split
  next hz => exact h z (by rw [touch_nonneg hz]; exact rfl)
  next =>
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (h _ (sample_mem hj)) (major_pos j).le) (by norm_num)

lemma nonneg {f : ℝ → ℝ} (h : ∀ t ∈ touch z, 0 ≤ f t) : 0 ≤ bound f z := by
  simpa [bound] using mono h

lemma induction_L (k : ℕ) : ∀ m ψ, Good ψ →
    ∃ C, 1 ≤ C ∧
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      {s : Set E} {x : E} {z : ℝ} {f : E × ℝ → F} {B : ℝ → ℝ},
      UniqueDiffOn ℝ s → x ∈ s →
      (∀ t ∈ touch z, OK k f (s ×ˢ Ici 0) (x,t) (B t)) →
      OK k (L m ψ f) (s ×ˢ univ) (x,z) (C * bound B z) := by
  induction k with
  | zero =>
    intro m ψ H
    obtain ⟨C,hC,hv⟩ := value_estimate H m
    refine ⟨C,hC,?_⟩
    intro E F _ _ _ _ s x z f B _ hx h
    refine OK.zero ⟨hx,trivial⟩ ((hv f (x,z)).trans
      (mul_le_mul_of_nonneg_left (mono (fun t ht => (h t ht).val)) (zero_le_one.trans hC))) ?_
    filter_upwards [nearby_touch (fun t ht => (h t ht).1)] with p hp
    exact continuous_L H m (fun t ht => (hp t ht).continuousWithinAt)
  | succ k ih =>
    intro m ψ H
    obtain ⟨a,ha,A⟩ := ih m ψ H
    obtain ⟨b,hb,Y⟩ := ih (m+1) ψ H
    obtain ⟨c,hc,Z⟩ := ih (m+2) _ H.diff
    have ha' : a ≤ a+b+c := by linarith only [hb,hc]
    refine ⟨a+b+c,ha.trans ha',?_⟩
    intro E F _ _ _ _ s x z f B hs hx h
    have hB : 0 ≤ bound B z := nonneg fun t ht => (norm_nonneg _).trans (h t ht).val
    have hf := fun t ht => (h t ht).lower
    have hd := fun t ht => (h t ht).deriv (hs.prod (uniqueDiffOn_Ici _)) ⟨hx,nonneg_of_mem ht⟩
    have ht := hs.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
    have hp : (x,z) ∈ s ×ˢ univ := ⟨hx,trivial⟩
    have hr : OK k (RHS m ψ f (fderivWithin ℝ f (s ×ˢ Ici 0))) (s ×ˢ univ) (x,z)
        ((a+b+c) * bound B z) := by
      rw [add_mul, add_mul]
      exact OK.add ht hp (OK.add ht hp
        ((A hs hx hd).clm ht hp (hor_norm E F))
        ((Y hs hx hd).clm ht hp (ver_norm E F)))
        ((Z hs hx hf).clm ht hp (dz_norm E F))
    exact OK.succ ht hp
      ((A hs hx hf).val.trans (mul_le_mul_of_nonneg_right ha' hB)) hr le_rfl
      (derive H m (fun t ht => (h t ht).1) hr.1)

lemma smooth (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (h : ∀ t ∈ touch z, ContDiffWithinAt ℝ k f (s ×ˢ Ici 0) (x,t)) :
    ContDiffWithinAt ℝ k (extend f) (s ×ˢ univ) (x,z) := by
  rw [extend_eq]
  obtain ⟨_,_,A⟩ := induction_L k 0 _ good_cutoff
  exact (A hs hx (fun t ht => ⟨h t ht,le_rfl⟩)).1

end Proof

open Proof

public section

theorem makeTheory : Theory where
  contDiffWithinAt_extend {E F} _ _ _ _ {s x z f k} hk hs hx h := by
    induction k using WithTop.recTopCoe with
    | top => exact False.elim (not_le_of_gt (by simp) hk)
    | coe k =>
      induction k using ENat.recTopCoe with
      | top =>
        exact contDiffWithinAt_infty.mpr fun n =>
          smooth hs hx (fun t ht => contDiffWithinAt_infty.mp (h t ht) n)
      | coe n => exact smooth (k := n) hs hx h
  estimate k := by
    obtain ⟨C,hC,A⟩ := induction_L k 0 _ good_cutoff
    refine ⟨C,hC,?_⟩
    intro E F _ _ _ _ s x z f hs hx h
    rw [extend_eq]
    exact (A hs hx (fun t ht => ⟨h t ht,le_rfl⟩)).2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Seeley.makeTheory

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Seeley
