module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntWeak
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer -- internal
import Mathlib.Analysis.Calculus.BumpFunction.Convolution -- internal
import Mathlib.MeasureTheory.Integral.DominatedConvergence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds

-- internal

/-!
# Multiplication by smooth coefficients

Multiplication by bounded-Cⁿ coefficients via any continuous bilinear
map preserves Hⁿ. No assumptions on the domain. For one weak
derivative we can even drop uniform bounds provided the output
derivative expression is in L² (`IsWpd.mult_of_lp`).

Proof: use the weak derivative with the coefficient folded into
the test function. This requires extending integration by parts
from smooth tests to C¹ tests. Use smooth approximation of tests by
convolution; convergence of the pairings is dominated convergence on
a fixed compact. Vector tests via coordinates. Once we have the
product rule, a straightforward induction gives membership and
the norm bound.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d : ℕ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set (X d)} {f g : X d → E} {i : Fin d}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {a : X d → F} {φ : X d → ℝ}
  {r : ℝ} {n : ℕ}

-- begin internal

private lemma ae_B (B : F →L[ℝ] E →L[ℝ] G)
    (hb : ∀ᵐ x ∂volIn s, ‖a x‖ ≤ r) :
    ∀ᵐ x ∂volIn s, ‖B (a x) (f x)‖ ≤ ‖B‖ * r * ‖f x‖ :=
  hb.mono fun _ hx => (B.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (norm_nonneg B)) (norm_nonneg _))

-- end internal

lemma memLp_mult (hf : MemLp f 2 (volIn s)) (B : F →L[ℝ] E →L[ℝ] G)
    (ha : AEStronglyMeasurable a (volIn s)) (hb : ∀ᵐ x ∂volIn s, ‖a x‖ ≤ r) :
    MemLp (fun x => B (a x) (f x)) 2 (volIn s) := /-impl-/
  hf.of_le_mul (B.aestronglyMeasurable_comp₂ ha hf.aestronglyMeasurable) (ae_B B hb)

lemma lpNorm_mult (hf : MemLp f 2 (volIn s)) (B : F →L[ℝ] E →L[ℝ] G)
    (ha : AEStronglyMeasurable a (volIn s)) (hr : 0 ≤ r)
    (hb : ∀ᵐ x ∂volIn s, ‖a x‖ ≤ r) :
    lpNorm (fun x => B (a x) (f x)) 2 (volIn s) ≤ ‖B‖ * r * lpNorm f 2 (volIn s) := /-impl-/ by
  let _ := ha -- API matches memLp_mult
  exact mono_mul_lp hf (by positivity) (ae_B B hb)

open ContinuousLinearMap Metric

-- begin internal

open scoped Convolution

-- To allow C¹ coefficients we first extend IBP to C¹ tests,
-- regularizing by a normalized bump convolution.

private def conv (b : ContDiffBump (0 : X d)) (φ : X d → F) : X d → F :=
  b.normed volume ⋆[lsmul ℝ ℝ] φ

private lemma conv_deriv (b : ContDiffBump (0 : X d)) (hc : ContDiff ℝ 1 φ)
    (hk : HasCompactSupport φ) :
    fderiv ℝ (conv b φ) = conv b (fderiv ℝ φ) := funext fun x =>
  (hk.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    b.continuous_normed.locallyIntegrable hc x).fderiv

private lemma conv_smooth (b : ContDiffBump (0 : X d)) {f : X d → F} (hf : Continuous f) :
    ContDiff ℝ ∞ (conv b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _
    b.contDiff_normed hf.locallyIntegrable

private lemma conv_supp (b : ContDiffBump (0 : X d)) {δ : ℝ}
    (hδ : b.rOut ≤ δ) {f : X d → F} {K : Set (X d)} (hs : tsupport f ⊆ K) :
    tsupport (conv b f) ⊆ cthickening δ K := by
  refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_cthickening
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [b.support_normed_eq] at hx
  refine closedBall_subset_cthickening (hs (subset_tsupport f hy)) δ ?_
  simpa using (mem_ball.mp hx).le.trans hδ

private lemma conv_bounded [CompleteSpace F] {f : X d → F} (hc : Continuous f)
    (hk : HasCompactSupport f) :
    ∃ C : ℝ, ∀ b x, ‖conv b f x‖ ≤ C := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous hc
  refine ⟨M, fun b x => ?_⟩
  rw [← dist_zero_right]
  exact dist_convolution_le ((norm_nonneg _).trans (hM x))
    b.support_normed_eq.subset b.nonneg_normed b.integral_normed hc.aestronglyMeasurable
    (fun y _ => by simpa using hM y)

private lemma conv_lim [CompleteSpace F] (hf : LocallyIntegrableOn f (interior s))
    {K : Set (X d)} (hk : IsCompact K) {δ : ℝ} (hs : cthickening δ K ⊆ interior s)
    {b : ℕ → ContDiffBump (0 : X d)} (hb : ∀ j, (b j).rOut ≤ δ)
    (hb' : Tendsto (fun j => (b j).rOut) atTop (𝓝 0))
    (hc : Continuous a) (ha : tsupport a ⊆ K)
    (L : F →L[ℝ] ℝ) :
    Tendsto (fun j => ∫ x, L (conv (b j) a x) • f x)
      atTop (𝓝 (∫ x, L (a x) • f x)) := by
  have hi := (hf.mono_set hs).integrableOn_isCompact hk.cthickening
  have eq (u : X d → F) (h : tsupport u ⊆ cthickening δ K) :
      (∫ x in cthickening δ K, L (u x) • f x) = (∫ x, L (u x) • f x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (h hy)), map_zero, zero_smul]
  simp_rw [← fun j => eq _ (conv_supp _ (hb j) ha),
    ← eq a (ha.trans (self_subset_cthickening K))]
  obtain ⟨M, hM⟩ := conv_bounded hc (hk.of_isClosed_subset (isClosed_tsupport _) ha)
  refine tendsto_integral_of_dominated_convergence (fun x => ‖L‖ * M * ‖f x‖)
    (fun j => (L.continuous.comp (conv_smooth (b j) hc).continuous).aestronglyMeasurable.smul
      hi.aestronglyMeasurable) (hi.integrable.norm.const_mul _) ?_ ?_
  · exact fun j => Eventually.of_forall fun x => (norm_smul_le ..).trans
      (mul_le_mul_of_nonneg_right ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hM _ _) (norm_nonneg L))) (norm_nonneg _))
  · exact Eventually.of_forall fun x => ((L.continuous.tendsto _).comp
      (ContDiffBump.convolution_tendsto_right_of_continuous hb' hc x)).smul tendsto_const_nhds

-- end internal

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
lemma IsWpd.test_c1 (h : IsWpd s i f g)
    (hf : LocallyIntegrableOn f (interior s))
    (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ interior s) :
    (∫ x, φ x • g x) = - ∫ x, pd i φ x • f x := /-impl-/ by
  obtain ⟨δ, hδ, hK⟩ := hk.exists_cthickening_subset_open isOpen_interior hs
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto' hδ
  let b (j) : ContDiffBump (0 : X d) :=
    ⟨r j / 2, r j, half_pos (hr j).1, half_lt_self (hr j).1⟩
  have hb (j) : (b j).rOut ≤ δ := (hr j).2.le
  let L := ContinuousLinearMap.apply ℝ ℝ (axis (X d) i)
  refine tendsto_nhds_unique
    (conv_lim (locallyIntegrableOn_of_lp h.lp) hk hK hb ht hc.continuous subset_rfl (.id ℝ ℝ))
    ((conv_lim hf hk hK hb ht (hc.continuous_fderiv one_ne_zero)
      (tsupport_fderiv_subset ℝ) L).neg.congr (fun j => ?_))
  have hsupp := conv_supp (f := φ) (b j) (hb j) subset_rfl
  have hp : WTest s (conv (b j) φ) :=
    ⟨conv_smooth _ hc.continuous, hk.cthickening.of_isClosed_subset (isClosed_tsupport _) hsupp,
      hsupp.trans hK⟩
  rw [← conv_deriv _ hc hk]
  exact (h.test hp).symm

-- begin internal
-- Vector-valued tests by decomposing them into scalar tests.

private lemma integralB (B : F →L[ℝ] E →L[ℝ] G)
    (hf : LocallyIntegrableOn f (interior s))
    (hc : Continuous a) (hk : HasCompactSupport a) (hs : tsupport a ⊆ interior s) :
    Integrable (fun x => B (a x) (f x)) ∧
      (∫ x, B (a x) (f x)) =
        ∑ j, B (Auer.basis F j) (∫ x, Auer.proj F j (a x) • f x) := by
  have hi (j) : Integrable (fun x => Auer.proj F j (a x) • f x) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport a) ?_).mp
      ((hf.integrableOn_compact_subset hs hk).continuousOn_smul
        ((Auer.proj F j).continuous.comp hc).continuousOn hk)
    exact (Function.support_smul_subset_left _ _).trans
      ((Function.support_comp_subset (map_zero _) _).trans (subset_tsupport _))
  have he (x) : B (a x) (f x) =
      ∑ j, B (Auer.basis F j) (Auer.proj F j (a x) • f x) := by
    conv_lhs => rw [← Auer.sum (a x)]
    simp only [map_sum, Auer.incl_apply, map_smul, sum_apply, smul_apply]
  simp_rw [he]
  have hj := fun j (_ : j ∈ Finset.univ) => (B (Auer.basis F j)).integrable_comp (hi j)
  exact ⟨integrable_finsetSum _ hj, (integral_finsetSum _ hj).trans
    (Finset.sum_congr rfl fun j _ => (B _).integral_comp_comm (hi j))⟩

-- end internal

/-- Integration by parts with a vector-valued compact C¹ test. -/
lemma IsWpd.test_bilinear (h : IsWpd s i f g) (B : F →L[ℝ] E →L[ℝ] G)
    (hf : LocallyIntegrableOn f (interior s))
    (hc : ContDiff ℝ 1 a) (hk : HasCompactSupport a) (hs : tsupport a ⊆ interior s) :
    Integrable (fun x => B (a x) (g x)) ∧ Integrable (fun x => B (pd i a x) (f x)) ∧
      (∫ x, B (a x) (g x)) = -∫ x, B (pd i a x) (f x) := /-impl-/ by
  obtain ⟨hi, he⟩ := integralB B (locallyIntegrableOn_of_lp h.lp) hc.continuous hk hs
  have hp : Continuous (pd i a) := (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hp' : tsupport (pd i a) ⊆ tsupport a := tsupport_fderiv_apply_subset ..
  obtain ⟨hi', he'⟩ := integralB B hf hp (hk.fderiv_apply ℝ _) (hp'.trans hs)
  refine ⟨hi, hi', ?_⟩
  rw [he, he', ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := tsupport_comp_subset (map_zero (Auer.proj F j)) a
  rw [h.test_c1 (φ := fun x => Auer.proj F j (a x)) hf ((Auer.proj F j).contDiff.comp hc)
    (hk.comp_left (map_zero _)) (hj.trans hs)]
  simp_rw [fun x => pd_clm i (Auer.proj F j) (hc.differentiable one_ne_zero x)]
  rw [map_neg]

/-- Product rule. To yield a weak partial according to our convention,
the derivative expression has to be in L². -/
lemma IsWpd.mult_of_lp (h : IsWpd s i f g) (B : F →L[ℝ] E →L[ℝ] G)
    (hf : LocallyIntegrableOn f (interior s)) (hc : COn 1 a (interior s))
    (hlp : MemLp (fun x => B (pd i a x) (f x) + B (a x) (g x)) 2 (volIn s)) :
    IsWpd s i (fun x => B (a x) (f x)) (fun x => B (pd i a x) (f x) + B (a x) (g x)) := /-impl-/ by
  refine .of_wtest hlp fun φ t => ?_
  -- Promote φ to a vector test by multiplying by the coefficient.
  let ψ x := φ x • a x
  have hs : tsupport ψ ⊆ tsupport φ := tsupport_smul_subset_left _ _
  have hχ (x) : ContDiffAt ℝ 1 ψ x ∧
      pd i ψ x = pd i φ x • a x + φ x • pd i a x := by
    by_cases hx : x ∈ tsupport φ
    · have ha := hc x (t.supp hx)
      exact ⟨(t.smooth.contDiffAt.of_le (by simp)).smul ha,
        pd_smul i (t.smooth.differentiable (by simp) x) ha.diff1⟩
    · have hx' : x ∉ tsupport ψ := fun h => hx (hs h)
      refine ⟨contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hx'), ?_⟩
      simp [pd, fderiv_of_notMem_tsupport ℝ hx', fderiv_of_notMem_tsupport ℝ hx,
        image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨hψ, hψ', he⟩ := h.test_bilinear B hf
    (contDiff_iff_contDiffAt.mpr fun x => (hχ x).1) t.compact.smul_right (hs.trans t.supp)
  -- Group summands to use just the integrability we have.
  have hx (x) : pd i φ x • B (a x) (f x) = B (ψ x) (g x) + B (pd i ψ x) (f x)
      - φ x • (B (pd i a x) (f x) + B (a x) (g x)) := by
    rw [(hχ x).2]
    simp only [ψ, map_smul, map_add, add_apply, smul_apply, smul_add]
    abel
  simp_rw [hx]
  rw [integral_sub (hψ.fun_add hψ') (t.integrable_lp hlp), integral_add hψ hψ', he,
    neg_add_cancel, zero_sub, neg_neg]

-- begin internal

omit [FiniteDimensional ℝ F] in
private lemma ae_coef {k} (hc : COn k a (interior s)) :
    AEStronglyMeasurable a (volIn s) :=
  hc.continuousOn.aestronglyMeasurable isOpen_interior.measurableSet

-- end internal

lemma IsWpd.mult (h : IsWpd s i f g) (B : F →L[ℝ] E →L[ℝ] G)
    (hf : MemLp f 2 (volIn s)) (hc : COn 1 a (interior s))
    (h0 : ∀ x ∈ interior s, ‖a x‖ ≤ r) (h1 : ∀ x ∈ interior s, ‖pd i a x‖ ≤ r) :
    IsWpd s i (fun x => B (a x) (f x)) (fun x => B (pd i a x) (f x) + B (a x) (g x)) := /-impl-/ by
  refine h.mult_of_lp B (locallyIntegrableOn_of_lp hf) hc ?_
  have hp := hc.pd (l := 0) i (by simp)
  exact (memLp_mult hf B (ae_coef hp) (ae_volIn_interior.mono h1)).add
    (memLp_mult h.lp B (ae_coef hc) (ae_volIn_interior.mono h0))

/-! ## Higher-order estimate

Induct in the order, using the derivative formula above to split
into a term with one derivative on the field and a term with one
derivative on the multiplier. Both are handled by the IH.

Bundle membership and bound to keep the induction terse. Also used in
the similar estimates for change of variables in Chain and Compose.
-/

-- begin internal

private def HBound (n : ℕ) (f : X d → E) (s : Set (X d)) (r : ℝ) : Prop :=
  MemH n f s ∧ hNorm n f s ≤ r

namespace HBound

section
omit [FiniteDimensional ℝ E]

private lemma mono {q : ℝ} (h : HBound n f s r) (hq : r ≤ q) : HBound n f s q :=
  ⟨h.1, h.2.trans hq⟩

private lemma nonneg (h : HBound n f s r) : 0 ≤ r :=
  (hNorm_nonneg ..).trans h.2

private lemma prev (h : HBound (n+1) f s r) : HBound n f s r :=
  ⟨h.1.of_le n.le_succ, (hNorm_of_le _ _ n.le_succ).trans h.2⟩

private lemma deriv (h : HBound (n+1) f s r) (i : Fin d) : HBound n (wpd s i f) s r :=
  ⟨h.1.wpd' i, (hNorm_wpd_le ..).trans h.2⟩

end

private lemma add {q : ℝ} (hf : HBound n f s r) (hg : HBound n g s q) :
    HBound n (f + g) s (r + q) :=
  ⟨hf.1.add hg.1, (hf.1.norm_add_le hg.1).trans (add_le_add hf.2 hg.2)⟩

private lemma succ (hp : MemLp f 2 (volIn s))
    (h : ∀ i, ∃ g, IsWpd s i f g ∧ HBound n g s r) :
    HBound (n+1) f s (lpNorm f 2 (volIn s) + d * r) := by
  choose g hd hm using h
  rw [show d * r = ∑ _i : Fin d, r by simp]
  refine ⟨memH_succ hp fun i => ⟨g i, hd i, (hm i).1⟩, (hNorm_succ_le ..).trans ?_⟩
  gcongr with i
  exact ((hm i).1.norm_congr (hd i).ae.symm).ge.trans (hm i).2

private lemma raise (hf : HBound n f s r) (q : ℝ)
    (h : ∀ i, ∃ g, IsWpd s i f g ∧ HBound n g s q) :
    HBound (n+1) f s (r + d * q) :=
  (succ hf.1.lp h).mono (add_le_add_left ((lpNorm_le_hNorm ..).trans hf.2) _)

end HBound

private lemma HBound.mult {q : ℝ} (hf : HBound n f s q)
    (B : F →L[ℝ] E →L[ℝ] G)
    (hc : COn n a (interior s)) (hr : 0 ≤ r)
    (hb : ∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ interior s, ‖pds w a x‖ ≤ r) :
    HBound n (fun x => B (a x) (f x)) s ((1 + 2*d)^n * (‖B‖ * r * q)) := by
  induction n generalizing f a with
  | zero =>
    obtain ⟨hf, hq⟩ := hf
    have hb0 := ae_volIn_interior.mono (hb [] le_rfl)
    refine ⟨memH_zero_iff.mpr (memLp_mult hf.lp B (ae_coef hc) hb0), ?_⟩
    rw [hNorm_order_zero, pow_zero, one_mul]
    rw [hNorm_order_zero] at hq
    exact (lpNorm_mult hf.lp B (ae_coef hc) hr hb0).trans
      (mul_le_mul_of_nonneg_left hq (by positivity))
  | succ n ih =>
    have hn : n ≤ n+1 := Nat.le_succ n
    have c1 : COn 1 a (interior s) := hc.lower (by simp)
    have cn : COn n a (interior s) := hc.lower (by simp)
    let R := (1 + 2*d)^n * (‖B‖ * r * q)
    have bn := fun w (hw : _ ≤ n) => hb w (hw.trans hn)
    have lo := ih hf.prev cn bn
    rw [show (1 + 2*d)^(n+1) * (‖B‖ * r * q) = R + d * (R + R) by unfold R; ring]
    refine lo.raise _ fun i => ?_
    have hd := (hf.1.wpd_deriv i).mult B hf.1.lp c1 (hb [] (by simp)) (hb [i] (by simp))
    have ih₁ := ih hf.prev (hc.partials_on (w := [i]) le_rfl) (fun w hw => by
      rw [← pds_append]
      exact hb _ (by simpa))
    exact ⟨_, hd, ih₁.add (ih (hf.deriv i) cn bn)⟩

-- end internal

lemma MemH.mult (hf : MemH n f s) (B : F →L[ℝ] E →L[ℝ] G)
    (hc : COn n a (interior s))
    (hb : ∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ interior s, ‖pds w a x‖ ≤ r) :
    MemH n (fun x => B (a x) (f x)) s := /-impl-/
  (HBound.mult ⟨hf, le_rfl⟩ B hc (abs_nonneg r) (fun w hw x hx =>
    (hb w hw x hx).trans (le_abs_self _))).1

lemma MemH.norm_mult (hf : MemH n f s) (B : F →L[ℝ] E →L[ℝ] G)
    (hc : COn n a (interior s)) (hr : 0 ≤ r)
    (hb : ∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ interior s, ‖pds w a x‖ ≤ r) :
    hNorm n (fun x => B (a x) (f x)) s ≤ (1 + 2*d)^n * ‖B‖ * r * hNorm n f s := /-impl-/ by
  simpa only [mul_assoc] using (HBound.mult ⟨hf, le_rfl⟩ B hc hr hb).2

lemma MemH.cutoff (hf : MemH n f s)
    (hc : COn n φ (interior s))
    (hb : ∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ interior s, ‖pds w φ x‖ ≤ r) :
    MemH n (fun x => φ x • f x) s := /-impl-/
  hf.mult (lsmul ℝ ℝ) hc hb

lemma MemH.norm_cutoff (hf : MemH n f s)
    (hc : COn n φ (interior s)) (hr : 0 ≤ r)
    (hb : ∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ interior s, ‖pds w φ x‖ ≤ r) :
    hNorm n (fun x => φ x • f x) s ≤ (1 + 2*d)^n * r * hNorm n f s := /-impl-/ by
  refine (hf.norm_mult (lsmul ℝ ℝ) hc hr hb).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hr) (hNorm_nonneg ..))
  exact mul_le_of_le_one_right (by positivity) opNorm_lsmul_le

lemma MemH.cutoff_compact (hf : MemH n f s)
    (hc : ContDiff ℝ n φ) (hk : HasCompactSupport φ) :
    MemH n (fun x => φ x • f x) s := /-impl-/ by
  obtain ⟨_, hb⟩ := CBd.exists_of_compact hk hc
  exact hf.cutoff (fun _ _ => hc.contDiffAt) (fun w hw x _ => hb.bound w hw x)

variable (E) in
/-- Localize and extend to the whole space. -/
lemma MemH.cutoff_bound (hc : ContDiff ℝ n φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X d → E⦄, MemH n f s →
      MemH n (φ • f) univ ∧ hNorm n (φ • f) univ ≤ C * hNorm n f s := /-impl-/ by
  obtain ⟨B, b⟩ := CBd.exists_of_compact hk hc
  refine ⟨(1 + 2*d)^n * B, mul_nonneg (by positivity) b.nonneg, fun f hf => ?_⟩
  have h : MemH n (φ • f) s := hf.cutoff_compact hc hk
  have sub := (tsupport_smul_subset_left φ f).trans hs
  refine ⟨h.of_tsupport sub, ?_⟩
  rw [h.norm_of_tsupport sub]
  exact hf.norm_cutoff (fun _ _ => hc.contDiffAt) b.nonneg (fun w hw x _ => b.bound _ hw x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
