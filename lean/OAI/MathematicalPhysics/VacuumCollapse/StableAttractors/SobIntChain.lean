module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntApprox -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntPatch -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntMult -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntComplete -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRDomains -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntJetBound -- internal
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

-- internal

/-!
# Weak chain rule and smooth pullbacks

* Derive the weak chain rule locally, approximating on balls. Package in
  terms of `HPull`: a C¹ map with a measure-theoretic bound on pullback.
* Give an induction bringing in norms for multiplying by entries of
  the Jacobian matrix (the `MultBound` in `pull_bound`).
* Specialize to smooth inner maps. Also get estimates and germ results
  for pullback by local diffeomorphisms, including on compact sets with
  **no** domain regularity.
  In `Sob.Int.Compose` we use the same induction for Sobolev inner maps.
* Finally, higher-order control of small dilations on balls.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Filter MeasureTheory Set
open scoped ContDiff Topology

variable {d e n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set (X d)} {t : Set (X e)} {φ : X d → X e} {f : X e → E} {J : ℝ}
  [FiniteDimensional ℝ E] {A : ℝ}

/-! ## Weak chain rule -/

-- begin internal

private def crhs (t : Set (X e)) (φ : X d → X e) (i : Fin d) (f : X e → E) :=
  fun x => ∑ j, pd i φ x j • wpd t j f (φ x)

variable {r M : ℝ}

/-- A uniform price on multiplying by an X-valued coefficient. -/
private def MultBound (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (a : X d → X e) (s : Set (X d)) (M : ℝ) :=
  ∀ (B : X e →L[ℝ] E →L[ℝ] E), ‖B‖ ≤ 1 →
    ∀ ⦃u r⦄, HBound n u s r → HBound n (fun x => B (a x) (u x)) s (M * r)

private lemma smooth_mult {a : X d → X e} (hc : COn n a (interior s)) (hA : 0 ≤ A)
    (hb : ∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ interior s, ‖pds w a x‖ ≤ A)
    (hM : (1 + 2*d)^n * A ≤ M) :
    MultBound E n a s M := by
  intro B hB u r hu
  apply (hu.mult B hc hA hb).mono
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hM) hu.nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hA hB) (by positivity)

private lemma crhs_bound (i : Fin d)
    (h : MultBound E n (pd i φ) s M)
    (hf : ∀ j, HBound n ((wpd t j f) ∘ φ) s r) :
    HBound n (crhs t φ i f) s (e * (M * r)) := by
  let B (j : Fin e) : X e →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.lsmul ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hB (j) : ‖B j‖ ≤ 1 := by
    refine (B j).opNorm_le_bound₂ zero_le_one (fun x y => ?_)
    change ‖x j • y‖ ≤ _
    rw [norm_smul, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x j) (norm_nonneg y)
  let u (j : Fin e) := fun x => pd i φ x j • wpd t j f (φ x)
  have hu (j) : HBound n (u j) s (M*r) := h (B j) (hB j) (hf j)
  rw [show crhs t φ i f = ∑ j, u j by ext; rw [Finset.sum_apply]; rfl]
  refine ⟨memH_sum (fun j _ => (hu j).1), (hNorm_sum_le (fun j _ => (hu j).1)).trans ?_⟩
  rw [show e * (M * r) = ∑ _j : Fin e, M * r by simp]
  exact Finset.sum_le_sum fun j _ => (hu j).2

omit [FiniteDimensional ℝ E] in
private lemma pull_zero (h : HPull s φ t J) (hf : HBound 0 f t r) :
    HBound 0 (f ∘ φ) s (Real.sqrt J * r) := by
  rw [HBound, memH_zero_iff, hNorm_order_zero] at hf ⊢
  exact ⟨h.lp hf.1, (h.lpNorm_le hf.1).trans
    (mul_le_mul_of_nonneg_left hf.2 (Real.sqrt_nonneg _))⟩

private lemma rhs_lp (h : HPull s φ t J) (i : Fin d)
    (hb : ∀ x ∈ interior s, ‖pd i φ x‖ ≤ A) (hf : MemH 1 f t) :
    MemLp (crhs t φ i f) 2 (volIn s) ∧
    lpNorm (crhs t φ i f) 2 (volIn s) ≤ e * |A| * Real.sqrt J * hNorm 1 f t := by
  rw [← memH_zero_iff, ← hNorm_order_zero, mul_assoc, mul_assoc]
  have hm : MultBound E 0 (pd i φ) s |A| := smooth_mult (h.c1.pd i (by simp))
    (abs_nonneg A) (by
      rintro (_ | _) hw x hx
      · exact (hb x hx).trans (le_abs_self _)
      · simp at hw) (by simp)
  have hf' : HBound 1 f t (hNorm 1 f t) := ⟨hf, le_rfl⟩
  exact crhs_bound i hm fun j => pull_zero h (hf'.deriv j)

private lemma chain_approx (h : HPull s φ t J) (i : Fin d)
    (hb : ∀ x ∈ interior s, ‖pd i φ x‖ ≤ A) (hf : MemH 1 f t)
    {L : ℝ} (ht : HGeom t L) :
    IsWpd s i (f ∘ φ) (crhs t φ i f) := by
  obtain ⟨u, hsm, hl⟩ := hf.approx ht
  have hu m := (hsm m).2.2.mem.mono (subset_univ t)
  have hd (m) : IsWpd s i (u m ∘ φ) (crhs t φ i (u m)) := by
    have du := (hsm m).1.differentiable (by simp)
    have c : COn 1 (u m) (interior t) := fun _ _ => ((hsm m).1.of_le (by simp)).contDiffAt
    have ae : pd i (u m ∘ φ) =ᵐ[volIn s] crhs t φ i (u m) := by
      refine ae_volIn_interior.mono fun x hx => ?_
      simp only [crhs, (hu m).pd_eq c]
      exact pd_comp i (du _) (h.c1 x hx).diff1
    exact (isWpd_pd (fun x hx => (du _).comp x (h.c1 x hx).diff1)
      ((rhs_lp h i hb (hu m)).1.ae_eq ae.symm)).congr .rfl ae
  have bd (m) :
      lpNorm (crhs t φ i (u m) - crhs t φ i f) 2 (volIn s) ≤
      e * |A| * Real.sqrt J * hNorm 1 (u m - f) t := by
    have ae : ∀ᵐ y ∂volIn t, ∀ j, wpd t j (u m - f) y = wpd t j (u m) y - wpd t j f y :=
      ae_all_iff.2 fun j => (hu m).ae_sub hf (w := [j]) le_rfl
    refine (mae_lp ?_).le.trans (rhs_lp h i hb ((hu m).sub hf)).2
    filter_upwards [h.ae ae] with x hx
    simp only [Pi.sub_apply, crhs, hx, smul_sub, Finset.sum_sub_distrib]
  exact .limit hd (fun m => h.lp (hu m).lp) (h.lp hf.lp) (rhs_lp h i hb hf).1
    (squeeze_zero (fun _ => lpNorm_nonneg)
      (fun m => (h.lpNorm_le ((hu m).sub hf).lp).trans
        (mul_le_mul_of_nonneg_left (lpNorm_le_hNorm 1 ..) (Real.sqrt_nonneg J)))
      (by simpa using hl.const_mul (Real.sqrt J)))
    (squeeze_zero (fun _ => lpNorm_nonneg) bd (by simpa using hl.const_mul (e * |A| * Real.sqrt J)))

-- end internal

/-- Weak chain rule. -/
lemma HPull.chain (h : HPull s φ t J) (hf : MemH 1 f t) (i : Fin d)
    (hb : ∀ x ∈ interior s, ‖pd i φ x‖ ≤ A) :
    IsWpd s i (f ∘ φ) (fun x => ∑ j, pd i φ x j • wpd t j f (φ x)) := /-impl-/ by
  refine .of_local (h.lp hf.lp) (rhs_lp h i hb hf).1 fun x hx => ?_
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (h.maps hx))
  let b := Metric.ball (φ x) r
  let u := s ∩ φ ⁻¹' b
  have pull : HPull u φ b J :=
    h.mono inter_subset_left (by
      rw [Metric.isOpen_ball.interior_eq]
      exact fun _ hy => (interior_subset hy).2)
  obtain ⟨L, hb'⟩ := (lipDomain_ball (φ x) hr).hGeom Metric.isBounded_ball
  have d := chain_approx pull i (fun y hy => hb y (interior_mono inter_subset_left hy))
    (hf.mono sub) hb'
  refine ⟨u, inter_mem (mem_interior_iff_mem_nhds.mp hx)
    ((h.c1 x hx).continuousAt (Metric.ball_mem_nhds _ hr)), d.congr .rfl ?_⟩
  have ae : ∀ᵐ y ∂volIn b, ∀ j, wpd b j f y = wpd t j f y :=
    ae_all_iff.mpr fun j => ((hf.wpd_deriv j).mono sub).ae
  filter_upwards [pull.ae ae] with z hz
  simp only [crhs, hz]

/-! ## Higher-order estimate -/

def chainCost (d e n : ℕ) : ℝ := /-impl-/
  ((1 + d*e : ℝ) * (1 + 2*d)^n)^n

lemma chainCost_nonneg (d e n : ℕ) : 0 ≤ chainCost d e n := /-impl-/ by
  unfold chainCost
  positivity

lemma memH_succ_bound {g : X d → E} (hp : MemLp g 2 (volIn s)) {R : ℝ}
    (h : ∀ i, ∃ a, IsWpd s i g a ∧ MemH n a s ∧ hNorm n a s ≤ R) :
    MemH (n+1) g s ∧ hNorm (n+1) g s ≤ lpNorm g 2 (volIn s) + d * R := /-impl-/
  HBound.succ hp h

-- begin internal

/-- Pay M for each multiplication by an entry of the Jacobian.
The order-n estimate pays at most n times on any branch. -/
private lemma pull_bound (h : HPull s φ t J)
    (hb : 0 < n → ∀ i, ∀ x ∈ interior s, ‖pd i φ x‖ ≤ A)
    (hM : 1 ≤ M) (mult : ∀ k < n, ∀ i, MultBound E k (pd i φ) s M)
    (hf : HBound n f t r) :
    HBound n (f ∘ φ) s (((1 + d*e) * M)^n * (Real.sqrt J * r)) := by
  induction n generalizing f with
  | zero => simpa only [pow_zero, one_mul] using pull_zero h hf
  | succ n ih =>
    replace hb := hb (Nat.succ_pos n)
    let R := ((1 + d*e) * M)^n * (Real.sqrt J * r)
    have low : ∀ ⦃g : X e → E⦄, HBound n g t r → HBound n (g ∘ φ) s R :=
      fun g => @ih g (fun _ => hb) (fun k hk => mult k (Nat.lt_succ_of_lt hk))
    have prev := low hf.prev
    apply (prev.raise (e*(M*R)) (fun i => ⟨_,
      h.chain (hf.1.of_le (Nat.succ_pos n)) i (hb i),
      crhs_bound i (mult n n.lt_succ_self i) (fun j => low (hf.deriv j))⟩)).mono
    rw [pow_succ', mul_assoc]
    change _ ≤ _ * R
    rw [mul_assoc, add_mul, one_mul, mul_assoc]
    exact add_le_add_left (le_mul_of_one_le_left prev.nonneg hM) _

private lemma chain_smooth (hf : MemH n f t) (h : HPull s φ t J)
    (hc : COn n φ (interior s)) (hA : 1 ≤ A)
    (hb : ∀ w : List (Fin d), 1 ≤ w.length → w.length ≤ n →
      ∀ x ∈ interior s, ‖pds w φ x‖ ≤ A) :
    MemH n (f ∘ φ) s ∧
    hNorm n (f ∘ φ) s ≤ chainCost d e n * A ^ n * Real.sqrt J * hNorm n f t := by
  rw [chainCost, ← mul_pow, mul_assoc, mul_assoc _ _ A]
  refine pull_bound h (fun hn i => hb [i] le_rfl hn)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ?_) hA) ?_ ⟨hf, le_rfl⟩
  · exact le_add_of_nonneg_right (by positivity)
  · intro k hk i
    refine smooth_mult (hc.pd i (by exact_mod_cast hk)) (zero_le_one.trans hA)
      (fun w hw => ?_) ?_
    · have := hb (w ++ [i]) (by simp) (by simpa using (show w.length+1 ≤ n by omega))
      rw [pds_append] at this
      exact this
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (le_add_of_nonneg_right (by positivity)) hk.le) (zero_le_one.trans hA)

-- end internal

lemma MemH.comp_smooth (hf : MemH n f t) (h : HPull s φ t J)
    (hc : COn n φ (interior s))
    (hb : ∀ w : List (Fin d), 1 ≤ w.length → w.length ≤ n →
      ∀ x ∈ interior s, ‖pds w φ x‖ ≤ A) :
    MemH n (f ∘ φ) s := /-impl-/
  (chain_smooth hf h hc (le_max_left 1 A)
    (fun w p q x hx => (hb w p q x hx).trans (le_max_right ..))).1

lemma MemH.norm_comp_smooth (hf : MemH n f t) (h : HPull s φ t J)
    (hc : COn n φ (interior s)) (hA : 1 ≤ A)
    (hb : ∀ w : List (Fin d), 1 ≤ w.length → w.length ≤ n →
      ∀ x ∈ interior s, ‖pds w φ x‖ ≤ A) :
    hNorm n (f ∘ φ) s ≤ chainCost d e n * A ^ n * Real.sqrt J * hNorm n f t := /-impl-/
  (chain_smooth hf h hc hA hb).2

/-! ## Compact sets and local diffeomorphisms -/

section Same

variable {g : X d → X d} {u : Set (X d)} {p : X d → E}

lemma hPull_compact (hs : IsCompact s) (hm : MapsTo g s u)
    (hc : COn 1 g s) (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ g x)) :
    ∃ J, HPull s g u J := /-impl-/ by
  have hm' : MapsTo g (interior s) (interior u) := by
    intro x hx
    have hxs := interior_subset hx
    rw [mem_interior_iff_mem_nhds, ← ((hc x hxs).hasStrictFDerivAt
      (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr
        (LinearMap.injective_iff_surjective.mp (hi x hxs)))]
    exact mem_map.mpr (mem_of_superset (mem_interior_iff_mem_nhds.mp hx) hm)
  choose! v hv J hp using fun x hx =>
    exists_local_hPull (hc x hx) (hi x hx) (univ_mem)
  obtain ⟨a, ha, hcov⟩ := hs.elim_nhds_subcover (fun x => interior (v x))
    (fun x hx => interior_mem_nhds.mpr (hv x hx))

  have hJ (x) (hx : x ∈ a) := (hp x (ha x hx)).nonneg
  have c : COn 1 g (interior s) := fun x hx => hc x (interior_subset hx)
  suffices H : HPull s g univ (∑ x ∈ a, J x) from ⟨_, H.mono subset_rfl hm'⟩
  refine ⟨Finset.sum_nonneg hJ, by simp [MapsTo], c, Measure.le_iff.mpr fun B hB => ?_⟩
  rw [Measure.map_apply_of_aemeasurable (c.continuousOn.aemeasurable isOpen_interior.measurableSet) hB,
    Measure.restrict_apply' isOpen_interior.measurableSet,
    Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_sum_of_nonneg hJ, Finset.sum_mul]
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le a
    (fun x => g ⁻¹' B ∩ interior (v x))).trans (Finset.sum_le_sum fun x hx => ?_))
  · intro z hz
    obtain ⟨x, hx, hv⟩ := mem_iUnion₂.mp (hcov (interior_subset hz.2))
    exact mem_iUnion₂.mpr ⟨x, hx, hz.1, hv⟩
  · let H := hp x (ha x hx)
    rw [← Measure.restrict_apply' isOpen_interior.measurableSet,
      ← Measure.map_apply_of_aemeasurable H.aemeasurable hB]
    exact H.bound B

lemma HPull.smooth_compact (h : HPull s φ t J) (hs : IsCompact s) (hc : COn n φ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f : X e → E⦄, MemH n f t →
      MemH n (f ∘ φ) s ∧ hNorm n (f ∘ φ) s ≤ C * hNorm n f t := /-impl-/ by
  let F x (w : ↥(hWords d n)) := pds w.val φ x
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuousOn (f := F)
    (continuousOn_pi.mpr fun w =>
      (hc.pds (l := 0) _ (by rw [zero_add]; exact_mod_cast mem_hWords.mp w.property)).continuousOn)
  have := chainCost_nonneg d e n
  refine ⟨chainCost d e n * (max 1 A)^n * Real.sqrt J, by positivity, fun f hf =>
    chain_smooth hf h (fun x hx => hc x (interior_subset hx)) (le_max_left 1 A)
      (fun w _ hw x hx => ?_)⟩
  exact (norm_le_pi_norm (F x) ⟨w, mem_hWords.mpr hw⟩).trans
    ((hA x (interior_subset hx)).trans (le_max_right ..))

variable (E) in
/-- Pullback on compact sets by a local diffeomorphism. -/
lemma comp_smooth_compact (hs : IsCompact s) (hm : MapsTo g s u)
    (hc : COn (max 1 n : ℕ) g s)
    (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ g x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃p : X d → E⦄, HOn n p u →
      HOn n (p ∘ g) s ∧ hNorm n (p ∘ g) s ≤ C * hNorm n p u := /-impl-/ by
  obtain ⟨J, h⟩ := hPull_compact hs hm (hc.lower (by exact_mod_cast le_max_left 1 n)) hi
  obtain ⟨C, hC, H⟩ := h.smooth_compact (E := E) hs
    (hc.lower (l := n) (by exact_mod_cast le_max_right 1 n))
  exact ⟨C, hC, fun p hp => ⟨⟨(H hp.mem).1, hp.continuousOn.comp hc.continuousOn hm⟩, (H hp.mem).2⟩⟩

lemma HAt.comp_smooth {x : X d} (hp : HAt n p (g x))
    (hc : CAt (max 1 n : ℕ) g x)
    (hi : Function.Injective (fderiv ℝ g x)) :
    HAt n (p ∘ g) x := /-impl-/ by
  obtain ⟨u, hu, pu⟩ := hp
  have ev : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℝ g y) :=
    hc.continuousAt_fderiv (by simp) (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hc.continuousAt hu) (inter_mem hc.ev_nat ev))
  obtain ⟨_, _, b⟩ := comp_smooth_compact E (g := g) (u := u) (n := n)
    (isCompact_closedBall x r)
    (fun _ hy => (h hy).1) (fun _ hy => (h hy).2.1) (fun _ hy => (h hy).2.2)
  exact ⟨_, Metric.closedBall_mem_nhds x hr, (b pu).1⟩

lemma HNear.comp_smooth (hp : HNear n p u) (hm : MapsTo g s u)
    (hc : COn (max 1 n : ℕ) g s)
    (hi : ∀ x ∈ s, Function.Injective (fderiv ℝ g x)) :
    HNear n (p ∘ g) s := /-impl-/ by
  rw [hNear_iff] at hp ⊢
  intro x hx
  obtain ⟨q, hq, e⟩ := hp _ (hm hx)
  exact ⟨q ∘ g, hq.comp_smooth (hc x hx) (hi x hx),
    e.comp_tendsto ((hc x hx).continuousAt.continuousWithinAt.tendsto_nhdsWithin hm)⟩

/-! ## Dilation at small scales

`dilate_uniform`: a uniform bound on dilations from fixed high Sobolev
order into itself. On low derivatives we use embedding; on high derivatives
the derivative-scaling offsets the loss from change of variables.

`hNorm_dilate_sub`: gain a power by subtracting the value at 0.
-/

-- begin internal
-- Uniform power bound for the scaled L² cost on high derivatives

private lemma pow_cost {d k n : ℕ} {a M : ℝ}
    (ha : 0 < a) (hm : 1 ≤ M) (hb : a ≤ M) (hk : d ≤ 2*k) (hn : k ≤ n) :
    a^k * Real.sqrt (|a|⁻¹ ^ d) ≤ M^n := by
  have : 0 ≤ M := zero_le_one.trans hm
  rw [abs_of_pos ha, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, inv_pow, mul_inv_le_iff₀ (by positivity)]
  rw [← Nat.sub_add_cancel (show d ≤ k*2 by omega), pow_add]
  gcongr
  exact (pow_le_pow_left₀ ha.le hb _).trans (pow_le_pow_right₀ hm (by omega))

private lemma dilate_uniform (hn : d < n) {L M : ℝ} (hm : 1 ≤ M)
    (hu : HGeom u L) [IsFiniteMeasure (volIn s)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃p : X d → E⦄ ⦃a : ℝ⦄, HOn n p u →
      0 < a → a ≤ M → MapsTo (fun x => a • x) s u →
      hNorm n (fun x => p (a • x)) s ≤ C * hNorm n p u := by
  let V := Real.sqrt ((volIn s).real univ)
  let B := hExtCost E d n L
  have hB : 0 ≤ B := hExtCost_nonneg ..
  refine ⟨Real.sqrt (hWords d n).card * (M^n * max 1 (V*B)), by positivity,
    fun p a hp ha hb hmps => ?_⟩
  have hn0 := hNorm_nonneg n p u
  have m := hmps.mono_left interior_subset
  have pull := hPull_dilate ha.ne' m
  rw [mul_assoc]
  refine hNorm_bound _ _ _ fun w hw => ?_
  rw [mae_lp (hp.mem.ae_wpds_dilate ha.ne' m hw)]
  change lpNorm (a^w.length • (wpds u w p ∘ _)) _ _ ≤ _
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by positivity)]
  by_cases high : d ≤ 2*w.length
  · refine (mul_le_mul_of_nonneg_left (pull.lpNorm_le (hp.mem.lp_wpds hw)) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul ((pow_cost ha hm hb high hw).trans
      (le_mul_of_one_le_right (by positivity) (le_max_left ..)))
      (lpNorm_wpds_le p u hw) lpNorm_nonneg (by positivity)
  · rw [mul_assoc]
    refine mul_le_mul ((pow_le_pow_left₀ ha.le hb _).trans (pow_le_pow_right₀ hm hw))
      ?_ lpNorm_nonneg (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hn0)
    rw [mul_assoc]
    refine lpNorm_bound_two (pull.lp (hp.mem.lp_wpds hw)) ?_ (by positivity)
    rw [hp.mem.pds_eq hw (hp.cOn (by omega))]
    filter_upwards [ae_volIn_interior] with x hx
    exact hp.pds_le hu (by omega) (pull.maps hx)

private lemma lip_factor {L : ℝ} (hu : HGeom u L) (hc : Convex ℝ u) (hn : d < 2*n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ⦃p : X d → E⦄, HOn (n+1) p u → COn 1 p u →
      ∀ ⦃x y⦄, x ∈ u → y ∈ u → ‖p y - p x‖ ≤ (B * hNorm (n+1) p u) * ‖y-x‖ := by
  have hB := hExtCost_nonneg (X d →L[ℝ] E) d n L
  refine ⟨_ * d, mul_nonneg hB (by positivity), fun p hp c _ _ hx hy => ?_⟩
  refine hc.norm_image_sub_le_of_norm_fderiv_le (fun _ hz => (c _ hz).diff1) (fun z hz => ?_) hx hy
  rw [mul_assoc]
  exact ((hp.fder c).eval hu hn hz).trans (mul_le_mul_of_nonneg_left
    (hp.mem.norm_fderiv (fun _ hz => c _ (interior_subset hz))) hB)

-- end internal

end Same

variable (E) in
/-- A small-dilation bound when subtracting a constant. -/
lemma hNorm_dilate_sub (d n : ℕ) (hn : d + 1 < n)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃a : ℝ⦄ ⦃f : X d → E⦄, 0 ≤ a → a * r ≤ R →
        HOn n f (Metric.ball 0 R) →
        HOn n (fun x => f (a • x) - f 0) (Metric.ball 0 r) ∧
        hNorm n (fun x => f (a • x) - f 0) (Metric.ball 0 r) ≤
          C * a * hNorm n f (Metric.ball 0 R) := /-impl-/ by
  obtain _ | n := n
  · omega
  let s : Set (X d) := Metric.ball 0 r
  let u : Set (X d) := Metric.ball 0 R
  let M := max 1 (R/r)
  have hm : 1 ≤ M := le_max_left ..
  obtain ⟨L, hu⟩ := (lipDomain_ball (0 : X d) hR).hGeom Metric.isBounded_ball
  have : IsFiniteMeasure (volIn s) := by
    rw [volIn, Metric.isOpen_ball.interior_eq]
    exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨C, hC, H⟩ := dilate_uniform (E := E) (s := s) (d := d) (n := n) (by omega) hm hu
  let V := Real.sqrt ((volIn s).real univ)
  obtain ⟨B, hB, lip⟩ := lip_factor (E := E) hu (convex_ball ..) (n := n) (by omega)
  refine ⟨V*(B*r) + d*C, by positivity, fun a f ha hb hf => ?_⟩
  rcases ha.eq_or_lt with rfl | ha
  · simp only [zero_smul, sub_self, mul_zero, zero_mul]
    exact ⟨hOn_zero .., (hNorm_zero ..).le⟩
  have hM : a ≤ M := ((le_div_iff₀ hr).mpr hb).trans (le_max_right ..)
  have map : MapsTo (fun x => a • x) s u := fun x hx => mem_ball_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) ha).trans_le hb)

  let N := hNorm (n+1) f u
  have hN : 0 ≤ N := hNorm_nonneg ..
  have c : COn 1 f (interior u) := by simpa using hf.cOn (k := 1) (by omega)
  have c' : COn 1 f u := (Metric.isOpen_ball.interior_eq (s := u)) ▸ c
  have g := hf.dilate ha.ne' map
  have k : HOn (n+1) (fun _ => f 0) s :=
    (COn.hOn (fun _ _ => CAt.const _) (isCompact_closedBall ..)).mono Metric.ball_subset_closedBall
  have h : HOn (n+1) (fun x => f (a • x) - f 0) s := g.sub k
  refine ⟨h, (hNorm_succ_le ..).trans ?_⟩
  change _ ≤ _ * a * N
  rw [show (V*(B*r)+d*C) * a * N =
    V * ((B*N) * (a*r)) + ∑ _i : Fin d, a * (C * N) by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        add_mul]
      congr 1 <;> ac_rfl]
  refine add_le_add (lpNorm_bound_two h.mem.lp ?_ (by positivity)) (Finset.sum_le_sum ?_)
  · -- Zeroth order term: here we use subtraction at the origin.
    filter_upwards [ae_volIn] with x hx
    refine (lip hf c' (Metric.mem_ball_self hR) (map hx)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [sub_zero, norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le ha.le
  · intro i _
    -- Apply uniform dilation to a first derivative; scaling furnishes the factor a.
    have hp := hf.pder c' i
    have eq : pd i (fun x => f (a • x) - f 0) = a • (fun x => pd i f (a • x)) := by
      funext x
      rw [pd, fderiv_sub_const, fderiv_comp_smul]
      rfl
    rw [h.mem.pd_eq (by simpa using h.cOn (k := 1) (by omega)), eq,
      (hp.dilate ha.ne' map).mem.norm_smul, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left ((H hp ha hM map).trans
      (mul_le_mul_of_nonneg_left (hf.mem.norm_pd_le c i) hC)) ha.le

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
