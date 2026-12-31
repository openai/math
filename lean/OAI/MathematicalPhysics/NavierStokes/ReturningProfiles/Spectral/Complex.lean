module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Split
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spectral dichotomy (complex)

`split_complex` constructs the splitting for a compact perturbation
of a strict contraction, using the classical Fredholm alternative,
a maximal finite-dimensional high space and the spectral radius formula.
-/

open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
open scoped Analysis.NormEstimates.FastNormed

/-!
## Fredholm alternative and power bounds

For complex operators, obtain an exponential power bound above the spectral
radius, and apply in the case compact + contraction. In that case a spectral
point above the contraction bound must be an eigenvalue, by factoring
through a compact perturbation of the identity.
-/

section
open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {M H : X →L[ℂ] X} {k : Cut} {r : ℝ}

theorem rate_of_radius (h : spectralRadius ℂ M < ENNReal.ofReal r) :
    Rate (fun n => M ^ n) r := by
  have hr : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => ‖M ^ n‖ / r ^ n) := by
    refine ⟨1, ?_⟩
    change ∀ᶠ n : ℕ in atTop, ‖M ^ n‖ / r ^ n ≤ 1
    filter_upwards [(spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M)
      |>.eventually_lt_const h, eventually_gt_atTop 0] with n hn hn'
    rw [ENNReal.ofReal_lt_ofReal_iff hr, one_div] at hn
    have hle := pow_le_pow_left₀ (by positivity) hn.le n
    rw [Real.rpow_inv_natCast_pow (by positivity) hn'.ne'] at hle
    rwa [div_le_iff₀ (by positivity), one_mul]
  obtain ⟨C, hC⟩ := hb.bddAbove_range
  refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
  rw [← div_le_iff₀ (by positivity)]
  exact (hC (Set.mem_range_self n)).trans (le_max_left ..)

public theorem radius_lt_iff :
    spectralRadius ℂ M < ENNReal.ofReal r ↔
    ∃ s : ℝ, 0 < s ∧ s < r ∧ Rate (fun n => M ^ n) s := by
  constructor
  · intro h
    have hr : 0 < r := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
    obtain ⟨s, _, hs, hs'⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    exact ⟨s, ENNReal.ofReal_pos.mp (bot_le.trans_lt hs),
      (ENNReal.ofReal_lt_ofReal_iff hr).mp hs', rate_of_radius hs⟩
  · rintro ⟨s, hs, hsr, C, hC, h⟩
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (hs.trans hsr)).mpr hsr)
    have ht : Tendsto (fun n : ℕ => (C + 1) ^ (1 / (n : ℝ)) * s) atTop (𝓝 s) := by
      simpa using ((tendsto_const_nhds (x := C + 1)).rpow
        (tendsto_const_div_atTop_nhds_zero_nat 1) (Or.inl (by positivity))).mul_const s
    refine le_of_tendsto_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius M)
      (ENNReal.tendsto_ofReal ht) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply ENNReal.ofReal_le_ofReal
    have h' : ‖M ^ n‖ ≤ (C + 1) * s ^ n :=
      (h n).trans (by gcongr; exact le_add_of_nonneg_right zero_le_one)
    refine (Real.rpow_le_rpow (by positivity) h' (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.pow_rpow_inv_natCast hs.le hn.ne']

theorem slow_of_spec (h : ∀ z ∈ spectrum ℂ M, ¬ k.high ‖z‖) :
    Slow k (fun n => M ^ n) := by
  cases subsingleton_or_nontrivial (X →L[ℂ] X)
  · have hr (t : ℝ) : Rate (fun n => M ^ n) t :=
      ⟨0, le_rfl, fun n => by beta_reduce; rw [Subsingleton.elim (M ^ n) 0, norm_zero, zero_mul]⟩
    cases k
    · exact ⟨1/2, by norm_num, by norm_num, hr _⟩
    · exact fun _ _ => hr _
  obtain ⟨z, hz, hz'⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  have hr {t : ℝ} (ht : ‖z‖ < t) : spectralRadius ℂ M < ENNReal.ofReal t := by
    rw [← hz', ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg z).trans_lt ht)).mpr ht
  cases k
  · exact radius_lt_iff.mp (hr (lt_of_not_ge (h z hz)))
  · exact fun t ht => rate_of_radius (hr ((le_of_not_gt (h z hz)).trans_lt ht))

/-- Outside the contraction bound any spectral point is an eigenvalue. -/
theorem eigen_of_spec (hc : IsCompactOperator ⇑(M - H)) {z : ℂ} (hz : z ∈ spectrum ℂ M)
    (hH : ‖H‖ < ‖z‖) : ∃ x ≠ 0, M x = z • x := by
  rw [spectrum.mem_iff] at hz
  obtain hX | hX := subsingleton_or_nontrivial X
  · rw [Subsingleton.elim (_ - M) 1] at hz
    exact (hz isUnit_one).elim
  let A := (algebraMap ℂ (X →L[ℂ] X)) z
  obtain ⟨u, hu⟩ : IsUnit (A - H) := spectrum.mem_resolventSet_of_norm_lt hH
  let K := (↑u⁻¹ : X →L[ℂ] X) * (M - H)
  have hk : IsCompactOperator K := hc.clm_comp _
  have hf : A - M = (u : X →L[ℂ] X) * (1 - K) := by
    rw [mul_sub, mul_one, show ↑u * K = M - H by simp [K], hu, sub_sub_sub_cancel_right]
  change ¬ IsUnit (A - M) at hz
  rcases hk.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with he | he
  · obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hx' : K x = x := hx.apply_eq_smul.trans (one_smul _ _)
    have heq : (A - M) x = 0 := by rw [hf]; simp [hx']
    exact ⟨x, hx.2, (sub_eq_zero.mp heq).symm⟩
  · rw [spectrum.mem_resolventSet_iff, map_one] at he
    rw [hf] at hz
    exact (hz (u.isUnit.mul he)).elim

theorem slow_of_eigen (hH : ‖H‖ < 1) (hc : IsCompactOperator ⇑(M - H))
    (h : ∀ z : ℂ, k.high ‖z‖ → ∀ x, M x = z • x → x = 0) :
    Slow k (fun n => M ^ n) := by
  refine slow_of_spec fun z hz hhi => ?_
  obtain ⟨x, hx, he⟩ := eigen_of_spec hc hz (hH.trans_le (Cut.one_le hhi))
  exact hx (h z hhi x he)
end

/-!
## Finiteness above the essential radius

For an operator `M` equal to a strict contraction plus compact,
find an invariant finite-dimensional high space with no high eigenvectors
left on the algebraic quotient. If not yet finished, extend by adjoining such
an eigenvector (lifted). By Riesz's lemma, the new space catches an image
under `M^n` of the radius-three ball, distance at least one from the
previous space (`boost`). This can only happen finitely often: with
`n` large, by compactness this image set can be covered by finitely
many open balls of radius one half. So maximize the balls hit!

This final space is exactly the sum of high generalized eigenspaces.
-/

section
open Module Module.End

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {M : X →L[ℂ] X} {k : Cut} {V : Submodule ℂ X}

structure FinHigh (M : X →L[ℂ] X) (k : Cut) (V : Submodule ℂ X) : Prop where
  finite : FiniteDimensional ℂ V
  inv : ∀ ⦃x⦄, x ∈ V → M x ∈ V
  eigen : ∀ ⦃x : X⦄ ⦃z : ℂ⦄, x ∈ V → x ≠ 0 → M x = z • x → k.high ‖z‖

def Final (M : X →L[ℂ] X) (k : Cut) (V : Submodule ℂ X) : Prop :=
  ∀ ⦃z : ℂ⦄, k.high ‖z‖ → ∀ x, M x - z • x ∈ V → x ∈ V

theorem start : FinHigh M k ⊥ :=
  ⟨inferInstance, by simp, fun _ _ hx h0 => (h0 (Submodule.mem_bot _ |>.mp hx)).elim⟩

theorem boost (hV : FinHigh M k V) (h : ¬ Final M k V) (n : ℕ) :
    ∃ W, FinHigh M k W ∧ V ≤ W ∧
      ∃ y, ‖y‖ ≤ 3 ∧ (M ^ n) y ∈ W ∧ ∀ a ∈ V, 1 ≤ dist ((M ^ n) y) a := by
  unfold Final at h
  push Not at h
  obtain ⟨z, hz, x, hrow, hx⟩ := h
  let W := V ⊔ ℂ ∙ x
  have := hV.finite
  have hVW : V ≤ W := le_sup_left
  have hw (y) (hy : y ∈ W) : M y - z • y ∈ V := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [map_add, map_smul, smul_add, add_sub_add_comm, smul_comm z c, ← smul_sub]
    exact V.add_mem (V.sub_mem (hV.inv ha) (V.smul_mem _ ha)) (V.smul_mem c hrow)
  refine ⟨W, ⟨by unfold W; infer_instance, ?_, ?_⟩, hVW, ?_⟩
  · intro y hy
    exact (W.sub_mem_iff_left (W.smul_mem z hy)).mp (hVW (hw y hy))
  · intro y r hy h0 heq
    by_cases hr : r = z
    · exact hr.symm ▸ hz
    have hv := hw y hy
    rw [heq, ← sub_smul, V.smul_mem_iff (sub_ne_zero.mpr hr)] at hv
    exact hV.eigen hv h0 heq
  · have hc : IsClosed (V.comap W.subtype : Set W) :=
      V.closed_of_finiteDimensional.preimage continuous_subtype_val
    have hxw : x ∈ W :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    obtain ⟨⟨y, hy⟩, hn, hd⟩ := riesz_lemma_of_norm_lt
      (show 1 < ‖(2 : ℂ)‖ by norm_num) (R := 3) (by norm_num) hc ⟨⟨x, hxw⟩, hx⟩
    have hm : (M ^ n) y - z ^ n • y ∈ V := by
      induction n with
      | zero => simp
      | succ n ih =>
          simpa [pow_succ', mul_apply_eq_comp, mul_smul, smul_comm z (z ^ n),
            smul_sub] using V.add_mem (hV.inv ih) (V.smul_mem (z ^ n) (hw y hy))
    refine ⟨y, hn, (W.sub_mem_iff_left (W.smul_mem _ hy)).mp (hVW hm), fun a ha => ?_⟩
    have hone : 1 ≤ ‖z ^ n‖ := by rw [norm_pow]; exact one_le_pow₀ (Cut.one_le hz)
    have hne : z ^ n ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hone)
    have h (b) (hb : b ∈ V) : 1 ≤ ‖y - b‖ := hd ⟨b, hVW hb⟩ hb
    specialize h _ (V.smul_mem ((z ^ n)⁻¹) (V.sub_mem ha hm))
    replace h := one_le_mul_of_one_le_of_one_le hone h
    rw [dist_eq_norm]
    rwa [← norm_smul, smul_sub, smul_inv_smul₀ hne, sub_sub_eq_add_sub,
      add_sub_cancel] at h

theorem exists_finHigh {H : X →L[ℂ] X} (hH : ‖H‖ < 1)
    (hc : IsCompactOperator ⇑(M - H)) (k : Cut) :
    ∃ V, FinHigh M k V ∧ Final M k V := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖H ^ n‖ ≤ 1 / 12 :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hH).norm.eventually
      (ge_mem_nhds (by simp))).exists
  let K := M ^ n - H ^ n
  have hc' (j : ℕ) : IsCompactOperator ⇑(M ^ j - H ^ j) := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, sub_self]
      exact isCompactOperator_zero
    | succ j ih =>
      rw [pow_succ', pow_succ', ← sub_add_sub_cancel _ (M * H ^ j), ← mul_sub, ← sub_mul]
      exact (ih.clm_comp M).add (hc.comp_clm _)
  obtain ⟨A, hA, hKA⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := K.toLinearMap) (hc' n) 3
  obtain ⟨t, _, ht, cov⟩ := hA.finite_cover_balls (show 0 < (1/4 : ℝ) by norm_num)
  have := Set.finite_coe_iff.mpr ht
  let near (V : Submodule ℂ X) : Set t := {b | ∃ a ∈ V, dist a b < 1/2}
  obtain ⟨V, hv, max⟩ := exists_maximalFor_of_wellFoundedGT (FinHigh M k) near ⟨⊥, start⟩
  refine ⟨V, hv, ?_⟩
  by_contra hf
  obtain ⟨W, hw, hsub, y, hy, hm, sep⟩ := boost hv hf n
  have cover : near V ⊆ near W := fun _ ⟨a, ha, h⟩ => ⟨a, hsub ha, h⟩
  obtain ⟨b, hb, hd⟩ := Set.mem_iUnion₂.mp (cov (hKA ⟨y, by simpa, rfl⟩))
  have d : dist ((M ^ n) y) b < 1/2 := by
    have : dist ((M ^ n) y) (K y) ≤ 1/4 := by
      simp only [K, dist_eq_norm, sub_apply, sub_sub_cancel]
      exact ((H ^ n).le_opNorm y).trans ((mul_le_mul hn hy (norm_nonneg _) (by norm_num)).trans (by norm_num))
    exact (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt this hd).trans_le (by norm_num))
  have : (⟨b, hb⟩ : t) ∈ near V := max hw cover ⟨_, hm, d⟩
  obtain ⟨a, ha, da⟩ := this
  exact not_lt_of_ge (sep a ha)
    ((dist_triangle_right _ _ b).trans_lt ((add_lt_add d da).trans_le (by norm_num)))

theorem eq_highSpace (hV : FinHigh M k V) (hf : Final M k V) :
    V = highSpace M k := by
  apply le_antisymm
  · let A : End ℂ V := M.toLinearMap.restrict (fun _ hx => hV.inv hx)
    have := hV.finite
    suffices (⊤ : Submodule ℂ V) ≤ (highSpace M k).comap V.subtype from
      fun x hx => this (show (⟨x, hx⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)
    rw [← A.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun z => ?_
    by_cases hz : A.maxGenEigenspace z = ⊥
    · exact hz.trans_le bot_le
    have he : A.HasEigenvalue z := HasUnifEigenvalue.lt zero_lt_one hz
    obtain ⟨x, hx⟩ := he.exists_hasEigenvector
    have hhi : k.high ‖z‖ := hV.eigen x.property (fun h => hx.2 (Subtype.ext h))
      (congrArg Subtype.val hx.apply_eq_smul)
    unfold A
    rw [maxGenEigenspace, genEigenspace_restrict]
    exact Submodule.comap_mono (le_iSup₂_of_le z hhi le_rfl)
  · refine iSup_le fun z => iSup_le fun hz x hx => ?_
    obtain ⟨n, hn⟩ := (mem_maxGenEigenspace _ _ _).mp hx
    clear hx
    induction n generalizing x with
    | zero =>
      have : x = 0 := hn
      exact this ▸ V.zero_mem
    | succ n ih =>
      rw [pow_succ] at hn
      exact hf hz x (ih (M x - z • x) hn)

theorem high_flag_end {H : X →L[ℂ] X} (hH : ‖H‖ < 1)
    (hc : IsCompactOperator ⇑(M - H)) (k : Cut) :
    FinHigh M k (highSpace M k) ∧ Final M k (highSpace M k) := by
  obtain ⟨W, hw, hf⟩ := exists_finHigh hH hc k
  rw [← eq_highSpace hw hf]
  exact ⟨hw, hf⟩
end

/-!
## Inverse on a finite-dimensional high subspace

For the sharper (polynomial) bound at unit radius, decompose in
generalized eigenvectors and induct through a Jordan chain.
-/

section
open Module Module.End

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

section
variable {f g : ℕ → X}

public theorem PolynomialBound.bound {h : ℕ → Y} {A : ℝ}
    (hf : PolynomialBound f) (hA : 0 ≤ A) (hb : ∀ n, ‖h n‖ ≤ A * ‖f n‖) :
    PolynomialBound h := by
  obtain ⟨C, d, hC, hf⟩ := hf
  refine ⟨A * C, d, mul_nonneg hA hC, fun n => (hb n).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf n) hA

theorem PolynomialBound.add (hf : PolynomialBound f) (hg : PolynomialBound g) :
    PolynomialBound (fun n => f n + g n) := by
  obtain ⟨C, d, hC, hf⟩ := hf
  obtain ⟨D, e, hD, hg⟩ := hg
  refine ⟨C + D, max d e, add_nonneg hC hD, fun n =>
    (norm_add_le _ _).trans ((add_le_add (hf n) (hg n)).trans ?_)⟩
  have : 1 ≤ (n : ℝ) + 1 := by simp
  rw [add_mul]
  gcongr
  · exact le_max_left ..
  · exact le_max_right ..

theorem PolynomialBound.steps (hf : PolynomialBound f)
    (h : ∀ n, ‖g (n+1)‖ ≤ ‖f n‖ + ‖g n‖) : PolynomialBound g := by
  obtain ⟨C, d, hC, hf⟩ := hf
  let D := max C ‖g 0‖
  have hD : 0 ≤ D := hC.trans (le_max_left ..)
  refine ⟨D, d+1, hD, fun n => ?_⟩
  induction n with
  | zero => simp [D]
  | succ n ih =>
    have hfn : ‖f n‖ ≤ D * ((n : ℝ) + 1) ^ d :=
      (hf n).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    refine (h n).trans ((add_le_add hfn ih).trans ?_)
    rw [add_comm, pow_succ, ← mul_assoc, ← mul_add_one, Nat.cast_succ, pow_succ,
      ← mul_assoc D (_ ^ d) (_ + _ + _)]
    gcongr
    exact le_add_of_nonneg_right zero_le_one

end

variable [NormedSpace ℂ X] [FiniteDimensional ℂ X]

theorem poly_point (T : End ℂ X)
    (he : ∀ z : ℂ, 1 < ‖z‖ → ∀ y, T y = z • y → y = 0) (v : X) :
    PolynomialBound (fun n => (T ^ n) v) := by
  have h0 : PolynomialBound (fun n => (T ^ n) 0) := ⟨0, 0, le_rfl, by simp⟩
  have hv : v ∈ ⨆ z : ℂ, T.maxGenEigenspace z := by
    rw [iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction (motive := fun x => PolynomialBound (fun n => (T ^ n) x))
    _ hv ?_ h0 (fun a b ha hb => by simpa only [map_add] using ha.add hb)
  intro z x hx
  by_cases hz : 1 < ‖z‖
  · have ht : T.maxGenEigenspace z = ⊥ := by
      by_contra hn
      have hh : T.HasEigenvalue z := HasUnifEigenvalue.lt zero_lt_one hn
      obtain ⟨y, hy⟩ := hh.exists_hasEigenvector
      exact hy.2 (he z hz y hy.apply_eq_smul)
    rw [ht, Submodule.mem_bot] at hx
    exact hx ▸ h0
  obtain ⟨m, hm⟩ := (mem_maxGenEigenspace _ _ _).mp hx
  clear hx
  induction m generalizing x with
  | zero =>
    have : x = 0 := hm
    exact this ▸ h0
  | succ m ih =>
    rw [pow_succ] at hm
    refine (ih (T x - z • x) hm).steps (fun n => ?_)
    rw [pow_succ, Module.End.mul_apply, map_sub, map_smul]
    let y := z • (T ^ n) x
    have ha := norm_add_le ((T ^ n) (T x) - y) y
    rw [sub_add_cancel] at ha
    refine ha.trans (add_le_add le_rfl ?_)
    unfold y
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (le_of_not_gt hz)

theorem poly_op (B : X →L[ℂ] X)
    (he : ∀ z : ℂ, 1 < ‖z‖ → ∀ x, B x = z • x → x = 0) :
    PolynomialBound (fun n => B ^ n) := by
  let T := Algebra.lmul ℂ _ B
  have ht : PolynomialBound (fun n => (T ^ n) 1) := by
    refine poly_point T (fun z hz A h => ?_) 1
    exact ContinuousLinearMap.ext fun x => he z hz (A x) (DFunLike.congr_fun h x)
  have hp (n : ℕ) : (T ^ n) 1 = B ^ n := by
    unfold T; rw [← map_pow]; exact mul_one _
  simpa only [hp] using ht

theorem inverse_estimates (A : X →L[ℂ] X) (k : Cut)
    (he : ∀ z : ℂ, ∀ x ≠ 0, A x = z • x → k.high ‖z‖) :
    ∃ B, A * B = 1 ∧ B * A = 1 ∧
      Slow k.flip (fun n => B ^ n) ∧
      (k = .all → PolynomialBound (fun n => B ^ n)) := by
  have := FiniteDimensional.complete ℂ X
  have hi : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun x hx => ?_
    by_contra h
    exact not_lt_of_ge (Cut.one_le (he 0 x h (by simpa))) (by simp)
  obtain ⟨u, hu⟩ : IsUnit A := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi⟩
  let B := (↑u⁻¹ : X →L[ℂ] X)
  have hab : A * B = 1 := by rw [← hu]; exact Units.mul_inv u
  have hb (z : ℂ) (hz : k.flip.high ‖z‖) (x) (hx : B x = z • x) : x = 0 := by
    by_contra h
    have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (Cut.one_le hz))
    have hx' : z⁻¹ • x = A x := by
      rw [inv_smul_eq_iff₀ hz0, ← map_smul, ← hx, ← mul_apply_eq_comp, hab]
      rfl
    have hhi := he _ _ h hx'.symm
    rw [norm_inv] at hhi
    cases k
    · exact not_lt_of_ge hhi (inv_lt_one_of_one_lt₀ hz)
    · exact not_lt_of_ge (inv_le_one_of_one_le₀ hz) hhi
  refine ⟨B, hab, ?_, ?_, ?_⟩
  · rw [← hu]; exact Units.inv_mul u
  · have hc : IsCompactOperator (id : X → X) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
    exact slow_of_eigen (H := 0) (by simp) (hc.clm_comp (B - 0)) hb
  · rintro rfl
    exact poly_op B hb
end

/-!
## Splitting off the finite high spectrum

For `M = H + compact`, `‖H‖ < 1`, we already have the high generalized
eigenspace `V` with inclusion `i`. Let `B` be inverse to `M` on `V`.
Take any continuous linear projection `J : X → V`. Then
`D = M - i J M` has only low spectrum (by finality of `V` and the
Fredholm alternative). The series

`R := ∑ n, B^(n+1) J M D^n`

gives a projection intertwining the action of `M`. Thus `P := i R`
is the needed spectral projection by the power bounds on `D` and `B`.
This constructs it directly, avoiding contour calculus.
-/

section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {k : Cut}

open ContinuousLinearMap (compL)

/-- Solve the Sylvester recurrence in operator norm. -/
theorem solve [CompleteSpace Y] {D : X →L[ℂ] X} {B : Y →L[ℂ] Y}
    (hd : Slow k (fun n => D ^ n)) (hb : Slow k.flip (fun n => B ^ n)) (U : X →L[ℂ] Y) :
    ∃ R : X →L[ℂ] Y, ∀ x, R x = U x + B (R (D x)) := by
  let a (n : ℕ) := (B ^ n) ∘L U ∘L (D ^ n)
  have hs : Summable a := by
    refine ((hd.summable_mul hb).mul_left ‖U‖).of_norm_bounded fun n => ?_
    refine ((B ^ n).opNorm_comp_le _).trans
      ((mul_le_mul_of_nonneg_left (U.opNorm_comp_le _) (norm_nonneg _)).trans ?_)
    exact le_of_eq (by ring)
  let R := ∑' n, a n
  let L := compL ℂ X Y Y B ∘L (compL ℂ X X Y).flip D
  have ha (n : ℕ) : a (n+1) = L (a n) := by
    unfold a
    rw [pow_succ', pow_succ]
    rfl
  have h0 : a 0 = U := by unfold a; rw [pow_zero, pow_zero]; rfl
  have hr : R = U + L R :=
    hs.tsum_eq_zero_add.trans
      (congrArg₂ (·+·) h0 ((tsum_congr ha).trans (L.map_tsum hs).symm))
  exact ⟨R, fun x => DFunLike.congr_fun hr x⟩

variable {M D : X →L[ℂ] X} {V : Submodule ℂ X}

theorem package [FiniteDimensional ℂ V]
    (hd : Slow k (fun n => D ^ n)) (hdm : ∀ x, M x - D x ∈ V)
    {B : V →L[ℂ] V} (hb : Slow k.flip (fun n => B ^ n))
    (hp : k = .all → PolynomialBound (fun n => B ^ n))
    (hmb : ∀ x : V, M (B x) = x)
    {R : X →L[ℂ] V} (hri : ∀ x : V, R x = x)
    (hr : ∀ x, B (R (M x)) = R x) :
    ∃ d : Split M k, d.Z = V := by
  let i := V.subtypeL
  let P := i ∘L R
  let F := i ∘L B ∘L R
  have hv : P.range = V := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; exact (R x).property
    · exact fun x hx => ⟨x, congrArg Subtype.val (hri ⟨x, hx⟩)⟩
  have hmf : M * F = P := ContinuousLinearMap.ext fun x => hmb (R x)
  have hfm : F * M = P := ContinuousLinearMap.ext fun x => congrArg Subtype.val (hr x)
  have hmd : M * (1 - P) = (1 - P) * D := by
    have hc : Commute M P := by
      show M * P = P * M
      rw [← hfm, ← mul_assoc, hmf, hfm]
    rw [((Commute.one_right M).sub_right hc).eq, ← sub_eq_zero, ← mul_sub]
    exact ContinuousLinearMap.ext fun x =>
      sub_eq_zero.mpr (congrArg Subtype.val (hri ⟨_, hdm x⟩)).symm
  have hfr (n : ℕ) : F ^ n * P = i ∘L (B ^ n) ∘L R := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, pow_succ']
      exact ContinuousLinearMap.ext fun x =>
        congrArg (fun y => i (B y)) (hri ((B ^ n) (R x)))
  have hfb (n : ℕ) : ‖F ^ n * P‖ ≤ (‖i‖ * ‖R‖) * ‖B ^ n‖ := by
    rw [hfr, mul_assoc, mul_comm ‖R‖]
    exact (i.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left ((B ^ n).opNorm_comp_le R) (norm_nonneg _))
  refine ⟨⟨P, F, ?_, by rw [hv]; infer_instance, ?_, hmf, hfm, ?_,
    hb.bound (by positivity) hfb, fun hk => (hp hk).bound (by positivity) hfb⟩, hv⟩
  · exact ContinuousLinearMap.ext fun x => congrArg i (hri (R x))
  · simpa only [pow_one] using hfr 1
  · refine hd.bound (norm_nonneg (1 - P)) (fun n => ?_)
    have hn : M ^ n * (1 - P) = (1 - P) * D ^ n := by
      induction n with
      | zero => rw [pow_zero, pow_zero, one_mul, mul_one]
      | succ n ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hmd, mul_assoc, pow_succ']
    simpa only [hn] using norm_mul_le (1 - P) (D ^ n)

variable [CompleteSpace X] {H : X →L[ℂ] X}

theorem split_high (hH : ‖H‖ < 1) (hc : IsCompactOperator ⇑(M - H))
    (hv : FinHigh M k V) (hf : Final M k V) : ∃ d : Split M k, d.Z = V := by
  have := hv.finite
  have := FiniteDimensional.complete ℂ V
  obtain ⟨J, hj⟩ := Submodule.ClosedComplemented.of_finiteDimensional V
  let i := V.subtypeL
  let C := J ∘L M
  let A := C ∘L i
  have ha (x : V) : (A x : X) = M x :=
    congrArg Subtype.val (hj ⟨_, hv.inv x.property⟩)
  obtain ⟨B, hab, hba, hb, hp⟩ := inverse_estimates A k fun z x hx he =>
    hv.eigen x.property (fun h => hx (Subtype.ext h))
      ((ha x).symm.trans (congrArg Subtype.val he))
  let D := M - i ∘L C
  have hdi (x : V) : D x = 0 := sub_eq_zero.mpr (ha x).symm
  have hdec (x) : M x - D x = (C x : X) := sub_sub_cancel _ _
  have hdm (x) : M x - D x ∈ V := by rw [hdec]; exact (C x).property
  have hd : Slow k (fun n => D ^ n) := by
    refine slow_of_eigen hH ?_ (fun z hz x he => ?_)
    · have hi : IsCompactOperator (id : V → V) :=
        (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
      unfold D
      rw [sub_right_comm]
      exact hc.sub ((hi.clm_comp i).comp_clm C)
    · have hz' : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (Cut.one_le hz))
      have hx : x ∈ V := hf hz x (by rw [← he]; exact hdm x)
      exact (smul_eq_zero.mp (he.symm.trans (hdi ⟨_, hx⟩))).resolve_left hz'
  obtain ⟨R, hr⟩ := solve hd hb (B ∘L C)
  have hri (x : V) : R x = x := by
    rw [hr, hdi, map_zero, map_zero, add_zero]
    exact DFunLike.congr_fun hba x
  refine package hd hdm hb hp (fun x => ?_) hri (fun x => ?_)
  · rw [← ha]
    exact congrArg Subtype.val (DFunLike.congr_fun hab x)
  · rw [sub_eq_iff_eq_add.mp (hdec x), map_add, hri, map_add]
    exact (hr x).symm

/-- Dichotomy for an operator which is compact modulo a strict contraction. -/
public theorem split_complex (hH : ‖H‖ < 1) (hc : IsCompactOperator ⇑(M - H)) (k : Cut) :
    ∃ d : Split M k, d.Z = highSpace M k := by
  obtain ⟨hv, hf⟩ := high_flag_end hH hc k
  exact split_high hH hc hv hf
end

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
