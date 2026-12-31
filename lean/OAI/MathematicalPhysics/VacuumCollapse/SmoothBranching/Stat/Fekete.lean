module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Sampling a family

Here we use a maximum-determinant (Fekete) argument to sample parameter
families. Even when the parameter dimension isn't small, smooth outputs
may be essentially determined by a subpower number of components; on
those components we can interpolate from sampled parameters. This is
useful for checking open estimates, since interpolation uses *actual*
samples (no need for estimates off the family).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

public section

section
open Matrix

variable {I P K : Type*} [Fintype I] [NormedField K]

private theorem near_max [DecidableEq I] {s : Set (Matrix I I K)} {r : ℝ}
    (hne : ∃ A ∈ s, A.det ≠ 0) (hb : ∀ A ∈ s, ∀ i j, ‖A i j‖ ≤ r) :
    ∃ A ∈ s, A.det ≠ 0 ∧ ∀ B ∈ s, ‖B.det‖ ≤ 2 * ‖A.det‖ := by
  obtain ⟨A, hA, hn⟩ := hne
  let t := (fun M => ‖M.det‖) '' s
  have hm : ‖A.det‖ ∈ t := ⟨A, hA, rfl⟩
  have hbt : BddAbove t := by
    refine ⟨∑ _ : Equiv.Perm I, ∏ _ : I, r, ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    dsimp only
    rw [det_apply']
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun σ _ => ?_)
    have he : ‖(↑(σ.sign : ℤ) : K)‖ = 1 := by
      rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
    rw [norm_mul, he, one_mul, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hb B hB ..)
  have hp := (norm_pos_iff.mpr hn).trans_le (le_csSup hbt hm)
  obtain ⟨_, ⟨B, hB, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨_, hm⟩ (half_lt_self hp)
  exact ⟨B, hB, norm_pos_iff.mp ((half_pos hp).trans hlt), fun C hC =>
    (le_csSup hbt (show ‖C.det‖ ∈ t from ⟨C,hC,rfl⟩)).trans (by linarith)⟩

/-- Given a nonempty bounded family of `|I|`-vectors, we may sample
`|I|` members (repeats allowed) so every member is a linear combination
of them with coefficients bounded by 2. No full-rank or closure assumption. -/
theorem sample [Nonempty P] {v : P → I → K} {r : ℝ} (h : ∀ p i, ‖v p i‖ ≤ r) :
    ∃ (a : I → P) (w : P → I → K), (∀ p i, ‖w p i‖ ≤ 2) ∧
      ∀ p, v p = ∑ i, w p i • v (a i) := by
  classical
  -- Complete a maximal set of genuine columns with filler columns.
  let s (S : Set I) := {A : Matrix I I K |
    (∀ i j, ‖A i j‖ ≤ max r 1) ∧ ∀ j ∈ S, ∃ p, ∀ i, A i j = v p i}
  let viable := {S | ∃ A ∈ s S, A.det ≠ 0}
  have hempty : ∅ ∈ viable := by
    refine ⟨1, ⟨fun i j => ?_, by simp⟩, by simp⟩
    refine le_trans ?_ (le_max_right r 1)
    simp only [Matrix.one_apply]
    split <;> simp
  obtain ⟨S, hs, hmax⟩ := viable.toFinite.exists_maximal ⟨_, hempty⟩
  -- Among such matrices choose one with near maximum determinant.
  obtain ⟨A, hA, hn, hd⟩ := near_max (s := s S) hs (fun _ h => h.1)
  let B p j := A.updateCol j (v p)
  have hB p j : B p j ∈ s (insert j S) := by
    constructor
    · intro i k
      rw [show B p j i k = _ from updateCol_apply]
      split
      · exact (h p i).trans (le_max_left ..)
      · exact hA.1 _ _
    · intro k hk
      by_cases he : k = j
      · refine ⟨p, ?_⟩
        simp [B, he]
      obtain ⟨q, hq⟩ := hA.2 k (hk.resolve_left he)
      exact ⟨q, fun i => by simpa [B, he] using hq i⟩
  -- Cramer; coefficients off S vanish by maximality.
  choose! a ha using hA.2
  let w p j := (B p j).det / A.det
  refine ⟨a, w, fun p j => ?_, fun p => ?_⟩
  · rw [show ‖w p j‖ = _ from norm_div .., div_le_iff₀ (norm_pos_iff.mpr hn)]
    exact hd _ ⟨(hB p j).1, fun k hk => (hB p j).2 k (Or.inr hk)⟩
  funext i
  rw [Finset.sum_apply]
  calc
    v p i = (A *ᵥ A.cramer (v p)) i * A.det⁻¹ := by
      rw [mulVec_cramer, Pi.smul_apply, smul_eq_mul, mul_comm A.det,
        mul_assoc, mul_inv_cancel₀ hn, mul_one]
    _ = _ := by
      rw [mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cramer_apply, Pi.smul_apply, smul_eq_mul]
      change A i j * (B p j).det * _ = (B p j).det / _ * _
      by_cases he : (B p j).det = 0
      · simp [he]
      have hj := hmax ⟨_, hB p j, he⟩ (Set.subset_insert ..) (Set.mem_insert j S)
      rw [ha j hj, div_eq_mul_inv, mul_assoc, mul_comm (v (a j) i)]

end

open Ultra Micro

private theorem complex_sample {I P : Type} [Fintype I] [Nonempty P]
    {v : P → I → ℂ} {r : ℝ} (h : ∀ p i, ‖v p i‖ ≤ r) :
    ∃ (a : I × Bool → P) (w : P → I × Bool → ℝ), (∀ p i, ‖w p i‖ ≤ 2) ∧
      ∀ p i, v p i = ∑ k, w p k • v (a k) i := by
  let u (p : P) (k : I × Bool) := if k.2 then (v p k.1).im else (v p k.1).re
  have hu (p : P) (k) : ‖u p k‖ ≤ r := by
    dsimp only [u]
    split
    · exact (Complex.abs_im_le_norm _).trans (h p _)
    · exact (Complex.abs_re_le_norm _).trans (h p _)
  obtain ⟨a, w, hw, e⟩ := sample hu
  refine ⟨a, w, hw, fun p i => Complex.ext ?_ ?_⟩
  · simpa [u] using congrFun (e p) (i, false)
  · simpa [u] using congrFun (e p) (i, true)

variable [Freq] [PacketAPI] {P : Hy Type} [∀ [UIdx], Nonempty P] {n : ℕ}

theorem sample_low {f : Family (P → V n → ℂ)} (hf : ∀ p : Family P, Low 1 (f p)) :
    ∃ (I : Hy Type) (_ : ∀ [UIdx], Nonempty I) (_ : ∀ [UIdx], Fintype I)
      (a : Family (I → P)) (w : Family (P → I → ℝ)),
      ↑(Fintype.card I) ≲ₛ 1 ∧ Ev (∀ p i, ‖w p i‖ ≤ 2) ∧
      ∀ p : Family P, f p ≋ ∑ i, w p i • f (a i) := by
  obtain ⟨R, hr, hR, hs⟩ := PacketAPI.width_low .one hf
  simp only [one_mul] at hs
  let s : Hy (Finset (Λ n)) := freqBall n |R|
  let I : Hy Type := ↥s × Bool
  have hne : ∀ [UIdx], Nonempty I :=
    ⟨⟨⟨0, mem_freqBall.mpr (by simp)⟩, false⟩⟩
  have hi : ↑(Fintype.card I) ≲ₛ 1 := by
    simp only [I, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, Nat.cast_mul,
      Nat.cast_ofNat]
    have hc : ↑s.card ≲ₛ (2 * |R|)^n :=
      .of_le (.of_forall (Nat.cast_nonneg _)) (hr.mono fun hx =>
        card_freqBall_le' (hx.trans (le_abs_self _)))
    have h : (2 * |R|)^n ≲ₛ 1 := by
      simpa only [one_mul, one_pow] using ((Budget.Bound.const 2).mul hR.abs).pow n
    simpa only [one_mul] using (hc.trans h).mul (.const 2)
  obtain ⟨C, -, -, hb⟩ := Testable.uniform (ι := P × Λ n) (R := poly.Bound)
    (fun q => ‖analyze (f q.1) q.2‖) (fun _ => 1)
    (fun q => (PacketAPI.soft (hf q.1).reg).point _)
  have hw : Ev (∃ (a : I → P) (w : P → I → ℝ),
      (∀ p i, ‖w p i‖ ≤ 2) ∧ ∀ p (i : ↥s),
        analyze (f p) i = ∑ k, w p k • analyze (f (a k)) i) :=
    hb.mono fun hh => complex_sample fun p i =>
      (le_abs_self _).trans (hh (p, i))
  obtain ⟨a, hw⟩ := ev_exists'.mp hw
  obtain ⟨w, hw⟩ := ev_exists'.mp hw
  refine ⟨I, hne, inferInstance, a, w, hi, hw.mono And.left, fun p => ?_⟩
  have hi' : ↑(Finset.univ (α := I)).card ≲[poly] 1 := by
    simpa using hi.mono subpow_le_poly
  have hw' (i : Family I) : w p i ≲[poly] 1 :=
    (Budget.Bound.of_abs_le (hw.mono fun he => (he.1 p i).trans (le_abs_self _))).trans (.const 2)
  have ht : TReg (∑ i, w p i • f (a i)) :=
    .hsum hi' fun i _ => (hf _).reg.const_smul (hw' i)
  apply Fuzz.sub_zero_iff.mp
  rw [PacketAPI.fuzz_iff ((hf p).reg.sub ht)]
  intro k hk
  have he : Ev (‖freq k‖ ≤ R) := by
    rcases hk.sub with h|h
    · exact hs p k h
    obtain ⟨i, -, hi⟩ := h.hsum hi'
    exact hs _ k (hi.const_smul (hw' i))
  have hz (j : Hy (Λ n)) (hj : Ev (‖freq j‖ ≤ R)) :
      Tiny ‖analyze (f p - ∑ i, w p i • f (a i)) j‖ := by
    refine Tiny.zero.of_eq ?_
    filter_upwards [hw,hj] with _ hw hj
    let i : ↥s := ⟨j, mem_freqBall.mpr (hj.trans (le_abs_self _))⟩
    rw [map_sub, Pi.sub_apply, map_sum, Finset.sum_apply]
    simp only [LinearMap.map_smul_of_tower, Pi.smul_apply]
    exact (norm_eq_zero.mpr (sub_eq_zero.mpr (hw.2 p i))).symm
  exact (PacketAPI.spect_complex.mp hk).elim (· (hz k he)) (· (hz (-k) (by simpa)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped ContDiff
open Metric

omit [Freq] [PacketAPI] in
private theorem encodeCompact [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    ∃ (n : ℕ) (g : V n → E) (ι : E → V n),
      ContDiff ℝ ∞ g ∧ ∀ x ∈ K, ι x ∈ closedBall 0 (1/8) ∧ g (ι x) = x := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨r, hr⟩ := (hK.image e.continuous).isBounded.subset_closedBall 0
  let D := 8 * max r 1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨_, fun y => e.symm (D • y), fun x => D⁻¹ • e x, by fun_prop, fun x hx => ⟨?_,?_⟩⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hd.le,
      inv_mul_le_iff₀ hd]
    have h := hr (Set.mem_image_of_mem e hx)
    rw [mem_closedBall, dist_zero_right] at h
    exact (h.trans (le_max_left ..)).trans_eq (by unfold D; ring)
  · beta_reduce
    rw [smul_inv_smul₀ hd.ne', e.symm_apply_apply]

private theorem low_wrap {η : V n → ℝ}
    (hη : Cyl.Short η) (hd : ContDiff ℝ ∞ η) {g : V n → E} (hg : ContDiff ℝ ∞ g)
    {f : Hy (E → ℂ)} (hf : ∀ x : Hy E, AllJetAt subpow 1 f x) :
    Low 1 (Cyl.wrapFun (η • (f ∘ g))) := by
  refine PacketAPI.low ⟨1, .one, fun x => NiceAt.one_iff.mpr ?_⟩ .one (.of_forall (Cyl.tPer_wrapFun _))
  obtain ⟨k, hk⟩ := ev_exists.mp (.of_forall (Cyl.exists_wrap_grid x))
  have hx : Ev (grid k + x ∈ closedBall 0 (1/2)) :=
    hk.mono fun he => by rw [add_comm, he, mem_closedBall, dist_zero_right]; exact Cyl.norm_wrap x
  have ha : AllJetAt subpow 1 (η • (f ∘ g)) (grid k + x) := by
    have hj := (AllJetAt.of_compact (isCompact_closedBall ..) (fun _ _ => hd.contDiffAt) hx).smul
      ((AllJetAt.of_compact (isCompact_closedBall ..) (fun _ _ => hg.contDiffAt) hx).comp_left (hf _))
    simpa only [one_mul] using! hj
  refine (ha.comp_add_left (grid k)).congr ?_
  refine hx.mono fun hi => ?_
  rw [mem_closedBall, dist_zero_right, add_comm] at hi
  simpa only [add_comm (grid k)] using (hη.smul_left _).wrap_ev (hi.trans_lt (by norm_num))

/-- Sample from a family of smooth functions on a fixed compact set.
The sample size is subpower. -/
theorem sample_compact [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {f : Family (P → E → ℂ)} (hf : ∀ p : Family P, ∀ x : Hy E, AllJetAt subpow 1 (f p) x) :
    ∃ (I : Hy Type) (_ : ∀ [UIdx], Nonempty I) (_ : ∀ [UIdx], Fintype I)
      (a : Family (I → P)) (w : Family (P → I → ℝ)),
      ↑(Fintype.card I) ≲ₛ 1 ∧ Ev (∀ p i, ‖w p i‖ ≤ 2) ∧
      ∀ (p : Family P) (x : Hy E), Ev (x ∈ K) →
        Tiny ‖f p x - (∑ i, w p i • f (a i)) x‖ := by
  obtain ⟨n, g, ι, hg, hi⟩ := encodeCompact hK
  let η : ContDiffBump (0 : V n) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have hs : Cyl.Short η := by
    intro x hx
    change x ∈ Function.support η at hx
    rw [η.support_eq, mem_ball, dist_zero_right] at hx
    exact hx.le
  obtain ⟨I, ne, fi, a, w, hc, hw, he⟩ :=
    sample_low (f := fun p => Cyl.wrapFun (⇑η • (f p ∘ g)))
      (fun p => low_wrap hs η.contDiff hg (hf p))
  refine ⟨I, ne, fi, a, w, hc, hw, fun p x hx =>
    ((he p).norm_sub (ι x)).of_eq (hx.mono fun hz => ?_)⟩
  have hu := (hi x hz).1
  have h := η.one_of_mem_closedBall hu
  rw [mem_closedBall, dist_zero_right] at hu
  have lt : ‖ι x‖ < 1/2 := hu.trans_lt (by norm_num)
  have e (q) : Cyl.wrapFun (⇑η • (f q ∘ g)) (ι x) = f q x := by
    rw [Cyl.wrapFun_eq _ lt]
    change η (ι x) • f q (g (ι x)) = _
    rw [h, (hi x hz).2, one_smul]
  simp only [e, Finset.sum_apply, Pi.smul_apply]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
