module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.FiniteRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Prec


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Ban

variable [P.Saturated] {X : Ban 𝕜 P}

theorem approx_inter (hX : X.Finite) {I : Sort*} [Nonempty I] (F : I → X.obj.Part)
    (hd : Directed (· ≥ ·) F) (hf : ∀ i, ∃ k, F k - F k ≤ F i)
    (hc : ∀ i, X.gauge.Closed (F i)) {R ε : ℝ} {η : ℝ≥0∞}
    (hR : 0 < R) (hε : 0 < ε) (hη : 0 < η) :
    ∃ i, h (X.ball R ⊓ F i) ((⨅ j, F j) + X.ball ε) < η := by
  have ht : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  obtain ⟨s, ⟨hs, hs'⟩, hs''⟩ := ((eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε))).and (ht.eventually (gt_mem_nhds hη))).exists
  obtain ⟨i, hi⟩ := hX.isLC.prec_inter F hd hf hR hs
  simp only [fun i => (hc i).cl_eq] at hi
  refine ⟨i, ?_⟩
  rw [inf_comm]
  exact lt_of_le_of_lt ((h_anti_right _ (add_le_add le_rfl
    (X.gauge.ball_mono (show s < ε from hs').le))).trans hi.le) hs''

theorem approx (hX : X.Finite) {I : Type*} {Y : I → Ban 𝕜 P} (f : ∀ i, X ⟶ Y i)
    {R ε : ℝ} {η : ℝ≥0∞} (hR : 0 < R) (hε : 0 < ε) (hη : 0 < η) :
    ∃ J : Finset I, ∃ δ > 0,
      h (X.ball R ⊓ (⨅ i ∈ J, ((Y i).ball δ).preimage (f i).hom))
        ((⨅ i, ker (f i)).part + X.ball ε) < η := by
  classical
  let T := Finset I × {r : ℝ // 0 < r}
  have : Nonempty T := ⟨(∅, ⟨1, zero_lt_one⟩)⟩
  let F (j : T) := ⨅ i ∈ j.1, ((Y i).ball j.2).preimage (f i).hom
  have bound (j : T) (i) (hi : i ∈ j.1) :
      F j ≤ ((Y i).ball j.2).preimage (f i).hom := iInf₂_le i hi
  have mono (j k : T) (sub : j.1 ⊆ k.1) (le : (k.2 : ℝ) ≤ j.2) : F k ≤ F j :=
    le_iInf₂ fun i hi => (bound k i (sub hi)).trans
      (Part.preimage_mono _ ((Y i).gauge.ball_mono le))
  have hd : Directed (· ≥ ·) F := fun j k =>
    ⟨(j.1 ∪ k.1, ⟨min (j.2 : ℝ) k.2, lt_min j.2.2 k.2.2⟩),
     mono _ _ Finset.subset_union_left (min_le_left ..),
     mono _ _ Finset.subset_union_right (min_le_right ..)⟩
  have hf (j) : ∃ k, F k - F k ≤ F j := by
    have hs := half_pos j.2.2
    let k : T := (j.1, ⟨_, hs⟩)
    refine ⟨k, le_iInf₂ fun i hi => Part.sub_le_iff.mpr ?_⟩
    intro U x y hx hy
    rw [Part.preimage_apply, PreAb.Hom.app_sub]
    simpa using (Y i).gauge.sub_mem hs.le hs.le (bound k i hi hx) (bound k i hi hy)
  obtain ⟨j, hj⟩ := approx_inter hX F hd hf
    (fun _ => .iInf fun i => .iInf fun _ =>
      ((Y i).gauge.closed_ball _).preimage (continuous (f i).hom)) hR hε hη
  refine ⟨j.1, j.2, j.2.2, lt_of_le_of_lt (h_anti_right _ (add_le_add ?_ le_rfl)) hj⟩
  rw [Space.part_iInf]
  refine le_iInf fun i => ?_
  rw [part_ker, ← (Y i).gauge.sep]
  simp only [Part.preimage_iInf]
  refine le_iInf₂ fun t ht => ?_
  exact iInf_le_of_le ({i}, ⟨t,ht⟩) (bound _ _ (Finset.mem_singleton_self i))

theorem approx_seq (hX : X.Finite) {Y : ℕ → Ban 𝕜 P} (f : ∀ n, X ⟶ Y n)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => h
      (X.ball R ⊓ (⨅ i ∈ Finset.range n, ((Y i).ball (n:ℝ)⁻¹).preimage (f i).hom))
      ((⨅ i, ker (f i)).part + X.ball ε)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => absurd h not_lt_bot, fun η hη => ?_⟩
  obtain ⟨J, δ, hδ, h⟩ := approx hX f hR hε hη
  filter_upwards [eventually_gt_atTop (J.sup id),
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop.eventually (ge_mem_nhds hδ)]
    with n hn hn'
  refine lt_of_le_of_lt (h_mono_left (inf_le_inf le_rfl ?_) _) h
  refine le_iInf₂ fun i hi => iInf₂_le_of_le i (Finset.mem_range.mpr ((Finset.le_sup
    (f := id) hi).trans_lt hn)) ?_
  exact Part.preimage_mono _ ((Y i).gauge.ball_mono hn')

variable {Y : Ban 𝕜 P}

theorem approx_one (hX : X.Finite) (f : X ⟶ Y)
    {R ε : ℝ} {η : ℝ≥0∞} (hR : 0 < R) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, h (X.ball R ⊓ (Y.ball δ).preimage f.hom)
      ((ker f).part + X.ball ε) < η := by
  obtain ⟨J, δ, hδ, h⟩ := approx hX (fun _ : Unit => f) hR hε hη
  rw [iInf_const] at h
  exact ⟨δ, hδ, lt_of_le_of_lt
    (h_mono_left (inf_le_inf le_rfl (le_iInf₂ fun _ _ => le_rfl)) _) h⟩

open Real

omit [P.Saturated] in
theorem preimage_scalar_exp (X : Ban 𝕜 P) (r c : ℝ) :
    (X.ball (exp r)).preimage (X.scalar (exp c)) = X.ball (exp (r-c)) := by
  have he : ‖(exp c : 𝕜)‖ = exp c := by rw [RCLike.norm_ofReal, abs_of_pos (exp_pos _)]
  have : IsIso (X.scalar (exp c)) :=
    X.scalar.isIso (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (he.symm ▸ exp_pos _)))
  have h := X.gauge.image_ball_scalar (exp c) (exp (r-c))
  rw [he, ← exp_add, add_sub_cancel] at h
  change (X.ball _).image (X.scalar _) = X.ball _ at h
  rw [← h, Part.preimage_image_of_mono]

omit [P.Saturated] in
private theorem approx_iter (f : X ⟶ Y) {η : ℝ≥0∞} {c : ℝ}
    (hc : h (X.ball 1 ⊓ (Y.ball (exp c)).preimage f.hom)
      (X.ball (exp (-1))) ≤ η) (n : ℕ) :
    h (X.ball 1 ⊓ (Y.ball (exp (c-n))).preimage f.hom)
      (X.ball (exp (-(n:ℝ)))) ≤ n * η := by
  induction n with
  | zero =>
    simp [h_eq_zero]
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul, add_comm _ η]
    refine (h_triangle_inf _ (X.ball (exp (-1))) _).trans (add_le_add ?_ ?_)
    · refine (h_mono_left (inf_le_inf le_rfl (Part.preimage_mono _
        (Y.gauge.ball_mono (exp_le_exp.mpr ?_)))) _).trans hc
      linarith
    · have hp := (h_preimage_le (X.ball (exp 0) ⊓ (Y.ball (exp (c-n))).preimage f.hom)
        (X.ball (exp (-(n:ℝ)))) (X.scalar (exp 1))).trans (by simpa only [exp_zero] using ih)
      rw [Part.preimage_inf, ← Part.preimage_comp, f.comm, Part.preimage_comp,
          preimage_scalar_exp, preimage_scalar_exp, preimage_scalar_exp, zero_sub,
          sub_sub, show -(n:ℝ) - 1 = -(n + 1:ℝ) by ring] at hp
      exact (h_mono_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)) _).trans hp

theorem rank_le_rk_of_mono (hX : X.Finite) (f : X ⟶ Y) [Mono f] :
    X.rank ≤ rk f := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨δ, hδ, hδ'⟩ := approx_one hX f zero_lt_one (exp_pos (-1))
    (ENNReal.coe_pos.mpr hη)
  have hh : h (X.ball 1 ⊓ (Y.ball (exp (log δ))).preimage f.hom)
      (X.ball (exp (-1))) ≤ η := by
    simpa [ker_eq_bot_of_mono, exp_log hδ] using hδ'.le
  apply ge_of_tendsto (((ocost_limit_shift f (log δ)).comp
    tendsto_natCast_atTop_atTop).add tendsto_const_nhds)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have lower := X.h_ball_lower zero_lt_one (exp_pos (-(n:ℝ)))
  rw [one_div, log_inv, log_exp, neg_neg, ENNReal.ofReal_natCast] at lower
  rw [Function.comp_apply, ENNReal.ofReal_natCast, ocost_preimage]
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by positivity
  have hn1 : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_left hn0 hn1, add_mul, ENNReal.div_mul_cancel hn0 hn1,
    mul_comm (η:ℝ≥0∞) (n:ℝ≥0∞)]
  exact lower.trans ((h_triangle_inf _ _ _).trans (add_le_add le_rfl (approx_iter f hh n)))

end Ban
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
