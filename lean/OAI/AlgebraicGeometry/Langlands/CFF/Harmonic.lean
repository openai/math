module

public import OAI.AlgebraicGeometry.Langlands.CFF.View.Draw
public import OAI.NumberTheory.Langlands.BLine.HarmBasic
import OAI.AlgebraicGeometry.Langlands.Berk.BoxModel

/-! # Pulling log norms to harmonic germs -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

open NumberTheory.Langlands

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Affinoid K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

open BLine Study Polynomial

variable [IsAlgClosed K]

omit [CompleteSpace K] in
private theorem poly_log (x : BLine K) :
    ∀ f ∈ (aeval (R := K) (id : K → K)).range,
      (∀ᶠ z in x.cn, f z ≠ 0) → HarmAt x (fun z => Real.log ‖f z‖) := by
  rintro _ ⟨P, rfl⟩
  change (∀ᶠ z in x.cn, aeval id P z ≠ 0) → HarmAt x (fun z => Real.log ‖aeval id P z‖)
  induction P using Berk.split_induction with
  | const a =>
    rw [aeval_C]
    exact fun _ => harmAt_const (Real.log ‖a‖)
  | linear a =>
    rw [map_sub, aeval_X, aeval_C]
    intro h
    have ha : 0 < x a := by
      refine (x.nonneg _).lt_of_ne ?_
      intro h0
      rw [eq_pt_iff.mpr h0.symm, cn_pt] at h
      exact h.self_of_nhds (sub_self a)
    exact (harmAt_log_dist ha).congr
      (.of_forall fun z => congrArg Real.log (dist_eq_norm_sub z a))
  | mul _ _ hp hq =>
    rw [map_mul]
    simp only [Pi.mul_apply, mul_ne_zero_iff, eventually_and, norm_mul]
    rintro ⟨hp', hq'⟩
    refine ((hp hp').add (hq hq')).congr ?_
    filter_upwards [hp', hq'] with z h₁ h₂
    rw [Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂)]

omit [CompleteSpace K] in
private theorem approx_log (x : BLine K) {f : K → K}
    (h : ApproxAt (aeval id).range x.cn f)
    {ε : ℝ} (he : 0 < ε) (hl : ∀ᶠ z in x.cn, ε < ‖f z‖) :
    HarmAt x (fun z => Real.log ‖f z‖) := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨g, ⟨m, p, hp, q, hq, c, hc, eq⟩, hg⟩ := h ε he
  let n := ringExpChar K ^ m
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by unfold n ringExpChar; positivity)
  have heq : ∀ᶠ z in x.cn, p z ≠ 0 ∧ q z ≠ 0 ∧
      Real.log ‖p z‖ = n * Real.log ‖f z‖ + Real.log ‖q z‖ := by
    filter_upwards [hU, hl] with z hz hl
    obtain ⟨eq, hq⟩ := eq z hz
    have hqn := hc.trans_le hq
    have hge : ‖g z‖ = ‖f z‖ := by
      have hd := (hg z hz).trans_lt hl
      rw [dist_comm, dist_eq_norm_sub] at hd
      rw [← sub_add_cancel (g z) (f z),
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hd.ne, max_eq_right hd.le]
    have hf := he.trans hl
    rw [← norm_pos_iff, ← norm_pos_iff (a := q z), ← eq, Pi.pow_apply, norm_mul,
      norm_pow, hge]
    rw [Real.log_mul (by positivity) hqn.ne', Real.log_pow]
    exact ⟨by positivity, hqn, rfl⟩
  have hp' := poly_log x p hp (heq.mono (fun _ h => h.1))
  have hq' := poly_log x q hq (heq.mono (fun _ h => h.2.1))
  refine ((hp'.sub hq').const_mul (n : ℝ)⁻¹).congr ?_
  filter_upwards [heq] with z hz
  rw [hz.2.2, add_sub_cancel_right, inv_mul_cancel_left₀ hn]

local notation "G" => gauss (0 : K) 1

omit [CompleteSpace K] [Algebra k K] [IsAlgClosed K] in
theorem Fan.harm_wt (D : Fan K (Place k F)) (f : F) :
    HarmAt G (fun z => Real.log (D.wt f (pt z))) := by
  have h (w) : HarmAt G
      (fun z => Real.log ((D.r w (pt z) / D.r D.pole (pt z)) ^ w.ord f)) := by
    by_cases hw : w = D.pole
    · subst w
      simp only [div_self (D.r_pole_pos _).ne', one_zpow]
      exact harmAt_const _
    simp_rw [D.ratio hw, pt_apply, Real.log_zpow]
    exact (harmAt_log_dist (by simp)).const_mul _
  refine (HarmAt.sum (t := (principal k f).support) (fun w _ => h w)).congr ?_
  have ht : ∀ᶠ z in (G).cn, ∀ w ∈ (principal k f).support, 0 < D.r w (pt z) :=
    (eventually_all_finset _).mpr (fun w _ =>
      (((D.continuous_r w).tendsto _).comp (tendsto_pt_cn G)).eventually
        (lt_mem_nhds (by simp)))
  filter_upwards [ht] with z hz
  rw [D.wt_div, Real.log_prod]
  exact fun w hw => (zpow_pos (div_pos (hz w hw) (D.r_pole_pos _)) _).ne'

theorem View.harm_log {Γ : Frame K S A} (V : View Γ R)
    {x : BLine K} (hx : x ∈ interior V.c.box.set) {a} (ha : 0 < V.draw x a) :
    HarmAt x (fun z => Real.log ‖V.point z a‖) := by
  obtain ⟨ε, he, he'⟩ := exists_between ha
  have hl := (V.tendsto_val (interior_subset hx) a).eventually (lt_mem_nhds he')
  rw [V.cn_eq hx] at hl
  by_cases h : x = G
  · subst x
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp (V.m.dense a) ε he
    have heq : ∀ᶠ z in (G).cn, ‖V.point z b‖ = ‖V.point z a‖ := by
      filter_upwards [hl] with z hz
      have hs : ‖V.point z b - V.point z a‖ < ‖V.point z a‖ := by
        rw [← map_sub]
        apply (V.norm_point_le _ _).trans_lt
        rw [← dist_eq_norm_sub, dist_comm]
        exact hd.trans hz
      rw [← sub_add_cancel (V.point z b) (V.point z a),
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hs.ne, max_eq_right hs.le]
    have hn : b ≠ 0 := by
      intro hb
      obtain ⟨z, hz, hz'⟩ := (hl.and heq).exists
      have : 0 < ‖V.point z b‖ := hz' ▸ he.trans hz
      simp [hb] at this
    obtain ⟨d, f, hd, _, heq', _⟩ := V.reduce_center hb hn
    refine ((V.D.harm_wt f).sub (harmAt_const (Real.log ‖d‖))).congr ?_
    filter_upwards [heq, heq', hl] with z hz hw hz'
    rw [← hw, hz, Real.log_mul (norm_ne_zero_iff.mpr hd) (he.trans hz').ne',
      add_sub_cancel_left]
  obtain ⟨U, hU, w, hp⟩ := V.exists_patch h
  rw [V.cn_eq hx] at hU
  exact approx_log _ ⟨U, hU, V.approx_all (hp.approx_eval
    (show id ∈ (aeval (R := K) (id : K → K)).range from ⟨X, aeval_X _⟩)) a⟩ he hl

end OAI.AlgebraicGeometry.Langlands.CFF
