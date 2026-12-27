module
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Bounded functional representatives

Elementary transference, in a convenient form. Given an additive subgroup
with a lower separation bound r modulo a subspace, a linear functional
vanishing on that subspace can be matched mod 2 (on the subgroup) by
one of norm O(1/r), also vanishing there. For the induction, allow more
generally a functional already zero mod 2 on the intersection.
No attempt to optimize constants; classical existence only.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Submodule Module

namespace Twang

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev evenL := AddSubgroup.zmultiples (2 : ℝ)

private theorem pluck (K : Submodule ℝ E) (x : E) {r : ℝ} (hr : 0 < r)
    (hx : r ≤ ‖K.mkQL x‖) (a : ℝ) :
    ∃ g : E →L[ℝ] ℝ, a - g x ∈ evenL ∧ ‖g‖ * r ≤ 1 ∧ (∀ y ∈ K, g y = 0) := by
  have hp := hr.trans_le hx
  obtain ⟨f,hf,hfx⟩ := exists_dual_vector ℝ (K.mkQL x) hp.ne'
  have fx : f (K.mkQL x) = ‖K.mkQL x‖ := hfx
  let t := 2 * (a / 2 - round (a / 2))
  refine ⟨(t / ‖K.mkQL x‖) • f.comp K.mkQL, ?_, ?_, ?_⟩
  · rw [smul_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, fx, div_mul_cancel₀ _ hp.ne']
    exact AddSubgroup.mem_zmultiples_iff.mpr
      ⟨round (a / 2), by rw [zsmul_eq_mul]; dsimp [t]; ring⟩
  · have q : ‖K.mkQL‖ ≤ 1 :=
      K.mkQL.opNorm_le_bound zero_le_one fun _ ↦ by
        rw [one_mul]
        exact Submodule.Quotient.norm_mk_le K _
    rw [norm_smul, norm_div, Real.norm_of_nonneg hp.le]
    have le : ‖f.comp K.mkQL‖ ≤ 1 :=
      (f.opNorm_comp_le _).trans (by rwa [hf, one_mul])
    rw [mul_right_comm]
    refine le.trans' (mul_le_of_le_one_left (norm_nonneg _) ?_)
    refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
    rw [div_mul_cancel₀ _ hp.ne']
    dsimp [t]
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith only [abs_sub_round (a / 2)]
  · intro y hy
    have h : K.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [smul_apply, ContinuousLinearMap.comp_apply, h, map_zero, smul_zero]

/-- Get a point within factor <3/2 of the inf. -/
public theorem near (S : Set ℝ) (h : S.Nonempty) {r : ℝ} (hr : 0 < r) (l : ∀ a ∈ S, r ≤ a) :
    ∃ s ≥ r, (∀ a ∈ S, s ≤ a) ∧ ∃ a ∈ S, a < 3/2 * s := by
  have hs := le_csInf h l
  exact ⟨_,hs,fun _ ↦ csInf_le ⟨r,l⟩,exists_lt_of_csInf_lt h (by linarith)⟩

private def Clear (D : AddSubgroup E) (K : Submodule ℝ E) (r : ℝ) (f : E →L[ℝ] ℝ) : Prop :=
  ∀ y ∈ D, ∀ z ∈ K, ‖y-z‖ < r → y ∈ K ∧ f y ∈ evenL

private theorem split (D : AddSubgroup E) (K : Submodule ℝ E) (h : ∃ x ∈ D, x ∉ K)
    {r : ℝ} (hr : 0 < r) {f : E →L[ℝ] ℝ} (c : Clear D K r f) :
    ∃ L > K, ∃ g : E →L[ℝ] ℝ, ‖g‖ * r ≤ 1 ∧ (∀ y ∈ K, g y = 0) ∧
      Clear D L (r/4) (f-g) := by
  let S := {a | ∃ y ∈ D, y ∉ K ∧ ∃ z ∈ K, a = ‖y-z‖}
  have sn : S.Nonempty := by
    obtain ⟨x,hx,hk⟩ := h
    exact ⟨_, x,hx,hk,0,K.zero_mem,rfl⟩
  have l : ∀ a ∈ S, r ≤ a := by
    rintro _ ⟨y,hy,hn,z,hz,rfl⟩
    exact le_of_not_gt (fun lt ↦ hn (c y hy z hz lt).1)
  obtain ⟨s,hs,bound,_,⟨x,hx,hn,z,hz,rfl⟩,short⟩ := near S sn hr l
  have hq : r ≤ ‖K.mkQL x‖ := by
    by_contra! small
    obtain ⟨y,hy,b⟩ := Submodule.Quotient.norm_mk_lt (K.mkQL x) (sub_pos.mpr small)
    have hdiff : x - y ∈ K := by
      apply (Submodule.Quotient.mk_eq_zero K).mp
      change K.mkQL (x-y) = _
      rw [map_sub, show K.mkQL y = _ from hy, sub_self]
    exact hn (c x hx _ hdiff (by rw [sub_sub_cancel]; linarith)).1
  obtain ⟨g,even,b,van⟩ := pluck K x hr hq (f x)
  let L := K ⊔ ℝ ∙ x
  have xl : x ∈ L := mem_sup_right (mem_span_singleton_self _)
  refine ⟨L, lt_of_le_not_ge le_sup_left (fun ge ↦ hn (ge xl)), g,b,van, ?_⟩
  intro y hy w hw small
  obtain ⟨v,hv,t,ht,rfl⟩ := mem_sup.mp hw
  obtain ⟨a,rfl⟩ := mem_span_singleton.mp ht
  let n := round a
  let d := a - n
  let u := y - n • x
  have hu : u ∈ D := D.sub_mem hy (D.zsmul_mem hx n)
  have uk : u ∈ K := by
    by_contra no
    refine (bound _ ⟨u,hu,no,_,K.add_mem hv (K.smul_mem d hz),rfl⟩).not_gt ?_
    rw [show u - (v + d • z) = (y - (v + a • x)) + d • (x - z) by
          dsimp [u,d]
          rw [smul_sub, sub_smul _ _ x, Int.cast_smul_eq_zsmul]
          abel]
    refine (norm_add_le ..).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_right (show |d| ≤ _ from abs_sub_round a) (norm_nonneg (x-z))
    linarith
  have eu := (c u hu u uk (by simpa)).2
  rw [show y = u + n • x from (sub_add_cancel ..).symm]
  refine ⟨L.add_mem (mem_sup_left uk) (L.toAddSubgroup.zsmul_mem xl n), ?_⟩
  rw [map_add, map_zsmul, sub_apply, van u uk, sub_zero]
  exact evenL.add_mem eu (evenL.zsmul_mem even _)

variable [FiniteDimensional ℝ E]

private theorem next (D : AddSubgroup E) (K : Submodule ℝ E)
    {r : ℝ} (hr : 0 < r) {f : E →L[ℝ] ℝ} (c : Clear D K r f)
    (n : ℕ) (bound : finrank ℝ E ≤ finrank ℝ K + n) :
    ∃ g : E →L[ℝ] ℝ, ‖g‖ * r ≤ 5 ^ n ∧ (∀ y ∈ K, g y = 0) ∧
      ∀ y ∈ D, f y - g y ∈ evenL := by
  induction n using Nat.strong_induction_on generalizing K r f with
  | h n ih =>
    by_cases ex : ∃ x ∈ D, x ∉ K
    · obtain ⟨L,hL,g,b,vg,cl⟩ := split D K ex hr c
      have := finrank_lt_finrank_of_lt hL
      have := Submodule.finrank_le L
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨h,b',vh,e⟩ := ih m (Nat.lt_succ_self _) L (by positivity) cl (by omega)
      refine ⟨g + h, ?_, fun y hy ↦ by simp [vg y hy, vh y (hL.le hy)], fun y hy ↦ ?_⟩
      · refine (mul_le_mul_of_nonneg_right (norm_add_le ..) hr.le).trans ?_
        rw [pow_succ]
        linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := m)]
      · rw [add_apply, ← sub_sub]
        exact e y hy
    · push Not at ex
      refine ⟨0, by simp, fun _ _ ↦ rfl, fun y hy ↦ ?_⟩
      simpa using (c y hy y (ex y hy) (by simpa)).2

public theorem match_mod_two (D : AddSubgroup E) (K : Submodule ℝ E)
    (incl : K.toAddSubgroup ≤ D)
    {r : ℝ} (hr : 0 < r) (sep : ∀ y ∈ D, y ∉ K → r ≤ ‖y‖)
    (f : E →L[ℝ] ℝ) (van : ∀ y ∈ K, f y = 0) :
    ∃ g : E →L[ℝ] ℝ, ‖g‖ * r ≤ 5 ^ (finrank ℝ E) ∧ (∀ y ∈ K, g y = 0) ∧
      ∀ y ∈ D, ∃ k : ℤ, g y = f y + 2 * k := by
  have c : Clear D K r f := by
    intro y hy z hz small
    have m : y-z ∈ K := by
      by_contra no
      exact (sep _ (D.sub_mem hy (incl hz)) no).not_gt small
    have yk : y ∈ K := by simpa using K.add_mem m hz
    exact ⟨yk, van y yk ▸ evenL.zero_mem⟩
  obtain ⟨g,b,v,e⟩ := next D K hr c (finrank ℝ E) (by omega)
  refine ⟨g,b,v,fun y hy ↦ ?_⟩
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (e y hy)
  rw [zsmul_eq_mul] at hk
  exact ⟨-k, by push_cast; linarith⟩

end Twang

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
