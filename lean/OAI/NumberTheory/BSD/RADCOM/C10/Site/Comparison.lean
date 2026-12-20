module

public import OAI.NumberTheory.BSD.RADCOM.C10.Site.SmoothModel
import OAI.NumberTheory.BSD.RADCOM.HMat.Cone
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Reverse comparison

A ratio (section mass over goal) has all positive-direction right derivatives
bounded above by a small error, by finite-penalty estimates.
A corner, high in all directions, has special value close to 1 from criticality.
Propagate this to a lower bound in the bulk; an upper bound is easier.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Isle
open Filter Topology
open scoped RealInnerProductSpace

structure Dial where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 4
  n : ℕ

namespace Dial

variable (d : Dial)

def corner : Mat := d.η⁻¹ • 1

def weight (s : Kit) : ℝ := d.η ^ (2*s.a)

/-- Mass unit (before amplifications). -/
def factor (s : Kit) : ℝ := d.weight s * scale s.a

theorem rate (s : Kit) : 0 < d.weight s := pow_pos d.pos _

theorem factor_pos (s : Kit) : 0 < d.factor s :=
  mul_pos (d.rate s) (scale_pos _)

theorem le_one : d.η ≤ 1 := d.small.trans (by norm_num)

/-- Specifications used in reverse comparison. The mass is expressed in
units `factor`. No differentiability of germ is required. -/
structure Track (s : Kit) (m : Mat → ℝ) : Prop where
  regular : LocallyLipschitzOn (region Bool) m
  edge : m d.corner * d.weight s = volStart s d.n
  cap {S} : S ∈ region Bool → m S ≤ volCap s d.n S
  slope {S} : S ∈ region Bool →
    ∃ M : Mat, (∀ Y : Mat, 0 ≤ Y → HasDerivWithinAt (fun t : ℝ => m (S + t • Y))
        ⟪M, Y⟫ (Set.Ici 0) 0) ∧
      ∀ x : QCol Bool, M.quad x ≤ m S * (drift s.a S).quad x + volErr s d.n S x

theorem corner_ge : (4 : ℝ) • (1 : Mat) ≤ d.corner := by
  unfold corner
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  rw [← one_div, le_div_iff₀ d.pos]
  linarith [d.small]

theorem corner_base : base Bool ≤ d.corner :=
  le_trans (smul_le_smul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 4) zero_le_one) d.corner_ge

end Dial

def cube : Set Mat := Set.Icc (base Bool) ((4 : ℝ) • 1)

theorem le_test {C : Type} {A B : HMat C} (h : ∀ x, ‖x‖ = 1 → A.quad x ≤ B.quad x) :
    A ≤ B := by
  apply HMat.le_iff.mpr
  intro x
  by_cases hx : x = 0
  · simp [hx]
  have hx' := norm_pos_iff.mpr hx
  have t := h (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ hx'.ne'])
  rw [HMat.quad_smul, HMat.quad_smul] at t
  exact le_of_mul_le_mul_left t (by positivity)

private theorem step_mvt {f : ℝ → ℝ} {b : ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∃ v ≤ b,
      HasDerivWithinAt (fun u => f (t + u)) v (Set.Ici 0) 0) :
    f 1 ≤ f 0 + b := by
  let B (t : ℝ) := f 0 + b*t
  choose! v hv hd using h
  have hB : Continuous B := by unfold B; fun_prop
  have d t : HasDerivAt B b t := by
    simpa [B] using ((hasDerivAt_id' t).const_mul b).const_add (f 0)
  have df t (ht : t ∈ Set.Ico (0 : ℝ) 1) : HasDerivWithinAt f (v t) (Set.Ici t) t := by
    have hr : HasDerivWithinAt (fun u => f (t+u)) (v t) (Set.Ici 0) (t - t) :=
      by rw [sub_self]; exact hd t ht
    simpa [Function.comp_def] using hr.comp t (h := fun x => x - t) (s := Set.Ici t)
      ((hasDerivAt_id' t).sub_const t).hasDerivWithinAt (fun x hx => show 0 ≤ x - t from sub_nonneg.mpr hx)
  simpa [B] using image_le_of_deriv_right_le_deriv_boundary hf df
    (B' := fun _ => b) (by simp [B]) hB.continuousOn (fun t _ => (d t).hasDerivWithinAt)
    hv (Set.right_mem_Icc.mpr zero_le_one)

namespace Dial
variable {d : Dial} {s : Kit} {m : Mat → ℝ}

private theorem Track.step (h : d.Track s m) {T Y : Mat} {e : ℝ}
    (hT : T ∈ region Bool) (hY : 0 ≤ Y)
    (he : ∀ x, ‖x‖ = 1 → volErr s d.n T x ≤ e * goal s.a T) :
    ∃ v ≤ e * Y.tr, HasDerivWithinAt
      (fun u : ℝ => m (T + u • Y) / goal s.a (T + u • Y)) v (Set.Ici 0) 0 := by
  obtain ⟨M, hd, hm⟩ := h.slope hT
  have hl : M ≤ m T • drift s.a T + (e * goal s.a T) • 1 := by
    apply le_test
    intro x hx
    rw [HMat.add_quad, HMat.smul_quad, HMat.smul_quad, HMat.one_quad, hx, one_pow, mul_one]
    exact (hm x).trans (by gcongr; exact he x hx)
  have hu := HMat.inner_mono_left hY hl
  have ei : ⟪(1 : Mat), Y⟫ = Y.tr := by
    rw [HMat.inner_eq_tr, HMat.mat_one, QMat.one_mul]; rfl
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, ei] at hu
  have gp := goal_pos (region_pd hT) s.a
  have dl : HasDerivAt (fun t : ℝ => T + t • Y) Y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add T
  have dg := derivGoal s.a (by simpa using hT) dl
  refine ⟨_, ?_, (hd Y hY).div dg.hasDerivWithinAt (by simpa using gp.ne')⟩
  simp only [zero_smul, add_zero]
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu gp.le]

private theorem Track.fence (h : d.Track s m) {T : Mat} {e : ℝ} (he : 0 < e)
    (err : ∀ S ∈ Set.Icc (base Bool) d.corner, ∀ x,
      ‖x‖ = 1 → volErr s d.n S x ≤ e * goal s.a S)
    (hT : T ∈ cube) :
    m d.corner / goal s.a d.corner ≤ m T / goal s.a T + e * d.corner.tr := by
  let Y := d.corner - T
  let l (t : ℝ) := T + t • Y
  have hY : 0 ≤ Y := sub_nonneg.mpr (hT.2.trans d.corner_ge)
  have hl (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      l t ∈ Set.Icc (base Bool) d.corner := by
    refine ⟨hT.1.trans (le_add_of_nonneg_right (smul_nonneg ht.1 hY)), ?_⟩
    rw [show d.corner = T + (1 : ℝ) • Y by simp [Y]]
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_right ht.2 hY)
  have hr t (ht : t ∈ Set.Icc (0 : ℝ) 1) : l t ∈ region Bool := mem_region (hl _ ht).1
  have lc : Continuous l := by unfold l; fun_prop
  have hc : ContinuousOn (fun t => m (l t) / goal s.a (l t)) (Set.Icc 0 1) :=
    (h.regular.continuousOn.comp lc.continuousOn (fun _ => hr _)).div
      ((goal_cont _).comp lc).continuousOn (fun _ ht =>
        (goal_pos (region_pd (hr _ ht)) _).ne')
  rw [show d.corner = l 1 by simp [l, Y]]
  rw [show T = l 0 by simp [l]]
  apply step_mvt hc
  intro t ht
  have ts := Set.Ico_subset_Icc_self ht
  obtain ⟨v, hv, hd⟩ := h.step (hr _ ts) hY (err _ (hl _ ts))
  have hyy : Y ≤ l 1 := by
    simpa only [l, one_smul] using le_add_of_nonneg_left
      (a := Y) (region_pd (mem_region hT.1)).nonneg
  refine ⟨v, hv.trans (mul_le_mul_of_nonneg_left (HMat.tr_mono hyy) he.le), ?_⟩
  simpa only [l, add_smul, add_assoc] using hd

private theorem corner_goal :
    d.weight s * goal s.a d.corner = (1 + d.η • offset).det ^ s.a := by
  rw [show 1 + d.η • offset = d.η • (d.corner + offset) by
    rw [smul_add, corner, smul_smul, mul_inv_cancel₀ d.pos.ne', one_smul]]
  rw [HMat.det_smul, mul_pow, ← pow_mul, abs_of_pos d.pos,
    show Nat.card Bool = 2 by simp]
  rfl

/-- Relative value accuracy. -/
def Accurate (s : Kit) (δ : ℝ) (m : Mat → ℝ) : Prop :=
  ∀ T ∈ cube, |m T - goal s.a T| ≤ δ * goal s.a T

theorem exists_dial (s : Kit) [s.OfSky] {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ d : Dial, ∀ m, d.Track s m →
      Accurate s δ m ∧
      ∀ T ∈ cube, ∀ x, ‖x‖ = 1 → volErr s d.n T x ≤ δ * m T := by
  let g (η : ℝ) := (1 - δ/2) * (1 + η • offset).det ^ s.a
  have her : ∀ᶠ η in 𝓝[>] (0 : ℝ), g η < 1 := by
    have c : Continuous g := by unfold g; fun_prop
    refine eventually_nhdsWithin_of_eventually_nhds
      ((c.tendsto 0).eventually (eventually_lt_nhds ?_))
    unfold g; rw [zero_smul, add_zero, HMat.det_one, one_pow, mul_one]
    linarith
  obtain ⟨η, hη, hηpos, hηle⟩ := (her.and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)))).exists
  let dd (n) : Dial := ⟨η, hηpos, hηle, n⟩
  let R := (dd 0).corner
  have hp : 0 ≤ R.tr := HMat.tr_nonneg
    (region_pd (mem_region (dd 0).corner_base)).nonneg
  let e := δ/2 / (1 + R.tr)
  have he : 0 < e := by unfold e; positivity
  have heq : e * (1 + R.tr) = δ/2 := div_mul_cancel₀ _ (by positivity)
  have hele : e ≤ δ/2 := by nlinarith only [heq, he, hp]
  have pd : ∀ S ∈ Set.Icc (base Bool) R, S.PosDef :=
    fun _ h => region_pd (mem_region h.1)
  obtain ⟨n, hb, hc, herr⟩ := (((tendsto_start s).eventually (eventually_gt_nhds hη)).and
    ((eventually_cap s isCompact_Icc pd hδ).and
      (eventually_err s isCompact_Icc pd he))).exists
  refine ⟨dd n, fun m h => ?_⟩
  have edge : 1 - δ/2 ≤ m R / goal s.a R := by
    rw [le_div_iff₀ (goal_pos (region_pd (mem_region (dd 0).corner_base)) _)]
    refine le_of_mul_le_mul_right ?_ ((dd n).rate s)
    rw [mul_assoc, mul_comm (goal _ _)]
    change (1 - δ/2) * ((dd n).weight s * goal s.a (dd n).corner) ≤
      m (dd n).corner * (dd n).weight s
    rw [corner_goal, h.edge]
    exact hb.le
  have sub : cube ⊆ Set.Icc (base Bool) R := Set.Icc_subset_Icc le_rfl (dd 0).corner_ge
  have low T (ht : T ∈ cube) : (1 - δ) * goal s.a T ≤ m T := by
    rw [← le_div_iff₀ (goal_pos (pd _ (sub ht)) _)]
    have l : 1 - δ/2 ≤ m T / goal s.a T + e * R.tr :=
      edge.trans (h.fence he herr ht)
    linarith only [l, he, heq]
  constructor
  · intro T ht
    have high := (h.cap (mem_region ht.1)).trans (hc _ (sub ht))
    rw [abs_le]
    constructor <;> linarith only [high, low T ht]
  · intro T ht x hx
    refine (herr T (sub ht) x hx).trans ?_
    have ht' := goal_pos (pd _ (sub ht)) s.a
    have low' : goal s.a T / 2 ≤ m T := by
      nlinarith only [ht', low T ht, hδ']
    calc
      _ ≤ δ/2 * goal s.a T := by gcongr
      _ = δ * (goal s.a T / 2) := by ring
      _ ≤ _ := by gcongr

end Dial
end OAI.NumberTheory.BSD.RADCOM.C10.Isle
