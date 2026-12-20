module

public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Frost
public import OAI.NumberTheory.BSD.RADCOM.C10.Rec.FreezeLaw
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation

import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Degree
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Spread
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.HMat.DetCalculus
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First variation for the freeze geometry

A template returned over a frost dock has a slope lower bound near
each parameter given by its own positive-direction derivatives. This
uses an exact translation to post-installation kernel ranks, which
have derivatives from first variation. The same derivative matrix
gives reached bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Stage.Frost
open Filter Topology
open scoped RealInnerProductSpace

variable {s : Kit} {Ω : Samples} {D C : Type} [Fintype D] {a : D → C}
    {S : Stage s Ω a} (f : S.Frost)

def L (Z) := (f.H Z)⁻¹.mat

/-- Rank multiplier upon exit, with normalization. -/
def m (Z) := (f.res Z).det ^ s.a / f.d.W.rk

variable [s.Law]

lemma m_pos {Z} (h : Z ∈ f.arc) : 0 < f.m Z :=
  div_pos (pow_pos (f.res_pos h).det_pos _) f.d.rk_W_pos

private lemma scale {Z} {x} {g}
    (h : Spread Ω f.J.r x g) :
    Spread Ω f.d.T.r (f.m Z * x) (fun ω => (f.res Z).det ^ s.a * g ω) := by

  have h' := h.const_mul ((f.res Z).det ^ s.a)
  refine ⟨h'.integrable, ?_⟩
  rw [← h'.eq]
  change _ * (f.J.r * f.d.W.rk) = _
  unfold m
  have := f.d.rk_W_pos
  field_simp

variable (U : S.Tpl)

lemma installed {V} (h : V ∈ f.J.dom) :
    f.J.ρ V (f.d.installed U) = S.ρ (f.t • 1) U := by
  refine congrArg S.avg (funext fun ω => ?_)
  rw [f.d.rk_installed U (f.J.cov_legal h ω), f.select_cov]

/-- Rank of the returned template. -/
def w (Z) := f.d.T.ρ Z (f.d.descend U)

lemma w_eq {Z} (h : Z ∈ f.arc) :
    f.w U Z = f.m Z * (S.ρ (f.t • 1) U - f.J.ρ (f.ψ Z) (f.d.ker U)) := by
  rw [← f.installed U (f.ψ_dom h)]
  refine Spread.congr f.d.T.r_pos (f.d.T.spread_ρ h.1 _)
    (f.scale ((f.J.spread_ρ (f.ψ_dom h) _).sub (f.J.spread_ρ (f.ψ_dom h) _))) ?_
  intro ω
  have hr : (f.d.R.res (f.d.G.cov Z ω)).PosDef := by rw [f.res_cov]; exact f.res_pos h
  change (f.d.descend U).rk (f.d.G.cov Z ω) = _
  rw [f.d.rk_descend U (f.d.G.cov_legal h.1 ω) hr, f.res_cov, f.cov_after h]


lemma w_target : f.w U (f.τ • 1) = S.ρ (f.t • 1) U := by
  refine f.d.extn.avg_eq (fun ω => ?_)
  change (f.d.descend U).rk (f.d.G.cov _ ω) = _
  rw [f.d.rk_descend_target U (f.d.G.cov_legal f.τ_mem.1 ω) (f.res_cov _ _),
    f.cov_after f.τ_mem, f.select_cov, f.d.extn_W]

/-- Auxiliary log-det coefficient. -/
def N (Z) := (s.a : ℝ) • (f.H Z)⁻¹

omit [s.Law] in
lemma M_eq {Z} (h : Z ∈ f.arc) (x : QCol D) :
    s.M (f.res Z)⁻¹ (f.c • x) = (f.N Z).quad x := by
  rw [f.inv_res h]
  unfold N Kit.M
  hmat [f.c_pos]

/-- The candidate derivative matrix of the returned template. -/
def Q (Z) (P : HMat D) :=
  -(f.m Z • (P.pull (f.L Z))) - f.w U Z • f.N Z

lemma bare_raw {Z} (h : Z ∈ f.arc) (x : QCol D) {r : ℝ} (hr : 0 ≤ r) :
    f.d.T.Bare Z (f.d.descend U) x
      (f.m Z * f.J.F (f.ψ Z) (f.L Z * x) (f.d.ker U) r r -
        (f.N Z).quad x * f.w U Z) := by
  intro b hb
  have hF := f.J.spread_F (f.ψ_dom h) (f.L Z * x) (f.d.ker U) hr hr
  have hρ := (f.d.T.spread_ρ h.1 (f.d.descend U)).const_mul ((f.N Z).quad x)
  have v := (f.scale (Z := Z) hF).sub hρ
  refine ⟨_, ?_, ?_, hb.trans_eq (v.congr f.d.T.r_pos
    (f.d.T.spread_avg v.integrable) (fun _ => rfl))⟩
  · exact (continuous_const.mul (f.J.continuous_F (f.ψ_dom h) _ _ hr hr)).sub
      (continuous_const.mul (f.d.T.continuous_rk h.1 _))
  intro ω
  have hp : (f.d.R.res (f.d.G.cov Z ω)).PosDef := by rw [f.res_cov]; exact f.res_pos h
  have h' := f.d.reached_descend (U := U) (z := f.d.G.B * x) (c := 0) (by
    rw [f.after_link h, f.select_B]
    exact .zero ..) hp hr
  rw [f.res_cov, f.cov_after h, f.after_link h, f.R_link, f.M_eq h, zero_add] at h'
  exact h'

lemma bare [s.CostLimit] {Z P} (h : Z ∈ f.arc)
    (hp : f.J.Slope (f.ψ Z) (f.d.ker U) P) (x) :
    f.d.T.Bare Z (f.d.descend U) x ((f.Q U Z P).quad x) := by
  intro b hb
  have v := (tendsto_const_nhds (x := f.m Z)).mul
    (f.J.tendsto_F (f.ψ_dom h) (f.L Z * x) (f.d.ker U))
  rw [hp.quad] at v
  have e : (f.Q U Z P).quad x =
      f.m Z * (-(P.quad (f.L Z * x))) - (f.N Z).quad x * f.w U Z := by
    unfold Q
    hmat
  rw [e] at hb
  obtain ⟨r,hr,hb'⟩ := ((eventually_ge_atTop 0).and
    ((v.sub_const _).eventually (lt_mem_nhds hb))).exists
  exact f.bare_raw U h x hr b hb'


section
omit [s.Law]

lemma deriv_H (Z Y) : HasDerivAt (fun r : ℝ => f.H (Z + r • Y)) (-Y) 0 := by
  simpa only [one_smul] using!
    ((((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add Z).const_sub (f.t • 1))

lemma deriv_ψ {Z} (h : Z ∈ f.arc) (Y) :
    HasDerivAt (fun r : ℝ => f.ψ (Z + r • Y)) (Y.push (f.L Z)) 0 := by
  have v := (f.deriv_H Z Y).hmat_inv (by simpa using (f.H_pos h).isUnit)
  rw [zero_smul, add_zero] at v
  unfold ψ
  apply HasDerivAt.sub_const
  convert! v using 1
  unfold L
  hmat

lemma deriv_m {Z} (h : Z ∈ f.arc) (Y) :
    HasDerivAt (fun r : ℝ => f.m (Z + r • Y))
      (-⟪f.N Z,Y⟫ * f.m Z) 0 := by
  have hr : HasDerivAt (fun r : ℝ => f.res (Z + r • Y)) ((f.c ^ 2) • -Y) 0 :=
    (f.deriv_H Z Y).const_smul (f.c ^ 2)
  have v := hr.hmat_det (by simpa using (f.res_pos h).isUnit)
  rw [zero_smul, add_zero, f.inv_res h] at v
  rw [show ⟪(f.c^2)⁻¹ • (f.H Z)⁻¹, (f.c^2) • -Y⟫ = -⟪(f.H Z)⁻¹,Y⟫ by
    rw [real_inner_smul_left, real_inner_smul_right, inner_neg_right]; qmat [f.c_pos]] at v

  have w := (v.pow s.a).mul_const f.d.W.rk⁻¹
  rw [zero_smul, add_zero] at w
  dsimp only [m, div_eq_mul_inv]
  convert! w using 1
  rw [N, real_inner_smul_left]
  cases s.a with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

end


open Asymptotics in
private lemma deriv_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x y : E} {T : Set E}
    (ht : T ∈ 𝓝 x) (hg : LocallyLipschitzOn T g)
    {p : ℝ → E} (hx : p 0 = x) (hp : HasDerivAt p y 0)
    {b} (hd : HasDerivWithinAt (fun r : ℝ => g (x + r • y)) b (Set.Ici 0) 0) :
    HasDerivWithinAt (fun r : ℝ => g (p r)) b (Set.Ici 0) 0 := by
  have ht' : 𝓝[T] x = 𝓝 x := nhdsWithin_eq_nhds.mpr ht
  obtain ⟨K,s,hs,hg⟩ := hg (mem_of_mem_nhds ht)
  rw [ht'] at hs
  have big : (fun r : ℝ => g (p r) - g (x + r • y)) =O[𝓝 0]
      (fun r => p r - p 0 - (r-0) • y) := by
    rw [isBigO_iff, hx]
    refine ⟨K, ?_⟩
    have h1 := hp.continuousAt.tendsto
    rw [hx] at h1
    have h2 : Tendsto (fun r : ℝ => x + r • y) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun r : ℝ => x + r • y) by fun_prop).tendsto 0
    filter_upwards [h1.eventually_mem hs, h2.eventually_mem hs] with r ha hb
    rw [sub_zero, sub_sub]
    exact hg.norm_sub_le ha hb
  rw [hasDerivWithinAt_iff_isLittleO]
  refine (((big.trans_isLittleO hp.isLittleO).mono nhdsWithin_le_nhds).add hd.isLittleO).congr_left ?_
  intro r
  rw [hx, zero_smul, add_zero]; abel

lemma deriv_w {Z P} (h : Z ∈ f.arc) (hp : f.J.Slope (f.ψ Z) (f.d.ker U) P)
    {Y} (hy : 0 ≤ Y) :
    HasDerivWithinAt (fun r : ℝ => f.w U (Z + r • Y))
      ⟪f.Q U Z P,Y⟫ (Set.Ici 0) 0 := by
  have dk := deriv_path (f.J.isOpen_dom.mem_nhds (f.ψ_dom h))
    (f.J.locallyLipschitzOn_ρ (f.d.ker U))
    (by rw [zero_smul, add_zero]) (f.deriv_ψ h Y)
    (hp.deriv (HMat.push_nonneg hy _))
  have v := (f.deriv_m h Y).hasDerivWithinAt.mul (dk.const_sub (S.ρ (f.t • 1) U))
  rw [zero_smul, add_zero] at v

  have he : ⟪f.Q U Z P,Y⟫ =
      -⟪f.N Z,Y⟫ * f.m Z * (S.ρ (f.t • 1) U - f.J.ρ (f.ψ Z) (f.d.ker U)) +
        f.m Z * -⟪P,Y.push (f.L Z)⟫ := by
    rw [Q, inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
      HMat.inner_pull, f.w_eq U h]
    ring
  rw [he]
  refine v.congr_of_eventuallyEq ?_ (f.w_eq U (by simpa using h))
  have ht : Tendsto (fun r : ℝ => Z + r • Y) (𝓝[Set.Ici 0] 0) (𝓝 Z) := by
    simpa using ((show Continuous (fun r : ℝ => Z + r • Y) by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ici 0))
  filter_upwards [ht.eventually (f.isOpen_arc.eventually_mem h)] with r hr
  exact f.w_eq U hr

lemma continuous_w {Z} (h : Z ∈ f.arc) : ContinuousAt (f.w U) Z :=
  f.d.T.continuousAt_ρ h.1 _

private lemma lsc_cov [s.CostLimit] (P : HMat D → HMat D)
    (hp : ∀ Z ∈ f.arc, f.J.Slope (f.ψ Z) (f.d.ker U) (P Z))
    {Z} (h : Z ∈ f.arc) (x : QCol D) :
    LowerSemicontinuousAt (fun V => ⟪f.Q U V (P V), x.cov⟫) Z := by
  intro r hr
  let g V := f.J.h (f.ψ V) (f.L V * x) (f.d.ker U)
  let k V := -((r + f.w U V * ⟪f.N V,x.cov⟫) / f.m V)
  have hi : ContinuousAt (fun V => (f.H V)⁻¹) Z :=
    (HMat.continuousAt_inv (f.H_pos h).isUnit).comp f.continuous_H.continuousAt
  have hg : UpperSemicontinuousAt g Z :=
    (f.J.upperSemicontinuousAt_h (f.d.ker U) (v := (f.ψ Z, f.L Z * x)) (f.ψ_dom h)).comp (g :=
      fun V => (f.ψ V, f.L V * x)) ((hi.sub continuousAt_const).prodMk
        ((HMat.continuous_mat.continuousAt.comp hi).qmat_mul continuousAt_const))
  have hm : Continuous f.m :=
    ((HMat.continuous_det.comp (show Continuous f.res from
      (continuous_const (y := f.c ^ 2)).smul f.continuous_H)).pow _).div_const _
  have hn : ContinuousAt f.N Z := by unfold N; fun_prop
  have hk : ContinuousAt k Z :=
    ((continuousAt_const.add ((f.continuous_w U h).mul
      (hn.inner continuousAt_const))).div hm.continuousAt (f.m_pos h).ne').neg
  have lt_neg_comm {x y : ℝ} : x < -y ↔ y < -x := by rw [← neg_lt_neg_iff, neg_neg]
  have iff {V} (hv : V ∈ f.arc) : r < ⟪f.Q U V (P V), x.cov⟫ ↔ g V < k V := by
    dsimp only [g,k]
    rw [Q, inner_sub_left, inner_neg_left, real_inner_smul_left,
      real_inner_smul_left, HMat.inner_cov, (hp V hv).quad,
      show ((P V).pull (f.L V)).quad x = (P V).quad (f.L V * x) by hmat,
      lt_neg_comm, div_lt_iff₀ (f.m_pos hv), lt_sub_iff_add_lt, neg_mul, mul_comm _ (f.m V)]
  obtain ⟨c,h1,h2⟩ := exists_between ((iff h).mp hr)
  filter_upwards [f.isOpen_arc.eventually_mem h, hg c h1, hk.eventually (lt_mem_nhds h2)]
    with V hv ha hb
  exact (iff hv).mpr (ha.trans hb)

private lemma lsc [s.CostLimit] (P : HMat D → HMat D)
    (hp : ∀ Z ∈ f.arc, f.J.Slope (f.ψ Z) (f.d.ker U) (P Z))
    {Z} (h : Z ∈ f.arc) {Y} (hy : 0 ≤ Y) :
    LowerSemicontinuousAt (fun V => ⟪f.Q U V (P V),Y⟫) Z := by
  obtain ⟨x,rfl⟩ := HMat.exists_sum_cov_fintype hy
  simp_rw [inner_sum]
  exact lowerSemicontinuousAt_sum (fun i _ => f.lsc_cov U P hp h (x i))


lemma Q_nonpos {Z P} (h : Z ∈ f.arc)
    (hp : f.J.Slope (f.ψ Z) (f.d.ker U) P) :
    f.Q U Z P ≤ 0 := by
  rw [← neg_nonneg, HMat.nonneg_iff]
  intro x
  rw [← HMat.inner_cov, inner_neg_left, neg_nonneg]
  have h' := (f.deriv_w U h hp (QMat.cov_nonneg x)).Ioi_of_Ici
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Set.Ioi 0 by simp)).mp h') ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_field, zero_smul, add_zero, sub_zero]
  refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) ht.le
  have le : Z ≤ Z + t • x.cov :=
    le_add_of_nonneg_right (smul_nonneg ht.le x.cov_nonneg)
  exact f.d.T.antitoneOn_ρ _ h.1 (f.d.T.mem_dom_of_le h.1 le) le

lemma fderiv_w {Z P} (h : Z ∈ f.arc)
    (hp : f.J.Slope (f.ψ Z) (f.d.ker U) P) (hd : DifferentiableAt ℝ (f.w U) Z)
    {Y} (hy : 0 ≤ Y) :
    fderiv ℝ (f.w U) Z Y = ⟪f.Q U Z P,Y⟫ := by
  have g : HasDerivAt (fun r : ℝ => Z + r • Y) Y 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add Z)
  have v : HasDerivAt (fun r : ℝ => f.w U (Z + r • Y)) (fderiv ℝ (f.w U) Z Y) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := f.w U) (l' := fderiv ℝ (f.w U) Z) 0 (by simpa using! hd.hasFDerivAt) g
  rw [← v.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
    (f.deriv_w U h hp hy).derivWithin (uniqueDiffWithinAt_Ici _)]

/-- Frozen templates have reached slope bounds all along the open arc. -/
theorem strong_deriv [s.FirstVar] :
    ∃ Q : HMat D → HMat D, ∀ Z ∈ f.arc,
      f.d.T.Strong Z (f.d.descend U) (Q Z) ∧
      ∀ Y, 0 ≤ Y →
        HasDerivWithinAt (fun r : ℝ => f.w U (Z + r • Y)) ⟪Q Z,Y⟫ (Set.Ici 0) 0 := by
  have hex (Z) (h : Z ∈ f.arc) : ∃ P, f.J.Slope (f.ψ Z) (f.d.ker U) P := by
    refine f.J.slope_ker (f.ψ_dom h) (f.d.installed U) ?_ f.d.split f.d.tint f.d.p_on.src
    filter_upwards [f.J.isOpen_dom.eventually_mem (f.ψ_dom h)] with V hv
    rw [f.installed U hv, f.installed U (f.ψ_dom h)]
  choose! P hp using hex
  refine ⟨fun V => f.Q U V (P V), fun Z h => ?_⟩
  refine ⟨⟨f.Q_nonpos U h (hp Z h), f.bare U h (hp Z h), ?_⟩,
    fun _ => f.deriv_w U h (hp Z h)⟩
  intro Y hy c hc
  filter_upwards [f.isOpen_arc.eventually_mem h, f.lsc U P hp h hy c hc] with V hv hV
  intro _ hd
  exact hV.trans_eq (f.fderiv_w U hv (hp V hv) hd hy).symm

end OAI.NumberTheory.BSD.RADCOM.C10.Stage.Frost
