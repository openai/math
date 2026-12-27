module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Forms
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# An archimedean leading-coefficient estimate

If a holomorphic function with q-expansion obeys the weight-w law
at a single unipotent, get an exponential gain in a bound for
the leading coefficient. We use the law near the boundary point
to get a sharper estimate on the circle than an a priori one,
and harvest that improvement using a Poisson kernel and the
maximum principle. No uniformization of any modular curve needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace GK
open Real Auto GF UpperHalfPlane Function.Periodic Filter Topology
open scoped MatrixGroups LaurentSeries

def scale (N : ℕ) := N ^ 6

def depth (M : ℕ) (z : ℍ) := 2 * π * z.im / (M : ℝ)

def shear (a : ℤ) : SL(2,ℤ) :=
  ⟨!![1, 0; -a, 1], by simp⟩

lemma shear_add (a b : ℤ) : shear (a+b) = shear a * shear b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two]
  ring

structure Law (N w : ℕ) (f : Mer) : Prop where
  hol : f.Hol
  eqn : Mer.slash (GQ.int (shear N)) f = den (shear N) ^ w * f

variable {M N w d : ℕ} {f : Mer} {F : ℂ⸨X⸩}

lemma Law.eval (h : Law N w f) (z : ℍ) :
    f (shear N • z) = den (shear N) z ^ w * f z := by
  have ha := Mer.Reg.of_ne (den_nz (shear N) z)
  rw [← Mer.slash_int, h.eqn, (ha.pow w).mul_apply (h.hol z), ha.pow_apply]

private lemma depth_shear (z : ℍ) :
    depth M (shear N • z) = depth M z / ‖den (shear N) z‖ ^ 2 := by
  change _ * ((shear N).mapGL ℝ • z).im / _ = _
  rw [im_smul_eq_div_normSq, depth, den_eq]
  simp [Complex.normSq_eq_norm_sq]
  ring

lemma norm_qp (z : ℍ) : ‖qp M z‖ = exp (-depth M z) := by
  rw [qp, norm_qParam, coe_im, depth]
  congr 1
  ring

private lemma qp_onto (h : 0 < M) {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1) :
    ∃ z : ℍ, qp M z = a := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast h
  refine ⟨⟨invQParam (M : ℝ) a, ?_⟩, qParam_right_inv hm.ne' ha⟩
  rw [im_invQParam]
  exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity))
    (Real.log_neg (norm_pos_iff.mpr ha) ha')

private lemma factor (hq : f.HasQ M F) (hf : f.Hol) (hd : F.order = d) :
    ∃ g : ℂ → ℂ, g 0 = F.leadingCoeff ∧
      (∀ a, ‖a‖ < 1 → DifferentiableAt ℂ g a) ∧
      ∀ z : ℍ, g (qp M z) = f z / (qp M z)^d := by
  let I := comap Complex.im atTop
  have hm : 0 < (M : ℝ) := by exact_mod_cast hq.pos
  let u (z : ℂ) := (f ∘ ofComplex) z / (qp M z)^d
  have eq (z : ℍ) : u z = f z / (qp M z)^d := by unfold u; rw [comp_ofComplex]
  have per : Function.Periodic u (↑(M : ℝ)) := by
    rw [Complex.ofReal_natCast]
    intro z
    unfold u
    rw [hq.period.periodic z,qp_add,qp_self hq.pos,mul_one]
  have di (z : ℍ) : DifferentiableAt ℂ u z :=
    (AnalyticAt.differentiableAt (hf z)).div ((differentiable_qParam _).pow _)
      (pow_ne_zero _ (qp_ne _))
  have i : ∀ᶠ z in I, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop _)
  have ten : Tendsto u I (𝓝 F.leadingCoeff) := by
    refine (hq.tendsto.comp tendsto_comap_im_ofComplex).congr' ?_
    filter_upwards [i] with z hz
    simp [hd,u,ofComplex_apply_of_im_pos hz]
  have dif : ∀ᶠ z in I, DifferentiableAt ℂ u z :=
    i.mono fun z hz => di ⟨z,hz⟩
  have b : BoundedAtFilter I u := by
    obtain ⟨c,hc⟩ := ten.norm.isBoundedUnder_le
    change ∀ᶠ z in I, ‖u z‖ ≤ c at hc
    exact Asymptotics.isBigO_iff.mpr ⟨c, by simpa⟩
  refine ⟨cuspFunction M u, ?_, ?_, fun z => (eq_cuspFunction hm.ne' per _).trans (eq _)⟩
  · simpa [Function.Periodic.cuspFunction] using (ten.comp (invQParam_tendsto hm)).limUnder_eq
  · intro a ha
    rcases eq_or_ne a 0 with rfl|h
    · exact differentiableAt_cuspFunction_zero hm per dif b
    obtain ⟨z,rfl⟩ := qp_onto hq.pos h ha
    exact differentiableAt_cuspFunction hm.ne' per (di _)

open Metric in
private lemma boundary {g : ℂ → ℂ} (hg : ∀ a, ‖a‖ < 1 → DifferentiableAt ℂ g a)
    {s C : ℝ} (hs : 0 < s) (hb : ∀ a, ‖a‖ = exp (-s) → ‖g a‖ ≤ C)
    (a : ℂ) (ha : ‖a‖ ≤ exp (-s)) : ‖g a‖ ≤ C := by
  have di : DifferentiableOn ℂ g (closedBall 0 (exp (-s))) := by
    intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    exact (hg x (hx.trans_lt (by simpa))).differentiableWithinAt
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (di.diffContOnCl_ball le_rfl)
  · simpa [frontier_ball _ (exp_pos _).ne']
  · simpa [closure_ball _ (exp_pos _).ne']

private def pk (v : ℂ) := (1+v)/(1-v)

private lemma pk_eq (v : ℂ) : (pk v).re = (1 - ‖v‖^2)/‖1-v‖^2 := by
  simp only [pk, Complex.div_re, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply]
  ring

private def center (M N : ℕ) := qp M (↑(N:ℝ)⁻¹)

private lemma center_norm : ‖center M N‖ = 1 := by
  simp [center, qp, norm_qParam]

private lemma waypoint (hm : 0 < (M : ℝ)) (hn : 0 < (N : ℝ))
    {v : ℂ} (hv : v ≠ 0) (h : ‖v‖ < 1) :
    ∃ z : ℍ, qp M z = v * center M N ∧
      ‖den (shear N) z‖ = N * (M / (2 * π)) * ‖Complex.log v‖ := by
  have hi : 0 < (invQParam M v + ((N:ℝ)⁻¹ : ℝ) : ℂ).im := by
    rw [Complex.add_im, Complex.ofReal_im, add_zero, im_invQParam]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity))
      (Real.log_neg (norm_pos_iff.mpr hv) h)
  refine ⟨⟨_,hi⟩, ?_, ?_⟩
  · rw [coe_mk,qp_add, qp, qParam_right_inv hm.ne' hv]
    simp [center]
  · rw [den_apply, coe_mk]
    have hn' : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [shear, mul_add, hn']
    simp [invQParam, abs_of_pos Real.pi_pos, mul_assoc]

private lemma shadow (hm : 1 ≤ (M : ℝ)) (hmn : (M:ℝ) ≤ N) (hn : 10 ≤ (N:ℝ))
    {s : ℝ} (es : s = (scale N : ℝ)⁻¹) {a : ℂ} (ha : ‖a‖ = exp (-s))
    (hp : 1/2 < (pk (a / center M N)).re) :
    ∃ z : ℍ, qp M z = a ∧ s ≤ ‖den (shear N) z‖ ∧
      4*s * (pk (a / center M N)).re ≤ depth M (shear N • z) := by
  rw [scale, Nat.cast_pow] at es
  have np : 0 < (N : ℝ) := by linarith
  have hs : 0 < s := by rw [es]; positivity
  let v := a / center M N
  let P := (pk v).re
  change 1/2 < P at hp
  have p : 0 < P := by linarith
  have ev : ‖v‖ = exp (-s) := by rw [norm_div, center_norm, div_one, ha]
  have hv : v ≠ 0 := norm_pos_iff.mp (ev ▸ exp_pos _)
  have h : ‖v‖ < 1 := by rw [ev]; simpa
  obtain ⟨z, hz, he⟩ := waypoint (by linarith : 0 < (M : ℝ)) np hv h
  rw [show v = _ from rfl, div_mul_cancel₀ _ (by rw [← norm_ne_zero_iff, center_norm]; simp)] at hz
  refine ⟨z,hz,?_,?_⟩

  · rw [he]
    have l := @Complex.abs_re_le_norm (Complex.log v)
    rw [Complex.log_re,ev,Real.log_exp,abs_neg, abs_of_pos hs] at l
    refine l.trans (le_mul_of_one_le_left (norm_nonneg _) ?_)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_le_four]
  have ez : depth M z = s := by
    have := norm_qp (M := M) z
    rwa [hz,ha,eq_comm,exp_eq_exp,neg_inj] at this
  let r := ‖1-v‖
  have rp : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro e; rw [← e,norm_one] at h; exact h.false))
  have pk : P * r^2 ≤ 2*s := by
    rw [show P = (1-‖v‖^2)/r^2 from pk_eq v, div_mul_cancel₀ _ (by positivity),
      ev, ← Real.exp_nat_mul]
    rw [Nat.cast_ofNat]
    linarith only [Real.add_one_le_exp (2 * -s)]
  have rh : r ≤ 1 / 2 := by
    have l : s ≤ 1/16 := by
      rw [es, inv_eq_one_div]
      gcongr
      exact (show (16:ℝ) ≤ 10^6 by norm_num).trans (by gcongr)
    nlinarith
  have lv : ‖Complex.log v‖ ≤ 2*r := by
    have : ‖v-1‖ = r := norm_sub_rev _ _
    have l := Complex.norm_log_one_add_half_le_self (this.trans_le rh)
    rw [add_sub_cancel, this] at l
    linarith
  have m : (M:ℝ)/(2*π) ≤ N := by
    apply le_trans _ hmn
    exact div_le_self (by linarith) (by linarith [Real.two_le_pi])
  rw [depth_shear, ez, le_div_iff₀ (pow_pos (norm_pos_iff.mpr (den_nz _ _)) _)]
  rw [he]
  change 4*s * P * _ ≤ s
  calc
    _ ≤ 4*s * P * ((N:ℝ)*N * (2*r))^2 := by gcongr
    _ = s * (16 * (N:ℝ)^4 * (P * r^2)) := by ring
    _ ≤ s * (16 * (N:ℝ)^4 * (2*s)) := by gcongr
    _ ≤ s := by
      apply mul_le_of_le_one_right hs.le
      rw [es]
      field_simp
      nlinarith only [hn]

/-- The archimedean gain. -/
lemma leading_bound (hq : f.HasQ M F) (h : Law N w f)
    (hmn : M ≤ N) (hn : 10 ≤ N)
    {s : ℝ} (es : s = (scale N : ℝ)⁻¹) (hd : F.order = d)
    {B : ℝ} (hb : ∀ z : ℍ, depth M z = s → ‖f z‖ ≤ exp B) :
    ‖F.leadingCoeff‖ ≤ exp (B + w * (scale N : ℝ) - d*s) := by
  have hm := hq.pos
  have hs : 0 < s := by rw [es, scale]; positivity
  obtain ⟨g,g0,dg,ge⟩ := factor hq h.hol hd
  have gn (z : ℍ) :
      ‖g (qp M z)‖ = ‖f z‖ * exp (d * depth M z) := by
    rw [ge,norm_div,norm_pow,norm_qp, ← exp_nat_mul, mul_neg, exp_neg, div_inv_eq_mul]
  have bg (a : ℂ) (ha : ‖a‖ ≤ exp (-s)) : ‖g a‖ ≤ exp (B + d*s) := by
    refine boundary dg hs ?_ a ha
    intro b eb
    have ne : b ≠ 0 := norm_pos_iff.mp (eb ▸ exp_pos _)
    obtain ⟨z,rfl⟩ := qp_onto hm ne (by rw [eb]; simpa)
    rw [norm_qp, exp_eq_exp, neg_inj] at eb
    rw [gn,eb,exp_add]
    gcongr; exact hb z eb
  let G (a : ℂ) := g a * Complex.exp (↑(4*d*s : ℝ) * pk (a / center M N))
  have dG (a) (ha : ‖a‖ < 1) : DifferentiableAt ℂ G a := by
    have hv : ‖a / center M N‖ < 1 := by simpa [center_norm]
    have he : 1 - (a / center M N) ≠ 0 :=
      sub_ne_zero.mpr (by intro e; rw [← e,norm_one] at hv; exact hv.false)
    refine (dg a ha).mul ?_
    unfold pk
    fun_prop
  have NG (a) : ‖G a‖ = ‖g a‖ * exp (4*d*s * (pk (a / center M N)).re) := by
    unfold G
    rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
  suffices ∀ a : ℂ, ‖a‖ = exp (-s) →
      ‖G a‖ ≤ exp (B + w * (scale N : ℝ) + 3*d*s) by
    have v := boundary dG hs this 0 (by rw [norm_zero]; positivity)
    rw [NG,g0,zero_div,show pk 0 = 1 by simp [pk], Complex.one_re, mul_one] at v
    refine (mul_le_mul_iff_left₀ (exp_pos (4*d*s))).mp (v.trans ?_)
    rw [← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  intro a ha
  rw [NG]
  let P := (pk (a / center M N)).re
  change _ * exp (4*d*s * P) ≤ _
  by_cases hp : P ≤ 1/2
  · calc
      _ ≤ exp (B + d*s) * exp (4*d*s * (1/2)) := by gcongr; exact bg a ha.le
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; nlinarith
  push Not at hp
  obtain ⟨z, hz, hz', ez⟩ := shadow (M := M) (N := N)
    (by exact_mod_cast hm) (by exact_mod_cast hmn) (by exact_mod_cast hn) es ha hp
  change 4*s * P ≤ _ at ez
  have hw : s ≤ depth M (shear N • z) := by nlinarith
  have ng := bg _ (by rw [norm_qp, exp_le_exp, neg_le_neg_iff]; exact hw)
  rw [gn, h.eval, norm_mul, norm_pow, mul_assoc] at ng
  have bf : ‖f z‖ * exp (d * depth M (shear N • z)) ≤
      exp (w * (scale N : ℝ)) * exp (B + d*s) := by
    rw [← le_div_iff₀' (pow_pos (hs.trans_le hz') _), div_eq_inv_mul, ← inv_pow] at ng
    refine ng.trans ?_
    rw [exp_nat_mul]
    gcongr
    have l := one_div_le_one_div_of_le hs hz'
    rw [one_div, one_div, es, inv_inv] at l
    exact l.trans (by linarith only [add_one_le_exp (scale N : ℝ)])
  rw [← hz, gn]
  rw [← hz, norm_qp,exp_eq_exp,neg_inj] at ha
  rw [ha, mul_right_comm]
  calc
    _ ≤ (exp (w * (scale N : ℝ)) * exp (B + d*s)) * exp (d*s) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ bf) (exp_pos _).le
      rw [show 4*(d:ℝ)*s*P = (d:ℝ)*(4*s*P) by ring]
      gcongr
    _ ≤ _ := by rw [← exp_add, ← exp_add, exp_le_exp]; nlinarith

lemma circle_bound (hq : f.HasQ M F) (hf : f.Hol) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, ∀ z : ℍ, depth M z = s → ‖f z‖ ≤ exp B := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hq.pos
  have he : Function.Periodic (f ∘ ofComplex) (↑(M : ℝ)) := by
    rw [Complex.ofReal_natCast]
    exact hq.period.periodic
  have hc : ContinuousOn (cuspFunction (M:ℝ) (f ∘ ofComplex)) (Metric.sphere 0 (exp (-s))) := by
    intro a ha
    rw [Metric.mem_sphere, dist_zero_right] at ha
    obtain ⟨z,rfl⟩ := qp_onto hq.pos
      (norm_pos_iff.mp (ha ▸ exp_pos _)) (by rw [ha]; simpa)
    exact (differentiableAt_cuspFunction hm.ne' he
      (AnalyticAt.differentiableAt (hf z))).continuousAt.continuousWithinAt
  obtain ⟨B,h⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
  refine ⟨B, fun z hz => ?_⟩
  have b := h (qp M z) (by rw [Metric.mem_sphere,dist_zero_right,norm_qp,hz])
  rw [qp, eq_cuspFunction hm.ne' he, comp_ofComplex] at b
  exact b.trans (by linarith [add_one_le_exp B])

/-- A Laurent series realized by a holomorphic function with unipotent
functional equation and a circle bound. -/
def Seen (M N w : ℕ) (F : ℂ⸨X⸩) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ f : Mer, f.HasQ M F ∧ Law N w f ∧
    ∀ z : ℍ, depth M z = (scale N : ℝ)⁻¹ → ‖f z‖ ≤ C

namespace Seen

variable {G : ℂ⸨X⸩} {v : ℕ} {C D : ℝ}

lemma zero (hM : 0 < M) : Seen M N w 0 0 := by
  refine ⟨le_rfl, 0, Mer.q_zero hM, ⟨Mer.hol_zero, by simp⟩, ?_⟩
  simp [Mer.zero_apply]

lemma mono (h : Seen M N w F C) (e : C ≤ D) : Seen M N w F D := by
  obtain ⟨hc,f,hq,hw,hf⟩ := h
  exact ⟨hc.trans e,f,hq,hw,fun z hz => (hf z hz).trans e⟩

lemma add (h : Seen M N w F C) (k : Seen M N w G D) :
    Seen M N w (F+G) (C+D) := by
  obtain ⟨hc,f,hq,hw,hf⟩ := h
  obtain ⟨hd,g,kq,kw,kf⟩ := k
  refine ⟨by positivity, f+g, hq.add kq, ⟨hw.hol.add kw.hol, ?_⟩, fun z hz => ?_⟩
  · rw [map_add,hw.eqn,kw.eqn,mul_add]
  · rw [(hw.hol z).add_apply (kw.hol z)]
    exact (norm_add_le ..).trans (add_le_add (hf z hz) (kf z hz))

lemma sum {ι : Type*} (hM : 0 < M) {F : ι → ℂ⸨X⸩} {C : ι → ℝ}
    (h : ∀ i, Seen M N w (F i) (C i)) (s : Finset ι) :
    Seen M N w (∑ i ∈ s, F i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (N:=N) (w:=w) hM)
  | insert i s hi ih => simpa [hi] using (h i).add ih

lemma mul (h : Seen M N w F C) (k : Seen M N v G D) :
    Seen M N (w+v) (F*G) (C*D) := by
  obtain ⟨hc,f,hq,hw,hf⟩ := h
  obtain ⟨hd,g,kq,kw,kf⟩ := k
  refine ⟨by positivity, f*g, hq.mul kq, ⟨hw.hol.mul kw.hol, ?_⟩, fun z hz => ?_⟩
  · rw [map_mul,hw.eqn,kw.eqn,pow_add,mul_mul_mul_comm]
  · rw [(hw.hol z).mul_apply (kw.hol z),norm_mul]
    gcongr
    · exact hf z hz
    · exact kf z hz

lemma intCast (hM : 0 < M) (z : ℤ) : Seen M N 0 z |(z:ℝ)| := by
  refine ⟨by positivity, z, ?_, ⟨?_,by simp⟩, fun a _ => ?_⟩
  · simpa using Mer.q_const hM z
  · simpa using Mer.hol_const z
  · rw [(Mer.Spec.intCast z).eq]
    simp

lemma pos (h : Seen M N w F C) : 0 < M :=
  (Classical.choose_spec h.2).1.pos

lemma pow (h : Seen M N w F C) (n : ℕ) :
    Seen M N (w*n) (F^n) (C^n) := by
  induction n with
  | zero => simpa using intCast (N:=N) h.pos 1
  | succ n ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ]
    exact ih.mul h

lemma leading {B : ℝ} (h : Seen M N w F (exp B))
    (hmn : M ≤ N) (hn : 10 ≤ N) (hd : F.order = d) :
    ‖F.leadingCoeff‖ ≤ exp (B + w * (scale N : ℝ) - d * (scale N : ℝ)⁻¹) := by
  obtain ⟨-,f,hq,hw,hf⟩ := h
  exact leading_bound hq hw hmn hn rfl hd hf

lemma of_law (hq : f.HasQ M F) (h : Law N w f) (hn : 0 < N) :
    ∃ B, Seen M N w F (exp B) := by
  obtain ⟨B,hb⟩ := circle_bound hq h.hol
    (show 0 < (scale N : ℝ)⁻¹ by unfold scale; positivity)
  exact ⟨B,by positivity,f,hq,h,hb⟩

end Seen

lemma scale_top : Tendsto scale atTop atTop :=
  tendsto_pow_atTop (by decide)

lemma scale_real : Tendsto (fun N => (scale N : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp scale_top

private lemma seen_level (hv : Weight 1 w (fun _ => f)) (hf : f.Hol)
    (hq : f.HasQ 1 F)
    (hb : ∃ C : ℝ, ∀ z : ℍ, ‖f z‖ ≤ C * max 1 (1 / z.im ^ (w:ℤ)))
    (M : ℕ) [NeZero M] :
    ∀ᶠ N in atTop, Seen M N w (dilate M F) (exp (scale N)) := by
  obtain ⟨C,hb⟩ := hb
  have sm := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero w).const_mul
      (|C| * 8^w)).comp scale_real
  rw [mul_zero] at sm
  filter_upwards [sm.eventually (ge_mem_nhds zero_lt_one),
    scale_real.eventually (eventually_ge_atTop 1)] with N hn sn
  refine ⟨by positivity, f, by simpa using hq.dilate M, ⟨hf, ?_⟩, fun z hz => ?_⟩
  · simpa using hv.slash 1 (shear N)
  · have sm' : |C| * (8 * scale N)^w ≤ exp (scale N) := by
      rw [← div_le_one (exp_pos _), div_eq_mul_inv, ← exp_neg, mul_pow,
        ← mul_assoc, mul_assoc (|C| * _)]
      exact hn
    refine (hb z).trans (.trans (mul_le_mul (le_abs_self _) (max_le ?_ ?_) (le_max_of_le_left zero_le_one) (abs_nonneg _)) sm')
    · exact one_le_pow₀ (by linarith)
    · rw [zpow_natCast, one_div, ← inv_pow]
      gcongr
      have m : 1 ≤ (M:ℝ) := by exact_mod_cast NeZero.pos M
      have := congrArg (·⁻¹) hz
      rw [depth, inv_inv, inv_div] at this
      rw [← this]
      have := z.im_pos
      field_simp
      linarith [Real.pi_le_four]

lemma seen_e4 (M : ℕ) [NeZero M] :
    ∀ᶠ N in atTop, Seen M N 4 (dilate M e4q) (exp (scale N)) :=
  seen_level wt_e4 hol_e4 q_e4 (by
    simpa [e4_apply] using ModularFormClass.exists_bound (by decide) ModularForm.E₄) M

lemma seen_delta (M : ℕ) [NeZero M] :
    ∀ᶠ N in atTop, Seen M N 12 (dilate M deltaQ) (exp (scale N)) :=
  seen_level wt_delta hol_delta q_delta (by
    have eq (z) : delta z = CuspForm.discriminant z := by
      rw [delta_apply, e4_apply, e6_apply, ← ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
      rfl
    simp_rw [eq]
    exact ModularFormClass.exists_bound (by decide) _) M

end GK
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
