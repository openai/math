module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Moving
public import OAI.NumberTheory.BSD.RADCOM.ALE
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.HMat.BlockBasic

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

open Set Filter
open scoped Topology

variable {G : QGroup} {a : ℕ}

/-- The local signed slope estimate. -/
@[expose] public def LocalSlope (S : Sky G a) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (B : Edges ι Packet) (D : HMat ι)
    (x : QCol ι) (σ c : ℝ), S.Signed B D x σ c →
    (fun _ => c) ≤ᵃ[𝓝[≠] (0:ℝ)] fun t =>
      (S.center B (D + t • (σ • x.cov)) - S.center B D) / t

namespace LocalSlope

lemma segment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Continuous f) (D H : E) (c : ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ u ∈ Icc 0 s, (fun _ => c) ≤ᵃ[𝓝[≠] (0:ℝ)] fun t =>
      (f (D + u • H + t • H) - f (D + u • H)) / t) :
    s * c ≤ f (D + s • H) - f D := by
  rcases hs.eq_or_lt with e|hs
  · simp [← e]
  rw [← le_div_iff₀' hs]
  by_contra! hn
  obtain ⟨b,hb,hbc⟩ := exists_between hn
  let g u := f (D + u • H) - u*b
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs.le) hg.continuousOn
  have hus : u < s := by
    apply hu.2.lt_of_ne; rintro rfl
    have h0 := hm (left_mem_Icc.mpr hs.le)
    simp [g] at h0
    linarith [(div_lt_iff₀ hs).mp hb]
  obtain ⟨t, ht, hm'⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (sub_pos.mpr hus))).and
      (((h u hu).eventually_gt hbc).filter_mono (nhdsGT_le_nhdsNE _))).exists
  have hi : u+t ∈ Icc 0 s := ⟨add_nonneg hu.1 ht.1.le, by linarith [ht.2]⟩
  have hf' : g (u+t) ≤ g u := hm hi
  simp only [g, add_smul, ← add_assoc] at hf'
  linarith only [hf', (lt_div_iff₀ ht.1).mp hm']

variable {ι : Type}

lemma mono_cov {f : HMat ι → ℝ}
    (h : ∀ D (x : QCol ι), f D ≤ f (D + x.cov)) : Monotone f := by
  intro D D' hd
  rw [← add_sub_cancel D D']
  exact HMat.nonneg_cov_induction (fun E => f D ≤ f (D+E)) (by simp)
    (fun _ _ ih x => by rw [← add_assoc]; exact ih.trans (h _ x)) (sub_nonneg.mpr hd)

variable [Finite ι]

def bump (x : QCol ι) (δ : ℝ) : HMat ι := δ • HMat.diag (fun i => ‖x i ()‖)

lemma bump_lim (x : QCol ι) : Tendsto (bump x) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (bump x) := by unfold bump; fun_prop
  simpa [bump] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi _))

lemma bump_vcat (x : QCol ι) (δ : ℝ) :
    bump (x.vcat (0 : QCol Unit)) δ = (bump x δ).aug 0 0 := by
  classical
  apply HMat.ext_apply
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [bump, HMat.aug, QMat.diag_apply]

omit [Finite ι] in
lemma cov_vcat (x : QCol ι) (t : ℝ) :
    t • (x.vcat (0 : QCol Unit)).cov = (t • x.cov).aug 0 0 := by
  apply HMat.ext_apply
  rintro (i|⟨⟩) (j|⟨⟩) <;> simp [HMat.aug, QMat.col_mul_row_apply]

omit [Finite ι] in
lemma aug_add_base' (D E : HMat ι) (x : QCol ι) (s : ℝ) :
    D.aug x s + E.aug 0 0 = (D+E).aug x s := by rw [← aug_add, add_zero, add_zero]

variable {S : Sky G a} (hS : S.LocalSlope) (B : Edges ι Packet)
    (D : HMat ι) (x y : QCol ι)
include hS

lemma lo :
    (fun _ => S.rate B D x) ≤ᵃ[𝓝[≠] (0:ℝ)] fun t =>
      (S.center B (D + t • x.cov) - S.center B D) / t := by
  simpa only [one_smul] using hS B D x 1 _ (.inl ⟨rfl,rfl⟩)

lemma hi {δ : ℝ} (hδ : 0 < δ) :
    (fun t => (S.center B (D + t • x.cov) - S.center B D) / t)
      ≤ᵃ[𝓝[≠] (0:ℝ)] fun _ => S.rate B (D + bump x δ) x := by
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
              (nhdsWithin_le_nhds (s := {0}ᶜ)),
       by simpa using (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := {0}ᶜ))⟩
  simpa [bump, div_neg, Function.comp_def] using
    ((hS B D x (-1) _ (.inr ⟨rfl,δ,hδ,rfl⟩)).comp_tendsto ht).neg

variable [S.LossLaw]

omit hS in
lemma rate_aug {t : ℝ} (ht : 0 ≤ t) :
    S.rate (B.aug 0) (D.aug x (t/a)) (y.vcat 0) ≤ t * S.rate B D y :=
  le_of_tendsto_of_tendsto (S.tendsto_loss _ _ _) ((S.tendsto_loss _ _ _).const_mul t)
    ((eventually_ge_atTop 0).mono fun _ hu => S.loss_aug B D x y ht hu)

lemma loss_step {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) :
    let f (D' : HMat ι) :=
      t * S.center B (D' + bump y δ) - S.center (B.aug 0) (D'.aug x (t/a))
    f D ≤ f (D + y.cov) := by
  intro f
  have hf : Continuous f :=
    (continuous_const.mul ((S.continuous_center B).comp
      (continuous_id.add continuous_const))).sub
      ((S.continuous_center _).comp (HMat.continuous_aug.comp
        (continuous_id.prodMk (continuous_const (y := (x,t/a))))))
  suffices (1:ℝ) * 0 ≤ f (D + (1:ℝ) • y.cov) - f D by simpa using this
  refine segment hf D _ 0 zero_le_one ?_
  intro u _
  generalize D + u • y.cov = D'
  have h₁ := (hS.lo B (D' + bump y δ) y).const_mul ht
  have h₂ := hS.hi (B.aug 0) (D'.aug x (t/a)) (y.vcat 0) hδ
  simp only [bump_vcat, cov_vcat, aug_add_base'] at h₂
  have hr := rate_aug (S := S) B (D'+bump y δ) x y ht
  refine (ALE.const (sub_nonneg.mpr hr)).trans ((h₁.sub h₂).trans ?_)
  refine ALE.of_forall fun s => ?_
  dsimp only [f]
  rw [add_right_comm D' (bump y δ)]
  apply le_of_eq; ring

lemma loss_mono {t : ℝ} (ht : 0 ≤ t) :
    Monotone (fun D => S.loss B D x t) := by
  apply mono_cov
  intro D y
  unfold loss
  have ht' (E : HMat ι) := ((S.continuous_center B).tendsto (E+0)).comp
    ((bump_lim y).const_add E)
  simp only [add_zero,Function.comp_def] at ht'
  apply le_of_tendsto_of_tendsto (((ht' D).const_mul t).sub_const _)
    (((ht' (D+y.cov)).const_mul t).sub_const _)
  filter_upwards [self_mem_nhdsWithin] with _ hδ
  exact hS.loss_step B D x y ht hδ

lemma rate_mono : Monotone (fun D => S.rate B D x) := by
  intro D D' h
  exact le_of_tendsto_of_tendsto (S.tendsto_loss B D x) (S.tendsto_loss B D' x)
    ((eventually_ge_atTop 0).mono fun _ ht => hS.loss_mono B x ht h)

lemma sec_down {s : ℝ} (hs : 0 ≤ s) :
    s * S.rate B D x ≤ S.center B (D + s • x.cov) - S.center B D :=
  segment (S.continuous_center B) D _ _ hs fun _ hu =>
    (ALE.const (hS.rate_mono B x (le_add_of_nonneg_right
      (smul_nonneg hu.1 x.cov_nonneg)))).trans (hS.lo _ _ _)

lemma sec_backward {s : ℝ} (hs : 0 ≤ s) :
    S.center B D - S.center B (D - s • x.cov) ≤ s * S.rate B D x := by
  have ht : Tendsto (fun δ => D - bump x δ) (𝓝[>] 0) (𝓝 D) := by
    simpa using (bump_lim x).const_sub D
  have hc := S.continuous_center B
  apply le_of_tendsto (((hc.tendsto _).comp ht).sub
    ((hc.tendsto _).comp (ht.sub_const _)))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  suffices s * (-S.rate B D x) ≤
      S.center B (D - bump x δ + s • ((-1:ℝ) • x.cov)) - S.center B (D - bump x δ) by
    simpa [sub_eq_add_neg,add_comm] using neg_le_neg this
  refine segment hc _ _ _ hs fun u hu => ?_
  let E := D - bump x δ + u • ((-1:ℝ) • x.cov)
  have hle : E + bump x δ ≤ D := by
    unfold E
    rw [add_right_comm, sub_add_cancel]
    simp [ smul_nonneg hu.1 x.cov_nonneg]
  exact (ALE.const (neg_le_neg (hS.rate_mono B x hle))).trans
    (hS B E x (-1) _ (.inr ⟨rfl,δ,hδ,rfl⟩))

lemma sec_up {s : ℝ} (hs : 0 ≤ s) :
    S.center B (D + s • x.cov) - S.center B D ≤ s * S.rate B (D + s • x.cov) x := by
  simpa using hS.sec_backward B (D + s • x.cov) x hs

lemma center_mono : Monotone (S.center B) := by
  apply mono_cov
  intro D x
  have h := hS.sec_down B D x zero_le_one
  rw [one_mul,one_smul] at h
  exact sub_nonneg.mp ((S.rate_nonneg ..).trans h)

lemma left_lim :
    Tendsto (fun s => (S.center B (D + s • x.cov) - S.center B D) / s)
      (𝓝[<] 0) (𝓝 (S.rate B D x)) := by
  refine ((hS.lo B D x).filter_mono (nhdsLT_le_nhdsNE _)).tendsto (ALE.of_eventually ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [div_le_iff_of_neg hs]
  have h := hS.sec_backward B D x (neg_nonneg.mpr (show s < 0 from hs).le)
  rw [neg_smul, sub_neg_eq_add] at h
  linarith only [h]

lemma deriv (t : ℝ) :
    HasDerivWithinAt (fun s => S.center B (D + s • x.cov))
      (S.rate B (D + t • x.cov) x) (Set.Iic t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
  have ht : Tendsto (fun s => s-t) (𝓝[<] t) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.sub_const t) (s := Iio t) (a := t)),
      (eventually_mem_nhdsWithin).mono fun s h => show s-t < 0 from sub_neg.mpr h⟩
  refine ((hS.left_lim B (D + t • x.cov) x).comp ht).congr (fun s => ?_)
  rw [slope_def_field, Function.comp_apply, add_assoc, ← add_smul, add_sub_cancel]

omit hS in
lemma budget_more (E : HMat ι) :
    budget (widths a (D+E)) = budget (widths a D) * Real.exp (a * E.tr) := by
  let := Fintype.ofFinite ι
  rw [widths_add, budget_add]
  simp [widths,HMat.tr,QMat.tr,HMat.diagonal, finsum_eq_sum_of_fintype, Finset.mul_sum]

lemma rate_le :
    S.rate B D x ≤ Real.exp 1 * a * ‖x‖ ^ 2 * budget (widths a D) := by
  by_cases hx : x = 0
  · subst x; simpa using hS.sec_down B D 0 zero_le_one
  have ha : 0 < (a : ℝ) := by exact_mod_cast S.pos
  let t := (a * ‖x‖ ^ 2 : ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = t * S.rate B D x := by ring
    _ ≤ _ := hS.sec_down B D x ht.le
    _ ≤ budget (widths a (D + t • x.cov)) :=
      (sub_le_self _ (S.center_nonneg B D)).trans (S.center_le_budget ..)
    _ = _ := by
      have h : (a : ℝ) * (t • x.cov).tr = 1 := by
        simp [t]
        field_simp
      rw [budget_more,h]
      unfold t; field_simp

lemma sub_le {E : HMat ι} (h : 0 ≤ E) :
    S.center B (D+E) - S.center B D ≤
      Real.exp 1 * a * E.tr * budget (widths a (D+E)) := by
  refine HMat.nonneg_cov_induction (fun E =>
    S.center B (D+E) - S.center B D ≤
      Real.exp 1 * a * E.tr * budget (widths a (D+E))) (by simp) ?_ h
  · clear E h
    intro E h ih x
    have hb : budget (widths a (D+E)) ≤ budget (widths a (D+E+x.cov)) := by
      rw [budget_more _ x.cov]
      exact le_mul_of_one_le_right (budget_nonneg _) (Real.one_le_exp
        (mul_nonneg (by positivity) (HMat.tr_nonneg x.cov_nonneg)))
    rw [← add_assoc, ← sub_add_sub_cancel _ (S.center B (D+E)) (S.center B D)]
    have hsec := hS.sec_up B (D+E) x zero_le_one
    rw [one_smul,one_mul] at hsec
    have := HMat.tr_nonneg h
    refine (add_le_add (hsec.trans (hS.rate_le B _ _)) (ih.trans
      (mul_le_mul_of_nonneg_left hb (by positivity)))).trans ?_
    apply le_of_eq; simp; ring

lemma eventual_bound {α : Type} {l : Filter α} {r A k} {D : HMat ι}
    {p : α → ι → Packet} (h : Centering a l r A k D)
    (hq : ∀ i, Tendsto (fun n => star (p n i).q) l (𝓝 (x i ())))
    (hδ : ∀ i, Tendsto (fun n => (p n i).δ) l (𝓝 0))
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ t, 0 ≤ t → S.probeLoss (B + A n) (k n) (p n) t ≤
      (S.center B (D + s • x.cov) - S.center B D) / s + ε := by
  let f E := (S.center B (E + s • x.cov) - S.center B E) / s
  have hf : Continuous f :=
    (((S.continuous_center B).comp (continuous_id.add continuous_const)).sub
      (S.continuous_center B)).div_const _
  have ht : Tendsto (fun d => D + bump x d) (𝓝[>] 0) (𝓝 D) := by
    simpa using (bump_lim x).const_add D
  obtain ⟨d,hd,hfd⟩ := (eventually_mem_nhdsWithin.and
    (((hf.tendsto D).comp ht).eventually_lt_const (show f D < f D + ε from by linarith))).exists
  have hr : S.rate B (D + bump x d) x ≤ f (D + bump x d) :=
    (le_div_iff₀' hs).mpr (hS.sec_down _ _ _ hs.le)
  filter_upwards [S.moving_upper B h x hq hδ hd (lt_of_le_of_lt hr hfd)] with n hn t ht
  exact (hn t ht).le

public theorem solve : S.CenterLaw where
  center_mono B := fun h => hS.center_mono B h
  loss_mono B _ _ h x _ ht := hS.loss_mono B x ht h
  rate_mono B _ _ h x := hS.rate_mono B x h
  secant_cov B D x _ hs := ⟨hS.sec_down B D x hs,hS.sec_up B D x hs⟩
  deriv_center B D x := hS.deriv B D x
  rate_le B D x := hS.rate_le B D x
  center_sub_le B D D' h := by
    simpa using hS.sub_le B D (sub_nonneg.mpr h)
  eventually_probeLoss_le B _ _ _ _ _ x := hS.eventual_bound B x

end LocalSlope
end OAI.NumberTheory.BSD.RADCOM.C09.Sky
