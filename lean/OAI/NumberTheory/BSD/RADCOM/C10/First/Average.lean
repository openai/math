module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Variation
public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Law
public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Rotor
import OAI.NumberTheory.BSD.RADCOM.C10.First.Lower
import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Rank
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Cost
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Legal
import OAI.NumberTheory.BSD.RADCOM.HMat.Support
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Integration of the frame slope results
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Filter Topology MeasureTheory Set Wing

variable {Ω : Samples}

def DropBound (x : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ b < x, ∀ᶠ δ in 𝓝[>] 0, b < F δ

lemma lower_spread {r x : ℝ} {F : ℝ → ℝ} {g : Ω → ℝ} {G : ℝ → Ω → ℝ}
    (hr : 0 < r)
    (hx : Spread Ω r x g)
    (hF : ∀ᶠ δ in 𝓝[>] 0, Spread Ω r (F δ) (G δ))
    (bd : ∃ C, ∀ᶠ δ in 𝓝[>] 0, ∀ ω, ‖G δ ω‖ ≤ C)
    (hl : ∀ᵐ ω ∂Ω.μ, DropBound (g ω) (fun δ => G δ ω)) :
    DropBound x F := by
  obtain ⟨C,hC⟩ := bd
  have hi := hF.mono fun δ h => h.integrable.inf hx.integrable
  have hm : Tendsto (fun δ => ∫ ω, (G δ ⊓ g) ω ∂Ω.μ)
      (𝓝[>] 0) (𝓝 (∫ ω, g ω ∂Ω.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => max C ‖g ω‖)
      (hi.mono fun δ h => h.aestronglyMeasurable) ?_
      ((integrable_const C).sup hx.integrable.norm) ?_
    · exact hC.mono fun δ h => Eventually.of_forall fun ω => by
        rw [Pi.inf_apply]
        rcases le_total (G δ ω) (g ω) with he | he
        · exact (congrArg _ (inf_eq_left.mpr he)).trans_le ((h ω).trans (le_max_left _ _))
        · rw [inf_eq_right.mpr he]; exact le_max_right _ _

    · filter_upwards [hl] with ω h
      exact tendsto_order.2 ⟨fun b hb => (h b hb).mono fun δ hδ => lt_min hδ hb,
        fun b hb => Eventually.of_forall fun _ => inf_le_right.trans_lt hb⟩
  intro b hb
  have hx' := (mul_lt_mul_of_pos_right hb hr).trans_eq hx.eq
  filter_upwards [hm.eventually (lt_mem_nhds hx'), hi, hF] with δ h h₁ h₂
  exact lt_of_mul_lt_mul_right (h.trans_le ((integral_mono h₁ h₂.integrable
    inf_le_left).trans_eq h₂.eq.symm)) hr.le

variable {s : Kit} [s.Law] [s.RotorLaw]
variable {D C : Type} {a : D → C}

namespace Stage
variable (S : Stage s Ω a) {Z : HMat D} (hZ : Z ∈ S.dom)
include hZ

lemma avg_cost (U : S.Tpl) (z : QCol S.I) :
    Integrable (fun ω => U.h (S.cov Z ω) z) Ω.μ ∧
    Tendsto (fun t => S.avg (fun ω => U.F (S.cov Z ω) z t t)) atTop
      (𝓝 (-S.avg (fun ω => U.h (S.cov Z ω) z))) := by
  let g t ω := U.F (S.cov Z ω) z t t
  let h ω := -U.h (S.cov Z ω) z
  have hl (ω) : Tendsto (fun t => g t ω) atTop (𝓝 (h ω)) := F_limit U (S.cov_legal hZ ω) z
  obtain ⟨M,hb⟩ := F_bound U (isCompact_range (S.continuous_cov_right Z))
    (forall_mem_range.mpr (S.cov_legal hZ)) z

  have hg {t} (ht : 0 ≤ t) : AEStronglyMeasurable (g t) Ω.μ :=
    (Samples.integrable ((U.locallyLipschitzOn_F ht ht).continuousOn.comp_continuous
      ((S.continuous_cov_right Z).prodMk continuous_const) (S.cov_legal hZ))).aestronglyMeasurable
  have hb' := (eventually_ge_atTop (0 : ℝ)).mono
    (fun t ht ω => show ‖g t ω‖ ≤ M from hb _ ⟨ω,rfl⟩ t ht)
  constructor
  · have hm : AEStronglyMeasurable h Ω.μ :=
      aestronglyMeasurable_of_tendsto_ae atTop (f := fun n : ℕ => g n)
        (fun n => hg (Nat.cast_nonneg _)) (Eventually.of_forall fun ω =>
          (hl ω).comp tendsto_natCast_atTop_atTop)
    have hi : Integrable h Ω.μ :=
      (integrable_const M).mono' hm (Eventually.of_forall fun ω =>
        le_of_tendsto (hl ω).norm (hb'.mono fun _ hh => hh ω))
    simpa [h] using hi.neg
  · rw [avg, ← neg_div, ← integral_neg]
    exact (tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      ((eventually_ge_atTop 0).mono fun _ ht => hg ht)
      (hb'.mono fun _ hh => Eventually.of_forall hh)
      (integrable_const M) (Eventually.of_forall hl)).div_const _

end Stage

public lemma costLimit : s.CostLimit where
  tendsto_F_term := F_limit
  tendsto_F S _ h x U := (S.avg_cost h U (S.B * x)).2
  integrable_h S _ h z U := (S.avg_cost h U z).1

variable {ι : Type} [Fintype ι] [Fintype D] (x : ι → QCol D)

def basisMap : QMat D ι :=
  .ofMatrix (Matrix.of fun i j => x j i ())

lemma basis_entry (i) : basisMap x * QMat.unitCol i = x i :=
  QMat.ext fun _ _ => by rw [QMat.mul_unitCol_apply]; rfl

def axis := ∑ i, (x i).cov

lemma axis_eq : axis x = (basisMap x).cov := by
  rw [← HMat.one_push, ← HMat.diagId_univ, HMat.diagId_eq_sum, HMat.sum_push]
  exact Finset.sum_congr rfl fun i _ => by rw [← QMat.cov_mul, basis_entry]

namespace Stage

variable (S : Stage s Ω a) {Z : HMat D} (hZ : Z ∈ S.dom)
include hZ

def frame (ω : Ω) : Frame ι :=
  ⟨S.I, S.P, S.B * basisMap x, S.cov Z ω, S.cov_legal hZ ω⟩

omit [s.Law] [s.RotorLaw] in
lemma step {δ : ℝ} (hd : 0 ≤ δ) : Z + δ • axis x ∈ S.dom :=
  S.mem_dom_of_le hZ (le_add_of_nonneg_right (smul_nonneg hd
    ((basisMap x).cov_nonneg.trans_eq (axis_eq x).symm)))

lemma spread_total_cost (U : S.Tpl) :
    Spread Ω S.r (-(∑ i, S.h Z (x i) U)) (fun ω => (S.frame x hZ ω).total U) := by
  have e (ω : Ω) : (S.frame x hZ ω).total U =
      -(∑ i, U.h (S.cov Z ω) (S.B * x i)) :=
    congrArg Neg.neg (Finset.sum_congr rfl fun i _ => by
      change U.h (S.cov Z ω) (S.B * basisMap x * QMat.unitCol i) = _
      rw [QMat.mul_assoc, basis_entry])
  simp_rw [e]
  exact (Spread.sum _ fun i _ => S.spread_avg (S.avg_cost hZ U (S.B * x i)).1).neg

omit [s.Law] [s.RotorLaw] in
lemma frame_eq (ω : Ω) (δ : ℝ) :
    (S.frame x hZ ω).X + δ • (S.frame x hZ ω).B.cov = S.cov (Z + δ • axis x) ω := by
  simp only [frame, Geo.cov, Geo.base]
  rw [HMat.add_push, HMat.smul_push, QMat.cov_mul, axis_eq]
  abel

def rankDrop (Z : HMat D) (U : S.Tpl) (δ : ℝ) :=
  (S.ρ Z U - S.ρ (Z + δ • axis x) U) / δ

omit [s.RotorLaw] in
lemma spread_drop (U : S.Tpl) {δ : ℝ} (hd : 0 ≤ δ) :
    Spread Ω S.r (S.rankDrop x Z U δ) (fun ω => (S.frame x hZ ω).drop U δ) := by
  rw [show (fun ω => (S.frame x hZ ω).drop U δ) =
      (fun ω => (U.rk (S.cov Z ω) - U.rk (S.cov (Z + δ • axis x) ω)) / δ) by
        funext ω; rw [← S.frame_eq x hZ]; rfl]
  exact ((S.spread_ρ hZ U).sub (S.spread_ρ (S.step x hZ hd) U)).div_const _

omit [s.RotorLaw] in
lemma bound_drop (U : S.Tpl) :
    ∃ M, ∀ᶠ δ in 𝓝[>] 0, ∀ ω, ‖(S.frame x hZ ω).drop U δ‖ ≤ M := by
  obtain ⟨M,_,hm⟩ := rk_secant_bound U (isCompact_range (S.continuous_cov_right Z))
    (forall_mem_range.mpr (S.cov_legal hZ)) (QMat.cov_nonneg (S.B * basisMap x))
  refine ⟨M, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with δ h ω
  rw [Frame.drop, norm_div, Real.norm_of_nonneg h.1.le, div_le_iff₀' h.1]
  exact hm _ ⟨ω,rfl⟩ _ ⟨h.1.le,h.2⟩

lemma drop_bound (U : S.Tpl) :
    DropBound (-(∑ i, S.h Z (x i) U)) (S.rankDrop x Z U) := by
  refine lower_spread S.r_pos (S.spread_total_cost x hZ U) ?_ (S.bound_drop x hZ U)
    (Eventually.of_forall fun ω b hb => (S.frame x hZ ω).le_drop U hb)
  filter_upwards [self_mem_nhdsWithin] with δ h
  exact S.spread_drop x hZ U (le_of_lt h)

omit [s.RotorLaw] in
lemma rigid_samples (U : S.Tpl)
    (hv : ∀ᶠ Z' in 𝓝 Z, S.ρ Z' U = S.ρ Z U) :
    ∀ᵐ ω ∂Ω.μ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      U.rk ((S.frame x hZ ω).X + δ • (S.frame x hZ ω).B.cov) = U.rk (S.frame x hZ ω).X := by

  have ht : Tendsto (fun δ => Z + δ • axis x) (𝓝[>] (0:ℝ)) (𝓝 Z) := by
    simpa using (((tendsto_nhdsWithin_of_tendsto_nhds (a := 0) (s := Ioi (0:ℝ)) tendsto_id)
      |>.smul_const (axis x)).const_add Z)
  obtain ⟨d,e,hd⟩ := ((ht.eventually hv).and self_mem_nhdsWithin).exists
  change (0:ℝ) < d at hd
  let D (δ : ℝ) ω := U.rk (S.frame x hZ ω).X - U.rk ((S.frame x hZ ω).X + δ • (S.frame x hZ ω).B.cov)
  have hD : Spread Ω S.r 0 (D d) := by
    rw [← sub_eq_zero.mpr e.symm]
    rw [show D d =
        (fun ω => U.rk (S.cov Z ω) - U.rk (S.cov (Z + d • axis x) ω)) from ?_]
    · exact (S.spread_ρ hZ U).sub (S.spread_ρ (S.step x hZ hd.le) U)
    · funext ω; rw [← S.frame_eq x hZ]; rfl
  have hm (ω) : MonotoneOn (fun δ => D δ ω) (Ici (0 : ℝ)) := by
    have hg := (S.frame x hZ ω).legal
    have hy := (S.frame x hZ ω).B.cov_nonneg
    exact fun _ ha _ hb hab => sub_le_sub_left (U.antitoneOn_rk
      (hg.mono (le_add_of_nonneg_right (smul_nonneg ha hy)))
      (hg.mono (le_add_of_nonneg_right (smul_nonneg hb hy)))
      (add_le_add_right (smul_le_smul_of_nonneg_right hab hy) _)) _

  have hn (ω) {δ : ℝ} (h : 0 ≤ δ) : 0 ≤ D δ ω := by
    calc
      0 = D 0 ω := by simp [D]
      _ ≤ _ := hm ω (self_mem_Ici) h h
  have he := (integral_eq_zero_iff_of_nonneg (fun ω => hn ω hd.le) hD.integrable).mp
    (hD.eq.symm.trans (zero_mul _))
  filter_upwards [he] with ω h
  filter_upwards [Ioc_mem_nhdsGT hd] with δ hδ
  have hv : D δ ω = 0 := le_antisymm
    ((hm ω hδ.1.le hd.le hδ.2).trans_eq h) (hn ω hδ.1.le)
  exact (sub_eq_zero.mp hv).symm

lemma drop_kernel (V : S.Tpl)
    (hV : ∀ᶠ Z' in 𝓝 Z, S.ρ Z' V = S.ρ Z V)
    {P R : Pins S.I} (t : PinSplit P R S.P) (α : R.J ↪ ℕ)
    {g : s.N.Arr} (hg : g.src = s.plate R (pinTint α)) :
    let K := V.ker t α g
    Tendsto (S.rankDrop x Z K) (𝓝[>] 0) (𝓝 (-(∑ i, S.h Z (x i) K))) := by
  intro K
  suffices DropBound (-(-(∑ i, S.h Z (x i) K))) (fun δ => -S.rankDrop x Z K δ) from
    tendsto_order.2 ⟨S.drop_bound x hZ K,
      fun b hb => (this _ (neg_lt_neg hb)).mono fun _ h => neg_lt_neg_iff.mp h⟩
  refine lower_spread S.r_pos (S.spread_total_cost x hZ K).neg
    (G := fun δ ω => -(S.frame x hZ ω).drop K δ) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hd
    exact (S.spread_drop x hZ K (le_of_lt hd)).neg
  · simpa only [norm_neg] using S.bound_drop x hZ K
  filter_upwards [S.rigid_samples x hZ V hV] with ω h
  exact fun _ hb => ((S.frame x hZ ω).limit_drop V t α hg h).neg.eventually (lt_mem_nhds hb)

public lemma list_upper (U : S.Tpl) {r : ℝ} (hr : ∑ i, S.h Z (x i) U < r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      S.ρ (Z + δ • ∑ i, (x i).cov) U - S.ρ Z U ≤ δ * r := by
  filter_upwards [self_mem_nhdsWithin, S.drop_bound x hZ U _ (neg_lt_neg hr)]
    with δ hd hb
  rw [rankDrop, axis, lt_div_iff₀' hd] at hb
  linarith

public lemma list_kernel (V : S.Tpl)
    (hV : ∀ᶠ Z' in 𝓝 Z, S.ρ Z' V = S.ρ Z V)
    {P R : Pins S.I} (t : PinSplit P R S.P) (α : R.J ↪ ℕ)
    {g : s.N.Arr} (hg : g.src = s.plate R (pinTint α)) :
    let K := V.ker t α g
    HasDerivWithinAt (fun δ : ℝ => S.ρ (Z + δ • ∑ i, (x i).cov) K)
      (∑ i, S.h Z (x i) K) (Ici 0) 0 := by
  intro K
  rw [hasDerivWithinAt_iff_tendsto_slope, show Ici (0:ℝ) \ {0} = Ioi 0 by simp, ← neg_neg (∑ i, S.h Z (x i) K)]
  refine (S.drop_kernel x hZ V hV t α hg).neg.congr (fun δ => ?_)
  rw [slope_def_field, sub_zero, zero_smul, add_zero, rankDrop, ← neg_div, neg_sub, axis]

end Stage
end OAI.NumberTheory.BSD.RADCOM.C10
