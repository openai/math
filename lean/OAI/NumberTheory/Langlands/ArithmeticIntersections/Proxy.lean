module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.LowTest
public import OAI.NumberTheory.Langlands.Values
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral

/-!
# Core-owner proxies for optimal cuts, uniformly on the phase group
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped _root_.Topology ENNReal

namespace Arith.Bundle

variable {R : Arith} [Arith.Ambient R] (A : R.Bundle) (J : CutTilt A.Cut)

lemma testBid_mark (v : ℝ) :
    let D := A.degree + J.charges
    A.Rational (D.mark v) ∧ A.testBid J v (D.mark v) = D.capacity ⊤ v := by
  intro D
  have hr : A.Rational (D.mark v) :=
    (A.rational_iff_reward_ne_bot J v _).mpr (ne_of_eq_of_ne (D.reward_mark v) (by simp))
  exact ⟨hr,EReal.coe_eq_coe_iff.mp ((A.coe_testBid J v hr).trans (D.reward_mark v))⟩

lemma Neutral.mark_tRight [ChargeTensorAPI] {B : R.Bundle} (hb : B.Neutral) (v : ℝ) :
    ((A.tensor B).degree + (J.refMap (tRight B.gen).sub).charges).mark v =
      (tRight B.gen).sub ((A.degree + J.charges).mark v) :=
  (((A.pairTensorLaw B).charges_left J).capacityMap_left hb.total_zero hb.profit_zero).ge _

end Arith.Bundle

namespace Sample

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
    {s : Sample P G} {A B : R.Bundle}

/-- Simultaneous approximation after masking by a positive-codimension core cut. -/
def Screens (s : Sample P G) (A : R.Bundle) (X : TimeGroup G → A.Cut) : Prop :=
  ∀ ε > (0 : ℝ), ∃ (B : R.Bundle) (K : B.Cut) (W : (A.tensor B).Cut),
    0 < B.rank - rk K ∧ s.Core B K ∧ s.Core (A.tensor B) W ∧
    ∀ z, dist (s.act (A.tensor B) z W) ((X z).boxPlus (s.act B z K)) ≤
      (B.rank - rk K)*ε

lemma Action.actTilt_tRight (hs : s.Action) {J : CutTilt A.Cut}
    (hJ : J.Uses (s.Core A)) (hb : B.Neutral) (z : TimeGroup G) :
    s.actTilt (A.tensor B) z (J.refMap (tRight B.gen).sub) =
      (s.actTilt A z J).refMap (tRight B.gen).sub := by
  induction J with
  | nil => rfl
  | cons p J ih =>
    rw [CutTilt.uses_cons] at hJ
    simp only [CutTilt.refMap_cons, actTilt_cons, ih hJ.2, hs.act_tRight hJ.1 hb]

end Sample

namespace KernelSource.Good

private lemma dist_sup_aux {L : Type} [Lattice L] [Ranked L] (X : L) {Y W : L} (h : Y ≤ W) :
    rdist W (X ⊔ Y) =
      2 * (rk X - rk (X ⊓ W)) + rk W - rk (X ⊔ Y) := by
  have he := rk_sup_add_rk_inf W (X ⊔ Y)
  rw [rdist_eq]
  rw [sup_left_comm W X, sup_eq_left.mpr h] at he ⊢
  linarith only [rk_sup_add_rk_inf X W, he]

private lemma dist_box_aux {R : Arith} {A B : R.Bundle} (X : A.Cut)
    {Y : B.Cut} {W : (A.tensor B).Cut} (h : (tLeft A.gen).sub Y ≤ W) :
    dist W (X.boxPlus Y) =
      2 * (rk X * B.rank - rk ((tRight B.gen).sub X ⊓ W)) + rk W - rk (X.boxPlus Y) := by
  rw [dist_eq_rdist,Sb.boxPlus, dist_sup_aux _ h,Sb.rk_tRight_sub]
  rfl

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
  [UpperAPI] [CoreAPI] [SuccessiveAPI] [GermExactAPI]
  {k : KernelSource R G} (hk : k.Good s m)
  {A : R.Bundle} {J : CutTilt A.Cut}
include hk

omit [SuccessiveAPI] in
/-- Pick a right secant and use premium centered halfway along it. -/
lemma mark_proxy (ha : A.Neutral) (hJ : J.Uses (s.Core A))
    {v : ℝ} (hv : 0 ≤ v) {ε : ℝ} (hε : 0 < ε) :
    s.Proxy A ((A.degree + J.charges).mark v) 1 ε := by
  let D := A.degree + J.charges
  have hsec := (Degree.tiny_scale (s := 2) (by norm_num)).eventually
    (D.secant v (ε := ε/4) (by positivity))
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hsec⟩ := (hp.and hsec).exists
  obtain ⟨hr,he⟩ := A.testBid_mark J v
  have hl := D.capacity_mark v (v+h)
  apply Sample.Proxy.one _ hh
  refine (hk.premium_split ha (add_pos_of_nonneg_of_pos hv hh) hh hJ hr
    (ε := h*ε/2) (by positivity)).mono ?_
  rw [show v+h+h = v+2*h by ring,add_sub_cancel_right]
  unfold Arith.Bundle.testBid at he ⊢
  unfold D at *
  linarith only [hl,he,hsec]

lemma screens_mark [Arith.ChargeTensorAPI] (ha : A.Neutral) (hJ : J.Uses (s.Core A))
    {v : ℝ} (hv : 0 ≤ v) :
    s.Screens A (fun z =>
      (A.degree + (s.actTilt A z J).charges).mark (scale z * v)) := by
  intro ε hε
  obtain ⟨B,K,W,hpos,hc,hw,hkw,h⟩ := hk.mark_proxy ha hJ hv hε
  refine ⟨B,K,W,hpos,hc,hw,fun z => ?_⟩
  have hs := hk.sample.action
  have hkw' := (hs.act_le_act (hs.core_tLeft hc ha) hw z).mpr hkw
  rw [hs.act_tLeft hc ha] at hkw'
  have hJ' : (J.refMap (tRight B.gen).sub).Uses (s.Core (A.tensor B)) :=
    (CutTilt.uses_refMap ..).mpr (hJ.mono (fun _ hx => hs.core_tRight hx hc.neutral))
  have he := hk.mark_incidence hJ' hw z v
  rw [hs.actTilt_tRight hJ hc.neutral,
    hc.neutral.mark_tRight,hc.neutral.mark_tRight] at he
  rw [one_mul,dist_box_aux _ hkw,Sb.rk_boxPlus] at h
  rw [dist_box_aux _ hkw',he,Sb.rk_boxPlus,hk.mark_rk ha hJ z v,
    hs.rk_act hc,hs.rk_act hw]
  exact h

end KernelSource.Good

namespace Sample.Screens

private lemma bridge {L : Type} [PseudoMetricSpace L] {c : ℝ} {X Y X' Y' : L}
    (hx : dist Y X ≤ c) (hy : dist Y' X' ≤ c)
    {U : L} {d : ℝ} (hu : dist U X' ≤ d) :
    dist X U ≤ c + dist Y Y' + c + d :=
  (dist_triangle ..).trans (add_le_add ((dist_triangle4 X Y Y' X').trans
    (add_le_add (add_le_add ((dist_comm ..).trans_le hx) le_rfl) hy))
    ((dist_comm ..).trans_le hu))

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  {s : Sample P G} {A : R.Bundle} {X : TimeGroup G → A.Cut}

lemma continuous (hx : s.Screens A X) (hs : s.Action) : Continuous X := by
  refine continuous_iff_continuousAt.mpr (fun z => Metric.tendsto_nhds.mpr (fun ε hε => ?_))
  obtain ⟨B,K,W,hp,hk,hw,h⟩ := hx (ε/4) (by positivity)
  have ht := ((hw.continuous.tendsto z).dist tendsto_const_nhds).add
    (((hk.continuous.tendsto z).dist tendsto_const_nhds).const_mul A.rank)
    (b := A.rank * dist (s.act B z K) (s.act B z K))
    (a := dist (s.act (A.tensor B) z W) (s.act (A.tensor B) z W))
  rw [dist_self,dist_self,mul_zero,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hp (half_pos hε)))] with y hy
  have hu := bridge (h y) (h z) (A.dist_boxPlus_r B (X z) (s.act B y K) _)
  rw [dist_eq_rdist,rdist,Sb.gap_boxPlus_left,Sb.gap_boxPlus_left,← add_mul,hs.rk_act hk] at hu
  rw [← mul_lt_mul_iff_left₀ hp]
  refine hu.trans_lt ?_
  linarith only [hy]

variable [GermMaskAPI]

lemma matching (hx : s.Screens A X) (hs : s.Action) (hp : P.ValidOn s.uses) :
    s.Matching A X := by
  intro ε hε
  obtain ⟨B,K,W,hr,hk,hw,h⟩ := hx (ε/4) (by positivity)
  have ha : 0 ≤ A.rank := R.rank_nonneg _
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ > (0 : ℝ), (A.rank+1)*δ = (B.rank-rk K) * (ε/2) :=
    ⟨_/_,div_pos (mul_pos hr (half_pos hε)) (by positivity),mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨c,hc,hc'⟩ := hk.family.matching δ hδ
  obtain ⟨e,he,he'⟩ := hw.family.matching δ hδ
  refine ⟨min c e,lt_min hc he,?_⟩
  intro z γ hγ d hd hd'
  rw [γ.distance_eq]
  have hk' := hc' z γ hγ hd (hd'.trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (scale_pos _).le))
  have hw' := he' z γ hγ hd (hd'.trans
    (mul_le_mul_of_nonneg_right (min_le_right ..) (scale_pos _).le))
  rw [γ.distance_eq] at hk' hw'
  have hg := hγ.good hp
  let u n := z * (γ.theta s)⁻¹ * tauBack n
  let x (f : ℝ → TimeGroup G) := γ.bar A d fun n => X (f n)
  let k (f : ℝ → TimeGroup G) := γ.bar B d fun n => s.act B (f n) K
  let w (f : ℝ → TimeGroup G) := γ.bar (A.tensor B) d fun n => s.act (A.tensor B) (f n) W
  let z' := fun _ : ℝ => z
  let box (x : γ.Cut A d) (k : γ.Cut B d) := γ.left A B d x ⊔ γ.right A B d k
  have hbox (f) : dist (w f) (box (x f) (k f)) ≤ d * ((B.rank-rk K)*(ε/4)) := by
    unfold box x k
    rw [← hg.bar_boxPlus]
    refine (hg.dist_bar_le ..).trans ?_
    rw [max_eq_left hd.le]
    refine mul_le_mul_of_nonneg_left (le_of_tendsto' (γ.tendsto_lim_of_compact isCompact_Icc
      (.of_forall (fun _ => ⟨dist_nonneg,h _⟩))) (fun i => h (f i.1))) hd.le
  have hu : dist (box (x u) (k z')) (box (x u) (k u)) ≤ d*δ*A.rank := by
    apply ((le_add_of_nonneg_right (rdist_nonneg ..)).trans (rdist_sup_add_rdist_inf ..)).trans
    rw [rdist_self, zero_add, ((γ.cyl_right A B).scales d).map_rdist]
    exact mul_le_mul_of_nonneg_right hk' ha
  have hscale : dist (box (x z') (k z')) (box (x u) (k z')) =
      dist (x z') (x u) * (B.rank-rk K) := by
    have h := (hg.sup_right A B d (fun _ => s.act B z K)).map_rdist (x z') (x u)
    rw [γ.lim_const,hs.rk_act hk] at h
    exact h
  have hb := bridge (hbox z') (hbox u) hu
  rw [hscale] at hb
  change dist (w z') (w u) ≤ _ at hw'
  exact (mul_le_mul_iff_left₀ hr).mp (hb.trans (by
    linarith only [hw',congrArg (d * ·) hδ']))

end Sample.Screens

lemma Arith.Bundle.mark_bound {R : Arith} [Arith.Ambient R] (A : R.Bundle) (J : CutTilt A.Cut)
    {v : ℝ} (hv : 0 ≤ v) :
    (↑(-(v*A.rank)) : EReal) ≤ A.d ((A.degree + J.charges).mark v) := by
  obtain ⟨hr,h⟩ := A.testBid_mark J v
  rw [← hr.valD_eq,EReal.coe_le_coe_iff]
  have h' := (Degree.capacity_nonneg ..).trans_eq h.symm
  rw [Arith.Bundle.testBid] at h'
  have hx := (J.charge_nonneg _).trans (sub_nonneg.mp h')
  linarith only [hx,mul_le_mul_of_nonneg_left
    ((rk_mono (a := (A.degree + J.charges).mark v) le_top).trans_eq
      (show _ = A.rank from Sb.rk_top _)) hv]

lemma OptimizationAPI.of_inputs [UpperAPI] [CoreAPI] [SuccessiveAPI] [GermAPI]
    [Arith.ChargeTensorAPI] :
    OptimizationAPI := by
  constructor
  intro G _ _ _ _ _ _ _ _ R _ P s m k hk
  have hs := hk.sample.action
  refine ⟨hs,fun hx => hk.d_translate hx, ?_⟩
  intro A ha J hJ v
  rcases le_total v 0 with h|h
  · refine ⟨⊥,hs.core_bot ha, ⟨le_rfl,le_top⟩,?_⟩
    rw [Degree.reward_bot,Degree.optVal_bot,ha.capacity_zero _ _ h,EReal.coe_zero]
  have hx := hk.screens_mark ha hJ h
  refine ⟨_,?_, ⟨bot_le,le_top⟩, (Degree.reward_mark _ v).trans (Degree.optVal_bot ..).symm⟩
  refine ⟨_, ⟨ha, fun z => (A.testBid_mark _ _).1.visible, hx.continuous hs, ?_,
    hx.matching hs hk.sample.places⟩, ?_⟩
  · intro z ε hε
    have ht : Tendsto (fun n => scale (z * tauBack n)*v*A.rank) atTop (𝓝 0) := by
      simp only [scale_mul,scale_tauBack]
      simpa using (((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
        (scale z)).mul_const v).mul_const A.rank
    filter_upwards [ht.eventually (ge_mem_nhds hε)] with n hn
    rw [zero_sub]
    exact ⟨_, (dist_self _).trans_le hε.le,
      (EReal.coe_le_coe_iff.mpr (neg_le_neg hn)).trans
        (A.mark_bound _ (mul_nonneg (scale_pos _).le h))⟩
  · simp [Sample.actTilt_one hJ]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
