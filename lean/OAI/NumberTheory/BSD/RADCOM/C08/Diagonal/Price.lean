module
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PriceTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.StarTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.AlgebraTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Integral
import OAI.NumberTheory.BSD.RADCOM.C03.Clear.Basic
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernel
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Mass
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08
open Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR Filter Topology

section
variable [AlgebraTheory] [CoreTheory] [SectionTheory] [StarTheory.{0}]
  {W : Coh} [W.Core] [W.Scaled] {G : QGroup}
  {T S : Kernel W G} {R : Rotor W G} [R.Law] [R.HasTapes]
  {P Q : Profile G}


set_option linter.unusedSectionVars false

private lemma pair_unit
    (hT : T.Normal R) (hS : S.Input R) (hp : P.Lsc) :
    len (T.diag S P) = W.cap S.obj (S.ker P) T.width := by
  let N : KNet W G Unit :=
    ⟨S.obj, (W.η.ob S.obj).full, fun _ => S, fun _ => 1, fun _ => (W.η.ob S.obj).id⟩
  have h : N.Input R :=
    ⟨⟨hS.neutral.clear_full.reg, fun _ => hS.toBasic, fun _ => W.neutral_one.bundle,
      fun _ => by dsimp [N]; rw [mul_one]; exact W.integral_id hS.neutral.bundle⟩,
      fun _ => hS⟩
  have hc : N.Clear := ⟨hS.neutral.clear_full, fun _ => W.neutral_one⟩
  have e := hT.star_spec.clear h hc (fun _ => hp) 1
  unfold KNet.kernel KNet.diag at e
  dsimp [N] at e
  rw [Z.R_one, Coh.capAt_one, meets_const, meets_const, Profile.rt_one, W.η.ob_one, full_one,
      mul_one, mul_one, Ob.comap_id, inf_of_le_left (hS.ker_le P), inf_of_le_right (hS.ker_le P),
      ← id_mul, Ob.comap_id, ← full_mul, ← W.η.ob_mulT] at e
  have d := (hT.diag hS.toBasic).diag_le P
  rwa [inf_of_le_left d, inf_of_le_right d, eq_comm] at e

private lemma pair (hT : T.Input R) (hS : S.Input R) (hp : P.Lsc) :
    len (T.diag S P) = T.ρ * W.cap S.obj (S.ker P) T.width := by
  obtain ⟨A, _, _, ha, _, har, _⟩ := Coh.Scaled.exists_scale (W := W) _ (inv_pos.mpr hT.ρ_pos)
  have n : (T.amplify A).Normal R :=
    ⟨hT.amplify ha (har.symm ▸ inv_pos.mpr hT.ρ_pos),
     by rw [Kernel.amplify_ρ, har, inv_mul_cancel₀ hT.ρ_pos.ne']⟩
  have d := hT.diag hS.toBasic
  have e := pair_unit n hS hp
  rw [d.amplify, Cut.len_mul le_rfl (d.diag_le P),
      show len (W.η.ob A).full = _ from har] at e
  exact (inv_mul_eq_iff_eq_mul₀ hT.ρ_pos.ne').mp e

private lemma pair_symm (hT : T.Input R) (hS : S.Input R) (hp : P.Lsc) :
    T.ρ * W.cap S.obj (S.ker P) T.width =
      S.ρ * W.cap T.obj (T.ker P.rev) S.width := by
  have d := hT.diag hS.toBasic
  rw [← pair hT hS hp, ← pair hS hT hp.rev, ← d.swap, (mono_swap ..).len_map]
  rw [src_swap, ← W.η.ob_mulT]
  exact d.diag_le P

variable {v w : ℝ}

private def deficit (R : Rotor W G) (w : ℝ) (P : Profile G) (v : ℝ) : ℝ :=
  v * max (max w 0 - P.mass) 0 - W.cap (R.tape w).obj ((R.tape w).ker P) v

private lemma deficit_rev (R : Rotor W G) [R.Law] [R.HasTapes] (w : ℝ)
    (hp : P.Lsc) (hv : 0 ≤ v) :
    deficit R w P v = v * max (max w 0 - P.mass) 0 -
      W.cap (R.tape v).obj ((R.tape v).ker P.rev) (max w 0) := by
  unfold deficit
  congr 1
  simpa only [R.tape_ρ, one_mul, R.tape_width, max_eq_left hv] using
    pair_symm (R.tape_input v) (R.tape_input w) hp

private lemma deficit_eq (hT : T.Input R) (hw : T.width = max w 0) (hp : P.Lsc) (hv : 0 ≤ v) :
    deficit R w P v =
      (v * len (T.ker P) - W.cap T.obj (T.ker P) v) / T.ρ := by
  have e := pair_symm (R.tape_input v) hT hp
  rw [R.tape_ρ, one_mul, R.tape_width_of_nonneg hv, hw] at e
  rw [deficit_rev R w hp hv, e, hT.len_ker, hw, eq_div_iff hT.ρ_pos.ne']
  ring

private lemma cap_rt (hT : T.Input R) (P : Profile G) (z : Z G) (v : ℝ) :
    W.cap T.obj (T.ker (P.rt z)) (z.R * v) = z.R * W.cap T.obj (T.ker P) v := by
  rw [← hT.tr_ker, (hT.core P).cap_tr]

variable (R)

private lemma deficit_right (w : ℝ) (P : Profile G) (z : Z G) (v : ℝ) :
    deficit R w (P.rt z) (z.R * v) = z.R * deficit R w P v := by
  unfold deficit
  rw [P.mass_rt, cap_rt (R.tape_input _), mul_sub, mul_assoc]

private lemma deficit_left (w : ℝ) (hp : P.Lsc) (z : Z G) (hv : 0 ≤ v) :
    deficit R (z.R * w) ((P.rev.rt z).rev) v = z.R * deficit R w P v := by
  have mass : ((P.rev.rt z).rev).mass = z.R * P.mass := by
    rw [Profile.mass_rev, Profile.comass_rt, Profile.comass_rev]
  have max_eq (a : ℝ) : max (z.R * a) 0 = z.R * max a 0 := by
    rw [mul_max_of_nonneg _ _ z.R_pos.le, mul_zero]
  rw [deficit_rev R _ (hp.rev.rt z).rev hv, deficit_rev R _ hp hv, Profile.rev_rev,
      mass, max_eq, cap_rt (R.tape_input _), ← mul_sub, max_eq]
  ring

private lemma deficit_scale (w : ℝ) (hp : P.Lsc) {r : ℝ} (hr : 0 < r) (hv : 0 ≤ v) :
    deficit R (r * w) (P.scale r) (r * v) = r^2 * deficit R w P v := by
  let z : Z G := Z.tau (Real.log r)
  have ltv : P.ltv z⁻¹ = P.rt z⁻¹ := by
    ext
    rw [Profile.ltv_apply, Profile.rt_apply, inv_inv]
    exact congrArg _ (Z.tau_comm ..)
  rw [← show z.R = r from Real.exp_log hr, sq, mul_assoc, ← deficit_left R w hp z hv,
      ← deficit_right, Profile.rev_rt, Profile.rev_rev, ltv,
      Profile.rt_scale, Profile.rt_inv_cancel']

private lemma deficit_ltv (w : ℝ) (hp : P.Lsc) (z : Z G) (hv : 0 ≤ v) :
    deficit R w (P.ltv z) (z.R * v) = z.R * deficit R w P v := by
  have e := deficit_scale R (z⁻¹.R * w) ((hp.rev.rt z⁻¹).rev) z.R_pos hv
  rw [deficit_left R w hp _ hv, Profile.rev_rt, Profile.rev_rev, inv_inv,
      Profile.scale_scale _ (Z.R_pos _).le z.R_pos.le, Z.R_inv,
      mul_inv_cancel₀ z.R_ne_zero, Profile.scale_one,
      mul_inv_cancel_left₀ z.R_ne_zero, sq, mul_assoc, mul_inv_cancel_left₀ z.R_ne_zero] at e
  exact e

private lemma cost_lsc (hT : T.Basic) : LowerSemicontinuous T.cost := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  induction c with
  | top => simp
  | bot =>
    convert isClosed_empty (X := Profile G) using 1
    ext
    simp [T.cost_ne_bot]
  | coe c =>
    have h := Coh.Metric.closed hT.neutral.bundle
    convert h.preimage (hT.continuous_ker.prodMk
      (continuous_const (y := -(c * T.ρ)))) using 1
    ext P
    change T.cost P ≤ c ↔ W.Reg T.obj (T.ker P) ∧ -(c * T.ρ) ≤ W.deg T.obj (T.ker P)
    unfold Kernel.cost
    split
    · rw [EReal.coe_le_coe_iff, div_le_iff₀ hT.ρ_pos, neg_le, and_iff_right ‹_›]
    · simp [*]

private lemma cost_zero_of_clear {w : ℝ}
    (h : W.Clear (R.tape w).obj ((R.tape w).ker P)) : R.price.cost w P = 0 := by
  change (R.tape w).cost P = _
  rw [Kernel.cost_of_reg _ h.reg, h.eq]
  simp

private lemma cost_zero (hw : w ≤ P.mass) : R.price.cost w P = 0 := by
  have t := R.tape_normal w
  refine cost_zero_of_clear R ?_
  rw [(t.ker_eq_bot _).mpr (max_le hw P.mass_nonneg)]
  exact t.neutral.clear_bot

private lemma cost_lower (hp : P.Lsc) (w : ℝ) :
    ↑((w - P.mass) * P.comass : ℝ) ≤ R.price.cost w P := by
  change _ ≤ (R.tape w).cost P
  unfold Kernel.cost
  split
  · rw [EReal.coe_le_coe_iff, R.tape_ρ, div_one, mul_comm]
    have t := R.tape_normal w
    have e := t.nonpos hp ‹_› le_rfl
    rw [t.len_eq] at e
    refine le_trans ?_ (le_neg_iff_add_nonpos_left.mpr e)
    exact mul_le_mul_of_nonneg_left
      ((sub_le_sub_right (le_max_left ..) P.mass).trans (le_max_left ..)) P.comass_nonneg
  · exact le_top

private structure DeficitLaw : Prop where
  tendsto {P : Profile G} {T : Kernel W G} (hT : T.Input R) (hp : P.Lsc)
      {w : ℝ} (hw : T.width = max w 0) :
    Tendsto (fun v => (deficit R w P v : EReal)) atTop (𝓝 (T.cost P))
  nonneg (w : ℝ) (P : Profile G) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ deficit R w P v
  concave {P : Profile G} (hp : P.Lsc) {v : ℝ} (hv : 0 ≤ v) :
    ConcaveOn ℝ (Set.Ici P.mass) (fun w => deficit R w P v)

namespace DeficitLaw
variable {R} (h : DeficitLaw R)
include h

private lemma limit (hp : P.Lsc) (w : ℝ) :
    Tendsto (fun v => (deficit R w P v : EReal)) atTop (𝓝 (R.price.cost w P)) :=
  h.tendsto (R.tape_input w) hp rfl

private lemma shift (hp : P.Lsc) (hq : Q.Lsc) {x b r : ℝ} (hr : 0 < r)
    (hk : ∀ {v}, 0 ≤ v → deficit R x Q (r * v) = b * deficit R w P v) :
    R.price.cost x Q = ↑b * R.price.cost w P := by
  refine tendsto_nhds_unique ((h.limit hq x).comp (tendsto_id.const_mul_atTop hr)) ?_
  refine (EReal.Tendsto.const_mul (h.limit hp w) (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with v hv
  exact (EReal.coe_mul ..).symm.trans (congrArg _ (hk hv).symm)

private lemma regular (hp : P.Lsc) (hw : P.mass < w)
    (hc : R.price.cost w P ≠ ⊤) : R.price.Regular P := by
  refine ⟨hp, fun x => ?_⟩
  rcases le_total x P.mass with hx | hx
  · rw [cost_zero R hx]; simp
  obtain ⟨y, hy, a, b, ha, hb, hab, e⟩ :
      ∃ y, P.mass ≤ y ∧ w ∈ openSegment ℝ x y := by
    rcases lt_trichotomy x w with hi|rfl|hi
    · obtain ⟨y,h⟩ := exists_gt w
      exact ⟨y, (hw.trans h).le, Ioo_subset_openSegment ⟨hi, h⟩⟩
    · exact ⟨x, hw.le, left_mem_openSegment_iff.mpr rfl⟩
    · refine ⟨P.mass, le_rfl, ?_⟩
      rw [openSegment_symm]
      exact Ioo_subset_openSegment ⟨hw, hi⟩
  have ineq : ↑a * R.price.cost x P ≤ R.price.cost w P := by
    refine le_of_tendsto_of_tendsto (EReal.Tendsto.const_mul (h.limit hp x)
      (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))) (h.limit hp w) ?_
    filter_upwards [eventually_ge_atTop 0] with v hv
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, ← e]
    refine le_trans ?_ ((h.concave hp hv).2 hx hy ha.le hb.le hab)
    exact le_add_of_nonneg_right (mul_nonneg hb.le (h.nonneg _ _ hv))
  intro he
  rw [he, EReal.mul_top_of_pos (EReal.coe_pos.mpr ha)] at ineq
  exact hc (top_unique ineq)

omit h in
private lemma fin_iff : R.price.cost w P ≠ ⊤ ↔
    W.Reg (R.tape w).obj ((R.tape w).ker P) :=
  Kernel.cost_ne_top _

private lemma basic : R.price.Basic where
  nonneg _ w := (R.tape_normal w).cost_nonneg _
  eq_zero _ := cost_zero _
  zero w := cost_zero_of_clear _ (by
    rw [(R.tape_normal w).ker_zero]; exact (R.tape_normal w).neutral.clear_full)
  lower := cost_lower _
  rt hp w z := h.shift hp (hp.rt z) z.R_pos fun _ => deficit_right R w _ z _
  ltv hp w z := h.shift hp (hp.ltv z) z.R_pos fun hv => deficit_ltv R w hp z hv
  scale hp w _ hr := h.shift hp (hp.scale _) hr fun hv => deficit_scale R w hp hr hv
  regular hp := h.regular hp
  regular_sup hp hq := by
    refine ⟨hp.lsc.sup hq.lsc, fun w => fin_iff.mpr ?_⟩
    rw [(R.tape_normal w).ker_sup]
    exact (fin_iff.mp (hp.finite w)).inf (fin_iff.mp (hq.finite w))
  regular_inf {P Q} hp hq := by
    obtain ⟨w, hw⟩ := exists_gt (P ⊔ Q).mass
    refine h.regular (hp.lsc.inf hq.lsc)
      ((Profile.mass_mono (inf_le_left.trans le_sup_left)).trans_lt hw) (fin_iff.mpr ?_)
    rw [(R.tape_normal w).ker_inf P Q (hw.le.trans (le_max_left ..))]
    exact (fin_iff.mp (hp.finite w)).sup (fin_iff.mp (hq.finite w))
  exists_thin ε he := by
    obtain ⟨w, hw⟩ := exists_gt ε
    obtain ⟨F, hF⟩ := (R.tape_normal w).exists_focus
      ((he.trans hw).trans_le (le_max_left ..)) 1 ε he
    exact ⟨F, h.regular hF.lsc (hF.mass_le.trans_lt hw) (fin_iff.mpr hF.reg),
      hF.mass_pos, hF.thin⟩

private lemma priceSpec : R.PriceSpec where
  len_diag hT hS := pair hT hS
  cost hT _ hp _ hw := tendsto_nhds_unique (h.tendsto hT hp hw) (h.limit hp _)
  basic := h.basic
  lsc w := cost_lsc (R.tape_normal w).toBasic

end DeficitLaw

private lemma deficitLaw : DeficitLaw R where
  tendsto {P T} hT hp _ hw := by
    have a := hT.neutral.bundle
    suffices Tendsto (fun v => ↑(-(W.cap T.obj (T.ker P) v - v * len (T.ker P)) / T.ρ : ℝ))
        atTop (𝓝 (T.cost P)) by
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with v hv
      simp only [deficit_eq hT hw hp hv, neg_sub]
    unfold Kernel.cost
    split
    · exact EReal.tendsto_coe.mpr ((a.tendsto_cap_sub ‹_›).neg.div_const _)
    · refine EReal.tendsto_coe_nhds_top_iff.mpr ?_
      simp only [div_eq_mul_inv]
      exact (tendsto_neg_atBot_atTop.comp (a.tendsto_cap_sub_atBot ‹_›)).atTop_mul_const
        (inv_pos.mpr hT.ρ_pos)
  nonneg w P _ hv := by
    have t := R.tape_normal w
    refine sub_nonneg.mpr ?_
    simpa only [t.len_eq, R.tape_width] using t.neutral.cap_le_mul ((R.tape w).ker P) hv
  concave {P} hp v hv := by
    have c := convex_Ici (𝕜 := ℝ) P.mass
    refine (ConcaveOn.sub
      (((concaveOn_id c).sub (convexOn_const P.mass c)).smul hv)
      (((R.tape_normal v).neutral.bundle.convexOn_cap ((R.tape v).ker P.rev)).subset
        (Set.subset_univ _) c)).congr (fun w hw => ?_)
    change P.mass ≤ w at hw
    rw [deficit_rev R _ hp hv, max_eq_left (P.mass_nonneg.trans hw),
      max_eq_left (sub_nonneg.mpr hw)]
    rfl

end

public theorem priceTheory
    [AlgebraTheory] [CoreTheory] [SectionTheory] [StarTheory.{0}] : PriceTheory where
  spec R := (deficitLaw R).priceSpec

end OAI.NumberTheory.BSD.RADCOM.C08
