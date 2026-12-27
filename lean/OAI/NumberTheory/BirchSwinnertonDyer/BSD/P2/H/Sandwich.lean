module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Pairing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Measure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Length
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Neutral
import OAI.NumberTheory.BirchSwinnertonDyer.FMSubobject
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.ToScoreMetric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Path

/-!
# Degree sandwiches
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
open SharedCat _root_.CategoryTheory CategoryTheory Limits MeasureTheory
open scoped SimpleScore Score

variable {A : Arith} {X : A.C}

namespace Modification
variable {f g : SimpleScore (Cut X)} {U : Cut X}

private theorem expand_deg (c : ℝ) (f : SimpleScore (Cut X)) (U : Cut X) :
    c * f.toScore.deg U =
    ∑ s ∈ f.grid,
      (c * s * size (f.level s ⊓ U) - c * s * size (f.strict s ⊓ U)) := by
  have h : f.toScore.deg U = f.lovasz (fun V => size (V ⊓ U)) := by
    rw [Score.deg_layer f.bounded_toScore.l1, SimpleScore.lovasz]
    congr 1
    funext s
    by_cases hs : s ≤ 0 <;> simp [hs]
  rw [h, ← f.sum_weighted_jump _ f.grid_grid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [SimpleScore.jump]; ring

private theorem expand_gain [Bundle X] (P : Subobject X) (U : Cut X)
    (f : SimpleScore (Cut X)) :
    gain P U = ∑ s ∈ f.grid,
      (gain P (f.level s ⊓ U) - gain P (f.strict s ⊓ U)) := by
  refine Eq.trans ?_ (f.sum_jump (fun V => gain P (V ⊓ U)) f.grid_grid).symm
  simp [gain_bot]

theorem lower_gain [Bundle X] (v : Shift A) (hf : f.Rational) (hn : f ≤ 0)
    (hu : Rational U) :
    v.weight * f.toScore.deg U ≤ gain (v.patch f) U := by
  rw [expand_deg, expand_gain _ U f]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : s ≤ 0
  · have hv := (hf s).inf hu
    have hw := (hf.strict s).inf hu
    have h : sat (f.level s ⊓ U) ⊓ (v (-s)).down X ≤ v.patch f := by
      rw [inf_comm, ← Depth.onSub_of_saturated _ _ hv.saturated]
      exact ((v _).onSub_mono (hv.sat_mono (hf s) inf_le_left)).trans (v.onSub_le_patch ..)
    have hh := gain_delta_le hw hv (inf_le_inf (f.strict_le_level _) le_rfl)
      (by simp) (v.liftCut_patch f) (hle := h.trans le_sup_right)
    rwa [gain_down hv, gain_down hw, v.cost_apply (neg_nonneg.mpr hs), mul_neg, neg_neg] at hh
  · have hl := hn s
    rw [SimpleScore.level_zero, _root_.ite_eq_right hs, le_bot_iff] at hl
    rw [hl, bot_unique ((f.strict_le_level _).trans hl.le)]
    simp

private theorem depth_bound [Neutral X] {P : Subobject X} {V : Cut X}
    (d : Depth A) (hu : Clear U) (hv : Clear V) (h : IsCompl U V)
    (hp : P ≤ sat U ⊔ d.down X) :
    sat V ⊓ P ≤ d.down X := by
  have htop : sat U ⊔ sat V = ⊤ := by rw [← hu.sat_sup hv, h.sup_eq_top, sat_top]
  have hbot : sat U ⊓ sat V = ⊥ := by
    rw [← hu.rational.sat_inf hv.rational, h.inf_eq_bot, sat_bot]
  rw [← d.onSub_top, ← htop, d.onSub_sup, ← sup_assoc,
      sup_eq_left.mpr (d.onSub_le _)] at hp
  apply le_trans (inf_le_inf le_rfl hp)
  rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ (d.onSub_le _), hbot, sup_bot_eq]
  exact d.onSub_le_down _

theorem upper_gain [Neutral X] (v : Shift A) (hf : f.Clear) (hn : f ≤ 0)
    (hg : g.Clear) (ho : f + g = 0) (hu : Rational U) :
    gain (v.patch f) U ≤ -v.weight * g.toScore.deg U := by
  have ho' (s) : IsCompl (f.strict (-s)) (g.level s) := by
    have hh : f.toScore + g.toScore = 0 := by rw [← SimpleScore.toScore_add, ho]; simp
    simpa using (Score.add_eq_zero_iff ..).mp hh (-s)
  have hz : g.level 0 = ⊤ := by
    have hh := (ho' 0).sup_eq_top
    rwa [neg_zero, (SimpleScore.le_const_iff ..).mp hn, bot_sup_eq] at hh
  rw [expand_deg, expand_gain _ U g]
  apply Finset.sum_le_sum
  intro s _
  by_cases hs : 0 ≤ s
  · have hv := (hg.rational s).inf hu
    have hw := (hg.rational.strict s).inf hu
    have hd : sat (g.level s ⊓ U) ⊓ v.patch f ≤ (v s).down X := by
      exact le_trans (inf_le_inf (hv.sat_mono (hg.rational s) inf_le_left) le_rfl)
        (depth_bound (v s) (hf.strict _) (hg _) (ho' _) (by
          simpa using v.patch_le_test hf.rational (-s)))
    have hh := gain_delta_le hw hv (inf_le_inf (g.strict_le_level _) le_rfl)
      (v.liftCut_patch f) (by simp) (hle := hd.trans le_sup_right)
    rwa [gain_down hv, gain_down hw, v.cost_apply hs, ← neg_mul] at hh
  · have hs' : g.strict s = ⊤ := top_unique (hz.ge.trans (g.level_le_strict (not_le.mp hs)))
    rw [hs', top_unique (hs'.ge.trans (g.strict_le_level s))]
    simp

end Modification

section
variable [Bundle X] {U : Cut X} {P : Subobject X}

omit [Bundle X] in
private theorem size_push_arrow (T : Subobject X) (V : Cut (T : A.C)) :
    size (pushCut T.arrow V) = size V := by
  rw [size_pushCut, pullCut_bot_of_mono]
  simp

theorem subdeg_le_deg_tone (hp : liftCut P = ⊤) (hu : Rational U) :
    subdeg (sat U ⊓ P) ≤ (tone P).deg U := by
  let T := sat U ⊓ P
  have hT : pushCut T.arrow ⊤ = U := by
    rw [pushCut_arrow_top, show T = _ from rfl, liftCut_inf, hp, hu.liftCut_sat, inf_top_eq]
  rw [subdeg, ← trace_pitch, Score.trace_layer (l1_pitch (T : A.C)), Score.deg_layer (l1_tone hp)]
  refine integral_mono (l1_pitch (T : A.C)).integrable_layer ((l1_tone hp).integrable_deg_layer U)
    (fun s => ?_)
  rw [← size_push_arrow T, ← size_push_arrow T ⊤, hT]
  gcongr
  apply size_mono
  apply le_inf
  · exact pitch_le_tone hp T.arrow
      (by rw [imageSubobject_mono, Subobject.mk_arrow]; exact inf_le_right) _
  · exact (pushCut_mono _ le_top).trans hT.le

theorem subdeg_eq_deg_tone (hp : liftCut P = ⊤) (s : ℝ) :
    subdeg (sat ((tone P).level s) ⊓ P) = (tone P).deg ((tone P).level s) := by
  have h0 : deg (kernel P.arrow) = 0 := by
    have h := (rational_top X).cutDeg_pull P.arrow
    rw [imageSubobject_mono, Subobject.mk_arrow, sat_top, inf_top_eq,
        pullCut_top, cutDeg_top, subdeg] at h
    exact (add_eq_left.mp h.symm)
  rw [inf_comm, ← add_zero (subdeg _), ← h0]
  have he := (rational_level_tone hp s).cutDeg_pull P.arrow
  rw [imageSubobject_mono, Subobject.mk_arrow] at he
  rw [← he]
  have h := Score.deg_own (l1_tone hp) s
  rw [law_tone hp, level_tone hp, level_pitch, size_push_arrow] at h
  simp_rw [sub_eq_add_neg] at h
  rw [← H0_eq_integral, ← cutChi_geCut, cutChi] at h
  rw [level_tone hp, pullCut_pushCut_of_mono, level_pitch]
  linarith

end

namespace Region
open Modification
variable {ι : Type*} [Fintype ι] (R : Region A ι)
    {f g : ι → SimpleScore (Cut X)}

omit [Fintype ι] in
private theorem eff (f : ι → SimpleScore (Cut X)) :
    ∃ a : ι → ℝ, ∀ i, (f i).shift (-a i) ≤ 0 := by
  refine ⟨fun i => (f i).separates.choose, fun i => ?_⟩
  rw [SimpleScore.zero_eq, SimpleScore.le_const_iff, SimpleScore.strict_shift, zero_sub, neg_neg]
  exact bot_unique (((f i).strict_le_level _).trans (f i).separates.choose_spec.le)

theorem le_deg_hn [Bundle X] (hf : ∀ i, (f i).Rational) {U : Cut X}
    (hu : Rational U) :
    cutDeg U + ∑ i, R.weight i * (f i).toScore.deg U ≤ (R.hn f).deg U := by
  obtain ⟨a,ha⟩ := eff f
  rw [R.hn_as_tone hf ha, Score.deg_shift (l1_tone (R.liftCut_modify _))]
  apply le_trans _ (add_le_add_left (subdeg_le_deg_tone (R.liftCut_modify _) hu) _)
  rw [← sub_le_iff_le_add, add_sub_assoc, add_comm, ← le_sub_iff_add_le]
  change _ ≤ gain _ U
  rw [gain_modify, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_trans _ (lower_gain (R.shift i) ((hf i).shift _) (ha i) hu)
  rw [SimpleScore.toScore_shift, Score.deg_shift (f i).bounded_toScore.l1]
  unfold weight
  exact le_of_eq (by ring)

variable [Neutral X]

theorem deg_hn_le (hf : ∀ i, (f i).Clear) (hg : ∀ i, (g i).Clear)
    (ho : ∀ i, f i + g i = 0) {U : Cut X}
    (hu : ∃ s, U = (R.hn f).level s) :
    (R.hn f).deg U ≤ cutDeg U + ∑ i, -R.weight i * (g i).toScore.deg U := by
  obtain ⟨a,ha⟩ := eff f
  obtain ⟨s,hs⟩ := hu
  have hur : Rational U := hs ▸ R.rational_level_hn _ _
  rw [R.hn_as_tone (fun i => (hf i).rational) ha] at hs ⊢
  rw [Score.level_shift] at hs
  rw [Score.deg_shift (l1_tone (R.liftCut_modify _)), hs,
      ← subdeg_eq_deg_tone (R.liftCut_modify _), ← hs,
      ← le_sub_iff_add_le, add_sub_assoc, add_comm, ← sub_le_iff_le_add]
  change gain _ U ≤ _
  rw [gain_modify, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hop : (f i).shift (-a i) + (g i).shift (a i) = 0 := by
    rw [SimpleScore.shift_add, SimpleScore.add_shift, ho]
    simp; rfl
  apply le_trans (upper_gain _ ((hf i).shift _) (ha i) ((hg i).shift _) hop hur)
  rw [SimpleScore.toScore_shift, Score.deg_shift (g i).bounded_toScore.l1]
  unfold weight
  exact le_of_eq (by ring)

omit [Neutral X] in
private theorem sum_layer (w : ι → ℝ) (f : ι → SimpleScore (Cut X))
    {x : Score (Cut X)} (hx : x.L2) :
    let F := fun t => (∑ i, w i * (f i).toScore.deg (x.level t)) -
      if t ≤ 0 then ∑ i, w i * (f i).trace else 0
    Integrable F ∧ (∑ i, w i * (f i).toScore.inner x) = ∫ t, F t := by
  intro F
  have he (t) : F t = ∑ i, w i * ((f i).toScore.deg (x.level t) -
      if t ≤ 0 then (f i).toScore.trace else 0) := by
    by_cases ht : t ≤ 0 <;> simp [F, ht, mul_sub, Finset.sum_sub_distrib]
  rw [funext he]
  have hi := fun i => ((f i).bounded_toScore.l2.integrable_layer hx).const_mul (w i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl (fun i _ => by rw [integral_const_mul,
    Score.inner_layer (f i).bounded_toScore.l2 hx])

theorem le_inner_hn (hf : ∀ i, (f i).Rational)
    {x : Score (Cut X)} (hx : x.Hyaline) (hx' : x.L2) :
    (∑ i, R.weight i * (f i).toScore.inner x) ≤ (R.hn f).inner x := by
  rw [(sum_layer R.weight f hx').2, Score.inner_layer (R.bounded_hn hf).l2 hx']
  refine integral_mono (sum_layer R.weight f hx').1
    ((R.bounded_hn hf).l2.integrable_layer hx') (fun t => ?_)
  rw [R.trace_hn hf, deg_eq_zero, zero_add]
  apply sub_le_sub_right
  simpa only [(hx t).2, zero_add] using R.le_deg_hn hf (hx t).rational

theorem inner_hn_le (hf : ∀ i, (f i).Clear) (hg : ∀ i, (g i).Clear)
    (ho : ∀ i, f i + g i = 0) :
    (R.hn f).inner (R.hn f) ≤ ∑ i, -R.weight i * (g i).toScore.inner (R.hn f) := by
  have hfr := fun i => (hf i).rational
  have hl := (R.bounded_hn hfr).l2
  have ht : (R.hn f).trace = ∑ i, -R.weight i * (g i).trace := by
    rw [R.trace_hn hfr, deg_eq_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_mul, ← mul_neg]
    congr 1
    rw [eq_neg_iff_add_eq_zero, ← SimpleScore.trace_add, ho]
    simp
  rw [Score.inner_layer hl hl, (sum_layer (fun i => -R.weight i) g hl).2]
  refine integral_mono (hl.integrable_layer hl)
    (sum_layer (fun i => -R.weight i) g hl).1 (fun t => ?_)
  rw [ht]
  apply sub_le_sub_right
  exact (R.deg_hn_le hf hg ho ⟨_,rfl⟩).trans (add_le_of_nonpos_left (cutDeg_nonpos _))

theorem cutDeg_level_hn_ge (hf : ∀ i, (f i).Rational)
    {a b : ι → ℝ} (ha : ∀ i, SimpleScore.const (a i) ≤ f i)
    (hb : ∀ i, f i ≤ SimpleScore.const (b i)) (s : ℝ) :
    ((∑ i, R.weight i * a i) - (∑ i, R.weight i * b i)) * size ((R.hn f).level s) ≤
      cutDeg ((R.hn f).level s) := by
  have h := Score.deg_mono (Score.L1.const _) (R.l1_hn f)
    (R.const_le_hn hf ha) ((R.hn f).level s)
  have hb' (i) : (f i).shift (-b i) ≤ 0 := by
    simpa [SimpleScore.zero_eq] using SimpleScore.shift_mono (a := -b i) (hb i) le_rfl
  rw [R.hn_as_tone hf hb', Score.level_shift] at h ⊢
  rw [Score.deg_const, Score.deg_shift (l1_tone (R.liftCut_modify _)),
      ← subdeg_eq_deg_tone (R.liftCut_modify _)] at h
  rw [sub_mul]
  apply le_trans (sub_le_iff_le_add.mpr h)
  apply subdeg_le inf_le_left
  rw [liftCut_inf, liftCut_modify, inf_top_eq]

end Region
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
