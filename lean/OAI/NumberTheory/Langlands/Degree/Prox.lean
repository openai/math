module

public import OAI.NumberTheory.Langlands.ProxDefs
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.Degree.CompatDefs
public import OAI.NumberTheory.Langlands.EN.IsHN
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.Degree.LovaszUSC
import OAI.NumberTheory.Langlands.Degree.CompatBounds
import OAI.NumberTheory.Langlands.LovaszMajorant
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import Mathlib.Data.EReal.Inv
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration

/-!
# Proximal points for Lovász cost

Assume `D.hn.L2`. Verify the supporting certificate directly by
majorization for the tilted degree (giving equality on levels too).
-/

public section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Degree

open Geometry.Langlands

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {D : Degree L} {t : ℝ}

open scoped NNReal

lemma cost_ind (D : Degree L) (z : L) : D.cost (.ind z) = -D z :=
  congrArg Neg.neg (D.lovasz_ind z)

lemma cost_constant (D : Degree L) (a : ℝ) :
    D.cost (.constant a) = -↑(a * D.total) :=
  congrArg Neg.neg (D.lovasz_constant a)

lemma cost_zero (D : Degree L) : D.cost 0 = 0 := by
  change D.cost (.constant 0) = _
  rw [cost_constant, zero_mul, EReal.coe_zero, neg_zero]

lemma cost_dilate (D : Degree L) (ht : 0 ≤ t) (x : Score2 L) :
    D.cost (dilate t x) = ↑t * D.cost x := by
  rw [Score2.dilate_eq, cost, cost, Score2.toScore_scale, D.lovasz_scale _ ht, mul_neg]

omit [CutOK L] in
lemma cost_smul (D : Degree L) (r : ℝ≥0) (x : Score2 L) :
    (r • D).cost x = ↑(r : ℝ) * D.cost x := by
  rw [cost, cost, lovasz_smul, mul_neg]

omit [CutOK L] in
lemma Neutral.cost_nonneg (h : D.Neutral) (x : Score2 L) : 0 ≤ D.cost x :=
  EReal.neg_nonneg.mpr (h.lovasz_nonpos _)

variable (D)

lemma cost_addConst (hD : D.hn.L2) (x : Score2 L) (a : ℝ) :
    D.cost (x.addConst a) = D.cost x - ↑(a * D.total) := by
  have hx : D.Admissible x := D.admissible_of_l2 hD x.l2
  rw [cost, cost, Score2.toScore_addConst, D.lovasz_addConst hx,
    EReal.neg_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))]

lemma neg_pairing_hn2_le (hD : D.hn.L2) (x : Score2 L) :
    -↑(pairing D.hn2 x) ≤ D.cost x := by
  rw [cost, EReal.neg_le_neg_iff]
  exact D.lovasz_le_pairing hD x

lemma cost_ne_bot (hD : D.hn.L2) (x : Score2 L) : D.cost x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (by simp) (D.neg_pairing_hn2_le hD x)

lemma cost_hn2 (hD : D.hn.L2) :
    D.cost D.hn2 = -↑(pairing D.hn2 D.hn2) := by
  rw [cost, D.lovasz_hn2 hD, pairing_self]

private lemma cost_ind_tight (hD : D.hn.L2) (a : L) (ha : D.Tight a) :
    D.cost (.ind a) = -↑(pairing D.hn2 (.ind a)) := by
  rw [cost_ind, ha.eq_pair_hn, Score2.pairing_eq, D.hn2_eq hD]
  rfl

lemma lowerSemicontinuous_cost (hD : D.hn.L2) : LowerSemicontinuous D.cost := by
  intro x a h
  exact (D.upperSemicontinuous_lovasz hD x _ (EReal.lt_neg_of_lt_neg h)).mono
    fun _ hy ↦ EReal.lt_neg_of_lt_neg hy

lemma cost_tilt_score (hD : D.hn.L2) (x z : Score2 L) :
    (D + x.degree).cost z = D.cost z - ↑(pairing x z) := by
  rw [cost, cost, D.lovasz_add_l2 hD (pairing_degree_l2 x), lovasz_pairing]
  exact EReal.neg_add (by simp) (by simp)

lemma hn_l2_tilt_score (hD : D.hn.L2) (x : Score2 L) :
    (D + x.degree).hn.L2 := D.tilt_l2 hD x

private lemma scaled_l2 (hD : D.hn.L2) (t : ℝ) : (t.toNNReal • D).hn.L2 := by
  rw [hn_smul]
  exact hD.scale _

lemma proxAt_eq_prox (t : ℝ) :
    D.proxAt t = (t.toNNReal • D).prox := rfl

lemma proxAt_one_eq_prox : D.proxAt 1 = D.prox := by
  rw [proxAt_eq_prox, Real.toNNReal_one, one_smul]

lemma hn_l2_proxAt (hD : D.hn.L2) (t : ℝ) (x : Score2 L) :
    (t.toNNReal • D + x.degree).hn.L2 :=
  hn_l2_tilt_score _ (D.scaled_l2 hD t) x

lemma toScore_proxAt (hD : D.hn.L2) (t : ℝ) (x : Score2 L) :
    (D.proxAt t x).toScore = (t.toNNReal • D + x.degree).hn :=
  hn2_eq _ (D.hn_l2_proxAt hD t x)

lemma toScore_proxAt_one (hD : D.hn.L2) (x : Score2 L) :
    (D.proxAt 1 x).toScore = (D + x.degree).hn := by
  simp only [D.toScore_proxAt hD, Real.toNNReal_one, one_smul]

lemma mean_proxAt (hD : D.hn.L2) (ht : 0 ≤ t) (x : Score2 L) :
    (D.proxAt t x).mean = t * D.total + x.mean := by
  rw [D.toScore_proxAt hD, mean_hn, total_add, total_smul, Real.coe_toNNReal _ ht]
  rw [Score.degree_total x.l2.l1]

theorem isCutProx (hD : D.hn.L2) (ht : 0 < t) (x : Score2 L) :
    IsCutProx D.cost t x (D.proxAt t x) := by
  let H := t.toNNReal • D + x.degree
  have hH := D.hn_l2_proxAt hD t x
  change IsCutProx _ _ _ H.hn2
  have he (z) : D.cost z = (↑(pairing x z) + H.cost z) / ↑t := by
    dsimp [H]
    symm
    rw [EReal.div_eq_iff (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (EReal.coe_ne_zero.mpr ht.ne'),
      cost_tilt_score _ (D.scaled_l2 hD t), cost_smul, Real.coe_toNNReal _ ht.le,
      add_comm, EReal.sub_add_cancel, mul_comm]
  have hsharp (z) (hz : H.cost z = -↑(pairing H.hn2 z)) :
      D.cost z = ↑((pairing x z - pairing H.hn2 z) / t) := by
    rw [he, hz, EReal.coe_div, EReal.coe_sub, sub_eq_add_neg]
  refine ⟨⟨?_, hsharp _ (H.cost_hn2 hH)⟩, ?_, ?_⟩
  · intro z
    rw [he, EReal.coe_div, EReal.coe_sub, sub_eq_add_neg]
    exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr ht.le)
      (add_le_add le_rfl (H.neg_pairing_hn2_le hH z))
  · intro s
    apply hsharp
    apply H.cost_ind_tight hH
    rw [H.hn2_eq hH]
    exact (H.opt_hn_ge s).tight
  · intro s
    apply hsharp
    apply H.cost_ind_tight hH
    rw [H.hn2_eq hH]
    exact (H.opt_hn_gt s).tight

theorem isProxSupport (hD : D.hn.L2) (ht : 0 < t) (x : Score2 L) :
    IsProxSupport D.cost t x (D.proxAt t x) :=
  (D.isCutProx hD ht x).toIsProxSupport

theorem lipschitz_proxAt (hD : D.hn.L2) (ht : 0 < t) : LipschitzWith 1 (D.proxAt t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul] using
      (D.isProxSupport hD ht x).dist_le (D.isProxSupport hD ht y) ht

theorem proxAt_scale (hD : D.hn.L2) (ht : 0 < t) {a : ℝ} (ha : 0 < a) (x : Score2 L) :
    D.proxAt (a * t) (x.scale a) = (D.proxAt t x).scale a := by
  rw [← Score2.dilate_eq, ← Score2.dilate_eq]
  exact (D.isProxSupport hD (mul_pos ha ht) _).unique
    ((D.isProxSupport hD ht x).scale ha (D.cost_dilate ha.le _)) (mul_pos ha ht)

theorem proxAt_from_one (hD : D.hn.L2) (ht : 0 < t) (x : Score2 L) :
    D.proxAt t x = (D.proxAt 1 (x.scale t⁻¹)).scale t := by
  rw [← D.proxAt_scale hD zero_lt_one ht, mul_one, ← Score2.dilate_eq,
    ← Score2.dilate_eq, dilate_dilate _ ht.le (inv_nonneg.mpr ht.le),
    mul_inv_cancel₀ ht.ne', one_dilate]

theorem tendsto_proxDrop (hD : D.hn.L2) (x : Score2 L) :
    Tendsto (fun t ↦ (proxDrop t x (D.proxAt t x) : EReal)) (𝓝[>] 0) (𝓝 (D.cost x)) :=
  IsProxSupport.tendsto_proxDrop (fun _ ht ↦ D.isProxSupport hD ht x)
    (D.lowerSemicontinuous_cost hD)

theorem convex_cost (hD : D.hn.L2) : EGeoConvex D.cost := by
  intro x a hx y b hy t ht ht'
  rw [Score2.interp_eq x y ht ht', cost, EReal.neg_le]
  refine le_trans ?_ (D.lovasz_superadd_l2 hD (x.scale _).l2 (y.scale _).l2)
  rw [Score2.toScore_scale, Score2.toScore_scale, D.lovasz_scale _ (sub_nonneg.mpr ht'),
    D.lovasz_scale _ ht, ← EReal.coe_neg, neg_add, ← mul_neg, ← mul_neg,
    EReal.coe_add, EReal.coe_mul, EReal.coe_mul, EReal.coe_neg, EReal.coe_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left (EReal.neg_le_of_neg_le hx)
    (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht')))
    (mul_le_mul_of_nonneg_left (EReal.neg_le_of_neg_le hy) (EReal.coe_nonneg.mpr ht))

theorem dense_cost [MetricSpace L] [RankMetric L]
    (hD : D.hn.L2) (hd : Dense {a | D a ≠ ⊥}) : Dense {x | D.cost x ≠ ⊤} := by
  apply Score2.dense_of_ind
  · intro x hx y hy t ht ht'
    obtain ⟨a, ha, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hx)
    obtain ⟨b, hb, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hy)
    exact ((D.convex_cost hD ha.le hb.le ht ht').trans_lt (EReal.coe_lt_top _)).ne
  · intro r
    apply subset_closure
    change D.cost _ ≠ ⊤
    rw [cost_constant, ← EReal.coe_neg]
    exact EReal.coe_ne_top _
  · intro i r hr
    have hs : Set.MapsTo (fun i ↦ dilate r (Score2.ind i)) {i | D i ≠ ⊥} {x | D.cost x ≠ ⊤} := by
      intro i hi
      change D.cost (dilate r (Score2.ind i)) ≠ ⊤
      rw [D.cost_dilate hr, cost_ind, EReal.mul_ne_top]
      exact ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.mpr hr),
        .inl (EReal.coe_ne_top _), .inr (mt EReal.neg_eq_top_iff.mp hi)⟩
    exact hs.closure (Score2.continuous_dilate_ind hr) (hd i)

theorem tendsto_proxAt [MetricSpace L] [RankMetric L]
    (hD : D.hn.L2) (hd : Dense {a | D a ≠ ⊥}) (x : Score2 L) :
    Tendsto (fun t ↦ D.proxAt t x) (𝓝[>] 0) (𝓝 x) :=
  IsProxSupport.tendsto_of_dense (fun _ ht ↦ D.isProxSupport hD ht) (D.dense_cost hD hd) x

end

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable (D : Degree L)

theorem isHN_cost (hD : D.hn.L2) : EN.IsHN D.cost D.hn2 :=
  ⟨fun y ↦ by rw [pairing_comm, EReal.coe_neg]; exact D.neg_pairing_hn2_le hD y,
    by rw [D.cost_hn2 hD, pairing_self, EReal.coe_neg]⟩

theorem isHN_proxAt (hD : D.hn.L2) {t : ℝ} (ht : 0 < t) (x : Score2 L) :
    EN.IsHN (fun z ↦ ↑t * D.cost z - ↑(pairing z x)) (D.proxAt t x) := by
  have := isHN_cost _ (D.hn_l2_proxAt hD t x)
  have e : (fun z ↦ ↑t * D.cost z - ↑(pairing z x)) =
      (t.toNNReal • D + x.degree).cost := by
    ext z
    rw [cost_tilt_score _ (D.scaled_l2 hD t), cost_smul, Real.coe_toNNReal _ ht.le,
      pairing_comm]
  rw [e]
  exact this

end OAI.NumberTheory.Langlands.Degree
