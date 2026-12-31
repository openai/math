module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.Tender
import OAI.NumberTheory.Langlands.Rack.Kernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Theater.WeakCharge
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Combinatorics.Langlands.GapSup

/-!
# Clipping with small extra price

On compacta the additional price (call loss to the ceiling) is
uniformly small for sufficiently high clipping. Uses local uniform
approximation by regular expressions (hence uniform integrability).
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

open BLine Set _root_.Filter Topology MeasureTheory Rack Jensen
namespace Theater

open Combinatorics.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
    {A B : Row C}

variable {T : Theater K S} {u : K → S A} {m : K → ℝ}

lemma Tender.trim (h : T.Tender u m) (l r : S A) :
    T.Tender (fun z => u z ⊓ r ⊔ l) (fun z => m z + gap (u z) r) := by
  intro y hy
  obtain ⟨V,o,yv,s,ob⟩ := h y hy
  refine ⟨_,o,yv,s,fun ε he => ?_⟩
  obtain ⟨x,n,p,f⟩ := ob _ (half_pos he)
  have clip (a b : S A) : gap (a ⊓ r ⊔ l) (b ⊓ r ⊔ l) ≤ gap a b :=
    (gap_sup₂ ..).trans (by simp; exact (gap_inf₂ ..).trans (by simp))
  refine ⟨_,_,p.crop (.const r) (.const l),fun z hz => ?_⟩
  obtain ⟨a,b,c⟩ := f z hz
  refine ⟨(clip ..).trans (a.trans (half_le_self he.le)), (clip ..).trans (b.trans (half_le_self he.le)), ?_⟩
  rw [abs_le] at c ⊢
  constructor <;> linarith only [a,b,c,gap_triangle (x z) (u z) r, gap_triangle (u z) (x z) r]

lemma Money.trim (h : T.Money u m) (l r : S A) :
    T.Money (fun z => u z ⊓ r ⊔ l) (fun z => m z + gap (u z) r) where
  tender := h.tender.trim l r
  pad b := by
    simpa only [S.mul_sup_right, S.mul_inf_right, S.gap_mul_right] using
      (h.pad b).trim (S.mul b l) (S.mul b r)

lemma Tender.lit (h : T.Tender u m)
    (hb : ∀ y ∈ T.U, ∃ d, ∀ᶠ z in y.cn, Between (u z) d) :
    T.Lit u := by
  refine lit_of_cont_rdist (fun z hz => Metric.tendsto_nhds.mpr fun ε he => ?_) hb
  obtain ⟨V,o,v,_,ob⟩ := h _ hz
  obtain ⟨x,n,p,f⟩ := ob _ (show 0 < ε/6 by positivity)
  have d w (hw : pt w ∈ V) : rdist (u w) (x w) ≤ ε/3 := by
    obtain ⟨a,b,_⟩ := f w hw
    exact (add_le_add b a).trans_eq (by ring)
  have k := (tendsto_pt_cn _).eventually (o.eventually_mem v)
  rw [cn_pt] at k
  filter_upwards [k, Metric.tendsto_nhds.mp (p.reg.cont z v) (ε/3)
    (by positivity)] with w hw dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rdist_nonneg ..)]
  refine lt_of_le_of_lt ((rdist_triangle _ (x w) _).trans
    (add_le_add (d w hw) (rdist_triangle _ (x z) _))) ?_
  have r := BTMetric.rdist_le_dist (x w) (x z)
  rw [S.mass, Real.sqrt_one, one_mul] at r
  linarith [d z v, rdist_comm (u z) (x z)]

private lemma gap_small {x y : S A} {d t ε : ℝ}
    (h : dist x y ≤ d) (he : 0 < ε) (ht : d^2 / ε < t) :
    gap x (shift y t) ≤ ε := by
  have tp : 0 < t := lt_of_le_of_lt (by positivity) ht
  exact le_of_mul_le_mul_left
    (((gap_shift_bound x y tp.le).trans (pow_le_pow_left₀ dist_nonneg h _)).trans
      ((div_lt_iff₀ he).mp ht).le) tp

lemma Tender.tail (h : T.Tender u m) {H} (hc : IsCompact H) (hs : H ⊆ T.U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ t, 0 ≤ t ∧ ∀ z, pt z ∈ H →
      gap (u z) (shift 0 t) ≤ ε ∧ gap (shift 0 (-t)) (u z) ≤ ε := by
  let V (t : ℝ) := {p : BLine K | ∀ᶠ z in p.cn,
    gap (u z) (shift 0 t) ≤ ε ∧ gap (shift 0 (-t)) (u z) ≤ ε}
  have op t : IsOpen (V t) := isOpen_iff_mem_nhds.mpr (fun _ h => eventually_cn h)
  have mono : Monotone V := fun _ _ k _ hp => by
    simp only [V,mem_ofPred] at hp ⊢
    exact hp.mono fun _ j => ⟨(gap_shift_antitone _ _ k).trans j.1,
      (gap_mono_left (shift_mono_right _ (neg_le_neg k)) _).trans j.2⟩
  have cover : H ⊆ ⋃ t, V t := by
    intro y hy
    obtain ⟨_,o,v,_,ob⟩ := h y (hs hy)
    obtain ⟨x,n,p,f⟩ := ob _ (half_pos he)
    obtain ⟨d,k⟩ := p.reg.bounded y v
    obtain ⟨t,ht⟩ := exists_gt (d^2 / (ε/2))
    refine mem_iUnion.mpr ⟨t, ?_⟩
    simp only [V,mem_ofPred]
    filter_upwards [(tendsto_pt_cn y).eventually (o.eventually_mem v),k] with z hz d₀
    obtain ⟨a,b,_⟩ := f z hz
    rw [← add_halves ε]
    refine ⟨(gap_triangle ..).trans (add_le_add b (gap_small d₀ (half_pos he) ht)),
      (gap_triangle ..).trans (add_le_add ?_ a)⟩
    rw [gap_shift_left,neg_neg]
    exact gap_small ((dist_comm ..).trans_le d₀) (half_pos he) ht
  obtain ⟨t,k⟩ := hc.elim_directed_cover V op cover mono.directed_le
  refine ⟨max t 0, le_max_right .., fun z hz => ?_⟩
  have f := mono (le_max_left t 0) (k hz)
  simp only [V,mem_ofPred,cn_pt] at f
  exact f.self_of_nhds

lemma Take.clip {W} (h : T.Take W u m) {H} (hc : IsCompact H) (hs : H ⊆ T.U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ v n, T.Lit v ∧ T.Take W v n ∧
      ∀ z, pt z ∈ H →
        gap (u z) (v z) ≤ n z - m z ∧ gap (v z) (u z) ≤ ε ∧ n z - m z ≤ ε := by
  obtain ⟨t,tp,d⟩ := h.money.tender.tail hc hs he
  have k := h.money.trim (shift 0 (-t)) (shift 0 t)
  refine ⟨_,_,k.tender.lit (fun _ _ => ⟨t,.of_forall fun _ => ?_⟩),
    ⟨fun z w hz => ?_,k⟩,fun z hz => ?_⟩
  · exact ⟨le_sup_right, sup_le inf_le_right (shift_mono_right _ (neg_le_self tp))⟩
  · filter_upwards [h.locally_const z w hz] with y hy
    rw [hy]
  · rw [add_sub_cancel_left]
    obtain ⟨a,b⟩ := d z hz
    exact ⟨(gap_anti_right le_sup_left _).trans (by simp [gap]),
      (by rwa [sup_comm,BT.gap_sup_of_le _ inf_le_left]),a⟩

end Theater

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
