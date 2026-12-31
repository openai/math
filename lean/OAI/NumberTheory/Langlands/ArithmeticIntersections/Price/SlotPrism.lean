module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.FitsTuple
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.EvalSlot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.CrossSum
public import OAI.NumberTheory.Langlands.Prism.Loss
import OAI.NumberTheory.Langlands.Prism.LossCompute

/-!
# Addition loss of scalar slots at a sector

Slot tuple over disjoint profiles. The loss is given by summed
overlap. It already stabilizes at width cardinality times a depth
bound (by a general prism loss lemma, then so does the loss of
every subtuple).

We first compute prism excess for an arbitrary profile diamond.
This is also useful for direct overlaps.

The statements are purely about a sector's aperture formula holding
in prism windows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {R : Arith} [R.Coherent] {K : GField}
  {Z : Type*} [Lattice Z] [Ranked Z] [BT Z] {o : Z}

structure SlotPrism {X : R.Bundle} (r w : ℝ) (P : Profile K.G → X.Cut)
    (T : Prism X.Cut o) (v : FinPlace K) : Prop extends IsSlots X r w P where
  lengths (d : PosReal) : ApertureLengthsAt r w 0 d
    (fun f => T.rect d (P f)) (fun u => d * rk u) v

namespace SlotPrism

variable {X : R.Bundle} {r w : ℝ} {P : Profile K.G → X.Cut}
    {T : Prism X.Cut o} {v : FinPlace K}
    (h : SlotPrism r w P T v)
    {f a b : Profile K.G}

include h

lemma rk_diamond_inf (dis : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) :
    rk (P (f + a) ⊓ P (f + b)) = r * f.mass := by
  have hf : f ≤ f + a + b :=
    (le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)
  rw [h.slot_diamond_inf dis hw, h.rk_slot_of_mass ((Profile.mass_le_mass hf).trans hw)]

lemma overlap_le (dis : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) (d : PosReal) :
    T.overlap d (P (f + a)) (P (f + b)) ≤ r * overlap v a b := by
  rw [Prism.overlap, h.rk_diamond_inf dis hw, mul_sub, sub_le_iff_le_add']
  simpa only [sub_zero] using (h.lengths d).upper dis hw

lemma overlap_deep (dis : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w)
    {D : ℝ} (hD : DepthBound v a b D) {d : PosReal} (hd : D ≤ d) :
    T.overlap d (P (f + a)) (P (f + b)) = r * overlap v a b := by
  rw [Prism.overlap, h.rk_diamond_inf dis hw, mul_sub, sub_eq_iff_eq_add']
  simpa only [sub_zero] using (h.lengths d).formula dis hw hD (by rwa [sub_zero])

lemma acute_diamond (dis : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) :
    T.Acute (P (f + a)) (P (f + b)) :=
  Prism.acute_of_bound (h.overlap_le dis hw)

lemma excess_diamond (hv : OverlapRules v)
    (dis : (a ⊓ b).mass = 0) (hw : (f + a + b).mass ≤ w) :
    T.excess (P (f + a)) (P (f + b)) = r * overlap v a b := by
  obtain ⟨D, hD, depth⟩ := hv.depth a b
  obtain ⟨d, hd⟩ := exists_gt D
  apply le_antisymm (Prism.excess_le (h.overlap_le dis hw))
  let d' : PosReal := ⟨d, hD.trans_lt hd⟩
  rw [← h.overlap_deep dis hw depth (d := d') hd.le]
  exact (h.acute_diamond dis hw).overlap_le d'

lemma acute (dis : (a ⊓ b).mass = 0) (hw : (a + b).mass ≤ w) :
    T.Acute (P a) (P b) := by
  simpa only [zero_add] using h.acute_diamond (f := 0) dis (by rwa [zero_add])

lemma excess (hv : OverlapRules v) (dis : (a ⊓ b).mass = 0) (hw : (a + b).mass ≤ w) :
    T.excess (P a) (P b) = r * overlap v a b := by
  simpa only [zero_add] using h.excess_diamond hv (f := 0) dis (by rwa [zero_add])

lemma overlap_deep_eq (hv : OverlapRules v)
    (dis : (a ⊓ b).mass = 0) (hw : (a + b).mass ≤ w)
    {D : ℝ} (hD : DepthBound v a b D) {d : PosReal} (hd : D ≤ d) :
    T.overlap d (P a) (P b) = T.excess (P a) (P b) := by
  rw [h.excess hv dis hw]
  simpa only [zero_add] using h.overlap_deep (f := 0) dis (by rwa [zero_add]) hD hd

variable [RankCC Z] {ι : Type*} [Fintype ι] {a : ι → Profile K.G}

lemma proper (ha : FitsTuple w a) : T.Proper (fun i => P (a i)) := by
  rw [T.proper_iff_acute (ha.indep h.toIsSlots)]
  intro s i hi
  rw [← ha.slot_sum h.toIsSlots]
  exact h.acute (ha.pair_sum hi) (ha.sum_add_mass hi)

lemma loss (hv : OverlapRules v) (ha : FitsTuple w a) :
    T.loss (fun i => P (a i)) = r * crossSum v a := by
  classical
  refine (h.proper ha).loss_eq (fun s =>
    r * ((overlap v (∑ i ∈ s, a i) (∑ i ∈ s, a i) -
      ∑ i ∈ s, overlap v (a i) (a i)) / 2)) ?_ ?_
  · simp [hv.zero]
  · intro s i hi
    rw [← ha.slot_sum h.toIsSlots,
      h.excess hv (ha.pair_sum hi) (ha.sum_add_mass hi),
      Finset.sum_insert hi, Finset.sum_insert hi, hv.diag_add]
    ring

lemma stable (hv : OverlapRules v) (ha : FitsTuple w a) {D : ℝ} (hD : 0 ≤ D)
    (depth : DepthBound v (∑ i, a i) (∑ i, a i) D)
    {d : PosReal} (hd : Fintype.card ι * D < d.val) :
    T.deficit d (fun i => P (a i)) = T.loss (fun i => P (a i)) := by
  refine (h.proper ha).deficit_eventually_eq hD ?_ hd
  intro s i hi d hd
  rw [← ha.slot_sum h.toIsSlots]
  refine h.overlap_deep_eq hv (ha.pair_sum hi) (ha.sum_add_mass hi)
    (hv.mono ?_ ?_ depth) hd.le
  · exact Finset.sum_le_sum_of_subset_of_nonneg (s.subset_univ) (fun _ _ _ => bot_le)
  · exact Finset.single_le_sum (fun j _ => show 0 ≤ a j from bot_le) (Finset.mem_univ i)

end SlotPrism

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
