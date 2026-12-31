module

import OAI.NumberTheory.Langlands.ERealIntegral
public import OAI.NumberTheory.Langlands.Degree.EnergyJoin
public import OAI.NumberTheory.Langlands.Degree.PotentialFacts
public import OAI.MeasureTheory.Langlands.CastSum

/-!
# Lovász grading inequality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

private theorem eIntegral_sum_upper {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ι → α → EReal} (h : ∀ i, UpperIntegrable (f i) μ) (s : Finset ι) :
    UpperIntegrable (fun a => ∑ i ∈ s, f i a) μ ∧
      eIntegral μ (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, eIntegral μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (upperIntegrable_zero (μ := μ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(h i).add ih.1, by rw [eIntegral_add (h i) ih.1,ih.2]⟩

open scoped ENNReal NNReal
open _root_.MeasureTheory Set

namespace Degree

open MeasureTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

private def part (z : L) (t : ℝ) (a : L) : ℝ :=
  D.rawD (z ⊓ a) - if t ≤ 0 then D.rawD a else 0

omit [CutOK L] in
private theorem layer_part (F : Score L) (t : ℝ) (hz : D (F.ge t) ≠ ⊥) :
    D.layer F t = ↑(D.part (F.ge t) t ⊤ - D.part (F.ge t) t ⊥) := by
  unfold layer part
  simp only [inf_top_eq,inf_bot_eq,rawD,D.bot,EReal.toReal_zero,ite_self,sub_zero]
  split
  · rw [EReal.coe_sub,D.coe_of_ne_bot hz,D.coe_of_ne_bot D.top_ne_bot]
  · rw [sub_zero,sub_zero,D.coe_of_ne_bot hz]

variable {a b : L}

private def slack (z : L) (a b : L) : ℝ :=
  D.rawD ((z ⊓ b) ⊔ a) + D.rawD (z ⊓ a) - (D.rawD (z ⊓ b) + D.rawD a)

private theorem slack_nonneg (h : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥)
    {z} (hz : D z ≠ ⊥) : 0 ≤ D.slack z a b := by
  have u := D.netR_super (D.finite_sup_inf hz hb).2 ha 0
  simp only [netR,zero_mul,sub_zero,inf_assoc,inf_eq_right.mpr h] at u
  exact sub_nonneg.mpr u

omit [CutOK L] in
private theorem slack_zero (h : a ≤ b) {z} (hz : a ≤ z ∨ z ≤ a) :
    D.slack z a b = 0 := by
  unfold slack
  rcases hz with hz|hz
  · rw [sup_eq_left.mpr (le_inf hz h),inf_eq_right.mpr hz,sub_self]
  · rw [inf_eq_left.mpr (hz.trans h),inf_eq_left.mpr hz,sup_eq_right.mpr hz,add_comm,sub_self]

private theorem slice_layer (h : a ≤ b) (ha : D a ≠ ⊥) (hb : D b ≠ ⊥)
    (F : Score L) (t : ℝ) (hz : D (F.ge t) ≠ ⊥) :
    (D.slice' h).layer (F.slice h) t =
      ↑(D.part (F.ge t) t b - D.part (F.ge t) t a + D.slack (F.ge t) a b) := by
  have hf := (D.finite_sup_inf (D.finite_sup_inf hz hb).2 ha).1
  rw [layer,Score.ge_slice,D.slice'_apply ha hb,D.slice'_apply ha hb,
    RankIcc.val_cut,RankIcc.val_top,← D.coe_rawD hf,← D.coe_rawD ha,← D.coe_rawD hb]
  unfold part slack
  split
  · rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring
  · rw [sub_zero, ← EReal.coe_sub]; congr 1; ring

variable {n : ℕ} (C : FlagChain L n) (hc : ∀ k, D.Regular (C.cut k))

include hc

private theorem sum_layer (F : Score L) (t : ℝ) (hz : D (F.ge t) ≠ ⊥) :
    ∑ i, (D.slice' (C.le i)).layer (F.slice (C.le i)) t =
      D.layer F t + ↑(∑ i, D.slack (F.ge t) (C.lo i) (C.hi i)) := by
  simp_rw [fun i => D.slice_layer (C.le i) (hc _).finite (hc _).finite F t hz]
  rw [D.layer_part F t hz,← ereal_sum,Finset.sum_add_distrib,C.sum_sub,EReal.coe_add]

theorem chain_l2 (i) : (D.slice' (C.le i)).hn.L2 :=
  D.energyFacts.regular_slice_ft _ (hc _) (hc _)

private theorem grade_layer {X : Score2 L} (hx : D.lovasz X ≠ ⊥) :
    D.lovasz X ≤ ∑ i, (D.slice' (C.le i)).lovasz (X.slice (C.le i)) ∧
    (C.Aligned X →
      (∑ i, (D.slice' (C.le i)).lovasz (X.slice (C.le i))) ≤ D.lovasz X) := by
  have u i : UpperIntegrable ((D.slice' (C.le i)).layer (X.slice (C.le i))) volume :=
    admissible_of_l2 _ (D.chain_l2 C hc i) (X.l2.slice _)
  have hz := D.ae_ne_bot_ge hx
  unfold lovasz
  rw [← (eIntegral_sum_upper u _).2]
  constructor
  · apply eIntegral_mono_ae
    filter_upwards [hz] with t ht
    rw [D.sum_layer C hc _ _ ht]
    exact le_add_of_nonneg_right (EReal.coe_nonneg.mpr (Finset.sum_nonneg fun i _ =>
      D.slack_nonneg (C.le i) (hc _).finite (hc _).finite ht))
  · intro ha
    apply eIntegral_mono_ae
    filter_upwards [hz] with t ht
    rw [D.sum_layer C hc _ _ ht,
      Finset.sum_eq_zero (fun i _ => D.slack_zero (C.le i) (ha _ t)),
      EReal.coe_zero,add_zero]

variable (hD : D.hn.L2)

include hD

theorem grade_slice_mem {X} (hx : X ∈ D.potential.dom) (i) :
    X.slice2 (C.le i) ∈ (D.slice' (C.le i)).potential.dom := by
  have p := (D.mem_potential hD X).mp hx
  rw [mem_potential _ (D.chain_l2 C hc i),Score2.toScore_slice2]
  intro h
  apply p
  have l := (D.grade_layer C hc p).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),h,EReal.bot_add] at l
  exact le_bot_iff.mp l

theorem grade_potential {X} (hx : X ∈ D.potential.dom) :
    D.potential X ≤ ∑ i, (D.slice' (C.le i)).potential (X.slice2 (C.le i)) ∧
      (C.Aligned X →
        D.potential X = ∑ i, (D.slice' (C.le i)).potential (X.slice2 (C.le i))) := by
  have eq i : (D.slice' (C.le i)).lovasz (X.slice (C.le i)) =
      ↑((D.slice' (C.le i)).potential (X.slice2 (C.le i))) :=
    lovasz_potential _ (D.chain_l2 C hc i) (D.grade_slice_mem C hc hD hx i)
  have g := D.grade_layer C hc ((D.mem_potential hD X).mp hx)
  simp only [eq,D.lovasz_potential hD hx,← ereal_sum,EReal.coe_le_coe_iff] at g
  exact ⟨g.1,fun ha => g.1.antisymm (g.2 ha)⟩

end Degree

end OAI.NumberTheory.Langlands
