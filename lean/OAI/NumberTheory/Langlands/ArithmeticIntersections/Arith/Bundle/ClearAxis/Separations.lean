module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CellAPI
public import OAI.NumberTheory.Langlands.Biscore.BiscoreLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadClear
import OAI.NumberTheory.Langlands.AcProjectors

/-!
# Spectral projections of a clear axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearAxis

open Filter MeasureTheory Set
open scoped Ac _root_.Topology
variable {R : Arith} [Coherent R] {X : R.Bundle} (P : X.ClearAxis)

/-- Distribution concentrated on the antidiagonal. -/
abbrev board := P.pos.pairGrid P.neg

abbrev Table := ℝ × ℝ

def sample (z : ℝ) (x : Table) := if 0 ≤ z then z*x.1 else (-z)*x.2

lemma opposite : ∀ᵐ x ∂P.board.law, x.2 = -x.1 :=
  P.toBiscore.neg_ae (P.pos.realizes_fst P.neg) (P.pos.realizes_snd P.neg)

lemma realizes (z) : P.board.Realizes (P.point z) (sample z) := by
  unfold sample point
  split_ifs with h
  · simpa [h] using (P.pos.realizes_fst P.neg).scale h
  · simpa [h] using (P.pos.realizes_snd P.neg).scale (neg_nonneg.mpr (not_le.mp h).le)

lemma sample_ae (z) : sample z =ᵐ[P.board.law] (fun x => z*x.1) := by
  filter_upwards [P.opposite] with x hx
  simp [sample, hx]

variable {s t : Set Table}

def notch (s : Set Table) : Set Table := {x | 0 < x.1+x.2 ∨ (x.2 = -x.1 ∧ x ∈ s)}

lemma notch_upper (hs : MeasurableSet s) : UpperEvent (notch s) := by
  refine ⟨(measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).union
    ((measurableSet_eq_fun measurable_snd measurable_fst.neg).inter hs), ?_⟩
  rintro ⟨x,y⟩ ⟨x',y'⟩ ⟨hx,hy⟩ (h | h)
  · left; exact h.trans_le (add_le_add hx hy)
  · change x ≤ x' at hx
    change y ≤ y' at hy
    have hh : y = -x := h.1
    by_cases e : 0 < x'+y'
    · exact Or.inl e
    · have : x = x' := by linarith
      have : y = y' := by linarith
      subst_vars
      exact Or.inr h

lemma notch_eq (s) : notch s =ᵐ[P.board.law] s := by
  filter_upwards [P.opposite] with x hx
  change (x ∈ notch s) = (x ∈ s)
  simp [notch, hx]

def region (s) := P.board.cut (notch s)

lemma region_upper (hs : UpperEvent s) : P.region s = P.board.cut s :=
  P.board.cut_congr (notch_upper hs.meas) hs (P.notch_eq s)

@[simp] lemma region_empty : P.region ∅ = ⊥ :=
  (P.region_upper .empty).trans P.board.cut_empty

@[simp] lemma region_univ : P.region univ = ⊤ :=
  (P.region_upper .univ).trans P.board.cut_univ

lemma region_union (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.region (s ∪ t) = P.region s ⊔ P.region t := by
  rw [region, show notch (s ∪ t) = notch s ∪ notch t by
    ext; simp only [notch, mem_ofPred_eq, mem_union]; tauto,
    P.board.cut_union (notch_upper hs) (notch_upper ht)]
  rfl

lemma region_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.region (s ∩ t) = P.region s ⊓ P.region t := by
  rw [region, show notch (s ∩ t) = notch s ∩ notch t by
    ext; simp only [notch, mem_ofPred_eq, mem_inter_iff]; tauto,
    P.board.cut_inter (notch_upper hs) (notch_upper ht)]
  rfl

lemma region_mass (hs : MeasurableSet s) : rk (P.region s) = P.board.law.real s :=
  (P.board.rk_cut (notch_upper hs)).trans (measureReal_congr (P.notch_eq s))

lemma region_mono (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : s ≤ᵐ[P.board.law] t) : P.region s ≤ P.region t := by
  have e : notch (s ∩ t) =ᵐ[P.board.law] notch s := by
    refine (P.notch_eq _).trans (EventuallyEq.trans ?_ (P.notch_eq _).symm)
    filter_upwards [h] with x hx
    exact propext (and_iff_left_iff_imp.mpr hx)
  apply inf_eq_left.mp
  rw [← P.region_inter hs ht]
  exact P.board.cut_congr (notch_upper (hs.inter ht)) (notch_upper hs) e

lemma region_clear (hs : MeasurableSet s) : X.Clear (P.region s) :=
  ClearRay.pairGrid P.pos_clear P.neg_clear P.neutral _ (notch_upper hs)

def focus (s : Set Table) : Mor X.inB X.inB :=
  Classical.epsilon fun p =>
    R.gen.map p ≫ₐ R.gen.map p = R.gen.map p ∧
    (R.gen.map p).range = P.region s ∧ (R.gen.map p).ker = P.region sᶜ

private lemma spec (hs : MeasurableSet s) :
    (R.gen.map (P.focus s)).Idem ∧
    (R.gen.map (P.focus s)).range = P.region s ∧
    (R.gen.map (P.focus s)).ker = P.region sᶜ := by
  unfold Mor.Idem focus
  apply Classical.epsilon_spec (p := fun p : Mor X.inB X.inB =>
    (R.gen.map p).Idem ∧
    (R.gen.map p).range = P.region s ∧ (R.gen.map p).ker = P.region sᶜ)
  obtain ⟨U,hU⟩ := (R.exists_sub_nGen_iff P.neutral.inN _).mpr (P.region_clear hs)
  obtain ⟨V,hV⟩ := (R.exists_sub_nGen_iff P.neutral.inN _).mpr (P.region_clear hs.compl)
  have c : IsCompl U V := by
    apply IsCompl.of_eq <;> apply (R.isometry_sub_nGen _).injective
    · rw [R.exact_nGen.sub_inf, hU, hV, ← P.region_inter hs hs.compl, inter_compl_self,
        region_empty, AF.sub_bot]
    · rw [R.exact_nGen.sub_sup, hU, hV, ← P.region_union hs hs.compl, union_compl_self,
        region_univ, AF.sub_top]
  obtain ⟨p,i,r,k⟩ := Sb.exists_projector c
  refine ⟨R.nIncl.map p, ?_, ?_, ?_⟩
  · change R.nGen.map p ≫ₐ R.nGen.map p = R.nGen.map p
    rw [← AF.map_seq, i.eq]
  · change (R.nGen.map p).range = _
    rwa [← R.exact_nGen.sub_range, r]
  · change (R.nGen.map p).ker = _
    rwa [← R.exact_nGen.sub_ker, k]

lemma range_focus (hs : MeasurableSet s) :
    (R.gen.map (P.focus s)).range = P.region s := (P.spec hs).2.1

lemma ker_focus (hs : MeasurableSet s) :
    (R.gen.map (P.focus s)).ker = P.region sᶜ := (P.spec hs).2.2

@[simp] lemma focus_empty : P.focus ∅ = 0 := by
  apply R.faithful_gen
  rw [AF.map_zero]
  apply (P.spec MeasurableSet.empty).1.ext (by simp [Mor.Idem])
  · simp [P.range_focus MeasurableSet.empty]
  · simp

lemma focus_compl (hs : MeasurableSet s) : P.focus sᶜ = aid _ - P.focus s := by
  apply R.faithful_gen
  rw [AF.map_sub, AF.map_aid]
  apply (P.spec hs.compl).1.ext (P.spec hs).1.compl
  · rw [(P.spec hs).1.range_compl, P.ker_focus hs, P.range_focus hs.compl]
  · rw [(P.spec hs).1.ker_compl, P.range_focus hs, P.ker_focus hs.compl, compl_compl]

@[simp] lemma focus_univ : P.focus univ = aid _ := by
  simpa using P.focus_compl MeasurableSet.empty

private lemma region_invariant (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (R.gen.map (P.focus t)).Sends (P.region s) (P.region s) := by
  apply (P.spec ht).1.invariant.mpr
  rw [P.range_focus ht, P.ker_focus ht, ← P.region_inter hs ht, ← P.region_inter hs ht.compl,
    ← P.region_union (hs.inter ht) (hs.inter ht.compl)]
  simp [← inter_union_distrib_left]

lemma focus_inter (hs : MeasurableSet s) (ht : MeasurableSet t) :
    P.focus (s ∩ t) = P.focus s ≫ₐ P.focus t := by
  apply R.faithful_gen
  rw [AF.map_seq]
  have i := (P.spec hs).1
  have j := (P.spec ht).1
  have c : R.gen.map (P.focus s) ≫ₐ R.gen.map (P.focus t) =
      R.gen.map (P.focus t) ≫ₐ R.gen.map (P.focus s) := by
    rw [i.intertwiners i, P.range_focus hs, P.ker_focus hs]
    exact ⟨P.region_invariant hs ht, P.region_invariant hs.compl ht⟩
  apply (P.spec (hs.inter ht)).1.ext (i.seq j c)
  · rw [i.range_seq j c, P.range_focus (hs.inter ht), P.range_focus hs, P.range_focus ht,
      P.region_inter hs ht]
  · rw [i.ker_seq j c, P.ker_focus (hs.inter ht), P.ker_focus hs, P.ker_focus ht, compl_inter,
      P.region_union hs.compl ht.compl]

lemma focus_union (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    P.focus (s ∪ t) = P.focus s + P.focus t := by
  have e := P.focus_compl (hs.union ht)
  rw [compl_union, P.focus_inter hs.compl ht.compl, P.focus_compl hs, P.focus_compl ht,
    Mor.sub_seq, Mor.seq_sub, Mor.seq_sub, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid,
    ← P.focus_inter hs ht, disjoint_iff_inter_eq_empty.mp h, focus_empty] at e
  rw [sub_zero, sub_right_comm, ← sub_add_eq_sub_sub] at e
  exact sub_right_inj.mp e.symm

lemma focus_biUnion {ι : Type*} (g : ι → Set Table) (l : Finset ι)
    (m : ∀ i, MeasurableSet (g i)) (d : Pairwise (Function.onFun Disjoint g)) :
    P.focus (⋃ i ∈ l, g i) = ∑ i ∈ l, P.focus (g i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simp
  | insert i l hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert,
      P.focus_union (m _) (Finset.measurableSet_biUnion _ (fun j _ => m j)), ih]
    exact disjoint_iUnion_right.mpr (fun j =>
      disjoint_iUnion_right.mpr (fun hj => d (by rintro rfl; exact hi hj)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ClearAxis
