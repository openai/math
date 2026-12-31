module

public import OAI.NumberTheory.Langlands.BlochKato.Lottery
public import OAI.NumberTheory.Langlands.GridAPI
public import OAI.NumberTheory.Langlands.Surplus
public import OAI.NumberTheory.Langlands.ScoreComplete
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Lovasz
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Averaging degrees and pair reserves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open scoped NNReal

namespace Lottery

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (P : Lottery)

def meanDegree (f : P → Degree L) :=
  ∑ i : P, (P.w i).toNNReal • f i

omit [CutOK L] in
theorem total_meanDegree (f : P → Degree L) :
    (P.meanDegree f).total = P.avg (fun i => (f i).total) := by
  simp [meanDegree,Degree.total_sum,Real.coe_toNNReal _ (P.nonneg _),avg]

theorem positive_atom : ∃ i, 0 < P.w i := by
  by_contra! h
  have l := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
  rw [P.mass] at l
  exact not_le_of_gt zero_lt_one l

theorem avg_le_pos {f g : P → ℝ} (h : ∀ i, 0 < P.w i → f i ≤ g i) :
    P.avg f ≤ P.avg g :=
  Finset.sum_le_sum fun i _ => by
    rcases (P.nonneg i).eq_or_lt with e|e
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (h i e) e.le

omit [CutOK L] in
theorem finite_meanDegree (f : P → Degree L) {x} (h : ∀ i, f i x ≠ ⊥) :
    P.meanDegree f x ≠ ⊥ := by
  rw [meanDegree,Degree.sum_apply]
  generalize (Finset.univ : Finset P) = s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,EReal.add_ne_bot_iff,Degree.smul_apply,
      ← (f i).coe_of_ne_bot (h i), ← EReal.coe_mul]
    exact ⟨EReal.coe_ne_bot _,ih⟩

theorem meanDegree_slice (f : P → Degree L) {x y} (le : x ≤ y)
    (hx : ∀ i, f i x ≠ ⊥) (hy : ∀ i, f i y ≠ ⊥) :
    (P.meanDegree f).slice' le = P.meanDegree fun i => (f i).slice' le := by
  have tx := P.finite_meanDegree f hx
  ext z
  rw [Degree.slice'_apply _ tx (P.finite_meanDegree f hy)]
  suffices (P.meanDegree f) z.val =
      (P.meanDegree fun i => (f i).slice' le) z + (P.meanDegree f) x from by
    rw [this,← (P.meanDegree f).coe_of_ne_bot tx,EReal.add_sub_cancel_right]
  unfold meanDegree
  rw [Degree.sum_apply,Degree.sum_apply,Degree.sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Degree.smul_apply,Degree.smul_apply,Degree.smul_apply,
    ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (P.w i).toNNReal.coe_nonneg)
      (EReal.coe_ne_top _),
    Degree.slice'_apply _ (hx i) (hy i),
    ← (f i).coe_of_ne_bot (hx i),EReal.sub_add_cancel]

variable [Degree.GridAPI.{0}]

private theorem pot_zero (x : Score2 L) :
    let E : Degree L := 0
    E.hn.L2 ∧ x ∈ E.potential.dom ∧ (x ∈ E.potential.dom → E.potential x = 0) := by
  have d : (0 : Degree L).hn.L2 := by
    rw [Degree.hn_zero]
    exact Score.bounded_zero.l2
  exact ⟨d,by simp [((0 : Degree L).pf d).mem_dom, ((0 : Degree L).pf d).val]⟩

private theorem pot_atom (D : Degree L) (h : D.hn.L2) (x : Score2 L) {w : ℝ} (hw : 0 ≤ w) :
    let E := w.toNNReal • D
    E.hn.L2 ∧
    (x ∈ E.potential.dom ↔ (0 < w → x ∈ D.potential.dom)) ∧
    (x ∈ E.potential.dom → E.potential x = w * D.potential x) := by
  rcases hw.eq_or_lt with rfl|hw
  · simpa using pot_zero x
  · have p := (D.pf h).scale (Real.toNNReal_pos.mpr hw)
    refine ⟨(D.pf h).smul_l2 _, ?_, fun hx => (p.2 hx).trans ?_⟩
    · rw [p.1,imp_iff_right hw]; rfl
    · change (w.toNNReal : ℝ) * _ = _
      rw [Real.coe_toNNReal _ hw.le]

structure PotMean (f : P → Degree L) : Prop where
  l2 : (P.meanDegree f).hn.L2
  mem (x) : x ∈ (P.meanDegree f).potential.dom ↔
    ∀ i, 0 < P.w i → x ∈ (f i).potential.dom
  val {x} (hx : x ∈ (P.meanDegree f).potential.dom) :
    (P.meanDegree f).potential x = P.avg fun i => (f i).potential x

theorem potMean (f : P → Degree L) (h : ∀ i, (f i).hn.L2) : P.PotMean f := by
  classical
  have aux (s : Finset P) (x : Score2 L) :
      let E := ∑ i ∈ s, (P.w i).toNNReal • f i
      E.hn.L2 ∧
      (x ∈ E.potential.dom ↔ ∀ i ∈ s, 0 < P.w i → x ∈ (f i).potential.dom) ∧
      (x ∈ E.potential.dom → E.potential x = ∑ i ∈ s, P.w i * (f i).potential x) := by
    induction s using Finset.induction_on with
    | empty => simpa using pot_zero x
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨d,m,v⟩ := pot_atom _ (h i) x (P.nonneg i)
      dsimp only
      rw [Finset.sum_insert hi, (Degree.pf _ d).plus_dom ih.1,Set.mem_inter_iff,
        Finset.forall_mem_insert]
      exact ⟨(Degree.pf _ d).add_l2 ih.1, and_congr m ih.2.1,
        fun hx => ((Degree.pf _ d).plus_val ih.1 hx).trans (congrArg₂ (· + ·) (v hx.1)
          (ih.2.2 hx.2))⟩
  exact ⟨(aux Finset.univ 0).1,
    fun x => by simpa [meanDegree] using (aux Finset.univ x).2.1,
    fun {x} => (aux Finset.univ x).2.2⟩

private theorem reserve_left (f : P → Degree L) (h : ∀ i, (f i).hn.L2)
    (G : Degree L) (r : P → ℝ) (e : ∀ i, ((f i).pairWith G).HasReserve (r i)) :
    ((P.meanDegree f).pairWith G).HasReserve (P.avg r) := by
  apply DegreePair.reserve_iff_gain.mpr
  intro b hb x hx
  have m := P.potMean f h
  let y := G.potential.prox b x
  have key i (hi : 0 < P.w i) :
      y ∈ (f i).potential.dom ∧ (f i).potential x + b * r i ≤ (f i).potential y :=
    (e i).h_gain hb ((m.mem x).mp hx i hi)
  have hy := (m.mem y).mpr fun i hi => (key i hi).1
  refine ⟨hy, ?_⟩
  change (P.meanDegree f).potential x + _ ≤ (P.meanDegree f).potential y
  rw [m.val hx,m.val hy,← P.avg_mul_left,← P.avg_add]
  exact P.avg_le_pos fun i hi => (key i hi).2

private theorem reserve_right (f : P → Degree L) (h : ∀ i, (f i).hn.L2)
    (G : Degree L) (r : P → ℝ) (e : ∀ i, (G.pairWith (f i)).HasReserve (r i)) :
    (G.pairWith (P.meanDegree f)).HasReserve (P.avg r) :=
  (P.reserve_left f h G r (fun i => (e i).swap)).swap

theorem reserve_independent (Q : Lottery)
    (f g : (P.prod Q) → Degree L)
    (h : ∀ i, (f i).hn.L2) (k : ∀ i, (g i).hn.L2)
    (l : ∀ ⦃u v⦄, u.1 = v.1 → f u = f v)
    (r : ∀ ⦃u v⦄, u.2 = v.2 → g u = g v)
    (c : (P.prod Q) → ℝ)
    (hc : ∀ i, ((f i).pairWith (g i)).HasReserve (c i)) :
    (((P.prod Q).meanDegree f).pairWith ((P.prod Q).meanDegree g)).HasReserve
      ((P.prod Q).avg c) := by
  have e : (P.prod Q).avg c =
      (P.prod Q).avg (fun u => (P.prod Q).avg (fun v => c (u.1,v.2))) := by
    simp [prod_avg]
  rw [e]
  refine reserve_left _ _ h _ _ fun u => reserve_right _ _ k _ _ fun v => ?_
  have p : f u = f (u.1,v.2) := l rfl
  have q : g v = g (u.1,v.2) := r rfl
  rw [p,q]
  exact hc _

end Lottery

end OAI.NumberTheory.Langlands.BlochKato
