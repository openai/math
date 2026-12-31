module

public import OAI.NumberTheory.Langlands.Grid.Cogrid
public import OAI.NumberTheory.Langlands.ScoreAlgebra
public import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit
import OAI.NumberTheory.Langlands.Grid.GridGen
import OAI.NumberTheory.Langlands.Meter.Split

/-!
# Adjoining an opposite pair to a grid
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Biscore
open Grid

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {Ω : Type*} [PartialOrder Ω] [MeasurableSpace Ω] {G : Grid Ω L}
  {P : Biscore L}

theorem mutual_grid_pos (h : ∀ {s}, UpperEvent s → P.Splits (G.cut s)) :
    Mutual G P.pos.grid := by
  refine ⟨?_, fun _ => P.pos.grid.compatible_of_chain _⟩
  intro u hu s t hs ht
  rw [G.cut_union hs ht]
  rcases hu.real_cases with rfl|rfl|⟨x,rfl⟩|⟨x,rfl⟩
  · simp
  · simp
  · rw [Score.cut_grid_Ici, Meter.Binary.sup_inf (h hs x) (h ht x) (P.isCompl x).1]
  · rw [Score.cut_grid_Ioi]
    have e := Meter.Binary.sup_inf (Meter.Binary.symm ((h hs).flip (-x)))
      (Meter.Binary.symm ((h ht).flip (-x))) ((-P).isCompl (-x)).symm.1
    simpa only [flip_neg, neg_neg] using e

variable {ι : Type*} [Countable ι]

theorem splits_grid [StandardBorelSpace Ω] {f : ι → Set Ω}
    (hf : ∀ i, UpperEvent (f i)) (hr : ∀ x y, (∀ i, x ∈ f i → y ∈ f i) → x ≤ y)
    (h : ∀ i, P.Splits (G.cut (f i))) {s} (hs : UpperEvent s) :
    P.Splits (G.cut s) := by
  let := Ranked.metricSpace L
  apply isClosed_splits.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨p,hp⟩ := exists_expr hf hr G.law hs hε
  refine ⟨G.cut (p.eval f), ?_, (G.rdist_cut hs (p.upperEvent hf)).trans_lt hp⟩
  clear hp
  rw [cut_eval _ hf]
  change P.Splits _
  induction p with
  | var i => exact h i
  | top => exact P.splits_top
  | bot => exact P.splits_bot
  | sup _ _ ih ik => exact ih.sup ik
  | inf _ _ ih ik => exact ih.inf ik

variable {F : ι → Score L}

theorem splits_cogrid {H : Grid (ι → ℝ) L} (hc : H.IsCogrid F)
    (h : ∀ i, P.Respects (F i)) {s} (hs : UpperEvent s) :
    P.Splits (H.cut s) := by
  refine splits_grid (f := fun p : ι × ℚ => {x | (p.2 : ℝ) ≤ x p.1})
    (fun _ => (hc _).event_ge _) ?_ (fun p => (hc _).cut_ge _ ▸ h p.1 _) hs
  intro x y h i
  by_contra! he
  obtain ⟨q,hy,hx⟩ := exists_rat_btwn he
  exact hy.not_ge (h (i,q) hx.le)

/-- Insert P's positive score into a cogrid. To insert also the negative score,
apply this twice (to P, -P). -/
theorem adjoin_pos (hc : Cogrid F) (h : ∀ i, P.Respects (F i)) :
    Cogrid (fun i : Option ι => i.elim P.pos F) := by
  obtain ⟨K,hK⟩ := exists_joint (mutual_grid_pos (splits_cogrid hc.isCogrid h))
  refine Cogrid.of_realizes (G := K)
    (f := fun i x => i.elim x.2 x.1) ?_
  rintro (_|i)
  · exact P.pos.realizes.snd hK
  · exact (hc.realizes i).fst hK

theorem adjoin (hc : Cogrid F) (h : ∀ i, P.Respects (F i)) :
    Cogrid (fun j : Option (Option ι) => j.elim P.neg (fun i => i.elim P.pos F)) := by
  refine adjoin_pos (P := -P) (adjoin_pos hc h) ?_
  rintro (_|i)
  · exact P.respects_pos.flip
  · exact (h i).flip

section
variable {Δ : Type*} [Preorder Δ] [MeasurableSpace Δ] {H : Grid Δ L}
  {p n f : Δ → ℝ}

theorem splits_of_realizes (hp : H.Realizes P.pos p) (hn : H.Realizes P.neg n)
    {s} (hs : UpperEvent s) : P.Splits (H.cut s) := by
  intro t
  have a := hp.event_ge t
  have b := hn.event_gt (-t)
  rw [← hp.cut_ge, ← hn.cut_gt, ← H.cut_inter hs a, ← H.cut_inter hs b,
      ← H.cut_union (hs.inter a) (hs.inter b), ← Set.inter_union_distrib_left,
      H.cut_inter hs (a.union b), H.cut_union a b, hp.cut_ge, hn.cut_gt,
      (P.isCompl t).sup_eq_top, inf_top_eq]

theorem respects_of_realizes (hp : H.Realizes P.pos p) (hn : H.Realizes P.neg n)
    {A} (ha : H.Realizes A f) : P.Respects A := by
  intro t
  rw [← ha.cut_ge]
  exact splits_of_realizes hp hn (ha.event_ge t)
end

namespace Respects
variable {A B : Score L}

theorem assoc (ha : P.Respects A) (hb : P.Respects B) :
    P.pos + A + B = P.pos + (A + B) := by
  let F : Bool → Score L := fun i => if i then A else B
  have hc : Cogrid F := Cogrid.of_pair A B (by rintro (_|_) <;> simp [F])
  have h := (adjoin_pos (P:=P) hc (by rintro (_|_); exact hb; exact ha)).realizes
  exact (((h none).add (h true)).add (h false)).eq_of
    ((h none).add ((h true).add (h false))) (fun _ => add_assoc ..)

theorem transfer (ha : P.Respects A) (hb : P.Respects B) :
    (A + P.pos) + B = A + (P.pos + B) := by
  rw [add_comm A, ha.assoc hb, add_comm A B, ← hb.assoc ha, add_comm]

theorem neg_pos_add (ha : P.Respects A) : P.neg + (P.pos + A) = A := by
  rw [← P.respects_neg.transfer ha, add_comm P.neg, P.opp, zero_add]

theorem add_le_add_iff (ha : P.Respects A) (hb : P.Respects B) :
    P.pos + A ≤ P.pos + B ↔ A ≤ B :=
  ⟨fun h => by rw [← ha.neg_pos_add, ← hb.neg_pos_add]; gcongr, fun h => by gcongr⟩

theorem cancel (ha : P.Respects A) (hb : P.Respects B)
    (h : P.pos + A = P.pos + B) : A = B := by
  rw [← ha.neg_pos_add, h, hb.neg_pos_add]

end Respects

namespace Comm
variable {Q R : Biscore L} (c : P.Comm Q)

/-- Sum of commuting measurements. -/
def add : Biscore L where
  pos := P.pos + Q.pos
  neg := P.neg + Q.neg
  opp := by
    rw [c.1.assoc (P.respects_neg.add c.2),
      add_comm P.neg, ← Q.respects_neg.assoc c.symm.2, Q.opp, zero_add, P.opp]

@[simp] theorem pos_add : c.add.pos = P.pos + Q.pos := rfl
@[simp] theorem neg_add : c.add.neg = P.neg + Q.neg := rfl

theorem comm_add (p : R.Comm P) (q : R.Comm Q) : R.Comm c.add :=
  ⟨p.1.add q.1, p.2.add q.2⟩

theorem respects_add {A} (p : P.Respects A) (q : Q.Respects A) :
    c.add.Respects A := by
  have hc : Cogrid (fun _ : Unit => A) := Cogrid.of_pair A A (fun _ => Or.inl rfl)
  have h := (adjoin (P:=P) (adjoin hc (fun _ => q))
    (by rintro (_|(_|_)); exact c.2; exact c.1; exact p)).realizes
  exact respects_of_realizes
    ((h (some none)).add (h (some (some (some none)))))
    ((h none).add (h (some (some none))))
    (h (some (some (some (some ())))))

end Comm
end Biscore

end OAI.NumberTheory.Langlands
