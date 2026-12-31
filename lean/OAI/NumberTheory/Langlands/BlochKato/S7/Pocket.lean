module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Calculus
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# A finite sublattice to hold two finite raw flags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d : L → ℝ} {X Y : Score2 L}

structure Pocket (p : L → Prop) where
  bag : Set L
  sub : bag ⊆ {x | p x}
  fin : bag.Finite
  bot : ⊥ ∈ bag
  top : ⊤ ∈ bag
  sup {x y} : x ∈ bag → y ∈ bag → x ⊔ y ∈ bag
  inf {x y} : x ∈ bag → y ∈ bag → x ⊓ y ∈ bag

namespace Pocket

variable (A : Pocket p)

def Holds (X : Score2 L) : Prop := ∀ t, X.ge t ∈ A.bag

omit [CutOK L] in
theorem test (hx : A.Holds X) : Test p X where
  step := A.fin.subset (range_subset_iff.mpr hx)
  cuts t := A.sub (hx t)

omit [Ranked L] [CutOK L] in
private theorem sSupInf {s : Set L} (hs : s ⊆ A.bag) :
    sSup s ∈ A.bag ∧ sInf s ∈ A.bag := by
  induction s, A.fin.subset hs using Finite.induction_on with
  | empty => simp [A.bot, A.top]
  | insert _ _ ih =>
    rw [sSup_insert, sInf_insert]
    obtain ⟨ha,hs⟩ := insert_subset_iff.mp hs
    exact ⟨A.sup ha (ih hs).1, A.inf ha (ih hs).2⟩

theorem holds_add (hx : A.Holds X) (hy : A.Holds Y) : A.Holds (X+Y) := by
  intro t
  rw [Score.ge_eq_iInf_gt, Score2.toScore_add]
  refine (A.sSupInf <| range_subset_iff.mpr fun s =>
    (A.sSupInf <| range_subset_iff.mpr fun _ => ?_).2).2
  rw [Score.gt_add]
  exact (A.sSupInf <| range_subset_iff.mpr fun t =>
    (A.sSupInf <| range_subset_iff.mpr fun _ => A.inf (hx _) (hy _)).1).1

private theorem capture (h : GoodRaw p d)
    {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] (G : Grid Ω L)
    (s : Set L) (hs : s.Finite) (sub : s ⊆ {x | p x})
    (inside : ∀ x ∈ s, ∃ e, UpperEvent e ∧ G.cut e = x) :
    ∃ A : Pocket p, s ⊆ A.bag := by
  choose e he ce using (fun x : s => inside x x.property)
  let code (w : Ω) : Set s := {x | w ∈ e x}
  have := hs.fintype
  let bag := {x | p x ∧ ∃ t, UpperEvent (code ⁻¹' t) ∧ G.cut (code ⁻¹' t) = x}
  have sb : s ⊆ bag := by
    intro x hx
    let y : s := ⟨x,hx⟩
    exact ⟨sub hx, {z | y ∈ z}, he y, ce y⟩
  refine ⟨⟨bag,fun _ h => h.1, ?_, ⟨h.bot, ∅, .empty, G.cut_empty⟩,
    ⟨h.top, univ, .univ, G.cut_univ⟩, ?_, ?_⟩, sb⟩
  · apply (finite_range (fun t => G.cut (code ⁻¹' t))).subset
    rintro _ ⟨_,t,_,rfl⟩
    exact mem_range_self t
  · rintro _ _ ⟨a,s,hs,rfl⟩ ⟨b,t,ht,rfl⟩
    exact ⟨h.sup a b, s ∪ t, hs.union ht, G.cut_union hs ht⟩
  · rintro _ _ ⟨a,s,hs,rfl⟩ ⟨b,t,ht,rfl⟩
    exact ⟨h.inf a b, s ∩ t, hs.inter ht, G.cut_inter hs ht⟩

theorem exists_holds (h : GoodRaw p d) (hx : Test p X) (hy : Test p Y) :
    ∃ A : Pocket p, A.Holds X ∧ A.Holds Y := by
  obtain ⟨A,hA⟩ := capture h (X.pairGrid Y) (range X.ge ∪ range Y.ge)
    (Finite.union hx.step hy.step)
    (union_subset (range_subset_iff.mpr hx.cuts) (range_subset_iff.mpr hy.cuts)) (by
      rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩)
      · have a := X.realizes_fst Y
        exact ⟨_, (UpperEvent.Ici t).preimage a.meas a.mono, a.cut_ge t⟩
      · have a := X.realizes_snd Y
        exact ⟨_, (UpperEvent.Ici t).preimage a.meas a.mono, a.cut_ge t⟩)
  exact ⟨A, fun t => hA (.inl (mem_range_self _)), fun t => hA (.inr (mem_range_self _))⟩

end Pocket

end OAI.NumberTheory.Langlands.BlochKato.S7
