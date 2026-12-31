module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.LatticeModifications.Shank
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
## Transporting periods through static diagonal packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications PIT Supply
open scoped Ac

structure Drum (B : Bench) where
  hit {X : B.N} : B.Arr X X → Prop
  wl {X : B.N} {f : B.Arr X X} : hit f → ∀ Y, hit (B.A.wl Y f)
  wr {X : B.N} {f : B.Arr X X} : hit f → ∀ Y, hit (B.A.wr f Y)
  split {X : B.N} {f : B.Arr X X} {ι : Type} [Fintype ι] {a : ι → B.N}
    (u : ∀ i, B.Arr (a i) X) (p : ∀ i, B.Arr X (a i)) :
    ∑ i, p i ≫ₐ u i = aid _ →
    (∀ i, ∃ g : B.Arr (a i) (a i), hit g ∧ u i ≫ₐ f = g ≫ₐ u i) → hit f

variable {I : Type} {b : Machine I}

variable {i : I} {p : Pkt (b.N i) Grade}
    {f : Mat (b.R i) (b.bench i).A p p} {t : Drum (b.bench i)}

structure Drummed (b : Machine I) (i : I) {p : Pkt (b.N i) Grade}
    (t : Drum (b.bench i)) (f : Mat (b.R i) (b.bench i).A p p) : Prop where
  off {j k} : j ≠ k → f.at j k = 0
  tick (j) : ∃ g : (b.bench i).Arr (p.term j).aux (p.term j).aux,
    t.hit g ∧ f.at j j = Ent.ofEq _ _ rfl g

namespace Drummed

lemma wl (h : Drummed b i t f) (q) : Drummed b i t (f.wl q) where
  off := by
    rintro ⟨j,k⟩ ⟨j',k'⟩ ne
    by_cases e : j = j'
    · subst j'
      have nk : k ≠ k' := by rintro rfl; contradiction
      rw [Mat.wl_same, h.off nk, Ent.wl_zero]
    · exact Mat.wl_ne _ _ _ _ e
  tick := by
    rintro ⟨j,k⟩
    obtain ⟨g,hg,e⟩ := h.tick k
    rw [Mat.wl_same, e, Ent.wl_ofEq]
    exact ⟨_,t.wl hg (q.term j).aux,rfl⟩

lemma wr (h : Drummed b i t f) (q) : Drummed b i t (f.wr q) where
  off := by
    rintro ⟨k,j⟩ ⟨k',j'⟩ ne
    by_cases e : j = j'
    · subst j'
      have nk : k ≠ k' := by rintro rfl; contradiction
      rw [Mat.wr_same, h.off nk, Ent.wr_zero]
    · exact Mat.wr_ne _ _ _ _ e
  tick := by
    rintro ⟨k,j⟩
    obtain ⟨g,hg,e⟩ := h.tick k
    rw [Mat.wr_same, e, Ent.wr_ofEq]
    exact ⟨_,t.wr hg (q.term j).aux,rfl⟩

lemma fire (h : Drummed b i t f) : t.hit (b.fire i f) := by
  refine t.split (a := fun j => (p.term j).val (b.R i))
    (fun j => (b.bench i).F.map (b.into i p j))
    (fun j => (b.bench i).F.map (b.off i p j)) ?_ ?_
  · have e := congrArg (b.bench i).F.map (b.wire_total i p)
    simp only [AF.map_sum, AF.map_seq, AF.map_aid] at e
    exact e
  · intro j
    refine ⟨(f.at j j).eval, ?_, ?_⟩
    · obtain ⟨g,hg,e⟩ := h.tick j
      rw [e, Ent.eval, Ent.ofEq, Car.act_regrade, Car.act_pure]
      exact t.wr hg _
    · rw [Machine.into_fire, Finset.sum_eq_single j]
      · intro k _ ne
        rw [h.off (Ne.symm ne), Ent.eval_zero, Mor.zero_seq]
      · exact fun hn => (hn (Finset.mem_univ j)).elim

end Drummed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
