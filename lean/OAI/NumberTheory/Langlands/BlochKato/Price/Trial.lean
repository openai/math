module

public import OAI.NumberTheory.Langlands.BlochKato.Price.TwoPositions.Theorems
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Basics for trials; reversal of positions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price
open scoped Ac

theorem Deck.nonempty {C : Ac} (X : C) (s : Finset ℕ) : Nonempty (Deck X s) := by
  obtain ⟨p⟩ := BiproData.exists_data (fun _ : s => X)
  exact ⟨{
    obj := p.obj
    ι := fun a => if h : a ∈ s then p.incl ⟨a, h⟩ else 0
    π := fun a => if h : a ∈ s then p.proj ⟨a, h⟩ else 0
    leg := fun a b ha hb => by
      rw [dite_eq_left ha, dite_eq_left hb]
      split
      · subst b; exact p.diag _
      · exact p.off (fun e => ‹a ≠ b› (congrArg Subtype.val e))
    total := by
      rw [← Finset.sum_attach, ← p.total]
      exact Finset.sum_congr rfl fun i _ => by rw [dite_eq_left i.2, dite_eq_left i.2]
  }⟩

def Deck.op {C : Ac} {X : C} {s} (p : Deck X s) : Deck X.op s where
  obj := p.obj.op
  ι a := (p.π a).op
  π a := (p.ι a).op
  leg a b ha hb := by
    rw [← Mor.op_seq, p.leg b a hb ha]
    simp only [eq_comm (a := b)]
    split <;> rfl
  total := p.total

variable {k I : Type} [NormedField k] [IsUltrametricDist k]

theorem Test.exists_scale (t : Test k I) : ∃ d, t.IntegralScale d := by
  classical
  let s (P : Pencil k I) := P.support.biUnion fun m =>
    (P m).support.image fun a => P m a
  let S := insert (1:k) (s t.P ∪ s t.Q)
  obtain ⟨c, _, h⟩ := Finset.exists_max_image S (‖·‖) ⟨1, Finset.mem_insert_self ..⟩
  have hc : 0 < ‖c‖ := lt_of_lt_of_le (by simp) (h 1 (Finset.mem_insert_self ..))
  have g (P : Pencil k I) (u : s P ⊆ S) : clears c⁻¹ P := by
    intro m a
    show ‖_‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hc, mul_one]
    by_cases ha : P m a = 0
    · simp [ha]
    have hm : m ∈ P.support := Finsupp.mem_support_iff.mpr (fun e => ha (by rw [e]; rfl))
    exact h _ (u (Finset.mem_biUnion.mpr
      ⟨m, hm, Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr ha)⟩))
  exact ⟨c⁻¹, inv_ne_zero (norm_pos_iff.mp hc),
    g _ (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert ..)),
    g _ (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert ..))⟩

namespace Trial
variable {C : Venue (o k)} {i j : I} {t : Test k I}

def make (i j : I) (t : Test k I) {X Y : C} (f : ℕ → Mor X Y) : Trial C i j t :=
  ⟨X, Y, f, (Deck.nonempty ..).some, (Deck.nonempty ..).some,
    t.exists_scale.choose, t.exists_scale.choose_spec⟩

lemma nonempty : Nonempty (Trial C i j t) :=
  ⟨make i j t (fun _ => aid (0:C))⟩

def op (b : Trial C i j t) : Trial C.op j i t :=
  ⟨b.Y.op, b.X.op, (fun a => (b.f a).op), b.row.op, b.col.op, b.d, b.scale⟩

lemma op_ratio (b : Trial C i j t) (r : Rank C) (w : ℝ) :
    b.op.ratio r.op w = b.ratio r w := by
  have h P h :
      r.op.val (b.op.block P h) = r.val (b.block P h) := by
    refine congrArg (r.val (X := b.col.obj) (Y := b.row.obj)) ?_
    exact Finset.sum_congr rfl fun _ _ => Mor.seq_assoc _ _ _
  rw [ratio, ratio, h, h]

end Trial

theorem TwoPositions.reversal : TwoPositions.Reversal := by
  intro k I _ _ i j _ w _ C r h
  refine ⟨h, ?_⟩
  funext t
  rw [Rank.profile, Rank.profile, show ({j, i} : Set I) = {i, j} by exact Set.pair_comm ..]
  split <;> try rfl
  let e : Trial C i j t ≃ Trial C.op j i t :=
    ⟨Trial.op, Trial.op, (by intro; rfl), (by intro; rfl)⟩
  rw [← e.iSup_comp]
  exact iSup_congr fun b => b.op_ratio r w

end OAI.NumberTheory.Langlands.BlochKato.Price
