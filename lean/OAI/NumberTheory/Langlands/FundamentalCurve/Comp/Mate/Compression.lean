module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Palette

/-!
# Compress a finite join in a band
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open Shutter ArithmeticIntersections.Toric
namespace Mate

open Topology.Langlands

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
  {b : BaseGeo X} (m : Mate b)

variable {i j : Strip}

lemma part_rect (le : j ≤ i) (u P Q y z) :
    b.part j (m.rect i u P Q y z) = m.rect j u P Q y z := by
  unfold BaseGeo.part rect BaseGeo.box
  rw [inf_left_comm,inf_left_comm (b.band.bin j).lit,inf_left_comm (b.band.bin j).lit,
    inf_of_le_left (b.band.bin_mono le).1]

lemma restrict (le : j ≤ i) (H t) :
    (b.band.bin j).castOn (m.freeze i H t) ≤ m.freeze j H t := by
  rw [castOn, Mor.push_le_iff]
  refine m.freeze_le fun u hu P y z lt => ?_
  rw [←Mor.push_le_iff,←castOn,
    (b.band.keeps (fun _ => m.band_rect ..) j).cast_eq,←BaseGeo.part,m.part_rect le]
  by_cases hn : m.tile j u P.s y z = ⊥
  · exact hn.le.trans bot_le
  exact m.freeze_tile hu P ((add_le_add (mul_le_mul_of_nonneg_right le.2
    (add_nonneg hu.1 (m.rect_pos hn).1.le)) le_rfl).trans_lt lt)

lemma outside (l : Uncut j i.lo) (r : Uncut j i.hi) (out : ¬ j ≤ i) (H t) :
    (b.band.bin j).castOn (m.freeze i H t) = ⊥ := by
  refine cast_eq_bot.mpr ((m.freeze_box.trans inf_le_right).trans ?_)
  rcases l with e|e
  · exact (inf_le_right.trans (b.band.mono e).2).trans le_sup_left
  rcases r with g|g
  · exact (out ⟨e,g⟩).elim
  · exact (inf_le_left.trans (b.band.mono g).1).trans le_sup_right

variable {p : Palette} (s : Finset (License p b.freq))

def finiteDiag (H) := s.sup fun e => m.freeze e.i H e.t

lemma finite_band (H x) : (b.band.pre x).Keeps (m.finiteDiag s H) := by
  rw [finiteDiag,Finset.sup_eq_iSup]
  exact keeps_iSup fun _ => keeps_iSup fun _ => m.band_freeze ..

lemma compression (H) :
    ∃ marks : Finset ℝ, ∀ j, (∀ x ∈ marks, Uncut j x) →
      b.part j (m.finiteDiag s H) ≤ ⊥ ∨
        ∃ t, p.allows j t ∧ b.part j (m.finiteDiag s H) ≤ m.freeze j H t := by
  classical
  refine ⟨(s.image (fun e => e.i.lo)) ∪ (s.image (fun e => e.i.hi)), fun j clean => ?_⟩
  let active := s.filter fun e => j ≤ e.i
  have gen (V) (k : ∀ e ∈ active, m.freeze j H e.t ≤ V) :
      b.part j (m.finiteDiag s H) ≤ V := by
    apply le_trans ((b.band.bin j).inf_cast _)
    rw [castOn,Mor.push_le_iff]
    refine Finset.sup_le fun e he => ?_
    rw [←Mor.push_le_iff,←castOn]
    by_cases le : j ≤ e.i
    · exact (m.restrict le ..).trans (k e (Finset.mem_filter.mpr ⟨he,le⟩))
    rw [m.outside (clean _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)))
      (clean _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))) le]
    exact bot_le
  by_cases ne : active.Nonempty
  · obtain ⟨e,he,top⟩ := active.exists_max_image License.t ne
    exact Or.inr ⟨e.t,p.narrow e.ok (Finset.mem_filter.mp he).2,
      gen _ (fun _ h => m.freeze_mono le_rfl (top _ h))⟩
  exact Or.inl (gen _ (fun _ h => (ne ⟨_,h⟩).elim))

open Filter _root_.Topology
open scoped RankMetric

lemma finite_test {a : Strip} {z}
    (test : ∀ s : Finset (License p b.freq),
      gap (b.part i (m.finiteDiag s a.hi)) (m.diagonal p a.lo) ≤ z) :
    m.growth p i a ≤ z := by
  classical
  have tend : Tendsto (fun s => m.finiteDiag s a.hi) atTop (𝓝 (m.diagonal p a.hi)) :=
    tendsto_finset_sup _
  exact le_of_tendsto ((continuous_gap.tendsto _).comp
    ((tendsto_const_nhds.inf_nhds tend).prodMk_nhds tendsto_const_nhds))
    (Eventually.of_forall test)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Mate
