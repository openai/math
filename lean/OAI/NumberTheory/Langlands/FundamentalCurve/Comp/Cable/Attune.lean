module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Broad

/-! Functoriality for an integral morphism on the spectator. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)

open FundamentalCurve.Toric
variable [Venue B] {E D X : B.R.Bundle}

variable {t} {e : Alive E} {n : Alive D}
  {F : (t.amp e).Tune} {G : (t.amp n).Tune}

structure Attune (F : (t.amp e).Tune) (G : (t.amp n).Tune)
    (g : Mor E.gen D.gen) : Prop where
  int : E.Integral D g
  sends (a I) {w} : 0 ≤ w → (aid (t.S I w).gen ⊗ₐ g).push (F a I w) ≤ G a I w

namespace Attune

variable {g : Mor E.gen D.gen} (h : Attune F G g)
include h

lemma screen {u} (p : 0 ≤ u) :
    (aid (t.T u).gen ⊗ₐ g).push (play F u) ≤ play G u := by
  obtain ⟨g,rfl⟩ := h.int
  unfold play
  refine Mor.push_le_iff.mpr (iSup_le fun a => Mor.push_le_iff.mp ?_)
  rw [← (t.T u).map_aid,←Bundle.map_tensor]
  refine via_tone p ((t.amp n).neutral p) (clear_play G p) _ ?_
  intro s I w k d
  refine le_trans ?_ (plays G a s I p k ⟨d.prime,d.ordered,d.time⟩)
  unfold sample feed
  have m : (s.red.map (aid (t.S I w).obj ⊗ₐ g)).push (s.sp ((t.amp e).S I w) (F a I w)) ≤
      s.sp ((t.amp n).S I w) (G a I w) := by
    refine s.move (A:=(t.S I w).tensor E) (D:=(t.S I w).tensor D) ?_
    erw [Bundle.map_tensor,Bundle.map_aid]
    exact h.sends _ _ (p.trans k)
  have z : (t.amp e).emit I w ≫ₐ (t.amp e).ender u w ≫ₐ (aid (t.T u).obj ⊗ₐ g) =
      aid (t.S I w).obj ⊗ₐ g ≫ₐ (t.amp n).emit I w ≫ₐ (t.amp n).ender u w := by
    change (t.emit I w ⊗ₐ _) ≫ₐ (t.ender u w ⊗ₐ _) ≫ₐ _ =
      _ ≫ₐ (t.emit I w ⊗ₐ _) ≫ₐ (t.ender u w ⊗ₐ _)
    simp [tMap_seq_tMap]
  rw [←Mor.seq_push,←Mor.seq_push, ←AF.map_seq, ←AF.map_seq,z, AF.map_seq,AF.map_seq,
      Mor.seq_push,Mor.seq_push]
  exact Mor.push_mono _ (Mor.push_mono _ m)

omit h [Venue B] in
lemma slide {A B' : B.R.G} (f : Mor A B') (x) :
    (f ⊗ₐ aid D.gen).push ((aid A ⊗ₐ g).push x) =
    (aid B' ⊗ₐ g).push ((f ⊗ₐ aid E.gen).push x) := by
  simp [←Mor.seq_push,tMap_seq_tMap]

lemma tests (a w) :
    (aid (t.T w).gen ⊗ₐ g).push (test (play F) a w) ≤ test (play G) a w := by
  refine (le_test (t := t.amp n)).mpr fun u v p q r s => ?_
  rw [amp_block,slide,←amp_block _ e]
  exact (Mor.push_mono _ (in_test (play F) p q r s)).trans (h.screen p)

lemma tape {d} (p : 0 ≤ d) (a) :
    (aid (t.T d).gen ⊗ₐ g).push (tapeNote F d a) ≤ tapeNote G d a := by
  rcases le_total a 0 with k|k
  · rw [tape_full G _ k]; exact le_top
  have l : d ≤ a+d := by linarith
  unfold tapeNote tailcode
  rw [←Mor.push_le_iff,amp_late _ n p l,slide, ← amp_late _ e p l]
  exact (Mor.push_mono _ (Mor.push_le_iff.mpr le_rfl)).trans (h.tests ..)

lemma tips {d w} (p : 0 ≤ d) (l : d ≤ w) :
    (aid (t.T d).gen ⊗ₐ g).push (tip (play F) w d) ≤ tip (play G) w d := by
  unfold tip
  rw [←Mor.push_le_iff,amp_late _ n p l,slide, ← amp_late _ e p l]
  exact (Mor.push_mono _ (Mor.push_le_iff.mpr le_rfl)).trans (h.screen (p.trans l))

lemma slot (I a) :
    (aid (t.S I 0).gen ⊗ₐ g).push (slotNote F I a) ≤ slotNote G I a := by
  refine le_iInf₂ fun w p => ?_
  rw [←Mor.push_le_iff,amp_signal _ n _ p,slide,←amp_signal _ e _ p]
  exact (Mor.push_mono _ (Mor.push_le_iff.mpr (resonates (play F) I a p))).trans (h.tests ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Attune
