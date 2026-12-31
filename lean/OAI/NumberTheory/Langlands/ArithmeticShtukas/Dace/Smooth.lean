module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Match
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsDraft
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Neutrality of matches in white widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
open LatticeModifications Supply PIT Cuisine Filter


variable {I : Type} {M : Machine I} {s : Station I} {a b : Batch M.N} {f : Tape M a b}
    {x : Qty} {y : I → Qty} {m : I → Marker} {c : ℝ}

lemma moment (pad : 0 ≤ s.pad) (h : Swell M s x a y m c) : Moment s a x y m c where
  near := h.marked.toClear.near pad
  deck := by
    filter_upwards [h.marked.term,h.marked.badge] with i t b
    exact ⟨fun j => ⟨(t j).1,b.1 j,(t j).2⟩, b.2.1.1,b.2.2⟩
  allowed := h.marked.allowed
  spare := h.marked.regular.spare
  mass := h.mass

lemma Match.neutral {p : Lamps M} (hp : Foundation s p)
    (h : Match s.U f) (v : Swell M s x a y m c) :
    f.Neutral s p := by
  have l : Level s p a b :=
    (moment hp.pad v).sailed.level (moment hp.pad (h.swell v)).sailed v.white.nonneg
      (by simp [Sack.uniform]) hp
  exact l.split (fun i => (hp.furnished i).toGood) h.half

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
