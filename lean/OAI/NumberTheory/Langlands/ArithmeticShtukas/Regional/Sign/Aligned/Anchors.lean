module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Sign.Band
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Fixed anchors across growth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open LatticeModifications Supply

namespace Sign

/-- Same slots, same hubs. Doesn't constrain face. -/
structure Aligned (s s' : Sign) : Prop where
  x : s.pair.x = s'.pair.x
  y : s.pair.y = s'.pair.y
  left : s.left.val = s'.left.val
  right : s.right.val = s'.right.val

lemma Aligned.refl (s : Sign) : s.Aligned s := ⟨rfl,rfl,rfl,rfl⟩

variable {s s' : Sign}

lemma Aligned.wide (e : s.Aligned s')
    (sub : s.pair.face ⊆ s'.pair.face)
    (slots : s.pair.face.slots = s'.pair.face.slots)
    (j l x) (h : (s.band j l).Wide x) :
    (s'.band j l).Wide x := by
  obtain ⟨⟨hs,hn,hp⟩,lft,rgt⟩ := h
  refine ⟨⟨hs.mono sub, hn, slots ▸ hp⟩, ?_, ?_⟩
  · change l * j < x (s'.pair.x,s'.left.val.2)
    rw [← e.left, ← e.x]
    exact lft
  · change l * j < x (s'.pair.y,s'.right.val.2)
    rw [← e.right, ← e.y]
    exact rgt

end Sign

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
