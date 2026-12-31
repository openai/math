module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh.Skiff
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Cut.Fur

/-!
# Density of unit-pins
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh

open LatticeModifications PIT Lab _root_.CategoryTheory DG Filter

variable {I J D ι : Type} [AddCommGroup D] {S : I → Type} {M : Machine J}
  {p : ∀ i, S i → J} {U : UFrame I}

-- Control projection unfolding when comparing dense graph maps.
set_option backward.isDefEq.lazyProjDelta false in
lemma pinned [CanvasLaw] [CastLaw] {s : Sleigh U M p D ι} {L : Lab ι} {n}
    (h : s.flat.full.Production L n)
    (b : s.flat.hedge.Basic) (d : (s.front L).Dense .direct s.forget) :
    s.Pinned L := by
  let e : Cut s.cut.grove := ⟨s.clip.Pin, Clippings.Pin.clip⟩
  have he : e.Seats := by
    intro x
    change s.clip.Clip at x
    have v := x.grown.ready.root
    have w : s.clip.Eligible (x.grain.ag.root M) x.width :=
      x.eligible.mono fun _ i => i.ready.root
    exact ⟨⟨⟨_,v⟩, _, w⟩, rfl⟩
  exact he.after_dense h b d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Sleigh
