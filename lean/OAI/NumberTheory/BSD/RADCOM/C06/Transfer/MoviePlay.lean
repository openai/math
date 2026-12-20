module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Movie

/-!
# Playing a movie
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

variable {C : Sheet} {M : Meter W}
local notation "a₀" => W.ract P

theorem Natural.star {F G : C.Map (W.R P)} {f} (h : Natural F G f)
    {Y Z : W.N.Ob} {g} (hg : g :ₒ Y ⟶ Z) :
    Natural (((a₀).right Y).comp F) (((a₀).right Z).comp G)
      (fun S => f S ⋆[a₀] g) where
  on S := (a₀).on_star (h.on _) hg
  square k := by
    change G.arr k ⋆[a₀] Z.id ⊚ (f k.src ⋆[a₀] g) =
      (f k.tgt ⋆[a₀] g) ⊚ (F.arr k ⋆[a₀] Y.id)
    rw [← (a₀).comp_star_comp ((h.on _).tgt.trans (G.src_arr k).symm),
        ← (a₀).comp_star_comp ((F.tgt_arr k).trans (h.on _).src.symm),
        h.square, Arr.id_comp hg.tgt, Arr.comp_id hg.src]
    · exact hg.src.symm
    · exact hg.tgt

/-- The functor obtained by playing the frame at lane `y`. -/
abbrev Deck.output (k : Deck C W P) (M : Meter W) (y : M.Q.Lane) :=
  ((a₀).right (M.coeff.ob y.2)).comp (k.pad (Lane.dev y.1))

theorem Movie.play_nat {k : Deck C W P} (x : Movie k E)
    (M : Meter W) {y z : M.Q.Lane} (e : M.Q.Edge y z) :
    Natural (k.output M y) (k.output M z)
      (fun S => ((x.frame S).play M).arr e) := by
  have h := x.step_nat (Lane.Edge.valid e.1) (Lane.valid y.1)
  rw [Lane.Edge.go] at h
  exact h.star (M.valid e.2)

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
