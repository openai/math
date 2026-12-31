module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Square.SquareCmp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TrimIsoAPI

/-!
# Diagonal square lemma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Square

open scoped Ac


variable {I : Type} {U : UFrame I} {R S T T' : Arith} {p : Passage U (fun _ => R) T}
  {q : Passage U (fun _ => S) T'}

theorem diagonalSquareAPI [InducedAPI] [TrimIsoAPI] : DiagonalSquareAPI where
  square := by
    intro I U _ R S T T' L L' _ _ _ _ _ _ _ _ s s' a h l l' b c d d'
    obtain ⟨m,⟨u⟩⟩ := InducedAPI.induce (fun _ => a) (fun _ => h) l l'.pass
    obtain ⟨e,_⟩ := TrimIsoAPI.extend (b.seq m) (a.seq c) (cmp d d' u)
      (natural d d' u)
      (fun X Y => (Mor.seq_assoc ..).trans (mul d d' u X Y))
      ((Mor.seq_assoc ..).trans (unit d d' u))
    exact ⟨m,u.strong,⟨e⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Square
