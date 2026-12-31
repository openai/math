module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LLift
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Transfer padding along an identification

An isomorphism
`A ⊗ P → (A ⊗ R) ⊗ Q → B ⊗ Q`
given `P ≅ R ⊗ Q` and `A ⊗ R ≅ B`, and its naturality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith
open scoped Ac

variable {R : Arith} {u : R.Place} [u.Central]
  {A A' B B' C C' P Q D : R.Bundle}

/-- Intertwining by a bundle isomorphism. -/
def Across (u : R.Place) [u.Central] (f : u.Lhom A A') (g : u.Lhom B B')
    (e : IsoA A.obj B.obj) (e' : IsoA A'.obj B'.obj) : Prop :=
  f ≫ₐ u.ambToL e'.hom = u.ambToL e.hom ≫ₐ g

def twine (A B D P Q : R.Bundle)
    (p : IsoA P.obj (D.tensor Q).obj)
    (e : IsoA (A.tensor D).obj B.obj) :
    IsoA (A.tensor P).obj (B.tensor Q).obj :=
  ((IsoA.refl _).tensor p).trans <|
    (tAssoc _ _ _).symm.trans <|
    e.tensor (IsoA.refl _)

namespace Across

variable {f : u.Lhom A A'} {g : u.Lhom B B'}
  {e : IsoA A.obj B.obj} {e' : IsoA A'.obj B'.obj}

theorem trans (h : Across u f g e e')
    {k : u.Lhom C C'} {i : IsoA B.obj C.obj} {j : IsoA B'.obj C'.obj}
    (m : Across u g k i j) :
    Across u f k (e.trans i) (e'.trans j) := by
  simp only [Across, Arith.Place.ambToL, IsoA.trans] at *
  erw [AF.map_seq, AF.map_seq, ← Mor.seq_assoc, h, Mor.seq_assoc, m, ← Mor.seq_assoc]

private theorem refl (f : u.Lhom A A') :
    Across u f f (IsoA.refl _) (IsoA.refl _) := by
  simp only [Across, Arith.Place.ambToL, IsoA.refl]
  erw [AF.map_aid, AF.map_aid, Mor.seq_aid, Mor.aid_seq]

private theorem trivial (e : IsoA A.obj B.obj) :
    Across u (aid (u.atL A.inB)) (aid (u.atL B.inB)) e e := by
  rw [Across, Mor.aid_seq, Mor.seq_aid]

variable [SlopeTensor R]

private theorem tensor (h : Across u f g e e')
    {D' : R.Bundle} {x : u.Lhom C C'} {y : u.Lhom D D'}
    {i : IsoA C.obj D.obj} {j : IsoA C'.obj D'.obj}
    (m : Across u x y i j) :
    Across u (f ⊗ₐ x) (g ⊗ₐ y) (e.tensor i) (e'.tensor j) := by
  simp only [Across, Arith.Place.ambToL, IsoA.tensor] at *
  conv_lhs => arg 2; erw [u.atL_tensor_map]
  conv_rhs => arg 1; erw [u.atL_tensor_map]
  erw [← tMap_seq, h, m]
  exact tMap_seq ..

private theorem reassociate (f : u.Lhom A A') (B C : R.Bundle) :
    Across u (f ⊗ₐ aid (u.atL (B.tensor C).inB))
      ((f ⊗ₐ aid (u.atL B.inB)) ⊗ₐ aid (u.atL C.inB))
      (tAssoc _ _ _).symm (tAssoc _ _ _).symm := by
  have h := tAssoc_inv_nat f (aid (u.atL B.inB)) (aid (u.atL C.inB))
  rw [tMap_aid] at h
  exact h

end Across

theorem across_twine [SlopeTensor R] {f : u.Lhom A A'} {g : u.Lhom B B'}
    {e : IsoA (A.tensor D).obj B.obj} {e' : IsoA (A'.tensor D).obj B'.obj}
    (h : Across u (f ⊗ₐ aid (u.atL D.inB)) g e e')
    (p : IsoA P.obj (D.tensor Q).obj) :
    Across u (f ⊗ₐ aid (u.atL P.inB)) (g ⊗ₐ aid (u.atL Q.inB))
      (twine A B D P Q p e) (twine A' B' D P Q p e') :=
  ((Across.refl f).tensor (Across.trivial (A := P) (B := D.tensor Q) p)).trans <|
    (Across.reassociate f D Q).trans <|
    h.tensor (Across.refl _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
