module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate.CrateBound

/-!
# Tensor crates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith
open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central] {A B : R.Bundle}

namespace Crate

open CategoryTheory.Langlands

open BL BF

variable {v} [SlopeTensor R]

private lemma bounded_tensor (c : Crate v A) (d : Crate v B) :
    (v.bounded.iso (c.g.tensor d.g) : IsoA (bd _ (v.formal (c.port.tensor d.port)))
      (bd _ (v.formal (A.tensor B)))) =
    ((bd _).iso (v.formalMulIso _ _).symm).trans
      ((btensorIso (A := v.formal c.port) (B := v.formal d.port)
          (v.bounded.iso c.g) (v.bounded.iso d.g)).trans
        ((bd _).iso (v.formalMulIso _ _))) :=
  IsoA.ext (v.bounded_tensor c.g.hom d.g.hom)

private lemma act_pair {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C] {X Y Z X' Y' Z' : FB C}
    (p : IsoA Z (X ⊗ₒ Y)) (q : IsoA (X' ⊗ₒ Y') Z')
    (f : IsoA (bd C X) (bd C X')) (g : IsoA (bd C Y) (bd C Y'))
    (h : IsoA (bd C Z) (bd C Z'))
    (hh : h = ((bd _).iso p).trans ((btensorIso f g).trans ((bd _).iso q)))
    {x : BL X'} {y : BL Y'} (hx : BF.act f (base _) = x) (hy : BF.act g (base _) = y) :
    BF.act h (base _) = BF.act ((bd _).iso q) (x.tensor y) := by
  rw [hh, act_trans, act_bd_base, act_trans, ← tensor_chart, hx, hy]

@[instance_reducible] def tensor (c : Crate v A) (d : Crate v B) :
    Crate v (A.tensor B) where
  port := c.port.tensor d.port
  g := c.g.tensor d.g
  x := c.x.tensor d.x
  act := by
    exact (act_pair (v.formalMulIso c.port d.port).symm (v.formalMulIso A B) _ _ _
      (bounded_tensor c d) c.act d.act).trans (v.formalLat_tensor c.x d.x).symm

end Crate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
