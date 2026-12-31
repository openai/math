module

public import OAI.NumberTheory.Langlands.ResolutionSSQ
public import OAI.NumberTheory.Langlands.SSQRight
public import OAI.NumberTheory.Langlands.ResolutionCoefficient

/-! # Strict presentations compatible with movers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ

open scoped Ac

variable {R S : Arith} {W : Ac} [Tensor W]

section

variable {A B A' B' : R.Bundle} {q : SSQ A B} {r : SSQ A' B'}

private lemma invert {X Y X' Y' : R.C} {i : Mor X Y} {j : Mor X' Y'}
    {a : IsoA X X'} {b : IsoA Y Y'} (h : i ≫ₐ b.hom = a.hom ≫ₐ j) :
    j ≫ₐ b.inv = a.inv ≫ₐ i := by
  apply a.hom_epic.cancel.mp
  rw [a.hom_inv_seq, ← Mor.seq_assoc, ← h, Mor.seq_assoc, b.hom_inv, Mor.seq_aid]

lemma isoSquare_middle {a : IsoA A.obj A'.obj} {b : IsoA B.obj B'.obj}
    (j : IsoA q.M.obj r.M.obj)
    (h : q.i ≫ₐ a.hom = j.hom ≫ₐ r.i) (k : q.p ≫ₐ b.hom = j.hom ≫ₐ r.p) :
    q.obj.IsoSquare r.obj a b :=
  ⟨Sq.square_span _ h k, Sq.square_span _ (invert h) (invert k)⟩

end

variable {F : TFun W R.B} {G : TFun W S.B} {H : AF W S.B}
variable {C : W} {X : R.Bundle} (q : SSQ (F.bundle C) X) (Y : W)

/-- Spectator via the wire functor. -/
def partner : SSQ (F.bundle (C ⊗ₒ Y)) (X.tensor (F.bundle Y)) :=
  (q.right _).via _ (R.obj.iso (F.mul C Y)).symm

lemma partner_bow (m : BasedAddMap F.toAF H)
    {u : m.toAddMap.Mover F G} (hu : u.Valid)
    (e : IsoA (S.obj (H (C ⊗ₒ Y))) (S.obj (H C) ⊗ₒ S.obj (G Y)))
    (he : u.app (R.obj (F C)) Y ≫ₐ (m.ciso C).hom ▷ₐ S.obj (G Y) =
      m.c.map (R.obj.map (F.mul C Y).hom) ≫ₐ (m.ciso (C ⊗ₒ Y)).hom ≫ₐ e.hom) :
    ((q.partner Y).based m).obj.IsoSquare ((q.based m).right (G.bundle Y)).obj
      e (hu.iso X.obj Y).iso := by
  refine isoSquare_middle (hu.iso q.M.obj Y).iso ?_ (hu.natural_right q.p Y)
  change (m.c.map (q.i ▷ₐ _ ≫ₐ R.obj.map (F.mul C Y).hom) ≫ₐ
      (m.ciso (C ⊗ₒ Y)).hom) ≫ₐ e.hom =
    u.app q.M.obj Y ≫ₐ (m.c.map q.i ≫ₐ (m.ciso C).hom) ▷ₐ _
  rw [m.c.map_seq, Mor.seq_assoc, Mor.seq_assoc, ← he, wr_seq]
  exact (raₐ% hu.natural_right) q.i Y _

lemma partner_basedT (m : BasedTMap F G) :
    ((q.partner Y).based m.toBasedAddMap).obj.IsoSquare
      ((q.based m.toBasedAddMap).right (G.bundle Y)).obj
      (S.obj.iso (G.mul C Y)).symm
      (m.valid_mover.iso X.obj Y).iso := by
  apply q.partner_bow Y _ m.valid_mover
  rw [m.mover_post]
  rw [← Mor.seq_assoc, (m.covers_mul C Y).eq, Mor.seq_assoc]
  erw [(S.obj.iso (G.mul C Y)).hom_inv, Mor.seq_aid]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SSQ
