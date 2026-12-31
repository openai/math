module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.MDS
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere.Performance.Clear
import OAI.NumberTheory.Langlands.Wires.Running.RunPP

/-!
# Transport to cylinders
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

namespace Performance

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
  {G H : Stock K S} {t : Tie G H} {P : Desk t}
  {X Y Z : K}
  [Wires.ExtensionKit.{0,0}] {B : Cloud} {F : TFun K B.N}
  {w : Weather G H B F} (π : Performance P w)
  {U : K}

def Unbound {d} (p : Sb (B.W.eval d (F X))) : Prop :=
  ∃ (Z : K) (f : P.arr Z X), P.stored.Supports ⊥ f ∧ (π.eval d f).range = p

theorem Unbound.free (hw : w.Clear t) {d} {p : Sb (B.W.eval d (F X))}
    (hp : π.Unbound p) : B.R.SupportsSb ⊥ p := by
  obtain ⟨_,_,h,rfl⟩ := hp
  intro m n e
  rw [B.R.moveSb_range, B.R.moveSb_range, π.free hw h d e]

def landing (d) (e : IsoA (P.ob U) (P.ob (X ⊗ₒ Z))) :
    IsoA (B.W.eval d (F U)) (B.W.eval d (F X ⊗ₒ F Z)) :=
  (π.evalIso d e).trans ((B.W.eval d).iso (F.mul X Z)).symm

theorem landing_trans (d) (c : IsoA (P.ob Y) (P.ob U))
    (e : IsoA (P.ob U) (P.ob (X ⊗ₒ Z))) :
    (π.landing d (c.trans e)).hom = π.eval d c.hom ≫ₐ (π.landing d e).hom := by
  change π.eval d (c.hom ≫ₐ e.hom) ≫ₐ _ = _
  rw [eval_seq, Mor.seq_assoc]
  rfl

theorem landing_cyl (d) (f : P.arr Y X)
    (e : IsoA (P.ob X) (P.ob (X ⊗ₒ Z))) (e' : IsoA (P.ob Y) (P.ob (Y ⊗ₒ Z)))
    (h : f ≫ₐ e.hom = e'.hom ≫ₐ P.A.wr f Z) :
    (π.landing d e).hom.push (π.eval d f).range =
      B.R.cyl (F Z) (π.eval d f).range := by
  have g : π.eval d f ≫ₐ (π.landing d e).hom =
      (π.landing d e').hom ≫ₐ (B.R.activeAt d).wr (π.eval d f) (F Z) := by
    change π.eval d f ≫ₐ π.eval d e.hom ≫ₐ (B.W.eval d).map (F.mul X Z).inv =
      (π.eval d e'.hom ≫ₐ (B.W.eval d).map (F.mul Y Z).inv) ≫ₐ _
    rw [← Mor.seq_assoc, ← eval_seq, h, eval_seq, eval_wr]
    simp only [Mor.seq_assoc]
    rw [← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid]
  rw [← Mor.range_seq, g, (π.landing d e').hom_epic.range_seq, B.R.cyl_range]

theorem landing_then (d) (e : IsoA (P.ob U) (P.ob (X ⊗ₒ Z)))
    (p : Mor (X ⊗ₒ Z) Y) :
    π.eval d (e.hom ≫ₐ P.ob.map p) =
      (π.landing d e).hom ≫ₐ (B.W.eval d).map ((F.mul X Z).hom ≫ₐ F.map p) := by
  rw [eval_seq, eval_map]
  change _ = (π.eval d e.hom ≫ₐ (B.W.eval d).map (F.mul X Z).inv) ≫ₐ _
  rw [Mor.seq_assoc, ← AF.map_seq,
    ← Mor.seq_assoc (F.mul X Z).inv, IsoA.inv_hom, Mor.aid_seq]

theorem then_landing (d) (e : IsoA (P.ob U) (P.ob (X ⊗ₒ Z)))
    (p : Mor Y (X ⊗ₒ Z)) :
    π.eval d (P.ob.map p ≫ₐ e.inv) =
      (B.W.eval d).map (F.map p ≫ₐ (F.mul X Z).inv) ≫ₐ (π.landing d e).inv := by
  rw [eval_seq, eval_map]
  change _ = _ ≫ₐ (B.W.eval d).map (F.mul X Z).hom ≫ₐ π.eval d e.inv
  rw [← Mor.seq_assoc, ← AF.map_seq,
    Mor.seq_assoc (F.map p), IsoA.inv_hom, Mor.seq_aid]

end Performance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
