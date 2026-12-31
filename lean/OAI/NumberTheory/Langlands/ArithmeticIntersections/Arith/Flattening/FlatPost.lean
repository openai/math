module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.Flatten
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Iso
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Outer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Iso.IsoOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle

/-! Postcomposition of a flattening with a strong map. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening

open scoped Ac

private theorem outer_via {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    (p : Passage U R S) {A : ∀ i, (R i).Bundle} {B B' : p.T.Bundle}
    (b : Bridge p.core.pass A B) (i : IsoA B.obj B'.obj) :
    (b.via i).outer p = (b.outer p).via (B' := p.outMap.bundle B') (p.outMap.c.iso i) :=
  Bridge.ext (p.outMap.c.map_seq _ _)

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
  {R : ∀ i, J i → Arith} {T : I → Arith} {S L : Arith}
  {p : ∀ i, Passage (V i) (R i) (T i)} {q : Passage U T S}
  (w : Passage (U.bind V) (fun ij => R ij.1 ij.2) L)
  {m : Map S w.T}
  (g : Flattening p q w.core.pass m)
  {n : Map S L} (i : MapIso (m.seq w.outMap) n)

private theorem cut_push (C : S.Bundle) (Z : C.Cut) :
    ((w.outMap.bundle (m.bundle C)).map (n.bundle C) (i.c.app C.obj).hom).push
      (w.outMap.g.sub (m.g.sub Z)) = n.g.sub Z := by
  have k : (w.outMap.bundle (m.bundle C)).map (n.bundle C) (i.c.app C.obj).hom =
      (i.g.app C.gen).hom := by
    rw [Bundle.map, ← m.seq_bundle_iso]
    exact i.square.bundle_map C
  rw [k, ← m.exactG.seq_sub]
  exact i.g.push_sub Z

public def post (hn : n.Strong) : Flattening p q w n where
  strong := hn
  bridge b c := ((g.bridge b c).outer w).via (i.c.app _)
  cut b c _ _ _ hx hy := by
    rw [← cut_push w i]
    exact ((Bridge.outer_cut_iff ..).mpr ⟨_, g.cut b c hx hy, rfl⟩).via _
  mor b c b' c' f := by
    rw [Bridge.via_mor, Bridge.outer_mor, g.mor _ _ _ _ f]
    let a := (c.mor c' (fun k => (b k).mor (b' k) (f k)))
    change (i.c.app _).inv ≫ₐ (m.seq w.outMap).c.map a ≫ₐ (i.c.app _).hom = n.c.map a
    erw [i.c.natural a]
    simp
    rfl
  unit := by
    rw [g.unit, outer_via, Bridge.outer_unit, Bridge.via_via, Bridge.via_via]
    congr 1
    rw [← IsoA.trans_assoc]
    exact IsoA.ext i.c.unit
  tensor b c b' c' := by
    rw [g.tensor, outer_via, Bridge.outer_tensor, ← Bridge.via_tensor,
      Bridge.via_via, Bridge.via_via, Bridge.via_via]
    congr 1
    rw [← IsoA.trans_assoc]
    exact IsoA.ext (i.c.mul ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening
