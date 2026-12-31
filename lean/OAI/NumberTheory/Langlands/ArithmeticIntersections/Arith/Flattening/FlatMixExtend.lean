module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FlatMixing.FlatMix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening.Flatten
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Outer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps

/-! Extend a flattening on the core of the second passage. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening

open scoped Ac

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}
  {R : ∀ i, J i → Arith} {T : I → Arith} {S : Arith}
  {p : ∀ i, Passage (V i) (R i) (T i)} {q : Passage U T S}
  {w : Passage (U.bind V) (fun ij => R ij.1 ij.2) S}
  (g : Flattening p q.core.pass w q.outMap)
  {A A' : ∀ i j, (R i j).Bundle} {B B' : ∀ i, (T i).Bundle} {C C' : S.Bundle}

private def through (b : ∀ i, Bridge (p i) (A i) (B i)) (c : Bridge q B C) :
    Bridge w (fun ij => A ij.1 ij.2) C :=
  (g.bridge b c.inner).via c.iso

private theorem through_via (b : ∀ i, Bridge (p i) (A i) (B i))
    {X : q.T.Bundle} (c : Bridge q.core.pass B X) (i : IsoA (q.outMap.bundle X).obj C.obj) :
    through g b ((c.outer q).via i) = (g.bridge b c).via i := by
  let d : Bridge q B C := (c.outer q).via i
  have e : d.inner.comp c = c.iso := IsoA.ext (Mor.aid_seq _)
  have h : (g.bridge b d.inner).comp (g.bridge b c) = q.outMap.c.iso c.iso := by
    apply IsoA.ext
    rw [Bridge.comp_hom, g.mor b _ b _ (fun _ _ => aid _)]
    simp only [Bridge.mor_aid, ← Bridge.comp_hom, e, AF.iso_hom]
  have id : d.iso = (q.outMap.c.iso c.iso).trans i := rfl
  change (g.bridge b d.inner).via d.iso = _
  rw [id, ← h, ← Bridge.via_via, Bridge.via_comp]

private theorem undo {X Y : S.Bundle} (c : Bridge q B X) (i : IsoA X.obj Y.obj) :
    ((c.via i).via i.symm : Bridge q B X) = c := by
  rw [Bridge.via_via]
  have : i.trans i.symm = .refl _ := IsoA.ext i.hom_inv
  rw [this, Bridge.via_refl]

public def mix : FlatMixing p q w where
  bridge := through g
  mor b c b' c' f := by
    rw [← c.outer_inner, ← c'.outer_inner, through_via, through_via, Bridge.via_mor,
      g.mor b _ b' _ f, Bridge.via_mor, Bridge.outer_mor]
  cut b c _ _ _ hx hy := by
    rw [← c.outer_inner, Bridge.via_Cut_iff, Bridge.outer_cut_iff] at hy
    obtain ⟨_,hc,hz⟩ := hy
    rw [through, Bridge.via_Cut_iff, ← hz]
    exact g.cut b _ hx hc
  unit := by
    rw [← undo (Y := q.outMap.bundle q.T.unit) q.unit q.outMap.tc.unit, ← Bridge.outer_unit, through_via, g.unit]
    exact undo _ _
  tensor b c b' c' := by
    rw [← c.outer_inner, ← c'.outer_inner, through_via, through_via,
      ← Bridge.via_tensor, ← undo (Y := q.outMap.bundle (c.mid.tensor c'.mid))
        ((c.inner.outer q).tensor (c'.inner.outer q))
        (q.outMap.tc.mul _ _), ← Bridge.outer_tensor, Bridge.via_via,
      through_via, g.tensor, ← Bridge.via_via, undo, Bridge.via_tensor]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Flattening
