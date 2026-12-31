module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
public import OAI.NumberTheory.Langlands.CategoryEmb

/-!
# Transport cuts on images across a based square

Over the generic category of R, a based map m gives the pullback system
of cuts on m-images. Postcomposition by n and a based isomorphism to m'
give transport from that system to the one for m'. Its restriction on
the wires is precisely the operation of n.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMap

open scoped Ac

variable {C : Ac} [Tensor C] {R S L : Arith}
  {F : TFun C R.B} {G : TFun C S.B} {H : TFun C L.B}
  (m : BasedMap F G) (m' : BasedMap F H) (n : BasedMap G H)

abbrev TriangleIso := BasedTMap.Iso (m.seq n).toBasedTMap m'.toBasedTMap

variable (i : TriangleIso m m' n)

def triangle : WireSquare m.gT m'.gT where
  emb := n.gT
  iso := i.g
  scales := ⟨n.exactG, fun _ => (n.rank_eq _).trans (one_mul _).symm, zero_le_one⟩

theorem triangle_left {X : R.G} (p : R.wireSys.pred X) :
    (m.triangle m' n i).cut (m.categoryEmb.toEmb p) = m'.categoryEmb.toEmb p := by
  change (i.g.app X).hom.push (n.g.sub (m.g.sub p)) = _
  rw [← m.exactG.seq_sub]
  exact i.g.toAI.push_sub p

theorem triangle_wire {X : C} (p : (G.bundle X).Cut) :
    (m.triangle m' n i).cut ((m.giso X).inv.push p) = (m'.giso X).inv.push (n.cut p) := by
  change (i.g.app _).hom.push (n.g.sub _) = (m'.giso X).inv.push ((n.giso X).hom.push (n.g.sub p))
  rw [n.exactG.sub_push, ← Mor.seq_push, ← Mor.seq_push]
  suffices n.g.map (m.giso X).inv ≫ₐ (i.g.app _).hom = (n.giso X).hom ≫ₐ (m'.giso X).inv by rw [this]
  apply (m'.giso X).hom_monic.cancel.mp
  have h : (i.g.app _).hom ≫ₐ (m'.giso X).hom = n.g.map (m.giso X).hom ≫ₐ (n.giso X).hom := by
    exact (i.gfits X).trans (congrArg IsoA.hom (m.seq_giso n.toBasedAddMap X))
  rw [Mor.seq_assoc, Mor.seq_assoc, h, ← Mor.seq_assoc, ← AF.map_seq]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMap
