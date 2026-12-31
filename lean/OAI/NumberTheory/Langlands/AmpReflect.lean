module

public import OAI.NumberTheory.Langlands.AmpStack
public import OAI.NumberTheory.Langlands.EquivDefs
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-! # Reflection by equivalence on bundles -/

public section

namespace OAI.NumberTheory.Langlands.Port

open scoped Ac

theorem map_surjective {C D : Ac} [Tensor C] [Tensor D] (F : TFun C D) (h : F.IsEquiv)
    {X Y : C} (p : Port (F X) (F Y)) :
    ∃ q : Port X Y, q.map F = p := by
  obtain ⟨Z,e,rfl⟩ := p.exists_mk
  obtain ⟨T,⟨i⟩⟩ := h.essSurj Z
  let e' := ((IsoA.refl (F X)).tensor i).trans e
  refine ⟨mk T (h.full.preimageIso h.faithful ((F.mul X T).symm.trans e')), ?_⟩
  rw [map_mk, h.full.iso_preimageIso, mk_eq_mk]
  exact ⟨i, by simp [e']; rfl⟩

end OAI.NumberTheory.Langlands.Port

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Stack

open Arith

theorem reflect_bundle {R S : Arith} {I : Type} {m : Map R S}
    (equiv : m.bundleT.IsEquiv) (hm : m.Strong) {a b : Stack R I}
    (link : (a.map m).Link (b.map m)) : a.Link b := by
  obtain ⟨A,p,q,n,r,H⟩ := link
  obtain ⟨C,⟨e⟩⟩ := equiv.essSurj A.inB
  let t : BPort A (m.bundle C) := Port.ofIso e.symm
  apply lift_link hm (C := C) (p := p.trans t) (q := q.trans t)
  · exact Port.map_surjective _ equiv _
  · exact Port.map_surjective _ equiv _
  · exact n.of_iso (S.obj.iso e)
  · exact (S.rank_iso (S.gen.iso e)).trans r
  · intro i
    rw [p.cut_trans t, q.cut_trans t, H]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Stack
