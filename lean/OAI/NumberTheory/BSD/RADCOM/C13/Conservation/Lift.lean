module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Defs
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.ProductDefs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.BoxSubmodel
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle

/-!
# Constructing lifts of flat cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet

variable {T : Tower} {W : Coh} [W.Linear KB]
  {A H B : Pen T W.C}

theorem Mixed.nonempty {m u t} (h : Mixed A m u t) : A.dom.Nonempty :=
  h.dom ▸ mixedDom.nonempty m u t

theorem Mixed.product_free {m u v t}
    (a : Mixed A m u t) (h : Mixed H ∅ v 0) (b : Mixed B m (u ∪ v) t)
    (j : B.Joint A H) : B.Product A H where
  toJoint := j
  dom := by
    have hd := j.disjoint
    rw [a.supp, h.supp] at hd
    rw [a.dom, a.supp, h.dom, h.supp, b.dom,
      mixedDom.product hd a.disjoint h.disjoint (a.tail.mono Finset.subset_union_left) .zero,
      add_zero, Finset.union_empty]

theorem Base.product {d} {M : Marks d} {ta tw Q}
    (h : Base M A H B ta tw Q) : B.Product A H :=
  h.left.product_free h.ref.toMixed h.both h.joint


variable [T.Laws] [Pen.Laws] [W.Strict]

theorem Flat.lift {m u t n v s p w r}
    (a : Mixed A m u t) (h : Mixed H n v s) (b : Mixed B p w r)
    (prod : B.Product A H)
    {X} (x : Flat A X) : Lift A H B X (B.gen.cylR A.gen H.gen X) := by
  have prod' : B.gen.Product A.gen H.gen := prod.pushT W.η
  have flat := prod'.cylR_flat b.lex.gen a.lex.gen h.ex.gen a.linear.gen h.linear.gen
    (fun _ _ => Ob.flat _) x.flat
  obtain ⟨_,ha⟩ := a.nonempty
  obtain ⟨_,hh⟩ := h.nonempty
  refine ⟨x, ⟨?_, flat.toFlatCut⟩, flat.split⟩
  refine flat.reg_all b.toDomain b.bun (prod.mem ha hh) ?_
  rw [flat.split ha hh, prod.obj ha hh]
  exact (x.reg ha).mul ((h.bun hh).reg_full)


theorem Base.lift {d} {M : Marks d} {ta tw Q}
    (h : Base M A H B ta tw Q) {X} (x : Flat A X) :
    Lift A H B X (B.gen.cylR A.gen H.gen X) :=
  x.lift h.left h.ref.toMixed h.both h.product

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
