module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QTop

import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Reduced

public import OAI.NumberTheory.Langlands.AG.DimensionRelative
import OAI.NumberTheory.Langlands.AG.Spectral

/-!
# Dimension for QP spaces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}


variable (k) in
class OpenQP : Prop where
  qp {X Y : Space k} [QP Y] {j : X ⟶ Y} : OpenImm j → QP X

variable [QP X] [QP Y] [QP Z]

lemma qfinite (f : X ⟶ Y) : FiniteType f := by
  refine FiniteType.of_comp ?_ (FTSep.finiteType Y).representable
    (separated _).quasiSeparated
  exact Subsingleton.elim (toPt X) (f ≫ toPt Y) ▸ FTSep.finiteType X

private lemma ex (f : X ⟶ Y) : LocallyFiniteExpansion f :=
  (qfinite f).locallyFiniteType.locallyFiniteExpansion

private lemma expBase (X : Space k) [QP X] : LocallyFiniteExpansion (toPt X) :=
  (FTSep.finiteType X).locallyFiniteType.locallyFiniteExpansion

lemma fibers_comp {f : X ⟶ Y} {g : Y ⟶ Z} {d e}
    (hf : Flat f) (hd : FibersPureDim f d) (he : FibersPureDim g e) :
    FibersPureDim (f ≫ g) (d + e) :=
  hd.comp he (ex f) (ex g) hf

lemma qpure {f : X ⟶ Y} {d e} (hf : Flat f) (hd : FibersPureDim f d)
    (he : PureDim Y e) : PureDim X (d + e) :=
  hf.pureDim (ex f) (expBase X) (expBase Y) hd he

lemma qmono (f : X ⟶ Y) [Mono f] (x : X.Pt) : iDim (ptMap f x) = iDim x :=
  iDim_eq_of_dimCl ((expBase X).dimCl_mono (expBase Y) f x)

lemma Whole.openImm {i} (h : Whole Y i) {f : X ⟶ Y} (hf : OpenImm f)
    (hne : X.Pt) : Whole X i := by
  let := hf.mono
  obtain ⟨x,hx,g⟩ := h.generic
  obtain ⟨y,rfl⟩ := (g _).mem_open hf.isOpen (Set.mem_range_self hne)
  exact ⟨hf.reduced h.reduced, y, (qmono f y).symm.trans hx,
    fun _ => hf.pt.isInducing.specializes_iff.mp (g _)⟩

variable [GLengthAPI k]

lemma Whole.pure {i} (h : Whole X i) : ∃ d : ℕ, (d : ℤ) = i ∧ PureDim X d := by
  obtain ⟨x,hx,g⟩ := h.generic
  refine ⟨_,hx,fun y hy => ?_⟩
  have := GLengthAPI.t0 X
  obtain rfl := le_antisymm (g y) (hy (g y))
  exact (ENat.natCast_toNat (dimCl_ne_top_of_dim (GLengthAPI.dim_finite _) _)).symm

omit [GLengthAPI k] in
lemma pure_dim {d} (h : PureDim X d) (x : X.Pt) :
    Bounded X d ∧ (∃ y : X.Pt, iDim y = d) := by
  have := pt_quasiSober X
  obtain ⟨y,hy,-⟩ := pt_exists_isMin x
  refine ⟨fun z => Int.ofNat_le.mpr ?_, y, iDim_of_dimCl (h y hy)⟩
  simpa using ENat.toNat_le_toNat (h.dimCl_le z) (by simp)

end ChowBuild
end OAI.NumberTheory.Langlands.AG
