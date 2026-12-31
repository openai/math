module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Caliper

/-!
# Stencil masts

One mast on each side holds the optics for width-by-width readings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications Pair Illum Supply

variable {d : ℕ} {f : Starlight} {I : Type} {U : UFrame I}
variable [Serre.Available.{0}] [DG.Db.Law]

structure Mast (e : Spool f U) (z : f.records I) (D : Face)
    (c : Seal.Mode) (p : Plate d 0) where
  finder : StarFinder f U D z c
  scope : (f.bare U D z c).Scope
  open_ : scope.Open
  mount : Mount e finder.focus
  α : Caliper p (mount.hall finder.lens open_)

namespace Mast

variable {e : Spool f U} {z : f.records I} {D : Face}
    {c : Seal.Mode} {p : Plate d 0}
variable (x : Mast e z D c p)

abbrev lens := x.finder.lens
abbrev setup := x.mount.setup x.lens x.open_
abbrev hall := x.setup.hall

abbrev eye (i : p.Point) : x.scope.Eye := x.α.tile i

def At (w : p.Point → PIT.Qty) : Prop :=
  ∀ i, (x.eye i).w = w i

end Mast

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero
