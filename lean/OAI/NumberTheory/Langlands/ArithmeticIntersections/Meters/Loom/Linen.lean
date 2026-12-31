module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Clothes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reed

/-!
# Loom: clothes for old ports
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] [Full B.R]
variable {D : Type}
variable {c : Conservatory B} {p : Nat.Primes} {L : LabelCat B.R.Bs (Shelf D)} [L.Law]
variable (A : Row B.R.Bs)

variable (c p L) in
@[implicit_reducible] def linen (r : Reed ((B.prime p).atL A.asB.obj)) :
    Bolt c p L (L.inclR.row A) Unit :=
  fun _ => {
    L := ⟨.unit, r.inlet.port⟩
    low := .plain ..
    s := 0
    f := fun _ _ => r.inlet.f
    R := ⟨.unit, r.outlet.port⟩
    high := .plain ..
    v := 0
    g := fun _ _ => r.outlet.f
  }

lemma linen_clothes (r : Reed ((B.prime p).atL A.asB.obj)) {a : c.Cloud p L (L.inclR.row A)}
    (h : ∀ s u, a.patch s u = r.patch _ _) :
    (linen c p L A r).Clothes a where
  used := ⟨fun s u => (h s u).symm,
    .of_forall fun _ => ⟨Fabric.plain_tight,Fabric.plain_tight⟩⟩
  mesh _ := ⟨Fabric.wash_plain,Fabric.wash_plain⟩

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
