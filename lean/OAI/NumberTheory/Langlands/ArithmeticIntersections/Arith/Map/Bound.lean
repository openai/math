module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Twist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BoundCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.AcBasic

/-! # On bounded arrows -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} (m : Map R S)
  {v : R.Place} {w : S.Place} (h : m.place v = w)

variable {V : Set R.Place} {W : Set S.Place}
  (r : W ⊆ m.place '' V)

include r in
theorem inBounds {X Y : R.Bundle} {f} (hf : X.InBounds V Y f) :
    (m.bundle X).InBounds W (m.bundle Y) (m.g.map f) where
  effective :=
    let ⟨_, hd, h⟩ := hf.effective
    ⟨_, m.twist_nonneg hd, m.budget h⟩
  split _ hw :=
    let ⟨v, hv, e⟩ := r hw
    let ⟨_, _, hd, h, s⟩ := hf.split v hv
    ⟨_, _, m.twist_nonneg hd, m.budget h, m.twist_split e s⟩

@[instance_reducible] def onBound : AF (R.boundCat V) (S.boundCat W) where
  obj := m.bundle
  map f := ⟨m.g.map f.1, m.inBounds r f.2⟩
  map_aid _ := Subtype.ext (m.g.map_aid _)
  map_seq f g := Subtype.ext (m.g.map_seq f.1 g.1)
  map_add f g := Subtype.ext (m.g.map_add f.1 g.1)

theorem onBound_incl {X Y : R.B} (f : Mor X Y) :
    (m.onBound r).map ((R.bound V).incl.map f) =
    (S.bound W).incl.map (m.bundleAF.map f) :=
  Subtype.ext (m.bundle_map X Y f).symm

def packIso (X Y : S.Bundle) (i : IsoA X.obj Y.obj) (e : IsoA X.gen Y.gen)
    (a : X.map Y i.hom = e.hom) (b : Y.map X i.inv = e.inv) :
    @IsoA (S.boundCat W) X Y :=
  ⟨⟨e.hom, (S.bound W).integral ⟨_, a⟩⟩, ⟨e.inv, (S.bound W).integral ⟨_, b⟩⟩,
    Subtype.ext e.hom_inv, Subtype.ext e.inv_hom⟩

@[instance_reducible] def onBoundT : TFun (R.boundCat V) (S.boundCat W) where
  toAF := m.onBound r
  unit := packIso _ _ _ _ m.unit_hom m.unit_inv
  mul X Y := packIso _ _ _ _ (m.mul_hom X Y) (m.mul_inv X Y)
  mul_nat f g := Subtype.ext (m.tg.mul_nat f.1 g.1)
  assoc _ _ _ := Subtype.ext (m.tg.assoc ..)
  braid _ _ := Subtype.ext (m.tg.braid ..)
  lunit _ := Subtype.ext (m.tg.lunit ..)
  runit _ := Subtype.ext (m.tg.runit ..)

theorem onBoundT_unit : (m.onBoundT r).unit = (S.bound W).incl.iso m.bundleT.unit :=
  IsoA.ext (Subtype.ext m.unit_hom.symm)

theorem onBoundT_mul (X Y) :
    (m.onBoundT r).mul X Y = (S.bound W).incl.iso (m.bundleT.mul X Y) :=
  IsoA.ext (Subtype.ext (m.mul_hom X Y).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
