module

public import OAI.NumberTheory.Langlands.MotionPoint
import OAI.NumberTheory.Langlands.PointRestrict

/-!
# Intrinsic comparison: labeled isomorphisms, with restriction to fields
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.NumberField

variable (K L : Type)
  [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [Group L] [TopologicalSpace L] [GalCompact L] [Stabilizers L]


/-- Isomorphism of motion and compact-place data, respecting labels. -/
structure Compass where
  z : TimeGroup K ≃ₜ* TimeGroup L
  time (a) : (z a).1 = a.1
  gal (a) : TimeGroup.gal L (z a) = TimeGroup.gal K a
  pt : PlacePt K ≃ₜ PlacePt L
  act (a x) : pt (a • x) = z a • pt x
  abv (x) : (pt x).abv = x.abv

namespace Compass

variable {K L} (c : Compass K L)
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

/-- Reverse. -/
def symm : Compass L K where
  z := c.z.symm
  pt := c.pt.symm
  time a := by rw [← c.time, c.z.apply_symm_apply]
  gal a := by rw [← c.gal, c.z.apply_symm_apply]
  act a x := c.pt.injective (by rw [c.pt.apply_symm_apply, c.act, c.pt.apply_symm_apply,
    c.z.apply_symm_apply])
  abv x := by rw [← c.abv, c.pt.apply_symm_apply]


theorem place (x : PlacePt K) : (c.pt x).place ι = x.place ι :=
  Place.ext fun _ => by rw [← PlacePt.abv_emb, c.abv, PlacePt.abv_emb]

theorem stabilizer (x : PlacePt K) (a) : c.z a ∈ (c.pt x).D ↔ a ∈ x.D := by
  rw [PlacePt.mem_D, ← c.act, c.pt.injective.eq_iff, PlacePt.mem_D]

theorem mem_KF (a : TimeGroup K) : (c.z a).2 ∈ KF L ι ↔ a.2 ∈ KF K ι := by
  rw [Langlands.mem_KF, Langlands.mem_KF]
  change TimeGroup.gal L (c.z a) ∈ _ ↔ _
  rw [c.gal]
  rfl

def fieldFun (a : ZF K ι) : ZF L ι :=
  let z := c.z (ZF.subtype K ι a)
  (z.1, ⟨z.2, (c.mem_KF ι _).mpr a.2.2⟩)

theorem fieldFun_subtype (a) : ZF.subtype L ι (c.fieldFun ι a) = c.z (ZF.subtype K ι a) :=
  rfl

theorem continuous_fieldFun : Continuous (c.fieldFun ι) :=
  (ZF.subtype_isOpenEmbedding L ι).isInducing.continuous_iff.mpr
    (c.z.continuous.comp (ZF.subtype K ι).continuous)

/-- Restrict isomorphism to any field. -/
def field : ZF K ι ≃ₜ* ZF L ι where
  toFun := c.fieldFun ι
  invFun := c.symm.fieldFun ι
  left_inv a := ZF.subtype_injective K ι (c.z.symm_apply_apply _)
  right_inv a := ZF.subtype_injective L ι (c.z.apply_symm_apply _)

  continuous_toFun := c.continuous_fieldFun ι
  continuous_invFun := c.symm.continuous_fieldFun ι
  map_mul' a b := ZF.subtype_injective L ι (by rw [map_mul, fieldFun_subtype,
    fieldFun_subtype, fieldFun_subtype, map_mul, map_mul])

theorem field_subtype (a) : ZF.subtype L ι (c.field ι a) = c.z (ZF.subtype K ι a) :=
  rfl

theorem field_time (a) : (c.field ι a).1 = a.1 := c.time (ZF.subtype K ι a)

theorem field_gal (a) : ZF.gal L ι (c.field ι a) = ZF.gal K ι a :=
  (ι.injective_galMap ι.finite) (by rw [ZF.galMap_gal, ZF.galMap_gal, field_subtype, c.gal])

theorem field_stabilizer (x : PlacePt K) (a) :
    c.field ι a ∈ (c.pt x).DF ι ↔ a ∈ x.DF ι :=
  c.stabilizer x (ZF.subtype K ι a)


end Compass
end OAI.NumberTheory.Langlands.FundamentalCurve
