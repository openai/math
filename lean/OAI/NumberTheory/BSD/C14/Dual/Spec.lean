module

public import OAI.NumberTheory.BSD.C14.Dual.PlaceDefs
public import OAI.NumberTheory.BSD.C14.Dual.Sat
public import OAI.NumberTheory.BSD.C03.Place.Spec

/-!
# Dual cuts and specialization under strict arrows

Mirror of `Place.Spec`, wrapped in the local stage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC
open HeckeWeil.AR ShaFiniteness Stage Obj OrderDual Function
open scoped HeckeWeil.AR.DualLen

variable {A : AC}

namespace BarePlace

variable (v : A.BarePlace) (t : ℝ) {B D : A.Bundle} {X : B.DCut} {Y : D.DCut}

@[simp] theorem dsp_bot (B : A.Bundle) : v.dsp t B ⊥ = ⊥ :=
  congrArg (fun z => v.dwrapR t B (toDual z)) (v.sp_top t B)

@[simp] theorem dsp_top (B : A.Bundle) : v.dsp t B ⊤ = ⊤ :=
  congrArg (fun z => v.dwrapR t B (toDual z)) (v.sp_bot t B)

theorem dsp_mono {Z : B.DCut} (hx : B.DGood X) (h : X ≤ Z) :
    v.dsp t B X ≤ v.dsp t B Z :=
  v.sp_mono t hx.good h

theorem dmap_dsp_le (f : B ⟶ᵦ D) (hy : D.DGood Y) (hx : B.DGood X)
    (h : f.fiber.dmap Y ≤ X) :
    ((v.redL t).map f.obj).dmap (v.dsp t D Y) ≤ v.dsp t B X :=
  Hom.dmap_le_iff_le_dcomap.mpr
    (v.map_sp_le t f hx.good hy.good (Hom.dmap_le_iff_le_dcomap.mp h))


section
variable (f : B ⟶ᵦ D)

theorem dsp_dker (hs : f.IsStrict) :
    v.dsp t D f.fiber.dker = ((v.redL t).map f.obj).dker :=
  congrArg (fun z => v.dwrapR t D (toDual z)) (v.sp_range t f hs)

theorem dsp_drange (hs : f.IsStrict) :
    v.dsp t B f.fiber.drange = ((v.redL t).map f.obj).drange :=
  congrArg (fun z => v.dwrapR t B (toDual z)) (v.sp_ker t f hs)

theorem dsp_dmap (hf : Surjective f.obj) (hy : D.DGood Y) :
    v.dsp t B (f.fiber.dmap Y) = ((v.redL t).map f.obj).dmap (v.dsp t D Y) :=
  congrArg (fun z => v.dwrapR t B (toDual z)) (v.sp_comap t f hf hy.good)

theorem dsp_dcomap (hs : f.IsStrict) (hf : Injective f.obj) (X : B.DCut) :
    v.dsp t D (f.fiber.dcomap X) = ((v.redL t).map f.obj).dcomap (v.dsp t B X) :=
  congrArg (fun z => v.dwrapR t D (toDual z)) (v.sp_map t f hs hf (ofDual X))

theorem dsp_dcomap_of_le_drange (hs : f.IsStrict) (h : X ≤ f.fiber.drange) :
    v.dsp t D (f.fiber.dcomap X) = ((v.redL t).map f.obj).dcomap (v.dsp t B X) :=
  congrArg (fun z => v.dwrapR t D (toDual z))
    (v.sp_map_of_ker_le t f hs (X := ofDual X) h)

end

theorem dsp_dcomap_iso (e : B ≅ᵦ D) (X : B.DCut) :
    v.dsp t D (e.fiber.hom.dcomap X) =
      ((v.redL t).map e.obj.hom).dcomap (v.dsp t B X) :=
  v.dsp_dcomap t e.hom e.isStrict e.obj.bijective.1 X

theorem dsp_incl_dcomap {U : B.Cut} (hu : B.Good U) (X : U.sub.DCut) :
    v.dsp t B (U.incl.dcomap X) =
      ((v.redL t).map (B.sat U).incl).dcomap (v.dsp t (B.sub U hu) X) :=
  v.dsp_dcomap t (B.incl U hu) (B.isStrict_incl hu) (B.sat U).incl_injective X

theorem dsp_proj_dmap {U : B.Cut} (hu : B.Good U)
    {X : U.quot.DCut} (hx : (B.quot U hu).DGood X) :
    v.dsp t B (U.proj.dmap X) =
      ((v.redL t).map (B.sat U).proj).dmap (v.dsp t (B.quot U hu) X) :=
  v.dsp_dmap t (B.proj U hu) (B.sat U).proj_surjective hx

-- No rationality needed across isomorphisms.
theorem dsp_dmap_iso (e : B ≅ᵦ D) (Y : D.DCut) :
    v.dsp t B (e.fiber.hom.dmap Y) =
      ((v.redL t).map e.obj.hom).dmap (v.dsp t D Y) := by
  apply (v.redL t |>.mapIso e.obj).dmapIso.symm.injective
  change ((v.redL t).map e.obj.hom).dcomap _ = _
  rw [← v.dsp_dcomap_iso, Iso.dcomap_dmap]
  exact ((v.redL t |>.mapIso e.obj).dcomap_dmap _).symm

theorem strict_injective_redL {f : B ⟶ᵦ D} (hs : f.IsStrict)
    (hf : Injective f.obj) : Injective ((v.redL t).map f.obj) :=
  v.red_injective_of_strict t hs hf

end BarePlace

namespace Place

variable [A.Tensor] (v : A.Place) (t : ℝ) {B D : A.Bundle} {X : B.DCut} {Y : D.DCut}

theorem dspec_eq_dsp (hx : B.DGood X) :
    v.dspec t B X = v.dsp t B X :=
  congrArg (fun z => v.dwrapR t B (toDual z)) (v.spec_eq_sp t hx.good)

section
variable (f : B ⟶ᵦ D)

theorem dspec_dker (hs : f.IsStrict) :
    v.dspec t D f.fiber.dker = ((v.redL t).map f.obj).dker :=
  congrArg (fun z => v.dwrapR t D (toDual z)) (v.spec_range t f hs)

theorem dspec_drange (hs : f.IsStrict) :
    v.dspec t B f.fiber.drange = ((v.redL t).map f.obj).drange :=
  congrArg (fun z => v.dwrapR t B (toDual z)) (v.spec_ker t f hs)

theorem dspec_dmap (hf : Surjective f.obj) (Y : D.DCut) :
    v.dspec t B (f.fiber.dmap Y) = ((v.redL t).map f.obj).dmap (v.dspec t D Y) :=
  congrArg (fun z => v.dwrapR t B (toDual z)) (v.spec_comap t f hf (ofDual Y))

theorem dspec_dcomap (hs : f.IsStrict) (hf : Injective f.obj) (X : B.DCut) :
    v.dspec t D (f.fiber.dcomap X) = ((v.redL t).map f.obj).dcomap (v.dspec t B X) :=
  congrArg (fun z => v.dwrapR t D (toDual z)) (v.spec_map t f hs hf (ofDual X))

theorem dspec_dcomap_of_le_drange (hs : f.IsStrict) (h : X ≤ f.fiber.drange) :
    v.dspec t D (f.fiber.dcomap X) = ((v.redL t).map f.obj).dcomap (v.dspec t B X) :=
  congrArg (fun z => v.dwrapR t D (toDual z))
    (v.spec_map_of_ker_le t f hs (X := ofDual X) h)

end

theorem dspec_dcomap_iso (e : B ≅ᵦ D) (X : B.DCut) :
    v.dspec t D (e.fiber.hom.dcomap X) =
      ((v.redL t).map e.obj.hom).dcomap (v.dspec t B X) :=
  v.dspec_dcomap t e.hom e.isStrict e.obj.bijective.1 X

theorem dspec_incl_dcomap {U : B.Cut} (hu : B.Good U) (X : U.sub.DCut) :
    v.dspec t B (U.incl.dcomap X) =
      ((v.redL t).map (B.sat U).incl).dcomap (v.dspec t (B.sub U hu) X) :=
  v.dspec_dcomap t (B.incl U hu) (B.isStrict_incl hu) (B.sat U).incl_injective X

theorem dspec_proj_dmap {U : B.Cut} (hu : B.Good U)
    (X : U.quot.DCut) :
    v.dspec t B (U.proj.dmap X) =
      ((v.redL t).map (B.sat U).proj).dmap (v.dspec t (B.quot U hu) X) :=
  v.dspec_dmap t (B.proj U hu) (B.sat U).proj_surjective X

theorem dspec_dmap_iso (e : B ≅ᵦ D) (Y : D.DCut) :
    v.dspec t B (e.fiber.hom.dmap Y) =
      ((v.redL t).map e.obj.hom).dmap (v.dspec t D Y) :=
  v.dspec_dmap t e.hom e.obj.bijective.2 Y

variable (f : B ⟶ᵦ D)

theorem dspec_dmap_of_dker_le (hs : f.IsStrict) (h : f.fiber.dker ≤ Y) :
    v.dspec t B (f.fiber.dmap Y) = ((v.redL t).map f.obj).dmap (v.dspec t D Y) :=
  congrArg (fun z => v.dwrapR t B (toDual z))
    (v.spec_comap_of_le_range t f hs (Y := ofDual Y) h)

theorem dspec_dmap_of_surjective (hf : Surjective f.fiber)
    (hr : Surjective ((v.redL t).map f.obj)) (Y : D.DCut) :
    v.dspec t B (f.fiber.dmap Y) = ((v.redL t).map f.obj).dmap (v.dspec t D Y) :=
  congrArg (fun z => v.dwrapR t B (toDual z))
    (v.spec_comap_of_surjective t f hf hr (ofDual Y))

theorem dspec_dcomap_of_injective (hf : Injective f.fiber)
    (hr : Injective ((v.redL t).map f.obj)) (X : B.DCut) :
    v.dspec t D (f.fiber.dcomap X) = ((v.redL t).map f.obj).dcomap (v.dspec t B X) :=
  congrArg (fun z => v.dwrapR t D (toDual z))
    (v.spec_map_of_injective t f hf hr (ofDual X))

end Place
end OAI.NumberTheory.BSD.AC
