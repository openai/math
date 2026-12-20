module

public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.C12.BLex.Width
public import OAI.NumberTheory.BSD.C14.Box.PointDefs
public import OAI.NumberTheory.BSD.C03.Faithful
public import OAI.NumberTheory.BSD.Central.Point.Basic

/-!
# Showing a generic cut

`F.Shows Q f X U` packages good evaluation and cleanness at a width.
Here the comparison to the evaluation is an isomorphism (we use its
forward map f), and U is the evaluated cut, **dual**. Q specifies which
points are required for clean specialization.
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OrderDual
open OAI.NumberTheory.RankCircuits.EC (Geo)
open OAI.NumberTheory.HeckeWeil.AR
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.BLex

variable {E : Geo} {J : Scope} {A : AC} [A.Tensor]
variable (F : BLex (widthChart E J) A)
variable (Q : A.Point → Prop) {B : A.Bundle} {W : Width}

structure Shows (f : F.eval W ⟶ᵦ B) (X : F.gen.Cut) (U : B.DCut) : Prop where
  ambient : F.Good W
  bijective : Function.Bijective f.obj
  map : f.fiber.map (X.eval W) = ofDual U
  good : X.Good W
  clean {P : A.Point} (hp : Q P) : F.Clean P X W

/-- Comparison iso for reduction at any point. -/
@[expose] def compareTo [LexRedAPI] (P : A.Point)
    (h : F.Good W) (e : F.eval W ≅ᵦ B) : (F.red P).eval W ≅ₒ P.obj B :=
  (F.compareIso P h).symm.trans (P.mapIso e)

namespace Shows

variable {F Q} {f : F.eval W ⟶ᵦ B} {X : F.gen.Cut} {U : B.DCut}
  (h : F.Shows Q f X U)

@[expose] def iso : F.eval W ≅ᵦ B := f.toIso h.bijective

include h

theorem iso_hom : h.iso.hom = f := rfl

theorem cut : h.iso.fiber.cut (X.eval W) = ofDual U := h.map

theorem comap : f.fiber.comap (ofDual U) = X.eval W := by
  rw [← h.map]
  exact Hom.comap_map_of_injective h.iso.fiber.injective _

theorem dmap : f.fiber.dmap U = toDual (X.eval W) :=
  congrArg toDual h.comap

theorem dcomap : f.fiber.dcomap (toDual (X.eval W)) = U :=
  congrArg toDual h.map

theorem len_eval : len (X.eval W) = len (ofDual U) :=
  h.cut ▸ (h.iso.fiber.len_cut _).symm

theorem dlen : len (toDual (X.eval W)) = len U := by
  rw [← h.dmap]
  exact h.iso.fiber.len_dmap _

variable {P : A.Point}

theorem redGood (hp : Q P) :
    (F.specCut P X).Good W :=
  (h.clean hp).good_red

variable [LexRedAPI]

@[expose] def redIso (P : A.Point) : (F.red P).eval W ≅ₒ P.obj B :=
  F.compareTo P h.ambient h.iso

theorem redCut (hp : Q P) :
    (h.redIso P).cut ((F.specCut P X).eval W) = ofDual (P.dspec B U) := by
  rw [redIso, compareTo, Iso.trans_cut, ← (h.clean hp).compareIso_cut,
    Iso.symm_cut_cut]
  exact (P.mapIso_map_spec h.iso _).trans (congrArg (P.spec B) h.map)

theorem red_dmap (hp : Q P) :
    (h.redIso P).hom.dmap (P.dspec B U) = toDual ((F.specCut P X).eval W) :=
  congrArg toDual <| by
    rw [← h.redCut hp]
    exact Hom.comap_map_of_injective (h.redIso P).injective _

theorem redLen (hp : Q P) : len ((F.specCut P X).eval W) = len (X.eval W) :=
  (h.clean hp).len_eq

end Shows
end OAI.NumberTheory.BSD.BLex
