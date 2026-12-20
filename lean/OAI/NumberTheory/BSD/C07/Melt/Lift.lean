module

public import OAI.NumberTheory.BSD.C07.Melt.Event
public import OAI.NumberTheory.ShaFiniteness.Flags.Maps

import OAI.NumberTheory.BSD.C14.Register.IsoEmbed
import OAI.NumberTheory.BSD.C14.Box.PointSpec
import OAI.NumberTheory.BSD.Central.Point.TensorMaps

/-! Pulling along decompositions into tensor factors. -/

public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Obj
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

set_option autoImplicit false
namespace OAI.NumberTheory.BSD.AC.Point

variable {A : AC} [A.Tensor] (P : A.Point)
variable {X Y Z X' Y' Z' N : A.Bundle}

section
variable (e : X ≅ᵦ Y)

theorem tug_embed : Embed 1 (P.tug e) := (P.mapIso e).dmap_embed

@[simp] theorem len_tug (y) : len (P.tug e y) = len y :=
  (P.mapIso e).len_dmap _

@[simp] theorem tug_refl (x) : P.tug (.refl X) x = x := by simp [tug]

theorem tug_trans (i : Y ≅ᵦ Z) (z) :
    P.tug (e.trans i) z = P.tug e (P.tug i z) := by simp [tug, Hom.comp_dmap]

@[simp] theorem tug_symm_tug (y) : P.tug e.symm (P.tug e y) = y := by
  simp [← tug_trans]

@[simp] theorem tug_tug_symm (x) : P.tug e (P.tug e.symm x) = x := by
  simp [← tug_trans]

theorem dspec_tug (y : Y.DCut) :
    P.dspec _ (A.genPoint.tug e y) = P.tug e (P.dspec _ y) :=
  (P.dmap_dspec_iso e y).symm

theorem tug_nat_map (i : X' ≅ᵦ Y') {f : P.obj X ⟶ₒ P.obj X'}
    {g : P.obj Y ⟶ₒ P.obj Y'}
    (h : P.map i.hom ∘ₒ f = g ∘ₒ P.map e.hom) (y') :
    f.dmap (P.tug i y') = P.tug e (g.dmap y') := by
  rw [tug, ← Hom.comp_dmap, h, Hom.comp_dmap, tug]

theorem tug_nat (i : X' ≅ᵦ Y') {f : X ⟶ᵦ X'}
    {g : Y ⟶ᵦ Y'} (h : i.hom ∘ᵦ f = g ∘ᵦ e.hom) (y') :
    (P.map f).dmap (P.tug i y') = P.tug e ((P.map g).dmap y') := by
  apply tug_nat_map
  rw [← map_comp, h, map_comp]

end

@[simp]
theorem tug_top (e : X ≅ᵦ Y) : P.tug e ⊤ = ⊤ := (P.tug_embed e).top

theorem tug_inf (e : X ≅ᵦ Y) (y y') :
    P.tug e (y ⊓ y') = P.tug e y ⊓ P.tug e y' := (P.tug_embed e).inf ..

theorem tug_tens (e : X ≅ᵦ X') (i : Y ≅ᵦ Y') (x' y') :
    P.tug (e.tens i) (P.dbox _ _ x' y') =
      P.dbox _ _ (P.tug e x') (P.tug i y') := by
  rw [tug, Bundle.Iso.tens_hom, map_tens]
  exact P.dmap_tensHom_dbox_epi (P.mapIso e).surjective (P.mapIso i).surjective ..

section

variable (e : X ≅ᵦ Y ⊗ᵦ N)

theorem hoist_nat (i : X' ≅ᵦ Y' ⊗ᵦ N) {f : X ⟶ᵦ X'}
    {g : Y ⟶ᵦ Y'} (h : i.hom ∘ᵦ f = g ⊗ₕᵦ N.id ∘ᵦ e.hom) (y') :
    (P.map f).dmap (P.hoist i y') = P.hoist e ((P.map g).dmap y') := by
  rw [hoist, tug_nat _ _ _ h, map_tens, map_id, dmap_tensHom_id_dbox_top, hoist]

@[simp] theorem len_hoist (y) : len (P.hoist e y) = N.rank * len y := by
  rw [hoist, len_tug, len_dbox_top_right, mul_comm]

@[simp] theorem hoist_top : P.hoist e ⊤ = ⊤ := by simp [hoist]

theorem hoist_embed : Embed N.rank (P.hoist e) where
  nonneg := N.rank_nonneg
  len_eq := P.len_hoist e
  top := P.hoist_top e
  mono _ _ h := (P.tug_embed e).mono (P.dbox_mono Y N h le_rfl)
  inf _ _ := by rw [hoist, dbox_inf_left, tug_inf]; rfl

theorem hoist_inf (y y') : P.hoist e (y ⊓ y') = P.hoist e y ⊓ P.hoist e y' :=
  (P.hoist_embed e).inf ..

theorem hoist_drange (i : X' ≅ᵦ Y' ⊗ᵦ N) {f : X ⟶ᵦ X'}
    {g : Y ⟶ᵦ Y'} (h : i.hom ∘ᵦ f = g ⊗ₕᵦ N.id ∘ᵦ e.hom) :
    P.hoist e (P.map g).drange = (P.map f).drange := by
  rw [← Hom.dmap_top, ← hoist_nat _ e i h, hoist_top, Hom.dmap_top]

theorem dspec_hoist (y : Y.DCut) :
    P.dspec _ (A.genPoint.hoist e y) = P.hoist e (P.dspec _ y) := by
  rw [hoist, dspec_tug, genPoint_dbox, dspec_tens, dspec_top, hoist]

end

theorem hoist_slotCut {pr : Set Nat.Primes} {D E : RDiag A pr}
    (e : D ≅ᴰ E.rten N) {B C : Box} (h : C ≤ B) (w : ℝ) :
    A.genPoint.hoist (e.slot B w) (E.slotCut B w C) = D.slotCut B w C := by
  rw [D.slotCut_eq h, E.slotCut_eq h]
  exact A.genPoint.hoist_drange (e.slot B w) (e.slot C w) (e.hom.natural_res h w)

theorem dmap_dbox_le {f : X ⟶ᵦ X'} {g : Y ⟶ᵦ Y'}
    {x : X.DCut} {x' : X'.DCut} {y : Y.DCut} {y' : Y'.DCut}
    (hx : f.fiber.dmap x' ≤ x) (hy : g.fiber.dmap y' ≤ y) :
    (f ⊗ₕᵦ g).fiber.dmap (A.genPoint.dbox _ _ x' y') ≤ A.genPoint.dbox _ _ x y := by
  change (A.genPoint.map (f ⊗ₕᵦ g)).dmap _ ≤ _
  rw [map_tens]
  exact (A.genPoint.dmap_tensHom_dbox_le ..).trans (A.genPoint.dbox_mono _ _ hx hy)

theorem tug_assoc (x : (P.obj X).DCut) (y : (P.obj Y).DCut) (z : (P.obj Z).DCut) :
    P.tug (X.assoc Y Z) (P.dbox _ _ x (P.dbox _ _ y z)) =
      P.dbox _ _ (P.dbox _ _ x y) z :=
  P.dbox_assoc _ _ _ _ _ _

theorem tug_assoc_symm (x : (P.obj X).DCut) (y : (P.obj Y).DCut) (z : (P.obj Z).DCut) :
    P.tug (X.assoc Y Z).symm (P.dbox _ _ (P.dbox _ _ x y) z) =
      P.dbox _ _ x (P.dbox _ _ y z) := by
  rw [← tug_assoc, tug_symm_tug]

theorem tug_braid (x : (P.obj X).DCut) (y : (P.obj Y).DCut) :
    P.tug (X.braid Y) (P.dbox _ _ y x) =
      P.dbox _ _ x y :=
  P.dbox_braid _ _ _ _

theorem tug_rightComm (x : (P.obj X).DCut) (y : (P.obj Y).DCut) (z : (P.obj Z).DCut) :
    P.tug (X.rightComm Y Z) (P.dbox _ _ (P.dbox _ _ x z) y) =
      P.dbox _ _ (P.dbox _ _ x y) z := by
  rw [Bundle.rightComm, tug_trans, tug_trans, tug_assoc_symm, tug_tens, tug_refl,
    tug_braid, tug_assoc]

theorem hoist_assoc (Z : A.Bundle) (x y) :
    P.hoist (X.assoc Y Z).symm (P.dbox X Y x y) =
      P.dbox X _ x (P.dbox Y Z y ⊤) := by
  rw [hoist, tug_assoc_symm]

end OAI.NumberTheory.BSD.AC.Point

namespace OAI.NumberTheory.BSD.C07.Trial

open AC RankCircuits.EC

variable [RFClosed] {ι : Type} [Finite ι]
    {S : ArithSys} {E : Geo} {d : Dial}

namespace Recipe
variable (R : Recipe S E d) (T : Thermos S E ι)
    (a : ι → ℚ) (B : Box) (w : ℝ) (P : S.A.Point)

theorem spray_embed : Embed R.aux.rank (R.sprayAt T a B w P) :=
  P.hoist_embed _

theorem sprayAt_dbox (x y) :
    R.sprayAt T a B w P (P.dbox (T.Y a B w) (d.water S) x y) =
      P.dbox (T.Y a B w) R.fuel x (P.dbox (d.water S) R.aux y ⊤) :=
  P.hoist_assoc R.aux x y

theorem sprayAt_dbox_top (x) :
    R.sprayAt T a B w P (P.dbox (T.Y a B w) (d.water S) x ⊤) =
      P.dbox _ _ x ⊤ := by
  rw [sprayAt_dbox, Point.dbox_top]

theorem dspec_spray (x : (board T a B w d).obj.DCut) :
    P.dspec _ (R.sprayAt T a B w S.A.genPoint x) =
      R.sprayAt T a B w P (P.dspec _ x) :=
  P.dspec_hoist _ _

end Recipe
end OAI.NumberTheory.BSD.C07.Trial
