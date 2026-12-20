module
public import OAI.NumberTheory.BSD.C04.RF.Strong
public import OAI.NumberTheory.BSD.C03.Place.Cylinder
import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic

/-!
# Crossing the spectator axis

Crossing in an amplified restriction family acts in the restriction factor
and leaves the spectator unchanged. Supplements the left-cylinder
rule `Pre.cross_rten_map_cyl` (C04 RF Strong) with an explicit tensor
formula and the right-cylinder rule. Used for commuting crossings
in C07 trials, to preserve horizontal packet cuts.
-/

public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.BDiag.Pre

open AC

variable {A : AC} [A.Tensor] [A.Ntensor] [SlotAPI] {pr : Set Nat.Primes}
variable {V : PlaceEnv A pr} {p : pr} {B C : Box} {s : ℝ}
variable {X : RDiag A pr} {N : A.Bundle}
variable (hx : X.Pre V) (hc : X.HasCross (V.place p) s B C) (hN : N.Neutral)
include hx hc hN

theorem redLeft_cross_rten (w : ℝ) :
    ((V.place p).redLeft s (X.slot C w).obj N.obj).hom ∘ₒ
        (X.rten N).cross (V.place p) s B C w =
      X.cross (V.place p) s B C w ⊗ₕ N.obj.id ∘ₒ
        ((V.place p).redLeft s (X.slot B w).obj N.obj).hom := by
  have l := (V.place p).barePlaceLink_tensRight N
  have e : ((N.tensRightLink (X.slot B w)).red l s).relHom
      ((N.tensRightLink (X.slot C w)).red l s)
      (X.cross (V.place p) s B C w) ((X.rten N).cross (V.place p) s B C w) :=
    (N.tensRightDLink X).rel_cross l (hx.rten hN) hc w
  rw [BarePlace.red_tensRightLink, BarePlace.red_tensRightLink] at e
  simpa only [Obj.Iso.symm_symm] using! e.sq.vinv.w

theorem redTens_cross_rten (w : ℝ) :
    ((V.place p).redTens s (X.slot C w).obj N.obj).hom ∘ₒ
        (X.rten N).cross (V.place p) s B C w =
      X.cross (V.place p) s B C w ⊗ₕ ((V.place p).R s N).id ∘ₒ
        ((V.place p).redTens s (X.slot B w).obj N.obj).hom := by
  rw [BarePlace.redTens_left, BarePlace.redTens_left,
    Hom.assoc, hx.redLeft_cross_rten hc hN w, ← Hom.assoc, ← Hom.assoc,
    Hom.tens_comp_tens, Hom.tens_comp_tens]
  rfl

/-- Crossing transports right cylinders exactly (spectator factor). -/
theorem cross_rten_map_cyl' (w : ℝ) (U : ((V.place p).R s N).Cut) :
    ((X.rten N).cross (V.place p) s B C w).map
      ((V.place p).cyl' s (X.slot B w) N U) =
        (V.place p).cyl' s (X.slot C w) N U := by
  apply ((V.place p).redTens s (X.slot C w).obj N.obj).hom_map_injective
  rw [← Hom.comp_map, hx.redTens_cross_rten hc hN, Hom.comp_map,
    BarePlace.redTens_cyl', BarePlace.redTens_cyl',
    tensLeft_cut, tensLeft_cut, Hom.map_tens, Hom.map_top,
    Hom.range_eq_top.mpr (hx.cross_surjective hc w), Hom.id_map]

end OAI.NumberTheory.BSD.BDiag.Pre
