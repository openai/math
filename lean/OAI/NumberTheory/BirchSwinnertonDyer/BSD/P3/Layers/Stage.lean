module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Crown
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Restore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Amplitude

/-!
# Assembly of the layer stage

On a given rectangle with low comparison, produce the last-piece
tests, clipped comparison and model. Use the arithmetic leases and
effacement in degree 3 (local 2) to put the last degree back.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Layers

open BSDSpec.Laurent.Layers Replay Cascade Common Raw

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {D : Type 1} [LargeCategory D] [Abelian D]

variable (two : Provision.HasTwo S) (r : Ref K)
  (W : ModuleCat ℤ ⥤ D) [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W]

open mappingFiber

lemma center_high (x : EFin K S ℤ) (i : ℤ) (hi : 3 < i) :
    IsZero (((art S r W).center.obj x).homology i) :=
  (W.map_isZero (ModuleCat.isZero_iff_subsingleton.mpr
      (x.obj.subsingleton_Hc r x.adm i (by rw [Set.mem_Icc]; omega)))).of_iso
    (centerIso r W x i)

lemma local_high (v : SPlace K S) (hv : ¬ (tableau two r).arch v)
    (x : localCat v) (i : ℤ) (hi : 2 < i) : IsZero (x.obj.H i) := by
  rcases v with ⟨_ | v, _⟩
  · exact ModuleCat.isZero_iff_subsingleton.mpr (x.obj.subsingleton_H_local i hi)
  · exact (hv ((tableau_arch ..).mpr ⟨v, rfl⟩)).elim

/-- Transport vanishing in a local degree. -/
public lemma zone_zero (v : SPlace K S) (x : localCat v) (i j : ℤ) (h : i + 1 = j)
    (hx : IsZero (x.obj.H i)) :
    IsZero ((((art S r W).zone v).obj x).homology j) :=
  (W.map_isZero (hx.of_iso (asIso (loopH x.obj.cochains i j h)).symm)).of_iso
    (zoneIso r W v x j)

lemma high (a) (x : EFin K S ℤ) (hx : Clear (tableau two r) (art S r W) a x) :
    (((art S r W).wing.obj a).obj x).IsLE 3 := by
  rw [isLE_iff]
  intro i hi
  rw [exactAt_iff_isZero_homology]
  rcases a with ⟨_|v⟩
  · exact center_high r W x i hi
  · by_cases hv : (tableau two r).arch v
    · exact hx hv i (by omega)
    · exact zone_zero r W v ((eRes S r v).obj x) (i-1) i (by omega)
        (local_high two r v hv _ _ (by omega))

lemma center_vanish {x y : EFin K S ℤ} (f : x ⟶ y) (h : f.hom.Hc r 3 = 0) :
    homologyMap ((art S r W).center.map f) 3 = 0 := by
  rw [← cancel_mono (centerIso r W y 3).hom, zero_comp,
    centerIso_natural, h, W.map_zero, comp_zero]

lemma zone_vanish (v : SPlace K S) {x y : localCat v} (f : x ⟶ y) (h : f.hom.H 2 = 0) :
    homologyMap (((art S r W).zone v).map f) 3 = 0 := by
  change homologyMap f.hom.cochains 2 = 0 at h
  rw [← cancel_mono (zoneIso r W v y 3).hom, zero_comp, zoneIso_natural,
    loopMap_fac _ 2 3 (by decide), h, zero_comp, comp_zero, W.map_zero, comp_zero]

lemma efficient : Efficient (eOrbit S r) where
  table n := ((globalCollection K S).tier n).addB
  out n := ((globalCollection K S).tier n).addQ
  zero n x := ((globalCollection K S).tier n).zero x

lemma restoration (d : ℤ) :
    Restore (tableau two r) (eRack S r) (eOrbit S r) (art S r W) d where
  tight := high two r W
  ses n a x := (art_polished S r W).slot a (x.obj.tableSES n.unop.quotient)
  vanish hd n a x hn hx := by
    let y := (EFin.raw K S).obj x
    have hs : (tableau two r).Safe (Provision.probe y) n.unop := hn hd
    rcases a with ⟨_|v⟩
    · exact center_vanish r W (((eOrbit S r).unit.app n).app x)
        ((tableau_claims two r).safe_compact y hs)
    · by_cases hv : (tableau two r).arch v
      · exact (hx hv 3 (by decide)).eq_of_src ..
      · exact zone_vanish r W v ((eRes S r v).map (((eOrbit S r).unit.app n).app x))
          ((tableau_claims two r).safe_local y hs v hv)

variable {r W}

/-- Low comparison plus exactness in coefficients suffices atop the arithmetic. -/
public theorem Focus.stage {pg : Side (eRes S r) D} {e : Route (art S r W) pg} {d : ℤ}
    (h : Focus e d) (two : Provision.HasTwo S) (hd : d = 2 ∨ d = 3) :
    Nonempty (Stage (tableau two r) (eRack S r) e d) := by
  apply (restoration two r W d).stage (branches := eBranch S r) hd (efficient r)
    (art_polished S r W).ready h.polished.ready h.toLow
  exact h.crown two hd

end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
