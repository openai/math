module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.Components
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.TileProperties

/-!
# Tile questions

The interface here asks for

* a finite (super)set of candidates;
* computation of amplitude on closed irreducible sets at the base.

No uniformity in dimensions or ambient tile.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open AG Set Classical

open Groups (FI)

variable (T : Tile)

def superTask (J : FI) [ERep T.I] [Easy T.I] [ERep J] [Easy J] : ETask :=
  INPUT X : Set (T.Ext 1 J), ALL (_ : ZLC X) (_ : X ⊆ T.space 1 J),
    FIND l : Finset (Set (T.Ext 1 J)), ∀ W, T.Opt X W → W ∈ l

def amplitudeTask [ERep T.I] [Easy T.I] : ETask :=
  INPUT Y : Set (T.Pow 1), ALL (_ : ZI Y) (_ : ZC Y) (_ : Y ⊆ T.base 1),
    getE (T.a Y)

structure PeriodEstimates : Prop where
  candidates (J : FI) [ERep T.I] [Easy T.I] [ERep J] [Easy J] : Can (superTask T J)
  amplitude [ERep T.I] [Easy T.I] : Can (amplitudeTask T)

variable {T}

lemma PeriodEstimates.defectZ {J : FI} [ERep T.I] [Easy T.I] [ERep J] [Easy J]
    (h : PeriodEstimates T) (hs : T.Spec) :
    Can (INPUT W : Set (T.Ext 1 J), ALL (_ : ZI W) (_ : W ⊆ T.space 1 J),
          getE (T.defectZ W)) := by
  have := eff_image (T.qmorph_fst (r := 1) (J := J))
  eff_intro W hi hw
  eff_have : getE (T.amp W)
  · unfold Tile.amp
    rw [show T.a (T.fst '' W) = T.a (zcl (T.fst '' W)) from (amplitude_zcl _).symm]
    eff_apply h.amplitude _ (hi.image T.morph_fst).zcl zc_zcl
      (zcl_minimal (T.fst_image_subset hw) hs.zc_base)
    eff
  unfold Tile.defectZ
  eff

end OAI.AlgebraicGeometry.ZilberPink.Listing
