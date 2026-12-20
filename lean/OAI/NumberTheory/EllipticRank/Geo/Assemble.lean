module

public import OAI.NumberTheory.EllipticRank.Geo.Pocket
public import OAI.NumberTheory.EllipticRank.FW.Stencil

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

variable [track : Track p G]
open scoped Track SAM.Clock

/-- Common recipe meeting head-loss targets gives FW cube. -/
def buildCube {r} (h : a.Running r) : FW.Cube p V where
  toSkeleton := a.avatar r
  mod_n := show G.Mod (Nbar p) by trop only [Track.link p G]
  big := show 1 ≺ Nbar p by trop only [Track.link p G]
  sep := a.odd
  signal_pos := show 0 < G.res (mist p) by rtrop only [Track.link p G]
  legal_store := a.legal_store
  legal_edge := a.legal_march r
  fixed := a.march_fixed r
  sends := a.march_sends r
  square := a.march_square r
  short := a.short h
  rough := a.rough
  clear := a.clear
  mist := a.foggy
  pack s hr hb _ := ⟨a.supply h s hr hb⟩

include a in
/-- Thus a console rules out expansion: it would let Sampling supply
the recipe, contradicting FW obstruction. -/
theorem block [(meter p G).Fast] (sam : SAM.Sampling (meter p G) V) :
    ¬ SAM.Port (meter p G) V := by
  intro h
  obtain ⟨r,g⟩ := a.synthesize sam h
  exact (a.buildCube g).absurd

end Console
end OAI.NumberTheory.EllipticRank.Geo
