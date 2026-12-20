module

public import OAI.NumberTheory.EllipticRank.Geo.Codec
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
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

variable {M : SAM.Menu (Axes p) (Tests p) (Rows p)}

/-- A successful menu trial for one step via `laser`. -/
private theorem one (h : M.Solves V (meter p G) (reso p) (gap p G 50)) (f : Steps p) :
    ∃ s, (a.head f ⊓ (a.sing f (verse (M.trial s))).ker).dim ≤ gap p G 25 := by
  let b := (G.res (Abar p))^33
  have bh : 0 ≤ b := by unfold b; rtrop only [Track.link p G]
  have b2 : G.res (Rows p) ≤ b^2 := by unfold b; rtrop only [Track.link p G]
  obtain ⟨s,e⟩ := h (a.rig f) (a.laser f) (cols_rate f) (a.harness f) (a.harness_inj f).ker
    b bh b2
  refine ⟨s,(a.verse_bound ..).trans (e.trans ?_)⟩
  unfold b
  rtrop only [Track.link p G,a.input_dim f,(a.X f).obj.dim_nonneg]

/-- Simultaneous internal choice of successful stanzas via legality
and common menu. -/
theorem select (h : M.Solves V (meter p G) (reso p) (gap p G 50)) :
    ∃ t : Steps p ⟶ᵢ Verses p,
      ∀ f, (a.head f ⊓ (a.sing f (t f)).ker).dim ≤ gap p G 25 := by
  have : Testable (Steps p) := Scale.Small.testable G _
  have legal_score : Legal (fun f s => (a.head f ⊓ (a.sing f (verse (M.trial s))).ker).dim) := by
    unfold head; legal
  obtain ⟨pick,lp,best⟩ := legal_score.choose_min (by legal)
  let t0 := fun f => verse (M.trial (pick f))
  have lt : Legal t0 := by unfold t0; legal
  obtain ⟨t,e⟩ := lt.internal
  refine ⟨t, fun f => ?_⟩
  obtain ⟨s,k⟩ := a.one h f
  have g : t f = t0 f := by rw [e]
  rw [g]
  exact (best f s).trans k

end Console
end OAI.NumberTheory.EllipticRank.Geo
