module
public import OAI.NumberTheory.EllipticRank.Desk.Redeem
public import OAI.NumberTheory.EllipticRank.Desk.Style
public import OAI.NumberTheory.EllipticRank.Ambient.Delivered
public import OAI.NumberTheory.EllipticRank.Down.Stage

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Casting Square
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi

open OAI.NumberTheory.RankCircuits.XTR

/-- Rebasing contract including soundness for price and scan. -/
def RebaseDone :=
  ∀ (z : Plates true) [Rooted z], ∃ r : Rolling z, r.Sound ∧ r.SoundScan

variable (flux : Flux.Theorem) (music : SheetMusic) (lux : Luxury) (roll : RebaseDone)

include flux music lux roll

/-- Station from the raw systems, by Flux on our request and template, rebasing and
rendering. -/
theorem at_roost (z : Roost) (h : z.piece.Premiere) (g : Gauges z.M) (p : Concert) :
    ∃ d : Dock z.finish, Nonempty (Album d.station p) ∧ History d.station.toTrial := by
  have : Rooted z.M := z.ready.watered.rooted
  obtain ⟨u⟩ := z.setup h
  obtain ⟨d⟩ := z.hit music (flux.2 _ _ z.valid_ask u) p
  obtain ⟨_,sound,scan⟩ := roll z.M
  exact d.redeemed lux sound scan g

theorem at_playhouse (z : Playhouse) (b : Showpiece z)
    (h : b.Premiere) (g : Gauges (b.plates .mid .big)) (p : Concert) :
    ∃ d : Dock z.finish, Nonempty (Album d.station p) ∧ History d.station.toTrial := by
  obtain ⟨t,k⟩ := h.souvenirs
  exact at_roost flux music lux roll ⟨z,b,h.toReady,t,k⟩ h g p

/-- Station arrangement from upstream contracts. -/
theorem arranges (raw : Delivered) : Arranges := by
  obtain ⟨k,big,give⟩ := raw
  refine ⟨k,big,fun z e p => ?_⟩
  have bound : 10^12 ≤ z.K0 := by rw [e]; standardize; exact big

  obtain ⟨y,b,u,h,g⟩ := give (z.stage bound) e (by
    have i := Igneous.field_i z.E; standardize with i; exact i)
  rw [←z.finish_stage bound,←u]
  exact at_playhouse flux music lux roll y b h g p

end OAI.NumberTheory.EllipticRank.Desk
