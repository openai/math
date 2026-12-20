module
public import OAI.NumberTheory.EllipticRank.Bisq.Lower
public import OAI.NumberTheory.EllipticRank.Bisq.Varnish.Gloss
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Forte
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Earshot
public import OAI.NumberTheory.RankCircuits.Tunnel.Shine
public import OAI.NumberTheory.RankCircuits.Tunnel.Glance
public import OAI.NumberTheory.RankCircuits.Bard.Hearthstone
public import OAI.NumberTheory.EllipticRank.Oscillator.Zephyr

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Ramp XTR Tunnel Bisque Bisque.Relay
set_option synthInstance.maxSize 4096

attribute [local instance] avenue

/-- Lower+upper assembly around the `Glost` seam. -/
theorem bisq (z : Archive) [z.main.C.FullStock] [PlaceAPI] [SQ.Passage]
    [Rails] [z.Ukulele] (strings : z.HasStrings)
    (album : Album z.main (ticket z.E))
    (middle : ∀ h : Horn z.E z.Z, Glost h) :
    ∃ _ : z.Printer,
      z.PrinterOK ∧ z.Weld ∧
      (∀ x, z.Gobo (actorTag z.E) (z.enact x)) ∧
      (∀ s (l : Low s) x, z.Visible l (z.Zdrop (z.enact x))) ∧
      z.ClearHarp z.seed ∧
      Nonempty z.Lacquer ∧ z.Forte := by
  have := ticket_testable z.E
  obtain ⟨r⟩ := z.avenue_album album
  have := z.avenue_OK strings r
  obtain ⟨p⟩ := Bisque.lower r
  obtain ⟨pot,g⟩ := middle p.horn
  let s : Smelt z := ⟨p,pot,g⟩
  refine ⟨printer,printer_ok,weld,gobo,?_,?_,⟨lacquer⟩,forte⟩
  · intro i l x
    exact s.heat Fire.low (z.visible_kiln l) (z.visible_raw l) _ (uniform_print x)
  · rw [← Fire.shed_high z z.seed]
    refine s.heat Fire.high z.kiln_clearHarp ?_ _ (uniform_print z.seedCast)
    intro u hu a b
    rw [Fire.shed_high]
    exact z.clear_raw u hu a b
