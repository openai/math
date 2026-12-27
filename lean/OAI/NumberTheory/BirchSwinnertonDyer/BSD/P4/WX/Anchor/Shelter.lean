module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Locker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Spanway
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor.Ties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tangle

/-!
# Shelter of a packet

Pointwise geometry for packet slots. A single root leg and the
spokes of a star, or a plate of legs, make a regular forest;
concentration allows arbitrary widths at the active packet
vertices, including extra leg twist. Here we state versions for
a scalar slot and a primary word. Rationally pin increases at
active axes are invertible.

Slot restrictions along contacts include:
* thickness, when two legs impose an edge cut;
* thinness and ample destination slab, when a leg and an edge
  cut impose a leg.

No horizontal comparisons are needed in these geometric inputs.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor

open _root_.CategoryTheory CategoryTheory P2 SharedCat Rect

variable {τ υ ξ : ℕ}
variable {C : Context} {W : WX C} {i : W.α}
variable {D E : Backdrop C} {p q : Packet}
variable {ps qs : List (Cut W.T)} {x y : W.I}

variable (h : W.Anchor i D τ p ps x)
include h

theorem forest : W.Forest true ps := by
  exact h.forest_canopy

theorem holster : W.Holster ps := h.forest.holster h.bounded

theorem orderly : W.Orderly ps := h.holster.orderly

theorem ward_top : W.Ward ps x p.slab.hi :=
  h.holster.ward h.band_restr le_rfl

theorem tagged : W.Tagged ps x p.slab.hi :=
  ⟨h.light, h.forest, _, p.slab.bottom_hi, τ, _, h.band_mem, le_rfl⟩


theorem contact (k : W.Anchor i E υ q qs y) (e : Spanway τ p υ q) :
    W.station.Restr ps qs := by
  exact h.canopy_spanway k e



variable {a b : Rect.Caps} {d e : W.T}

/-- Raising poles is rationally invertible, even when the corresponding
width increases are in the backdrop (pin increases only). -/
theorem iso_deck (same : D.SameOff E p.face)
    (hd : W.Deck i D p a d) (he : W.Deck i E p b e)
    (w : W.α → Wrd W.I) (g : d ≤ e) :
    IsIso ((Γ (W.stage (.rat _) ps w)).map (homOfLE g)) := by
  exact h.canopy_iso_deck same hd he w g


theorem sound_one (hd : W.Deck i D p a d) :
    ((W.shelf ps 1).box d).Sound := by
  exact h.canopy_one hd

/-- Even with an extra arbitrary leg twist at the root. -/
theorem sound_extra (hd : W.Deck i D p a d) (z : W.L) (Y : Primary) (c : ℝ) :
    ((W.shelf ps (W.voice Y x c)).box (d + LegTwist.oneLeg x z)).Sound := by
  exact h.canopy_extra hd z Y c

theorem sound_voice (hd : W.Deck i D p a d) (Y : Primary) (c : ℝ) :
    ((W.shelf ps (W.voice Y x c)).box d).Sound := by
  simpa only [map_zero,add_zero] using h.sound_extra hd 0 Y c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor
