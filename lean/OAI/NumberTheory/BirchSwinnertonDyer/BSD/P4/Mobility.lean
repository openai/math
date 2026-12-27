module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Courier
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Swing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Vent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Delve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pulse

/-!
# Computing packet contacts by carriers

Here slots can be seen at a point window as in `Swing`; statements for
rational glass.

* `Anchor.vent_sequence`: on steps vent out of the primary slot exhibits
  a split cokernel of the cutoff rise, over footprint.
* `Anchor.vent_fly`: given packet contact, the flight on these quotients
  is induced by a direct slot operation, a restriction followed by
  switching across a spoke. Carrier data `Rect.Leap` geometrically
  chosen (`Packet.leap`); includes the case of matching roots where
  the carrier is cutoff increase.
-/
public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Rect P2 SharedCat Log

variable {C : Context}

theorem Rect.Backdrop.vent_over (D : Backdrop C) (Y : Primary) (p : Packet) (c a) :
    (D.vent Y p c a).over (C.inBlockQ (C.halo (D.foot p.face))) := by
  rw [D.vent_eq]; exact D.nozzle_over Y p c a

namespace WX.Anchor
variable (Y : Primary)

variable {W : WX C} {i : W.α} {x y : W.I} {ps qs : List (Cut W.T)}
variable {D E : Backdrop C} {p q : Packet}
variable (h : W.Anchor i D Y.height p ps x) (k : W.Anchor i E Y.height q qs y)
variable {c d : ℝ} {a : Rect.Caps} {s t : W.T}

@[expose] def sentFlex (hs : W.Deck i D p a s) (c d : ℝ) :
    (payQ C).obj (D.cuff Y p c a).raw ⟶ (payQ C).obj (D.cuff Y p d a).raw :=
  (h.cuff (.rat _) hs Y c).send (h.cuff _ hs Y d) (W.flexAt (.rat _) ps Y x c d s)


theorem vent_sequence (step : ∃ s I, p = .step s I) (hs : W.Deck i D p a s)
    (g : p.slab.hi ≤ c) :
    let f := h.sentFlex Y hs p.slab.bottom c
    let P := D.vent Y p c a
    let R := C.inBlockQ (D.foot p.face)
    f.over R ∧ f ≫ P = 0 ∧ ∃ σ τ,
      σ ≫ P = 𝟙 _ ∧ P ≫ σ + τ ≫ f = 𝟙 _ ∧ σ.over R ∧ τ.over R := by
  obtain ⟨r,I,rfl⟩ := step
  exact (by
    dsimp only [sentFlex]
    rw [← h.ratchet_eq Y hs ((Packet.step r I).slab.bottom_hi.trans g), D.vent_eq]
    have k := D.nozzle_half Y h.here I g a
    exact ⟨D.ratchet_over Y h.here a _, k.zero, k.split⟩)

variable {w : Spoke}

@[expose] def sentDispatch (e : Leap Y.height p q c d w) (α : Contact Y.height p q) (base : D ≤ E)
    (hs : W.Deck i D p 0 s) (ht : W.Deck i E q (w.cost Y) t) :
    (payQ C).obj (D.cuff Y p c 0).raw ⟶ (payQ C).obj (E.cuff Y q d (w.cost Y)).raw :=
  (h.cuff (.rat _) hs Y c).send (k.cuff _ ht Y d)
    ((h.dispatch k e α Y (.rat _)).Γ.app s t (h.leap_fee k e base Y hs ht))

@[reassoc] theorem vent_fly (e : Leap Y.height p q c d w) (α : Contact Y.height p q) (base : D ≤ E)
    (hs : W.Deck i D p 0 s) (ht : W.Deck i E q (w.cost Y) t)
    (g : p.slab.hi ≤ c) (g' : q.slab.hi ≤ d) :
    D.vent Y p c 0 ≫ Backdrop.fly base Y α =
      h.sentDispatch Y k e α base hs ht ≫ E.vent Y q d (w.cost Y) := by
  rw [D.vent_eq, E.vent_eq]; exact h.nozzle_fly Y k e α base hs ht g g'

end WX.Anchor
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
