module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.FamilyAccess

/-!
# Unary beads as representatives at the hub

Gauge API for the family at the hub window.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open Log P2 LegTwist

variable (C : Context) (s : Spec) (w : Wrd Unit)

/-- Our choice of hub representatives. -/
public noncomputable def edition : (script C s).Edition (family C s) :=
  Classical.choice (by
    rw [family_access]
    exact (script C s).publish.choose_spec)

@[expose] public noncomputable section

/-- The family representative at the hub. -/
abbrev hubRep (τ) (L) {d} (hd : d = hubBase C L) :
    RepBy (((tray C s w τ).box d).sec) ((family C s).word w τ L) :=
  (edition C s).rep w τ L hd

/-- Concentrated in fact at every twist (not just nominal ones). -/
theorem hub_sound (τ d) : ((tray C s w τ).box d).Sound :=
  (script C s).sound w τ d

/-- At the base. -/
abbrev boxRep (τ : ℕ := 1) :
    RepBy (box C s w τ).sec ((family C s).word w τ 0) :=
  hubRep C s w τ 0 ((hub C).beadBase_zero ..).symm

/-- At the simple-layer kernel's offset. -/
abbrev layerRep :
    RepBy (((tray C s w).box (base (hub C).ref - (hubCut C s).val)).sec)
      ((family C s).word w 1 (-s.leg)) :=
  hubRep C s w 1 (-s.leg) ((hub C).beadBase_neg ..).symm

theorem hub_blank (τ) : (tray C s w τ).Blank :=
  (hub_sound C s w τ (base (hub C).ref)).blank

theorem hub_short :
    (boxRep C s w 2).Rel (boxRep C s w) (shortDesk C s w) ((family C s).short w) :=
  (edition C s).short w

theorem hub_inc :
    (layerRep C s w).Rel (boxRep C s w 2) (incDesk C s w) ((family C s).inc w) :=
  (edition C s).inc w

theorem hub_pmap (V W f c τ) :
    (boxRep C s (plus V c) τ).Rel (boxRep C s (plus W c) τ)
      (deskAction C s τ ((swatch C s).pmap V W f c))
      ((family C s).pmap V W f c τ) :=
  (edition C s).pmap V W f c τ

theorem hub_asc (V τ) :
    (boxRep C s (plus V s.lo) τ).Rel (boxRep C s (plus V s.hi) τ)
      (deskAction C s τ ((swatch C s).asc V)) ((family C s).asc V τ) :=
  (edition C s).asc V τ

theorem hub_unit (c τ) :
    (boxRep C s (plus .unit c) τ).Rel (boxRep C s 1 τ)
      (deskAction C s τ ((swatch C s).punit c).hom)
      ((family C s).punit c τ).hom :=
  (edition C s).unit c τ

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
