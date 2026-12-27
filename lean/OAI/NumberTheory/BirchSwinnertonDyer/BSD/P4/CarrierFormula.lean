module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PaintUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy.RepProj

/-!
# Criterion for the carrier projector

Expressing that a given scalar family realizes the summand from
baseline scaling via the unit representation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory P6 Motion P2 P3.Vol SharedCat Log

variable {C : Context} {I : Type}

/-- Center-to-reference arrow in a covered zone. -/
abbrev Context.Zone.anchorInc {s} (h : C.Zone s) (u : I → ℝ) (k : I → ℝ → Dock) :=
  (Γ ((h.ink u).tray (h.wx u).unitTray)).map (homOfLE (h.anchor_le u k))

def Context.Zone.IsCarrier {s} (h : C.Zone s) (u : I → ℝ) (k : I → ℝ → Dock)
    (p : I → End C.R.W.arch) : Prop :=
  ∃ e : vunit (C.exactCat s u) ⟶ vunit _,
    (h.ink u).unitRep.Projects (h.anchorInc u k) e ∧
    ∀ i, e.mat i () () = p i

namespace WX
lemma ink_faithful (W : WX C) : W.ink.f.Faithful :=
  have : ((Glass.rat C.R).pushVP W).Faithful :=
    C.R.W.aAQHom.faithful_vp _ C.R.W.aAQ_injective
  inferInstanceAs (((Glass.rat C.R).pushVP W) ⋙ W.toArch).Faithful

end WX

namespace Context.Zone

variable {s t z : Finset ℝ}

abbrev scalarWeft (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) :
    WX.Limb.QWeft (d.limbL hz u) (d.limbR hz u) (.clear _)
      ((hz.mono d.sub_left).wx u).unitTray ((hz.mono d.sub_right).wx u).unitTray
      (hz.wx u).unitTray :=
  let g : WX.Limb.Two (d.limbL hz u) (d.limbR hz u)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) :=
    ⟨d.apart hz u, rfl, rfl⟩
  (g.weft (((hz.mono d.sub_left).wx u).blank_unit (.clear _)).valid).nil _

variable {J : Type} {r : J → I} {u : I → ℝ} {v : J → ℝ}

lemma step_base (h : C.Zone s) (hr : Bound.Lin v (u ∘ r)) :
    (h.step r hr).tm (.base (h.wx u).ref) = .base (h.wx v).ref := by
  simpa only [Function.comp_def,h.anchor_full] using h.step_anchor u r hr (fun _ _ => Dock.full)

lemma tm_base (hz : C.Zone z) (d : SplitZone s t z) (u : I → ℝ) :
    d.tm hz u (.base ((hz.mono d.sub_left).wx u).ref)
      (.base ((hz.mono d.sub_right).wx u).ref) = .base (hz.wx u).ref := by
  simpa only [anchor_full] using d.tm_anchor hz u (fun _ _ => Dock.full)

end Context.Zone

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
