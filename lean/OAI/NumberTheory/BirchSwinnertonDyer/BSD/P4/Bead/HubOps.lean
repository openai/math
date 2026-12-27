module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.SwatchAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.HubRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr

/-!
# Bead-family arrows: formulas at the hub

Each right-hand VP arrow has defeq raws (for pmap: `B.pmap`,
for asc: `B.asc`, for unit: `B.punit`). These formulas use ambient
station operations, cut to the slot and taken on sections via
`deskAction`. See also `deskAction_eq_eval` to rewrite using the
station operation *at* the slot.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open P2 _root_.CategoryTheory CategoryTheory LegTwist SharedCat

public section

variable (C : Context) (s : Spec)

theorem boxRep_pmap (V Y f c τ) :
    (boxRep C s (plus V c) τ).Rel (boxRep C s (plus Y c) τ)
      (deskAction C s τ ((hub C).beadGeo () V Y f c))
      ((family C s).pmap V Y f c τ) := by
  have e : (swatch C s).pmap = (hub C).beadGeo () :=
    congrArg Swatch.pmap (swatch_access C s)
  exact e ▸ hub_pmap C s V Y f c τ

theorem boxRep_asc (V τ) :
    (boxRep C s (plus V s.lo) τ).Rel (boxRep C s (plus V s.hi) τ)
      (deskAction C s τ ((hub C).beadAsc () s V)) ((family C s).asc V τ) := by
  have e : (swatch C s).asc = (hub C).beadAsc () s :=
    congrArg Swatch.asc (swatch_access C s)
  exact e ▸ hub_asc C s V τ

theorem boxRep_unit (c τ) :
    (boxRep C s (plus .unit c) τ).Rel (boxRep C s 1 τ)
      (deskAction C s τ ((hub C).beadUnit (hub_light C) () c).hom)
      ((family C s).punit c τ).hom := by
  have e : (swatch C s).punit = (hub C).beadUnit (hub_light C) () :=
    congrArg Swatch.punit (swatch_access C s)
  exact e ▸ hub_unit C s c τ

theorem deskAction_eq_eval (τ) (v w : Wrd Unit) (f : (hub C).α → WOp v w)
    (hf : (hub C).station.Has (x := fun _ => v) (y := fun _ => w) [] 0 f) :
    deskAction C s τ (v := v) (w := w)
        ((hub C).station.evalX0 (x := fun _ => v) (y := fun _ => w) f) =
      (Γmap ((hub C).station.eval0 (x := fun _ => v) (y := fun _ => w)
        [hubCut C s τ] f)).app (base (hub C).ref) := by
  have h := congrArg Sat.nat
    (hf.evalX_qslot (tray_solid C s v τ) (tray_solid C s w τ))
  rw [Sat.nat_qslot] at h
  exact congrArg (fun a => (Γmap a).app (base (hub C).ref)) h

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
