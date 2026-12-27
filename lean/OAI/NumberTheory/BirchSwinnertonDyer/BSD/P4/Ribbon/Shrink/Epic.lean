module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Shrink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.ESES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.EpicProof.EpicProof


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shrink

variable {C : Context} {X Y : Ribbon}

lemma restrict (h : X.Shrink Y) : X.Restrict Y :=
  ⟨h.le,h.root,h.coeff,h.base.le⟩

variable (h : X.Shrink Y) (hx : X.Valid C) (hy : Y.Valid C)

include h hx hy

private theorem solution :
    ∃ e : Wide.Epic (res C X Y),
      e.ceil = max (X.wide C).ceil (Y.wide C).ceil ∧
      Wide.Epic.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => e) ∧
      (∀ a ha, ((e.split (a := a) ha).section_).over (C.inBlock (X.axes C))) := by
  exact EpicProof.solution hx hy h

noncomputable def epic (h : X.Shrink Y) (hx : X.Valid C) (hy : Y.Valid C) :
    Wide.Epic (res C X Y) :=
  (solution h hx hy).choose

theorem epic_ceil : (h.epic hx hy).ceil = max (X.wide C).ceil (Y.wide C).ceil :=
  (solution h hx hy).choose_spec.1

theorem tame : Wide.Epic.Tame C.tame Place.sizeR (0 : Unit → ℝ) (fun _ => h.epic hx hy) :=
  (solution h hx hy).choose_spec.2.1

theorem epic_over (a) (ha) :
    (((h.epic hx hy).split (a := a) ha).section_).over (C.inBlock (X.axes C)) :=
  (solution h hx hy).choose_spec.2.2 _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Shrink
