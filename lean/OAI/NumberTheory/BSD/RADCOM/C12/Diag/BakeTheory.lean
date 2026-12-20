module
public import OAI.NumberTheory.BSD.RADCOM.C12.Oven
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.Bake
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs

/-!
# Diagram retention

`Bake` furnishes ovens. This file specifies the task of proving it,
in just the setting needed (horizontal or vertical, identity-base).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh C12

variable [UPTheory] {ι : Type 1} {U : Ultrafilter ι}
variable {W D : Coh} [W.Here] {G : QGroup}
variable (T : Tower)

/-- Use Bake as retention criterion. -/
def Flavor.oven {L : Joint U W D} {Z : Type 1} [One Z]
    (S : Flavor (Strong.id W) L Z) : Oven T D Z := ⟨fun F => Bake S F⟩

abbrev horizontal (L : Joint U W D) :=
  (horiz (Strong.id W) L).oven T

abbrev Rig.vertical {L : Joint U W D} {Φ : CoreAction W G}
    (M : Rig (Strong.id W) L Φ) :=
  M.vert.oven T

variable [D.Here] [D.Linear KB]

structure ReadyOvens {L : Joint U W D} (i : L.Const) {Φ : CoreAction W G}
    (M : Rig (Strong.id W) L Φ) : Prop where
  hor : (horizontal T L).Laws
  vert : (M.vertical T).Laws
  heat_h (Y : Tests T W.N) : (horizontal T L).Heat ((Y.push W.NIncl).push i.c)
  heat_v (Y : Tests T W.N) : (M.vertical T).Heat ((Y.push W.NIncl).push i.c)
  stable : (M.vertical T).Stable (fun z => (z.lim U).s)

class BakeTheory : Prop where
  ready [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [D.Linear KB] {G : QGroup}
    (T : Tower) [T.Laws]
    {L : Joint U W D} [Shifted L] (i : L.Const)
    {Φ : CoreAction W G} [Φ.Optimal]
    (M : Rig (Strong.id W) L Φ) :
    ReadyOvens T i M

end OAI.NumberTheory.BSD.RADCOM.Diag
