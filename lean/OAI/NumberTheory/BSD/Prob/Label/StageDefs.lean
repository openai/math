module

public import OAI.NumberTheory.BSD.Prob.Label.Ops
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage

/-! Restrictions of labels in Stage and the intertwining relation. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {C : ShaFiniteness.Stage} [C.Full] {X Y : C.Obj}
variable {α : Type*} [MeasurableSpace α]

def Cell.Intertwines (p : Cell X.Cut) (f : X ⟶ₒ Y) (q : Cell Y.Cut) : Prop :=
  f.map p.yes ≤ q.yes ∧ f.map p.no ≤ q.no

namespace Label

/-- The morphism intertwines the projections of all measurable events. -/
def Intertwines (x : Label X.Cut α) (f : X ⟶ₒ Y) (y : Label Y.Cut α) : Prop :=
  ∀ s, MeasurableSet s → f.map (x.ev s) ≤ y.ev s

/-- Induced label on a (preserved) subobject. -/
def viaMono (x : Label X.Cut α) (f : Y ⟶ₒ X) (hf : Function.Injective f) : Label Y.Cut α :=
  x.pushFull f.comap (Hom.ker_eq_bot.mpr hf) f.comap_top

/-- Induced label on a (preserved) quotient. -/
def viaEpi (x : Label X.Cut α) (f : X ⟶ₒ Y) (hf : Function.Surjective f) : Label Y.Cut α :=
  x.pushFull f.map f.map_bot (Hom.range_eq_top.mpr hf)

def sub (x : Label X.Cut α) (u : X.Cut) : Label u.sub.Cut α :=
  x.viaMono u.incl u.incl_injective

def quot (x : Label X.Cut α) (u : X.Cut) : Label u.quot.Cut α :=
  x.viaEpi u.proj u.proj_surjective

def interval (x : Label X.Cut α) (d n : X.Cut) : Label (d.interval n).Cut α :=
  (x.quot d).sub (d.proj.map n)

end Label
end OAI.NumberTheory.BSD
