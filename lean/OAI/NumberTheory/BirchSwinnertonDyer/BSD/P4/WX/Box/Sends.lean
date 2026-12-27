module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Sat

/-!
# The natural restriction of sections

One can always use `Box.Refines` to guarantee this restriction.
In greater generality, it works when the source cuts vanish on the
target slot after paying the twist difference (`QSlot.Step`).

The restriction is given already at the Sat level, over the twist
difference; this matters e.g. for proving compatibility across
windows by cancelling high-twist projections.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits Log
attribute [local instance_reducible] Γ

namespace WX.Box

variable {C : Context} {g : Glass C.R} {W : WX C}

/-- Admitting the natural restriction. -/
structure SendsG (x : W.Box) (g : Glass C.R) (y : W.Box) : Prop where
  w : x.w = y.w
  step : QSlot.Step (W.XG g x.w) x.d x.ps y.d y.ps

abbrev Sends (x y : W.Box) := x.SendsG (.clear _) y


variable {x y z : W.Box}

namespace SendsG

lemma refl (x : W.Box) (g : Glass C.R) : x.SendsG g x :=
  ⟨rfl,.refl ..⟩

lemma trans (h : x.SendsG g y) (k : y.SendsG g z) : x.SendsG g z :=
  ⟨h.w.trans k.w, h.step.trans (by rw [h.w]; exact k.step)⟩

variable (h : x.SendsG g y)

include h in
lemma d : x.d ≤ y.d := h.step.le

/-- The restriction of slots (at any twist pair paying
the same fee). -/
def sat : Sat (x.slotG g) (y.slotG g) (y.d - x.d) :=
  @Eq.rec _ x.w (fun w _ => Sat (x.slotG g) (QSlot (W.XG g w) y.ps) (y.d - x.d))
    h.step.move.sat y.w h.w


/-- Map of chart families. -/
abbrev chart :
    (x.slotG g).obj x.d ⟶ (y.slotG g).obj y.d :=
  h.sat.app _ _ (add_sub_cancel ..).le

/-- Restriction of sections. -/
def hom : x.secG g ⟶ y.secG g :=
  h.sat.Γ.app _ _ (add_sub_cancel ..).le

lemma hom_def : h.hom = (sections W.I _).map h.chart := rfl


section mk
variable {ps : List (Cut W.T)} {a : W.T}
variable (h : x.SendsG g ⟨⟨x.w,ps⟩,a⟩)

lemma sat_mk : h.sat = h.step.move.sat := rfl

lemma chart_mk : h.chart = h.step.hom := rfl

lemma hom_mk : h.hom = (sections W.I _).map h.step.hom := rfl

end mk

lemma chart_id (h : x.SendsG g x) : h.chart = 𝟙 _ :=
  h.step.hom_id

lemma hom_id (h : x.SendsG g x) : h.hom = 𝟙 _ := by
  rw [hom_def, chart_id, CategoryTheory.Functor.map_id]
  rfl

@[reassoc]
lemma chart_comp (k : y.SendsG g z) :
    h.chart ≫ k.chart = (h.trans k).chart := by
  obtain ⟨⟨w,ps⟩,a⟩ := y
  obtain ⟨⟨v,qs⟩,b⟩ := z
  have e : x.w = w := h.w
  have e' : w = v := k.w
  subst v
  subst w
  exact h.step.hom_trans k.step

@[reassoc]
lemma hom_comp (k : y.SendsG g z) :
    h.hom ≫ k.hom = (h.trans k).hom := by
  rw [hom_def,hom_def,← Functor.map_comp,chart_comp,hom_def]


def iso (k : y.SendsG g x) : x.secG g ≅ y.secG g where
  hom := h.hom
  inv := k.hom
  hom_inv_id := by rw [hom_comp,hom_id]
  inv_hom_id := by rw [hom_comp,hom_id]

lemma isIso (k : y.SendsG g x) : IsIso h.hom := (h.iso k).isIso_hom

lemma chart_isIso (k : y.SendsG g x) : IsIso h.chart :=
  ⟨k.chart, by rw [chart_comp,chart_id], by rw [chart_comp,chart_id]⟩


include h in
lemma shift (d) : (x.shift d).SendsG g (y.shift d) :=
  ⟨h.w,h.step.shift (by simp)⟩


lemma sat_shift (d a b p q) :
    (h.shift d).sat.app a b p = h.sat.app a b q := by
  obtain ⟨⟨w,ps⟩,v⟩ := y
  have e : x.w = w := h.w
  subst w
  exact (h.shift d).step.move.sat_app h.step.move _ _ p q

lemma Γ_shift (d a b p q) :
    (h.shift d).sat.Γ.app a b p = h.sat.Γ.app a b q :=
  congrArg (sections W.I _).map (h.sat_shift d a b p q)

lemma hom_shift (d) :
    (h.shift d).hom = h.sat.Γ.app (x.d+d) (y.d+d) (by apply le_of_eq; abel) :=
  h.Γ_shift ..


/-- Restriction when just moving across twists. -/
lemma chart_eq_map {t : W.Tray} {a b : W.T}
    (h : (t.box a).SendsG g (t.box b)) :
    h.chart = (t.slotG g).map (homOfLE h.d) :=
  h.step.hom_eq_map

lemma hom_eq_map {t : W.Tray} {a b : W.T}
    (h : (t.box a).SendsG g (t.box b)) :
    h.hom = (Γ (t.slotG g)).map (homOfLE h.d) :=
  congrArg (sections W.I _).map h.chart_eq_map


lemma of_restr (e : x.w = y.w)
    (r : QSlot.Restr (W.XG g x.w) x.ps y.ps)
    (d : x.d ≤ y.d) : x.SendsG g y :=
  ⟨e,QSlot.Step.ofMove (QSlot.Move.zero.mpr r) (by simpa)⟩

/-- Formula when a pure slot restriction is already available. -/
lemma chart_eq_res {ps : List (Cut W.T)} {b}
    (h : x.SendsG g ⟨⟨x.w,ps⟩,b⟩)
    (r : QSlot.Restr (W.XG g x.w) x.ps ps) :
    h.chart = (QSlot.res (W.XG g x.w) x.ps ps r).app x.d ≫
      (QSlot (W.XG g x.w) ps).map (homOfLE h.d) := by
  rw [chart_mk, ← cancel_epi ((QSlot.π (W.XG g x.w) x.ps).app x.d),
    h.step.π_hom,QSlot.π_res_app_assoc]


lemma hom_eq_res {ps : List (Cut W.T)} {b}
    (h : x.SendsG g ⟨⟨x.w,ps⟩,b⟩)
    (r : QSlot.Restr (W.XG g x.w) x.ps ps) :
    h.hom = (Γmap (QSlot.res (W.XG g x.w) x.ps ps r)).app x.d ≫
      (Γ (QSlot (W.XG g x.w) ps)).map (homOfLE h.d) := by
  rw [hom_def,h.chart_eq_res r,Functor.map_comp]
  rfl


lemma chart_eq_res_same {ps : List (Cut W.T)}
    (h : x.SendsG g ⟨⟨x.w,ps⟩,x.d⟩) :
    h.chart = (QSlot.res (W.XG g x.w) x.ps ps (QSlot.Step.self.mp h.step)).app x.d :=
  h.step.hom_eq_res

lemma hom_eq_res_same {ps : List (Cut W.T)}
    (h : x.SendsG g ⟨⟨x.w,ps⟩,x.d⟩) :
    h.hom = (Γmap (QSlot.res (W.XG g x.w) x.ps ps (QSlot.Step.self.mp h.step))).app x.d :=
  congrArg (sections W.I _).map h.chart_eq_res_same


end SendsG


namespace Refines

lemma sendsG (h : x.Refines y) (g : Glass C.R) : x.SendsG g y := by
  refine ⟨h.w,sub_nonneg.mpr h.d,fun p hp => ?_⟩
  obtain ⟨q,hq,e⟩ := h.ps p hp
  apply (QSlot.killed (W.XG g x.w) hq).mono
  change q.val ≤ p.val + (y.d - x.d)
  exact (le_sub_comm.mp e).trans_eq (by abel)

lemma sends (h : x.Refines y) : x.Sends y := h.sendsG _


/-- Restriction on sections. -/
abbrev hom (h : x.Refines y) : x.sec ⟶ y.sec := h.sends.hom

lemma hom_id (h : x.Refines x) : h.hom = 𝟙 _ :=
  h.sends.hom_id

@[reassoc]
lemma hom_comp (h : x.Refines y) (k : y.Refines z) :
    h.hom ≫ k.hom = (h.trans k).hom :=
  h.sends.hom_comp k.sends

lemma hom_map {t : W.Tray} {a b : W.T} (h : (t.box a).Refines (t.box b)) :
    h.hom = (Γ t.slot).map (homOfLE h.d) :=
  h.sends.hom_eq_map

lemma hom_shift (h : x.Refines y) (d) :
    (h.shift d).hom = h.sends.sat.Γ.app (x.d+d) (y.d+d)
      (by apply le_of_eq; abel) :=
  h.sends.hom_shift d

lemma isIso (h : x.Refines y) (k : y.Refines x) : IsIso h.hom :=
  h.sends.isIso k.sends

end Refines

namespace Same

abbrev isoG (e : x.Same y) (g : Glass C.R) : x.secG g ≅ y.secG g :=
  (e.refines.sendsG _).iso (e.symm.refines.sendsG _)

abbrev iso (e : x.Same y) : x.sec ≅ y.sec := e.isoG _

end Same
end WX.Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
