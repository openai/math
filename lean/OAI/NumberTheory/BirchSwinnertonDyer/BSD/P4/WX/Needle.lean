module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.Sends
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat


open _root_.CategoryTheory CategoryTheory Log

namespace WX

variable {C : Context} {W : WX C}

namespace Tray

/-- A pure slot restriction (integral model). -/
structure Feeds (x y : W.Tray) : Prop where
  w : x.w = y.w
  restr : QSlot.Restr (W.XG (.clear _) x.w) x.ps y.ps

namespace Feeds

variable {x y z : W.Tray}

lemma refl (x : W.Tray) : x.Feeds x := ⟨rfl,.refl _ _⟩

lemma trans (h : x.Feeds y) (k : y.Feeds z) : x.Feeds z :=
  ⟨h.w.trans k.w, h.restr.trans (by rw [h.w]; exact k.restr)⟩

lemma of_subset (w : x.w = y.w) (ps : x.ps ⊆ y.ps) : x.Feeds y :=
  ⟨w,QSlot.killed_of_subset _ ps⟩

lemma addCut (x : W.Tray) (p) : x.Feeds (x.cut p) :=
  .of_subset rfl (List.subset_cons_self _ _)

lemma cut (h : x.Feeds y) (p) : (x.cut p).Feeds (y.cut p) := by
  refine ⟨h.w, fun q hq => ?_⟩
  rcases List.mem_cons.mp hq with rfl|hq
  · exact QSlot.killed _ (List.mem_cons_self ..)
  · exact (h.trans (.addCut ..)).restr q hq


/-- The pure restriction. -/
def π (h : x.Feeds y) : x.slot ⟶ y.slot :=
  @Eq.rec _ x.w (fun w _ => x.slot ⟶ QSlot (W.XG (.clear _) w) y.ps)
    (QSlot.res _ _ _ h.restr) y.w h.w

lemma π_mk {qs} (h : x.Feeds ⟨x.w,qs⟩) :
    h.π = QSlot.res _ _ _ h.restr := rfl

lemma π_id (h : x.Feeds x) : h.π = 𝟙 _ := QSlot.res_self _ _ h.restr

@[reassoc]
lemma π_comp (h : x.Feeds y) (k : y.Feeds z) :
    h.π ≫ k.π = (h.trans k).π := by
  obtain ⟨w,qs⟩ := y
  obtain ⟨v,rs⟩ := z
  have e : x.w = w := h.w
  have e' : w = v := k.w
  subst v w
  exact QSlot.res_comp _ _ _ _ h.restr k.restr

lemma π_addCut (p) (h : x.Feeds (x.cut p)) :
    h.π = QSlot.π x.slot [p] :=
  QSlot.res_cons_pi _ _ _

lemma epi (h : x.Feeds y) : Epi h.π := by
  obtain ⟨w,qs⟩ := y
  have e : x.w = w := h.w
  subst w
  exact QSlot.epi_res _ _ _ h.restr

lemma epi_app (h : x.Feeds y) (d) : Epi (h.π.app d) := by
  obtain ⟨w,qs⟩ := y
  have e : x.w = w := h.w
  subst w
  exact QSlot.epi_res_app _ _ _ h.restr d


variable {a b : W.Box}

lemma sends (h : a.Feeds b.toTray) (le : a.d ≤ b.d) :
    a.Sends b :=
  .of_restr h.w h.restr le

lemma chart_eq (h : a.Feeds b.toTray) (s : a.Sends b) :
    s.chart = h.π.app a.d ≫ b.slot.map (homOfLE s.d) := by
  obtain ⟨⟨w,qs⟩,e⟩ := b
  have ew : a.w = w := h.w
  subst w
  exact s.chart_eq_res h.restr

lemma hom_eq (h : a.Feeds b.toTray) (s : a.Sends b) :
    s.hom = (Γmap h.π).app a.d ≫ (Γ b.slot).map (homOfLE s.d) := by
  obtain ⟨⟨w,qs⟩,e⟩ := b
  have ew : a.w = w := h.w
  subst w
  exact s.hom_eq_res h.restr

end Feeds
end Tray


namespace Box

/-- A pure restriction-increase between boxes. -/
structure Fills (x y : W.Box) : Prop where
  feeds : x.Feeds y.toTray
  le : x.d ≤ y.d

namespace Fills

variable {x y z : W.Box}

lemma refl (x : W.Box) : x.Fills x := ⟨.refl _,le_rfl⟩

lemma trans (h : x.Fills y) (k : y.Fills z) : x.Fills z :=
  ⟨h.feeds.trans k.feeds,h.le.trans k.le⟩

lemma shift (h : x.Fills y) (d) : (x.shift d).Fills (y.shift d) :=
  ⟨h.feeds,add_le_add_left h.le _⟩

lemma cut (h : x.Fills y) (p) : (x.cut p).Fills (y.cut p) :=
  ⟨h.feeds.cut p,h.le⟩

lemma inc {t : W.Tray} {a b} (le : a ≤ b) : (t.box a).Fills (t.box b) :=
  ⟨.refl _,le⟩

lemma rise (x : W.Box) (p : Cut W.T) :
    x.Fills (x.shift p.val) :=
  .inc (le_add_of_nonneg_right p.property)

lemma addCut (x : W.Box) (p) : x.Fills (x.cut p) :=
  ⟨.addCut ..,le_rfl⟩


lemma sends (h : x.Fills y) : x.Sends y := h.feeds.sends h.le

/-- Restriction-increase on sections. -/
abbrev hom (h : x.Fills y) : x.sec ⟶ y.sec := h.sends.hom

end Fills
end Box


variable (W) in
/-- Parameters for the zigzag: edge, pad and pin cuts. -/
@[ext] structure Needle where
  F : Cut W.T
  P : Cut W.T
  Z : Cut W.T

namespace Needle

abbrev mid (n : W.Needle) (x y : W.Box) : W.Box :=
  y.box (x.d + n.P.val)

abbrev gate (n : W.Needle) (x y : W.Box) : W.Box :=
  (n.mid x y).cut n.F

abbrev lock (n : W.Needle) (y : W.Box) : W.Box :=
  (y.shift n.P.val).cut n.Z


/-- The needle applies: x an extra quotient of y; restricts to y/F. -/
structure Pass (n : W.Needle) (x y : W.Box) : Prop where
  project : y.Feeds x.toTray
  cover : x.Feeds (y.toTray.cut n.F)
  le : x.d ≤ y.d

namespace Pass

variable {n : W.Needle} {x y : W.Box} (h : n.Pass x y)

section
include h

lemma toGate : x.Fills (n.gate x y) := ⟨h.cover,le_add_of_nonneg_right n.P.property⟩

lemma midGate : (n.mid x y).Fills (n.gate x y) :=
  ⟨h.project.trans h.cover, le_rfl⟩

lemma midLock : (n.mid x y).Fills (n.lock y) :=
  ⟨.addCut ..,add_le_add_left h.le _⟩

lemma toLock : y.Fills (n.lock y) :=
  ⟨h.midLock.feeds, le_add_of_nonneg_right n.P.property⟩

end

/-- Local section zigzag. -/
@[instance_reducible]
def zig : Zig x.sec y.sec where
  Gate := (n.gate x y).sec
  Mid := (n.mid x y).sec
  Lock := (n.lock y).sec
  enter := h.toGate.hom
  gate := h.midGate.hom
  lock := h.midLock.hom
  check := h.toLock.hom


/-- Checked retraction: inputs from a common slot. -/
lemma checked_project {z : W.Box} (p : z.Fills x) (q : z.Fills y)
    (gate : Mono h.zig.gate) {f : x.sec ⟶ y.sec} (hf : h.zig.Through f) :
    p.hom ≫ f ≫ h.zig.check = q.hom ≫ h.zig.check := by
  obtain ⟨s, se, sl⟩ := hf
  have r : z.Fills (n.mid x y) := ⟨q.feeds,p.le.trans h.toGate.le⟩
  have e : p.hom ≫ s = r.hom := by
    rw [← cancel_mono h.zig.gate, Category.assoc, se]
    exact (p.sends.hom_comp h.toGate.sends).trans
      (r.sends.hom_comp h.midGate.sends).symm
  rw [← sl, ← Category.assoc, e]
  exact (r.sends.hom_comp h.midLock.sends).trans
    (q.sends.hom_comp h.toLock.sends).symm

lemma retract {z : W.Box} (p : z.Fills x) (q : z.Fills y)
    (gate : Mono h.zig.gate) (check : Mono h.zig.check)
    {f : x.sec ⟶ y.sec} (hf : h.zig.Through f) :
    p.hom ≫ f = q.hom := by
  rw [← cancel_mono h.zig.check,Category.assoc]
  exact h.checked_project p q gate hf


end Pass


variable {x y x' y' : W.Box}

lemma fills_mid (n : W.Needle) (a : x.Fills x') (b : y.Fills y') :
    (n.mid x y).Fills (n.mid x' y') :=
  ⟨b.feeds,add_le_add_left a.le _⟩

lemma fills_gate (n : W.Needle) (a : x.Fills x') (b : y.Fills y') :
    (n.gate x y).Fills (n.gate x' y') :=
  (n.fills_mid a b).cut _

lemma fills_lock (n : W.Needle) (b : y.Fills y') :
    (n.lock y).Fills (n.lock y') :=
  (b.shift _).cut _

lemma Pass.sq {n : W.Needle} (h : n.Pass x y) (k : n.Pass x' y')
    (a : x.Fills x') (b : y.Fills y') :
    h.zig.Sq k.zig a.hom b.hom :=
  let e := (n.fills_gate a b).sends
  let s := (n.fills_mid a b).sends
  let t := (n.fills_lock b).sends
  ⟨e.hom,s.hom,t.hom,
    (h.toGate.sends.hom_comp e).trans (a.sends.hom_comp k.toGate.sends).symm,
    (h.midGate.sends.hom_comp e).trans (s.hom_comp k.midGate.sends).symm,
    (h.midLock.sends.hom_comp t).trans (s.hom_comp k.midLock.sends).symm,
    (h.toLock.sends.hom_comp t).trans (b.sends.hom_comp k.toLock.sends).symm⟩


/-- Unambiguous solvability of the removal zigzag. -/
structure Fired (n : W.Needle) (x y : W.Box) : Prop extends n.Pass x y where
  iso : IsIso toPass.zig.gate
  mono : Mono toPass.zig.check
  solution : ∃ f, toPass.zig.Through f

namespace Fired

variable {n : W.Needle} (h : n.Fired x y)

/-- The arrow it defines on sections. -/
def hom : x.sec ⟶ y.sec := h.solution.choose

lemma through : h.zig.Through h.hom := h.solution.choose_spec

lemma monic : Mono h.zig.gate := by
  have := h.iso
  infer_instance

lemma unique {f : x.sec ⟶ y.sec} (hf : h.zig.Through f) :
    f = h.hom := hf.unique h.through h.monic h.mono

lemma project_hom {z : W.Box} (p : z.Fills x) (q : z.Fills y) :
    p.hom ≫ h.hom = q.hom :=
  h.retract p q h.monic h.mono h.through

lemma naturality (k : n.Fired x' y') (a : x.Fills x') (b : y.Fills y') :
    h.hom ≫ b.hom = a.hom ≫ k.hom :=
  (h.sq k.toPass a b).comm h.through k.through k.monic k.mono

end Fired

end Needle

end WX

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
