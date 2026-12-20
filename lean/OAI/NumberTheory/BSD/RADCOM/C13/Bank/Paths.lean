module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.RF
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Operations
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map
import OAI.NumberTheory.BSD.RADCOM.Rank.On.Coh

/-!
# Transporting RF packet families

A path is a specialising isomorphism at each slot, intertwining slot arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Opening
open Sheet Ob Arr Cut

abbrev Slot := Box × ℝ

/-- Names of generic slot arrows. -/
inductive Edge
  | res (B C : Box) (w : ℝ)
  | rad (B : Box) (p : Nat.Primes) (u w : ℝ)

def Edge.start : Edge → Slot
  | .res B _ w => (B,w)
  | .rad B _ u _ => (B,u)

def Edge.stop : Edge → Slot
  | .res _ C w => (C,w)
  | .rad B _ _ w => (B,w)

/-- Names of special slot arrows. -/
structure Special where
  p : Nat.Primes
  h : ℝ
  B : Box
  C : Box
  w : ℝ

abbrev Special.start (s : Special) : Slot := (s.B,s.w)
abbrev Special.stop (s : Special) : Slot := (s.C,s.w)

structure Special.OK (s : Special) (P : GoodSet) : Prop where
  hp : s.p ∈ P
  hh : 0 ≤ s.h
  cross : Box.Cross s.p s.h s.B s.C

@[ext (iff := false)]
structure Slots (D : Coh) where
  node : Slot → D.C.Ob
  edge : Edge → D.G.Arr
  special : Special → D.C.Arr

section
variable {D : Coh} [D.Here]

def slots (F : D.C.RF) : Slots D where
  node i := F.S i.1 i.2
  edge
    | .res B C w => D.η.arr (F.res B C w)
    | .rad B p u w => D.η.arr ((F.slot B).rad p u w)
  special s := F.cross s.p s.h s.B s.C s.w


abbrev Special.red (s : Special) := (D.place s.p).red s.h

structure Slots.Typed (F : Slots D) (P : GoodSet) : Prop where
  edge (e : Edge) : F.edge e :ₒ D.η.ob (F.node e.start) ⟶ D.η.ob (F.node e.stop)
  special (s : Special) : s.OK P →
    (F.special s :ₒ s.red (F.node s.start) ⟶ s.red (F.node s.stop))

abbrev shadow (F G : Slots D) (f : Slot → D.G.Arr) (s : Special) (i : Slot) :=
  (D.place s.p).shadow s.h (F.node i) (G.node i) (f i)

structure Path (P : GoodSet) (F G : Slots D) (f : Slot → D.G.Arr) : Prop where
  left : F.Typed P
  right : G.Typed P
  spec (i) : D.SpecIso (fun p : {p : Nat.Primes // p ∈ P} => D.place p) (F.node i) (G.node i) (f i)
  edge (e : Edge) : f e.stop ⊚ F.edge e = G.edge e ⊚ f e.start
  special (s : Special) : s.OK P →
    shadow F G f s s.stop ⊚ F.special s = G.special s ⊚ shadow F G f s s.start

variable {P : GoodSet}

theorem typed {F : D.C.RF} (h : F.IsRF P) : (slots F).Typed P where
  edge
    | .res .. => D.η.arr_on (h.valid.res ..)
    | .rad .. => D.η.arr_on ((h.valid.slot _).rad ..)
  special _ _ := F.cross_on ..


section
variable {F G H : Slots D} {f g : Slot → D.G.Arr}

theorem Path.trans (a : Path P F G f) (b : Path P G H g) :
    Path P F H (fun i => g i ⊚ f i) where
  left := a.left
  right := b.right
  spec i := (b.spec i).comp (a.spec i) (fun _ => D.extended _)
  edge e := by rw [comp_assoc, a.edge, ← comp_assoc, b.edge, comp_assoc]
  special s h := by
    have key i : shadow F H (fun i => g i ⊚ f i) s i =
        shadow G H g s i ⊚ shadow F G f s i :=
      (b.spec i).shadow_comp (a.spec i) ⟨_, h.hp⟩ (D.extended _) h.hh
    rw [key,key,comp_assoc,a.special s h,← comp_assoc,b.special s h,comp_assoc]

private theorem flip {C : Sheet} {A B X Y : C.Ob} {f g a b : C.Arr}
    (tf : f :ₒ A ⟶ X) (tg : g :ₒ B ⟶ Y) (ta : a :ₒ A ⟶ B) (tb : b :ₒ X ⟶ Y)
    (fi : f.Iso) (gi : g.Iso) (e : g ⊚ a = b ⊚ f) :
    g.inv ⊚ b = a ⊚ f.inv := by
  refine gi.mono.cancel (by wt) (by wt) ?_
  rwₒ [← comp_assoc, gi.comp_inv, id_comp, ← comp_assoc, e, comp_assoc, fi.comp_inv, comp_id]


theorem Path.symm (a : Path P F G f) : Path P G F (fun i => (f i).inv) where
  left := a.right
  right := a.left
  spec i := (a.spec i).inv (fun _ => D.extended _)
  edge e := flip (a.spec _).on (a.spec _).on (a.left.edge e) (a.right.edge e)
    (a.spec _).iso (a.spec _).iso (a.edge e)
  special s h := by
    have key i : shadow G F (fun i => (f i).inv) s i = (shadow F G f s i).inv :=
      (a.spec i).shadow_inv ⟨_, h.hp⟩ (D.extended _) h.hh
    rw [key,key]
    exact flip ((D.place _).shadow_on ..) ((D.place _).shadow_on ..)
      (a.left.special s h) (a.right.special s h)
      ((a.spec _).shadow_iso ⟨_, h.hp⟩ h.hh) ((a.spec _).shadow_iso ⟨_, h.hp⟩ h.hh)
      (a.special s h)

theorem Path.congr_left (a : Path P F G f)
    (t : H.Typed P) (n : ∀ i, H.node i = F.node i)
    (e : ∀ e, H.edge e = F.edge e)
    (s : ∀ s, s.OK P → H.special s = F.special s) :
    Path P H G f where
  left := t
  right := a.right
  spec i := n i ▸ a.spec i
  edge x := e x ▸ a.edge x
  special x h := by
    rw [s _ h]
    simpa only [shadow,n] using a.special x h


theorem Path.map_ker (a : Path P F G f) (e : Edge) :
    (f e.start).map (F.edge e).ker = (G.edge e).ker := by
  have el := a.left.edge e
  have er := a.right.edge e
  have p := (a.spec e.start).on
  have r := (a.spec e.stop).on
  rwₒ [← (a.spec e.stop).iso.mono.ker_comp (f := F.edge e), a.edge, ker_comp,
    (a.spec e.start).iso.epi.map_comap]

end
end

variable {D : Coh} [D.Zonal] {E : Curve} {P : GoodSet}
  {F G : D.C.RF} {f : Slot → D.G.Arr}

section
variable (x : Path P (slots F) (slots G) f)
  {a : ℝ} {σ τ : D.RFPacket E} (h : F.IsRFPacket P a σ)
  (e : ∀ B w g b, (f (B,w)).map (σ B w g b) = τ B w g b)
include x h e

private theorem spec_eq {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d)
    (B w g b) :
    ((D.place p).shadow d (F.S B w) (G.S B w) (f (B,w))).map
      (F.specPacket p d σ B w g b) = G.specPacket p d τ B w g b := by
  unfold Table.specPacket
  rw [← e]
  exact ((x.spec (B,w)).spec_map ⟨_,hp⟩ (D.extended _) hd ((h.fan _ _).mem ..).2).symm


omit x h e in
private theorem map_le {C : Sheet} {i j r s : C.Arr} {A B : C.Cut}
    (he : j ⊚ r = s ⊚ i) (hm : r.map A ≤ B) :
    s.map (i.map A) ≤ j.map B := by
  rw [← map_comp, ← he, map_comp]
  exact j.map_mono hm

theorem Path.packet : G.IsRFPacket P a τ where
  fan B w := by
    have i := x.spec (B,w)
    exact (h.fan ..).map (i.iso.scaleOn i.on).toLatMapOn (e B w)
  spec_fan hp _ hd B w :=
    (h.spec_fan hp hd ..).map
      (((x.spec (B,w)).shadow_iso ⟨_,hp⟩ hd).scaleOn_charge
        ((D.place _).shadow_on ..) D.charge).toLatMapOn
      (spec_eq x h e hp hd B w)
  map_rad B p u w g b := by
    rw [← e, ← e]
    exact map_le (x.edge (.rad B p u w)) (h.map_rad ..)
  map_res B C w g b := by
    rw [← e, ← e]
    exact map_le (x.edge (.res B C w)) (h.map_res ..)
  map_cross {p d B C n} hp hd ha ht {S g g'} hs w b := by
    rw [← spec_eq x h e hp hd, ← spec_eq x h e hp hd]
    refine map_le ?_ (h.map_cross hp hd ha ht hs w b)
    have l := (D.place p).local_red hd
    rw [comp_assoc (G.cross ..), D.project_natural S (l _) (l _) ((D.place _).shadow_on ..),
      ← comp_assoc, ← comp_assoc (G.cross ..)]
    exact congrArg (· ⊚ _) (x.special ⟨p,d,B,C,w⟩ ⟨hp,hd,ha.cross⟩)

end


theorem Path.packets (x : Path P (slots F) (slots G) f)
    {ι : Type*} {s : Set ι} {a : ι → ℝ} {σ τ : ι → D.RFPacket E}
    (h : F.IsRFPacketFam P s a σ)
    (e : ∀ i ∈ s, ∀ B w g b, (f (B,w)).map (σ i B w g b) = τ i B w g b) :
    G.IsRFPacketFam P s a τ where
  packet hi := x.packet (h.packet hi) (e _ hi)
  fam B w := by
    have p := x.spec (B,w)
    exact (h.fam ..).map (p.iso.scaleOn p.on).toLatMapOn (fun i hi => e i hi B w)

end OAI.NumberTheory.BSD.RADCOM.C13.Opening
