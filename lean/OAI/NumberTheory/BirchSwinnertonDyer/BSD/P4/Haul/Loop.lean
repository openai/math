module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul.Swoop
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dichro
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Network
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RoundTrip
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Killed

/-!
# Availability of the return move

The joint slot over the outbound edge and finite pin. Inbound
edge acts trivially there (incidence), so get both moves jointly.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat BSD.Bound Log Filter

variable {α β I : Type} {b : Budget α}


/-- A short pin, for a Tate cutoff increase. -/
structure Pass (b : Budget α) where
  p : PinPrime b.u
  a : Span b
  c : α → ℝ
  d : α → ℝ
  lc : Lin b.u c
  ld : Lin b.u d
  le : c ≤ d
  small : ∀ i, a.val i / Real.log (p.p i) ≤ Real.exp (min (c i) (d i)) / 2

namespace Pass

variable (f : Pass b)

def toll (l : b.Light) : Toll b := f.p.charge l f.lc f.ld

lemma nz (l : b.Light) (i) : (f.toll l).val i ≠ 0 :=
  (f.p.charge_pos _ _ _ i).ne'

variable (x : I)

def pin : Cut (OTb b I) := f.p.cut x f.a

def src (w : α → Wrd I) (i) := Wrd.ins (.plus .tate) x (f.c i) * w i
def tgt (w : α → Wrd I) (i) := Wrd.ins (.plus .tate) x (f.d i) * w i

def raise (w : α → Wrd I) (i) : WOp (f.src x w i) (f.tgt x w i) :=
  (WOp.cutoff _ _ _ _).right _

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}
variable {w : α → Wrd I} (l : Load M b B w)

include l

lemma has : (M.station b B).Has [] 0 (f.raise x w) :=
  (M.distance x (a := .plus .tate) f.le (l.accept (.ins _ _ f.lc))
    (l.accept (.ins _ _ f.ld))).has_right l.valid

lemma source : (M.station b B).Slot [f.pin x] (f.src x w) :=
  M.single (f.has x l).src.valid _

lemma target : (M.station b B).Slot [f.pin x] (f.tgt x w) :=
  M.single (f.has x l).tgt.valid _

/-- Cutoff increase on the finite-pin slot. -/
def inc (_l : Load M b B w) :=
  QSlot.map [f.pin x] ((M.station b B).evalX0 (f.raise x w))

end Pass

structure Loop (b : Budget α) (I : Type) extends Pass b where
  x : I
  y : I
  ne : x ≠ y
  H : α → ℝ
  lh : Lin b.u H

/-- Arch duration at scale. -/
def ticket {s : α → ℝ} (h : Lin b.u s) : Span b :=
  ⟨⟨_,h.exp⟩,fun _ => Real.exp_nonneg _⟩

namespace Loop

variable (u : Loop b I)

def pt (i : α) : Swoop :=
  ⟨u.p.p i,u.c i,u.d i,u.H i,u.a.atIndex i,u.small i⟩

def K (i : α) := (u.pt i).K

lemma lk : Lin b.u u.K :=
  (u.lc.add (u.lh.sub u.ld)).add (lin_dilate_log u.lc u.ld u.p.bound)

def E : Track b I :=
  ⟨u.x,u.y,u.ne,⟨_,map_nonneg _ Swoop.phi_nonneg⟩,zooms_short u.ld u.lh Swoop.compact_phi⟩

def G : Track b I :=
  ⟨u.x,u.y,u.ne,⟨_,map_nonneg _ Swoop.psi_nonneg⟩,zooms_short u.lc u.lk Swoop.compact_psi⟩

def leave : Trip b I :=
  ⟨u.E.flip,.tate,u.H,u.d,u.lh,u.ld,fun i => (u.pt i).forward_E,false,
    ((PinSite.arch _).pole (ticket u.ld)).val,fun i => (u.pt i).pays_E⟩

def home : Trip b I :=
  ⟨u.G,.tate,u.c,u.H,u.lc,u.lh,fun i => (u.pt i).forward_G,true,
    ((PinSite.arch _).pole (ticket u.lc)).val,fun i => (u.pt i).pays_G⟩

def span := ticket u.ld + ticket u.lc
def fee : Cut (OTb b I) := arch u.x u.span

lemma fee_sum : u.fee.val = u.leave.fee + u.home.fee := by
  unfold fee arch span
  simp
  rfl

private lemma cheap {x : I} {r : α → ℝ} (h : Lin b.u r) {s : I → α → ℝ} (hx : s x = r)
    (v : I) :
    Slate (s v) ((arch x (ticket h)).val.width v) := by
  classical
  by_cases e : v = x
  · subst v
    simp [arch,hx]
    exact ⟨1,fun _ => by simp; exact le_rfl⟩
  · simp [arch,e]
    exact .zero

private lemma scales {r s} (hr : Lin b.u r) (hs : Lin b.u s) :
    ∃ t : I → α → ℝ, (∀ v, Lin b.u (t v)) ∧ t u.x = r ∧ t u.y = s := by
  classical
  exact ⟨fun v => if v = u.x then r else s,fun v => by dsimp; split <;> assumption,
    ite_eq_left rfl,ite_eq_right u.ne.symm⟩

lemma quick_leave : ∃ s, u.leave.Quick s := by
  obtain ⟨s,l,x,y⟩ := u.scales u.ld u.lh
  have st : u.E.Stunt s := Track.stunt l Swoop.phi_nonneg Swoop.compact_phi fun _ => by
    erw [x,y]; rfl
  exact ⟨_,st.flip,fun v _ => cheap u.ld x v,y.symm,x.ge⟩

lemma quick_home : ∃ s, u.home.Quick s := by
  obtain ⟨s,l,x,y⟩ := u.scales u.lc u.lk
  have st : u.G.Stunt s := Track.stunt l Swoop.psi_nonneg Swoop.compact_psi fun _ => by
    erw [x,y]; rfl
  exact ⟨_,st,fun v _ => cheap u.lc x v,x.symm,le_trans (fun i => (u.pt i).H_le_K) y.ge⟩

abbrev joint := [u.E.cut,u.pin u.x]

def back (w : α → Wrd I) (i) : WOp (u.tgt u.x w i) (u.src u.x w i) :=
  (u.leave.opW w i).comp (u.home.opW w i)

variable [Finite I] [LinearOrder I]
variable {R : Realization} [R.World] {M : Model R} [M.Full] {B : α → AxBlock ℝ I}

omit [Finite I] [LinearOrder I] [R.World] in
lemma tw_pin (s : Sonde R b B) :
    (s.tw (.ord b I)).cut (u.pin u.x) =
      STw.ordPin s.p u.x (WKey.duration (u.p.place s.i) (u.a.atIndex s.i)) :=
  Sonde.tw_cut_unaryCut ..

open P3

omit [Finite I] [LinearOrder I] [R.World] in
lemma tw_track (s : Sonde R b B) (t : Track b I) :
    (s.tw (.ord b I)).cut t.cut =
      LegTwist.edgeCut t.x t.y (t.e.atIndex s.i) := by
  simpa [Sonde.cuts, Track.cut, Track.gate] using s.cuts_gate t.gate (.ord b I)

omit [Finite I] [LinearOrder I] [R.World] in
lemma sense_joint (s : Sonde R b B) :
    s.cuts (.ord b I) u.joint =
      [LegTwist.edgeCut u.x u.y (u.pt s.i).E,
       STw.ordPin s.p u.x (WKey.duration (u.p.place s.i) (u.a.atIndex s.i))] := by
  simp only [Sonde.cuts, joint, List.map_cons,List.map_nil,tw_track,tw_pin]
  rfl

omit [M.Full] in
lemma crossed :
    (M.station b B).Restr [u.G.cut] u.joint := by
  intro s
  rw [sense_joint]
  simp only [Sonde.cuts,List.map_cons,List.map_nil,tw_track]
  let z := u.pt s.i
  have k := s.sense.killed_bounds u.ne z.p z.E z.G z.compact_E z.compact_G z.a z.incidence
  intro w q h
  obtain rfl := List.mem_singleton.mp h
  exact k w

omit [M.Full] in
lemma slot {w} (hw : M.Valid b B w) :
    (M.station b B).Slot u.joint w :=
  (Short.Panel.safe_contact (u.E.contact u.E.x_mem _)).slot M.catalog hw

variable {w : α → Wrd I} (l : Load M b B w)
include l

lemma hasBack :
    (M.station b B).Has u.joint u.fee.val (u.back w) := by
  rw [fee_sum]
  have a := u.quick_leave.choose_spec.carries l
  have b := u.quick_home.choose_spec.carries l
  have r : u.leave.cuts ⊆ u.joint := by
    change [u.E.flip.cut] ⊆ _
    simp [joint]
  exact (a.res (u.slot a.src.valid) (u.slot a.tgt.valid) ((M.station _ _).restr r)).comp
    (b.res (u.slot b.src.valid) (u.slot b.tgt.valid) u.crossed)

end Loop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Haul
