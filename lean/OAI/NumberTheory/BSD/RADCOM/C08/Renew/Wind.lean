module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Slice
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkArr
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor

/-!
# Choosing spools and aligned generic links

Given requested shifts (`C : Clock`; also bundles some ambient
parameters), at each old slot (`X`) and width (`w`) we choose a
`Spool`. Its generic link is prescribed from the old slot using radix
at escaping prime (`C.escape`).

For any line input (`l : Line C`) and any such slot and width, form
the associated sequence of induced slices `l.actual X w`.
Choose a generic link for their slice objects by endpoint alignment
with the corresponding plain slices (`l.Pin`).

* `Rack`: radial slot with candidate induction. Used for box slots
  (`boxRack`) and profile slots (`prRack`).
* `Clock.spool`, `PhaseRF.Ready.valid_spool`.
* `Line.pin`: choice as above. `Pin.tgt`, `Pin.thread`.
* `Pin.transport`: naturality for arrows.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Coh Filter Renew
universe u
variable {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [UPTheory] [EvalTheory]
  {W D : Coh} [W.Here] [D.Here] {L : Limit U (fun _ => W) D}
  {S : GoodSet} {G : QGroup}

namespace Renew

structure Clock (L : Limit U (fun _ => W) D) (S : GoodSet) (G : QGroup) where
  i : L.Const
  R : Rotation (W.evalBase S) G
  c : ι → ℝ
  high : Tendsto c U atTop
  p : ι → Nat.Primes
  good (k) : p k ∈ S
  escapes (q) : ∀ᶠ k in U, q ≠ p k

structure Line (C : Clock L S G) where
  s : ι → W.C.Slice
  n : ι → W.C.Slice
  j : L.BLink
  t : ℝ
  input : LineInput C.R.rotor.action C.c s n j t

structure Rack (W : Coh) (G : QGroup) where
  slot : W.C.Radial
  hat : ℝ → Hat W
  ρ : ℝ
  P : Profile G

abbrev Rack.obj (X : Rack W G) (w : ℝ) : W.C.Ob := X.slot.obj w

structure Rack.Valid (X : Rack W G) (R : Rotation (W.evalBase S) G) : Prop where
  flow : X.slot.IsFlow S
  indu (w) : Induces R.rotor.action (X.obj w) X.ρ X.P (X.hat w)
  basic : R.rotor.action.Basic

namespace Clock
variable (C : Clock L S G) (X : Rack W G) (w : ℝ)

abbrev width (w : ℝ) (k : ι) : ℝ := w + C.c k

def escape (k : ι) : W.C.Arr := X.slot.rad (C.p k) w (C.width w k)

theorem rises : ∀ᶠ k in U, w ≤ C.width w k :=
  (C.high.eventually (eventually_ge_atTop 0)).mono (fun _ => le_add_of_nonneg_right)

structure Winds (x : L.g.UPLink) : Prop where
  src : x.src = fun k => W.η.ob (X.obj (C.width w k))
  tgt : x.tgt = C.i.g.ob (W.η.ob (X.obj w))
  arr : (C.i.link (W.η.ob (X.obj w))).Arr x (fun k => W.η.arr (C.escape X w k))
    (C.i.g.ob (W.η.ob (X.obj w))).id

variable {X}

theorem flight (h : X.Valid C.R) :
    ∀ᶠ k in U, W.Isogeny (X.obj w) (X.obj (C.width w k)) (C.escape X w k) :=
  (C.rises w).mono fun k hk => h.flow.isogeny (C.good k) hk

theorem ex (h : X.Valid C.R) : ∃ x, C.Winds X w x := by
  have on : ∀ᶠ k in U, W.η.arr (C.escape X w k) :ₒ
      (C.i.link (W.η.ob (X.obj w))).src k ⟶ W.η.ob (X.obj (C.width w k)) :=
    (C.flight w h).mono fun _ hk => W.η.arr_on hk.on
  obtain ⟨x,src,tgt,a⟩ := (C.i.link (W.η.ob (X.obj w))).exists_step on ⟨rfl,rfl⟩
    ((C.flight w h).mono fun _ hk => hk.generic) (Ob.iso_id (C.i.g.ob (W.η.ob (X.obj w))))
  exact ⟨x,src,tgt,a⟩

open Classical in
def spool (X : Rack W G) (w : ℝ) : Spool L.toUltra where
  src k := X.obj (C.width w k)
  hat k := X.hat (C.width w k)
  g := if h : X.Valid C.R then (C.ex w h).choose else 0

theorem winds (h : X.Valid C.R) : C.Winds X w (C.spool X w).g := by
  simpa only [spool, dite_eq_left h] using (C.ex w h).choose_spec

end Clock
end Renew

namespace PhaseRF
variable (F : PhaseRF W S G) (R : Rotation (W.evalBase S) G)

def boxRack (B : Box) : Rack W G :=
  ⟨F.fam.slot B, F.boxHat R B, F.fam.ρ, B.profile⟩

def prRack (B : Box) (P : Profile G) : Rack W G :=
  ⟨F.prSlot B P, F.hat R B P, F.fam.ρ, P⟩

namespace Ready
variable {F R} [PrSlotTheory]

omit [UPTheory] in
theorem rack_box (h : F.Ready R) (B : Box) :
    F.prRack R B B.profile = F.boxRack R B := by
  rw [prRack, h.ps.slot_box]; rfl

variable [HatTheory] [C08.CoreTheory] [W.Scaled] [W.TorComplete]

omit [UPTheory] in
theorem prValid (h : F.Ready R) {B P} (hp : F.Mark B P) :
    (F.prRack R B P).Valid R := by
  have := R.rotor_law h.rotation_haar
  exact ⟨(h.ps.flow hp.regular B).toIsFlow, h.hats.indu hp, inferInstance⟩

omit [UPTheory] in
theorem boxValid [KernelTheory] (h : F.Ready R) (B) :
    (F.boxRack R B).Valid R :=
  h.rack_box B ▸ h.prValid (h.mark_box B)

theorem valid_spool [RawTheory.{u}] (C : Clock L S G) (h : F.Ready C.R)
    {B P} (hp : F.Mark B P) (w) :
    (C.spool (F.prRack C.R B P) w).Valid C.R.rotor.action C.c
      (C.i.c.ob (F.PS B P w)) F.fam.ρ P where
  bundle := C.i.bundle (h.ps.bundle hp.regular B w)
  rank := (C.i.r _).trans (h.rank_PS hp w)
  eta_src := by rw [(C.winds w (h.prValid hp)).src]; exact .of_forall fun _ => rfl
  eta_tgt := (C.i.eta_ob _).trans (C.winds w (h.prValid hp)).tgt.symm
  d k := by rw [C.i.d]; exact (h.d_PS hp w (C.c k) : _)
  indu k := h.hats.indu hp (C.width w k)
  negative boost code adm hat := RawTheory.negative h hp w C.high boost code adm hat

end Ready
end PhaseRF

namespace Renew.Line
variable {C : Clock L S G} (l : Line C)
variable (X : Rack W G) (w : ℝ)

def actual (k : ι) : W.C.Slice :=
  hatSlice (X.obj (C.width w k)) (X.hat (C.width w k)) (l.s k)

def cylinder (k : ι) : W.C.Slice :=
  (X.obj (C.width w k)).whole * l.n k

/-- A pin specifies an aligned link for the actual slice objects. -/
structure Pin (x : L.g.UPLink) : Prop where
  valid : X.Valid C.R
  src : x.src = fun k => W.η.ob (l.actual X w k).obj
  align : Endpt.Align x (fun k => W.η.slice (l.actual X w k))
    ((C.spool X w).g * l.j.g) (fun k => W.η.slice (l.cylinder X w k))

variable {X}

theorem hats (h : X.Valid C.R) :
    ∀ᶠ k in U,
      Hatted (X.obj (C.width w k)) (X.hat (C.width w k)) (l.s k) (l.actual X w k) ∧
      Hatted (X.obj (C.width w k)) (X.hat (C.width w k)) (l.n k) (l.cylinder X w k) := by
  filter_upwards [l.input.code, l.input.plain] with k u v
  exact ⟨(h.indu _).hatted u, (h.indu _).plain v⟩

theorem hosts (X : Rack W G) :
    ∀ᶠ k in U, (l.actual X w k).host = (l.cylinder X w k).host :=
  l.input.host.mono fun k e => congrArg (X.obj (C.width w k) * ·) e

theorem cylinder_eta (h : X.Valid C.R) :
    ∀ᶠ k in U, W.η.slice (l.cylinder X w k) =
      (W.η.ob (X.obj (C.width w k))).whole * W.η.slice (l.n k) := by
  filter_upwards [l.input.plain] with k v
  rw [cylinder, (h.flow.bundle (C.width w k)).whole.eta_mul v.sat, W.eta_whole]

private theorem dist_hat (h : X.Valid C.R) {A B u v}
    (hu : C.R.rotor.action.Code A u) (hv : C.R.rotor.action.Code B v) (e : A = B) :
    X.ρ * X.P.mass * dist u v = dist (X.hat w A u) (X.hat w B v) := by
  subst B
  rw [(h.indu w).dist_eq hu hv, (h.indu w).rank]

open Topology in
theorem near (h : X.Valid C.R) :
    Endpt.Near U (fun k => W.η.slice (l.actual X w k))
      (fun k => W.η.slice (l.cylinder X w k)) where
  src := (l.hats w h).mono fun _ hk => hk.1.sat.eta
  tgt := (l.hats w h).mono fun _ hk => hk.2.sat.eta
  host := (l.hosts w X).mono fun _ e => congrArg W.η.ob e

  lo := by
    have := h.basic
    have lim := l.input.near.lo.const_mul (X.ρ * X.P.mass)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [l.hats w h, l.input.code, l.input.plain, l.input.host] with k hk u v e
    rw [hk.1.lo, hk.2.lo]
    exact dist_hat _ h u.lo (v.coded _).lo e
  hi := by
    have := h.basic
    have lim := l.input.near.hi.const_mul (X.ρ * X.P.mass)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [l.hats w h, l.input.code, l.input.plain, l.input.host] with k hk u v e
    rw [hk.1.hi, hk.2.hi]
    exact dist_hat _ h u.hi (v.coded _).hi e

theorem pin (h : X.Valid C.R) : ∃ x, l.Pin X w x := by
  have d := l.near w h
  have compat : Endpt.Compat ((C.spool X w).g * l.j.g)
      (fun k => W.η.slice (l.cylinder X w k)) := by
    refine ⟨d.tgt, ?_⟩
    filter_upwards [l.j.eta_src, l.input.src, l.cylinder_eta w h] with k e j cyl
    change (C.spool X w).g.src k * l.j.g.src k = _
    rw [cyl, (C.winds w h).src, ← e, j]
    rfl
  obtain ⟨x,s,a⟩ := d.symm.exists_align compat
  exact ⟨x, h, s, a.symm⟩

namespace Pin
variable {l w} {x : L.g.UPLink} (h : l.Pin X w x)
include h

theorem tgt :
    x.tgt = C.i.g.ob (W.η.ob (X.obj w)) * D.η.ob l.j.tgt := by
  rw [h.align.eq, ← (C.winds w h.valid).tgt, l.j.eta_tgt]
  rfl

theorem unique {y : L.g.UPLink} (hy : l.Pin X w y) : x = y :=
  (h.align.trans hy.align.symm).same_link.eq (h.src.trans hy.src.symm)

omit h in
theorem thread {x : L.BLink} (h : l.Pin X w x.g)
    (e : x.src = fun k => (l.actual X w k).obj) :
    (C.spool X w).Thread l.s l.n l.j.g (l.actual X w) x where
  hat := (l.hats w h.valid).mono fun _ hk => hk.1
  src := .of_forall fun k => congrFun e k
  align := by
    apply h.align.replace
    · exact (l.near w h.valid).src.mono fun _ v => v.same
    · filter_upwards [l.cylinder_eta w h.valid, (l.near w h.valid).tgt] with k c v
      change (W.η.slice _).Same ((W.η.ob (X.obj _)).whole * _)
      rw [← c]
      exact v.same

variable {Y : Rack W G} {v : ℝ} {y : L.g.UPLink} (hy : l.Pin Y v y)
  {f : W.C.Arr} (hf : f :ₒ X.obj w ⟶ Y.obj v)
  (g : ι → W.C.Arr)
  (on : ∀ᶠ k in U, g k :ₒ X.obj (C.width w k) ⟶ Y.obj (C.width v k))
  (comm : ∀ᶠ k in U, g k ⊚ C.escape X w k = C.escape Y v k ⊚ f)
include hy hf on comm

private theorem spool_arr :
    (C.spool X w).g.Arr (C.spool Y v).g (fun k => W.η.arr (g k)) (C.i.g.arr (W.η.arr f)) := by
  have a := C.winds w h.valid
  have b := C.winds v hy.valid
  have src : ∀ᶠ k in U,
      W.η.arr (g k) :ₒ (C.spool X w).g.src k ⟶ (C.spool Y v).g.src k := by
    rw [a.src, b.src]
    exact on.mono fun _ hk => W.η.arr_on hk
  have j := (C.spool X w).g.arr_self _ src
  have eq := (j.comp a.arr).unique_of (b.arr.comp (C.i.const_arr (W.η.arr_on hf))) (by
    filter_upwards [comm, on, C.flight w h.valid, C.flight v hy.valid] with k e g u v
    have := u.on; have := v.on
    rwₒ [← W.η.arr_comp, ← W.η.arr_comp, e])
  have s := j.src.trans a.tgt
  rwₒ [Arr.comp_id, Arr.id_comp] at eq
  rwa [← eq]

/-- Naturality from old arrows and commuting squares across width-shift. -/
theorem transport {r : ι → W.C.Arr}
    (over : ∀ᶠ k in U, (l.actual X w k).Over (l.actual Y v k) (g k * (l.s k).host.id) (r k)) :
    x.Arr y (fun k => W.η.arr (r k)) (C.i.g.arr (W.η.arr f) * (D.η.ob l.j.tgt).id) := by
  rw [l.j.eta_tgt]
  apply h.align.symm.arr hy.align.symm
    (j := fun k => W.η.arr (g k * (l.s k).host.id))
    _ _ ((spool_arr h hy hf g on comm).mul (.id _))
  · filter_upwards [l.cylinder_eta w h.valid, l.cylinder_eta v hy.valid, l.input.host,
      l.input.plain, on, l.j.eta_src, l.input.src] with k cx cy e n g j u
    rwₒ [cx, cy, e, W.η.arr_mul, W.η.arr_id, ← j, u]
    exact (Slice.over_whole (W.η.arr_on g)).mul n.sat.eta.over_id
  · exact over.mono fun _ q => q.map W.η

end Pin
end Renew.Line
end OAI.NumberTheory.BSD.RADCOM
