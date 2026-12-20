module
public import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Kernel
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
import OAI.NumberTheory.BSD.RADCOM.Pencil.Koszul
import OAI.NumberTheory.BSD.RADCOM.Pencil.MapAdd
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Box

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Diag
open Sheet Coh Arr
set_option linter.unusedSectionVars false

variable [UPTheory] {ι : Type 1} {U : Ultrafilter ι} {W V D : Coh}
variable [W.Here] [V.Here] [D.Here] {F : W.Strong V} {L : Joint U V D} [Pack.Family F L]
variable {Z : Type 1} [One Z] {S : Flavor F L Z}

variable [S.Laws] {T : Tower} [T.Laws] [D.C.Linear KB] [Pen.Steps]
variable {H : Z → Pen T D.C} {c : ι → ℝ} {I : Set (HMat ℕ)} {b : HMat ℕ → Lens F L Z}
variable {u v d : HMat ℕ} {s t : T.A}

structure Nursery (S : Flavor F L Z) (H : Z → Pen T D.C) (c : ι → ℝ)
    (I : Set (HMat ℕ)) (b : HMat ℕ → Lens F L Z) : Prop where
  supp (z) : (H z).supp = (H 1).supp
  dom (z) : (H z).dom = (H 1).dom
  sound (z) : (H z).Sound D.Bundle
  sub : I ⊆ (H 1).dom
  cofinal : Pen.Cofinal (H 1).supp I
  baked : BakedOn S H c I b

namespace Nursery

variable (h : Nursery S H c I b)
local notation "Ω" => Pen.dom (H 1)

/-- Good lens: outgoing section arrows to initial widths are witnessed. -/
structure Good (u : HMat ℕ) where
  mem : u ∈ Ω
  x : Lens F L Z
  fits : x.Fits S c (fun z => (H z).obj u)
  out {v : HMat ℕ} {s : T.A} (hv : v ∈ I) : s ∈ T.H (v-u) →
    fits.Has (h.baked.fits hv) (fun z => (H z).map u v s)

/-- Find a tightly detecting map to a lens. Incoming sections postcomposed
to this lens are witnessed from any good lens. -/
structure Detector (v : HMat ℕ) where
  obj : Z → D.C.Ob
  y : Lens F L Z
  fits : y.Fits S c obj
  f : Z → D.C.Arr
  on (z) : f z :ₒ (H z).obj v ⟶ obj z
  mono (z) : (f z).Mono
  ti (z) : TrueImage D (f z)
  test {u : HMat ℕ} {s : T.A} (a : h.Good u) : s ∈ T.H (v-u) →
    a.fits.Has fits (fun z => f z ⊚ (H z).map u v s)

def start (hu : u ∈ I) : h.Good u where
  mem := h.sub hu
  x := b u
  fits := h.baked.fits hu
  out hv hs := ⟨fun z => (H z).map_on .., h.baked.witness hu hv hs⟩

def identity (hv : v ∈ I) : h.Detector v where
  obj z := (H z).obj v
  y := b v
  fits := h.baked.fits hv
  f z := ((H z).obj v).id
  on _ := ⟨rfl,rfl⟩
  mono _ := (Ob.iso_id _).mono
  ti _ := .epi (Ob.iso_id _).epi
  test a hs := (a.out hv hs).congr fun z => (id_comp ((H z).tgt_map ..)).symm

include h in
theorem at_mem (hu : u ∈ Ω) (z) : u ∈ (H z).dom := by rwa [h.dom]

structure Jump (_h : Nursery S H c I b) (d : HMat ℕ) (s t : T.A) : Prop where
  on : d.On (H 1).supp
  step : d.Step
  pen : T.Pencil d s t

theorem walk (P : HMat ℕ → Prop) (base : ∀ u ∈ I, P u)
    (step : ∀ {d s t}, h.Jump d s t → ∀ {u}, u ∈ Ω → P (u+d) → P u)
    (hu : u ∈ Ω) : P u := by
  have hd := (h.sound 1).domain
  obtain ⟨v,hv,_,le⟩ := h.cofinal u (hd.width hu)
  apply hd.walk_down hu (h.sub hv) le (base v hv)
  intro w hw d on hs
  obtain ⟨s,t,hp⟩ := T.exists_pencil hs
  exact step ⟨on,hs,hp⟩ hw

variable {h}

theorem Detector.has (r : h.Detector u) (a : h.Good u) : a.fits.Has r.fits r.f := by
  have one : (1:T.A) ∈ T.H (u-u) := by rw [sub_self]; exact T.one_mem
  refine (r.test a one).congr fun z => ?_
  rw [(h.sound z).map_one (h.at_mem a.mem z), comp_id (r.on z).src]

namespace Jump

variable (j : h.Jump d s t)
include j

theorem next (hu : u ∈ Ω) : u+d ∈ Ω := (h.sound 1).add_step hu j.on j.step

theorem ses (hu : u ∈ Ω) (z) : (H z).ExAt u d s t :=
  (h.sound z).exAt (h.at_mem hu z) (by rw [h.supp]; exact j.on) j.step j.pen

theorem column (hu : u ∈ Ω) (z) : TrueImage D ((H z).col u d s t) := by
  apply TrueImage.exact (j.ses hu z).toExact
  rw [Pen.tgt_row]
  exact (h.sound z).all (h.at_mem (j.next (j.next hu)) z)


/-- Descend a detector by composing column with double detector. -/
private def descend (j : h.Jump d s t) (hv : v ∈ Ω) (r : h.Detector (v+d)) : h.Detector v where
  obj z := r.obj z ⊞ r.obj z
  y := r.y.plus r.y
  fits := r.fits.plus r.fits
  f z := (r.f z ⊞ r.f z) ⊚ (H z).col v d s t
  on z := ((r.on z).plus (r.on z)).comp ((H z).col_on ..)
  mono z := ((r.mono z).plus (r.mono z)).comp (j.ses hv z).mono (by have := r.on z; wt)
  ti z := ((r.ti z).plus (r.ti z)).comp ((r.mono z).plus (r.mono z)) (j.column hv z)
    (by have := r.on z; wt)
  test := by
    intro u g a hg
    have hs := j.pen.left_at v
    have ht := j.pen.right_at v
    have left := T.mul_mem hs hg
    have right := T.mul_mem ht hg
    rw [sub_add_sub_cancel] at left right
    refine ((r.test a left).pair (r.test a right)).congr fun z => ?_
    have comp := (h.sound z).toAct
    have m := h.at_mem a.mem z
    have n := h.at_mem hv z
    have p := h.at_mem (j.next hv) z
    have := r.on z
    rwₒ [comp_assoc, Pen.col, pair_comp, comp.map_comp m n p hg hs,
      comp.map_comp m n p hg ht, plus_pair]

end Jump

theorem detector (h : Nursery S H c I b) (hu : u ∈ Ω) : Nonempty (h.Detector u) :=
  h.walk (fun u => Nonempty (h.Detector u)) (fun _ hv => ⟨h.identity hv⟩)
    (fun j _ hw hr => hr.map (j.descend hw)) hu

theorem Good.map (a : h.Good u) (a' : h.Good v) (hs : s ∈ T.H (v-u)) :
    a.fits.Has a'.fits (fun z => (H z).map u v s) := by
  obtain ⟨r⟩ := h.detector a'.mem
  exact (r.has a').cancel_mono (r.mono 1) (r.ti 1) (fun z => (H z).map_on ..) (r.test a hs)

namespace Jump

variable (j : h.Jump d s t)
include j

theorem row (a : h.Good (u+d)) (r : h.Detector (u+d+d)) :
    (a.fits.plus a.fits).Has r.fits (fun z => r.f z ⊚ (H z).row u d s t) := by
  have hs := j.pen.left_at (u+d)
  have ht := j.pen.right_at (u+d)
  refine ((r.test a (neg_mem ht)).copair (r.test a hs)).congr fun z => ?_
  rwₒ [Pen.row, comp_copair, (h.sound z).map_neg
    (h.at_mem a.mem z) (h.at_mem (j.next a.mem) z) ht]

/-- A lens witnessing the column into a good middle lens is itself good. -/
theorem good (hu : u ∈ Ω) (a : h.Good (u+d)) {x : Lens F L Z}
    {fit : x.Fits S c (fun z => (H z).obj u)}
    (col : fit.Has (a.fits.plus a.fits) (fun z => (H z).col u d s t)) :
    Nonempty (h.Good u) := by
  have left : fit.Has a.fits (fun z => (H z).map u (u+d) s) :=
    ((a.fits.fst a.fits).comp col).congr fun z => (H z).fst_col ..
  have right : fit.Has a.fits (fun z => (H z).map u (u+d) t) :=
    ((a.fits.snd a.fits).comp col).congr fun z => (H z).snd_col ..
  refine ⟨hu,x,fit,?_⟩
  intro v g hi hg
  have hv := h.sub hi
  obtain ⟨r⟩ := h.detector (j.next hv)
  let p := j.descend hv r
  refine (p.has (h.start hi)).cancel_mono (p.mono 1) (p.ti 1)
    (fun z => (H z).map_on ..) ?_
  have hg' : g ∈ T.H (v+d-(u+d)) := by rwa [add_sub_add_right_eq_sub]
  have k := r.test a hg'
  refine ((k.comp left).pair (k.comp right)).congr fun z => ?_
  have := r.on z
  have m := h.at_mem hu z
  have m' := h.at_mem (j.next hu) z
  have n := h.at_mem hv z
  have n' := h.at_mem (j.next hv) z
  have c := (h.sound z).toAct
  dsimp [p, descend, Pen.col]
  rwₒ [comp_assoc, comp_assoc, comp_assoc, pair_comp, plus_pair,
    c.map_comp m m' n' (j.pen.left_at _) hg',
    c.map_comp m m' n' (j.pen.right_at _) hg',
    c.map_comp m n n' hg (j.pen.left_at _),
    c.map_comp m n n' hg (j.pen.right_at _),
    mul_comm g s, mul_comm g t]

theorem column_lens (hu : u ∈ Ω) (a : h.Good (u+d)) : Nonempty (h.Good u) := by
  obtain ⟨r⟩ := h.detector (j.next a.mem)
  have mid (z) : ((H z).row u d s t).tgt = (r.f z).src := by
    have := r.on z
    wt
  have exact (z) : Exact ((H z).col u d s t) (r.f z ⊚ (H z).row u d s t) :=
    ⟨by wt, by rw [(r.mono z).ker_comp (mid z), (j.ses hu z).eq]⟩
  have ti := (r.ti 1).comp (r.mono 1) (.epi (j.ses hu 1).epi) (mid 1)
  obtain ⟨x, fit, col⟩ := (j.row a r).kernel ti (fun z => (H z).col_on ..)
    (fun z => (j.ses hu z).mono) exact
  exact j.good hu a col

end Jump

variable (h)

theorem good (hu : u ∈ Ω) : Nonempty (h.Good u) :=
  h.walk (fun u => Nonempty (h.Good u)) (fun _ hv => ⟨h.start hv⟩)
    (fun j _ hw ⟨a⟩ => j.column_lens hw a) hu

include h in
theorem bake : Bake S H := by
  classical
  let a u (hu : u ∈ Ω) := (h.good hu).some
  refine ⟨h.supp,h.dom,c,(fun u => if hu : u ∈ Ω then (a u hu).x else b u),?_,?_⟩
  · intro u hu
    rw [dite_eq_left hu]
    exact (a u hu).fits
  · intro u v s hu hv hs
    rw [dite_eq_left hu,dite_eq_left hv]
    exact ((a u hu).map (a v hv) hs).witness

end Nursery

theorem BakedOn.has (h : BakedOn S H c I b) (hu : u ∈ I) (hv : v ∈ I) (hs : s ∈ T.H (v-u)) :
    (h.fits hu).Has (h.fits hv) (fun z => (H z).map u v s) :=
  ⟨fun z => (H z).map_on .., h.witness hu hv hs⟩

end OAI.NumberTheory.BSD.RADCOM.Diag
