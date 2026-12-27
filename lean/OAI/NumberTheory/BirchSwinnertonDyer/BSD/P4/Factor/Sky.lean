module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fringe.Flats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Yard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Components

/-!
# Turning every early wire

Projection thus reveals the shifted model on the entire wide region.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
open P2 Log SharedCat Short _root_.CategoryTheory CategoryTheory Limits ShelfSpot
open scoped NNReal

universe u v w h

variable {R : Realization} [R.World] {M : ModelPlan} {n : ℕ∞}
    {α β I : Type} {b : Budget α} [Finite I] [LinearOrder I]
    {S : Drapery.{u,v,w,h} R}
    (X : Dawn S.toHorizon) (C : Catalog R M n) {j : Job R M n b I S}
    {D E : OTb b I} {s t : Span b.u}

def retick (q : β → α) : Span b.u → Span (b.comp q).u := retime q .rfl

namespace Job

section lengths
omit [Finite I] [LinearOrder I]
variable (j)

def floor : Span b.u := ⟨j.margin j.x,j.margin_nonneg _⟩

/-- Our generous threshold for detector length (adding H here to
fold the H requirement for projection into the minimum). -/
def eye : Span b.u :=
  j.floor + j.dur 1 + j.floor + j.H

lemma le_eye : j.H ≤ j.eye := le_add_self

lemma slate_H : Slate j.c j.H.val := Slate.mult ..

lemma slate_eye (hx : Slate j.c (j.margin j.x)) : Slate j.c j.eye.val :=
  ((hx.add (Slate.mult ..)).add hx).add j.slate_H

lemma eye_detect (h : D.width j.x ≤ (j.floor + j.dur 1).val) :
    j.Detect D j.eye :=
  ((add_comm ..).le).trans <| (add_le_add h le_rfl).trans (show (j.floor + j.dur 1 + j.floor) ≤ j.eye from le_self_add)

end lengths

omit [LinearOrder I] in
lemma Wide.fan (d : j.Wide D) (n : D.Null) :
    ∃ e : Fringe b, ∃ A N, e.Fan j.x A N D ∧ j.Wide A ∧
      (j.pull e.drop).Detect N (j.pull e.drop).eye := by
  obtain ⟨e,A,N,f,a,_,w⟩ := Fringe.narrow n d j.x j.hc
  exact ⟨e,A,N,f,a,(j.pull e.drop).eye_detect w⟩

omit [LinearOrder I] in
lemma Early.spread (_d : j.Early D) :
    ∃ E, D ≤ E ∧ ∃ e : Fringe b, ∃ A N, e.Fan j.x A N E ∧ j.Early A ∧
      (j.pull e.drop).Detect ((j.pull e.drop).up N) (j.pull e.drop).eye := by
  obtain ⟨Y,h,n,w⟩ := (j.up D).exists_null_ge_wideWith j.margin
  obtain ⟨e,A,N,f,a,r⟩ := Wide.fan (j := j) w n
  refine ⟨_,le_sub_iff_add_le.mpr h,e,_,_,f.sub j.π.val,?_,?_⟩
  · change j.Wide (A - _ + _)
    rwa [sub_add_cancel]
  · change (j.pull e.drop).Detect (N - (j.pull e.drop).π.val + _) _
    rwa [sub_add_cancel]

end Job

variable (j) in
/-- Factorization kit of ample strength, usable under reindexing. -/
structure Kit where
  v : Sail j
  r : Suit v
  f : Flight v
  time : Span b.u
  long : j.eye ≤ time
  L : ℝ≥0
  enough : time + j.H ≤ j.dur L
  feather : f.Feather C r.coat L
  fits : X.Fits (S := S)

variable {X C}

namespace Kit

variable (z : Kit X C j)

@[instance_reducible]
def pull (q : β → α) : Kit X C (j.pull q) :=
  ⟨_,z.r.pull q,z.f.pull q,retick q z.time,fun i => z.long (q i),
    z.L, fun i => z.enough (q i),Flight.Feather.pull z.feather q,z.fits⟩

abbrev u := z.f.base

lemma high : j.H ≤ z.time := j.le_eye.trans z.long

lemma through : z.u.Through X C z.r (j.dur z.L) :=
  Wing.Feather.through (Flight.Feather.base z.feather) z.fits

lemma turns (d : j.Early D) : z.u.Turns X C z.r d := by
  obtain ⟨_,l,e,_,_,f,a,h⟩ := d.spread
  let k := z.pull e.drop
  exact (f.turns a (z.f.base_pull _) (r := z.r)
    (k.through.detect (k.long.trans (le_self_add.trans k.enough)) h)).of_larger l

lemma project (d : j.Wide D) : ∃ p, z.u.Good X C z.r d p :=
  (z.turns d.early).project z.through ((add_le_add z.high le_rfl).trans z.enough)

def near : Cloth j (j.lim X) j.pq where
  tie d := (z.project d).choose
  rise d e := (z.project d).choose_spec.inc (z.project e).choose_spec

lemma good (d : j.Wide D) : z.u.Good X C z.r d (z.near.tie d) :=
  (z.project d).choose_spec

lemma pull_near (q : β → α) (d : j.Wide D) :
    ((z.near.tie d).push (X.mate b j.B q)).Same
      (without_expected_type (z.pull q).near.tie (d.pull q)) :=
  ((z.good d).pull (z.f.base_pull q)).same ((z.pull q).good _)

lemma g (d : j.Wide D) :
    (z.r.ww X C d.early).Lift (z.near.tie d.shift) (z.u.g d) :=
  (z.turns d.early).g (z.good d.shift)

lemma read (d : j.Wide D) (h : s ≤ z.time) :
    (z.near.tie d).Lift (j.pmark X C d s) (j.pq.hop (rd ..)) :=
  (z.good d).read z.through ((add_le_add h le_rfl).trans z.enough)

lemma read_lse (d : j.Wide D) (h : s ≤ z.time) (w : j.Wide (j.before D s)) :
    (z.near.tie d).LSE (j.pmark X C d s) (j.pq.hop (rd ..)) :=
  (z.good d).lse z.through ((add_le_add h le_rfl).trans z.enough) (z.turns d.early) w

end Kit

variable (X C j) in
/-- Kit with the extra commutation needed later. -/
structure Case where
  w : Vest j.bump
  f : Flight w.sail
  time : Span b.u
  long : j.eye ≤ time
  L : ℝ≥0
  enough : time + j.H ≤ j.dur L
  feather : f.Feather C w.rig L
  fits : X.Fits (S := S)
  comm : f.base.Comm (j.actQ j.dP) w.dwQ
  bg (a) : f.base.Comm (j.actQ (j.bgP a)) (w.bgQ a)

@[instance_reducible]
def Case.kit (k : Case X C j) : Kit X C j :=
  ⟨_, ⟨k.w.rig, k.w.represented⟩, k.f, k.time, k.long, k.L, k.enough, k.feather, k.fits⟩

lemma Job.Course.cases (p : j.Course C) (fits : X.Fits (S := S)) (h : Slate j.c s.val) :
    ∃ k : Case X C j, s ≤ k.time := by
  obtain ⟨l,hl,e⟩ := (((j.slate_eye p.slate).add h).add j.slate_H).fits j.hc
  have a : Arms C j ⟨l,hl⟩ := p.arms id _
  obtain ⟨w,f,v,c,g⟩ := a
  refine ⟨⟨w,f,j.eye + s,le_self_add,⟨l,hl⟩,e,v,fits,c,g⟩,?_⟩
  exact show s ≤ j.eye + s from le_add_self

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Factor
