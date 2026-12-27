module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Load
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# Local lattice delivery through the hangar

Through stability on the muted lattice pair and integral frames;
input to the Delivery construction (`PerfectPitch`) with local augmentation.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Subobject
open P3.Vol P3.Paired Rec SharedCat Landing

namespace Stable

variable {C : Type*} [Category C] [Abelian C]
  {X : CochainComplex C ℤ} {L : ∀ i, Subobject (X.X i)}
  {d : Up X.X} (e : ∀ i, X.d i (i+1) = d i)

include e in
lemma isSub_iff : X.IsSub L ↔ Stable d L := by
  constructor
  · exact fun h i => e i ▸ (h i (i+1)).factors
  · intro h
    exact .mkUp (fun i => by rw [e, mapsTo_iff_factors]; exact h i)

lemma isSub_d (h : X.IsSub L) (i : ℤ) :
    h.complex.d i (i+1) = ((isSub_iff e).mp h).restrict i := by
  rw [← cancel_mono (L (i+1)).arrow, restrict_arrow, ← e]
  exact (h i (i+1)).restrict_arrow

end Stable

variable {P : Probe.{0}} [P.Saturated]

variable {p : Nat.Primes} (K : Fleet P p .H)

/-- Integral frame. -/
structure Firm {X Y Z : Strong P} (s : SumFrame X Y Z) : Prop where
  fst : s.fst.mat.Integral
  snd : s.snd.mat.Integral
  inl : s.inl.mat.Integral
  inr : s.inr.mat.Integral

def FirmSlots (X : Slots (Strong P)) : Prop :=
  ∀ i, Firm (X.sum i).fixed

lemma Firm.sober {X Y Z : Strong P} {s : SumFrame X Y Z} (h : Firm s) :
    K.toKeel.Sober s :=
  ⟨K.obeys.integral h.inl, K.obeys.integral h.inr,
    K.obeys.integral h.fst, K.obeys.integral h.snd⟩

namespace FirmSlots

variable {X : Slots (Strong P)} (h : FirmSlots X)
include h

def fitLoad : FitLoad K.rev X where
  lane i := K.wt (X.lane i)
  load i := K.wt (X.term i)
  fst i := ((h i).sober K).fst
  snd i := ((h i).sober K).snd
  inl i := ((h i).sober K).inl
  inr i := ((h i).sober K).inr

lemma term_weight (i : ℤ) :
    K.wt (X.term i) =
      ((X.image K.rev).sum i).subobj (K.wt (X.lane (i-1))) (K.wt (X.lane i)) :=
  ((h i).sober K).wt_eq

end FirmSlots

namespace Hangar

variable {D R X Z S : Slots (Strong P)} {N : Slots (Seed P)}
  (G : Hangar D R X Z S (Seed.raised N))

/-- Integrality conditions for delivery. -/
structure FirmFit : Prop where
  port : FirmSlots D
  aux : FirmSlots Z
  A : ∀ i, (G.A i).inv.mat.Integral
  u : ∀ i, (G.u i).mat.Integral
  v : ∀ i, (G.v i).mat.Integral

variable (b : G.run.AtStart)
  (d : Up X.term) (hd : Square d)

/-- The arithmetic vertical as input to finite theory. -/
@[instance_reducible]
def pre : Pre R where
  D := D
  X := X
  base := G.base
  d := d
  sq := hd
  zero := D.term_zero 0 (b.deep _ (by decide)) (b.deep _ le_rfl)

variable (x : Blocks X.lane) (hx : IsDiff x) (fit : G.run.Fits x)

/-- The reduced pair of seeds. -/
@[instance_reducible]
def after : Pair (Seed P) ℤ :=
  Seed.rootPair (G.run.red x) (G.run.isDiff x S.sum (Seed.raised N).sum hx fit)

/-- Its forgetful image. -/
abbrev net : Pair (Lat P) ℤ :=
  (G.after x hx fit).map (Seed.forget P)

abbrev move :=
  G.run.move x X.sum S.sum (Seed.raised N).sum hx fit

include b in
lemma aux_zero : IsZero (Z.term 0) :=
  Z.term_zero 0 (b.aux _ (by decide)) (b.aux _ le_rfl)

include b in
lemma nonneg (i : ℤ) (hi : i < 0) : IsZero ((Seed.raised N).term i) :=
  b.nonnegRed.zero _ i hi

include b in
lemma attach_zero :
    IsIso (((G.core.image K.rev).seat 0).inl) :=
  SumFrame.isIso_inl _ (K.rev.map_isZero (G.aux_zero b))

variable (e : ∀ i, d i = x.d X.sum i)
include e in
lemma input_eq (i : ℤ) :
    ((G.pre b d hd).cx K).d i (i+1) = mapUp K.rev (x.d X.sum) i := by
  rw [Pre.cx_d]
  exact congrArg K.rev.map (e i)

variable (j : G.FirmFit) (M : K.toKeel.Floor R.term)

def cargo (j : G.FirmFit) (M : K.toKeel.Floor R.term) : G.Cargo K.rev where
  d := j.port.fitLoad K
  f := M
  z := j.aux.fitLoad K
  A i := K.obeys.integral (j.A i)
  u i := K.obeys.integral (j.u i)
  v i := K.obeys.integral (j.v i)

def freight : ∀ i, Subobject (K.rev.obj ((Seed.raised N).term i)) :=
  fun i => ((G.core.image K.rev).seat i).bin.subobj (M i) (K.wt (Z.term i))

section

variable {C : Type*} [Category C] [Abelian C]

private lemma matched {A Y V : C} (s : SumFrame A Y V)
    (J M : Subobject A) (L : Subobject Y) :
    Matched s.inl J M (s.bin.subobj J L) (s.bin.subobj M L) :=
  ⟨inferInstance, (s.bin.pull_inl ..).symm, (s.bin.pull_inl ..).symm, L.push s.inr, rfl, rfl⟩

private lemma subobj_seat {A Y V : Slots C} (L : Layers A Y V)
    (U : ∀ i, Subobject (A.lane i)) (W : ∀ i, Subobject (Y.lane i)) (i : ℤ) :
    (L.seat i).bin.subobj ((A.sum i).subobj (U _) (U _)) ((Y.sum i).subobj (W _) (W _)) =
    (V.sum i).subobj ((L.lane _).bin.subobj (U _) (W _)) ((L.lane _).bin.subobj (U _) (W _)) := by
  change push (L.seat i).inl _ ⊔ push (L.seat i).inr _ = _
  rw [Layers.seat_inl, Layers.seat_inr, Slots.dia, Slots.dia, BinSum.push_map, BinSum.push_map]
  simp only [BinSum.subobj, push_sup]
  exact sup_sup_sup_comm ..

end

include b in
lemma exit_blank (e : M 0 = ⊥) :
    G.freight K M 0 = ⊥ := by
  have z : K.wt (Z.term 0) = ⊥ := K.toKeel.wt_zero (G.aux_zero b)
  rw [freight, z, e, BinSum.subobj_bot]

include j in
lemma exit_matched (U : K.toKeel.Floor R.lane)
    (seam : ∀ i, K.wt ((Seed.raised N).lane i) =
      ((G.core.image K.rev).lane i).bin.subobj (U i) (K.wt (Z.lane i))) (i : ℤ) :
    Matched ((G.core.image K.rev).seat i).inl
      (((R.image K.rev).sum i).subobj (U _) (U _)) (M i)
      ((((Seed.raised N).image K.rev).sum i).subobj
        (K.wt ((Seed.raised N).lane _)) (K.wt ((Seed.raised N).lane _))) (G.freight K M i) := by
  rw [seam (i-1), seam i, ← subobj_seat (G.core.image K.rev) U (fun t => K.wt (Z.lane t)),
    ← j.aux.term_weight]
  exact matched ..

variable (h : ((G.pre b d hd).cx K).IsSub ((G.pre b d hd).lat K M))

include e h in
lemma start_stable :
    Stable (mapUp K.rev (x.d X.sum)) (G.cargo K j M).start :=
  (Stable.isSub_iff (G.input_eq K b d hd x e)).mp h

include e j h in
lemma exit_stable :
    Stable (mapUp K.rev ((G.run.red x).d (Seed.raised N).sum)) (G.freight K M) :=
  (G.cargo K j M).stable (G.start_stable K b d hd x e j M h)

include e j h in
lemma exit_restricts :
    ((G.move x hx fit).map K.rev).Restricts ((G.pre b d hd).lat K M) (G.freight K M) :=
  (G.cargo K j M).restricts hx fit (G.start_stable K b d hd x e j M h)

end Hangar

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph
