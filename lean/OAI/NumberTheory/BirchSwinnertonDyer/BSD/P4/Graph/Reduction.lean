module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GraphFactor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Haul
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Roll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank

/-!
# Costs for arithmetic graph reduction

We will use frames with

* constant-label estimates (delay at least zero), called `Staff`;
* sometimes, the stronger row-coordinate condition (`Clean`);
* for some slots in delivery, integrality (`Firm`).

`Economy` collects estimates used in the arithmetic fold as well
as the comparison with the analytic fold. It implies the
`Slim` condition on the output of a flight.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Graph

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal
open Depth P3.Vol P3.Paired Rec _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]

local notation "T" => Lat.tameSys P
local notation "fog" => SCat.forget T Regime.H

abbrev Lane (P : Probe.{0}) [P.Saturated] := ℤ → Strong P

variable {X Y Z : Lane P}

/-- Object estimate. -/
abbrev Calm (X : Lane P) :=
  RTame (Lat.tameSys P).integral intParam (fun i => (X i).seq)

/-- Rate estimate, in strong arithmetic. -/
def Rate (a : ℝ) (f : ∀ i, X i ⟶ Y i) : Prop :=
  ChargedLo a (fun i => (fog).map (f i))


lemma Calm.easy (hx : Calm X) : Easy (fun i => (fog).obj (X i)) := hx

namespace Rate

variable {a b : ℝ} {f g : ∀ i, X i ⟶ Y i} {k : ∀ i, Y i ⟶ Z i}

lemma by_rw {l : Label} (h : a ≤ l.a)
    (hf : SRWt T .H intParam (fun _ => l) (fun i => (f i).mat)) :
    Rate a f := ⟨l,h,hf⟩

lemma zero (hx : Calm X) (hy : Calm Y) : Rate a (fun i => (0 : X i ⟶ Y i)) :=
  ChargeAt.zero hx.easy hy.easy

lemma id (hx : Calm X) : Rate 0 (fun i => 𝟙 (X i)) := ChargeAt.id hx.easy

lemma source (h : Rate a f) : Calm X := ChargeAt.source h
lemma target (h : Rate a f) : Calm Y := ChargeAt.target h

lemma weaken (h : Rate a f) (e : b ≤ a) : Rate b f := ChargeAt.weaken h e

lemma congr (h : Rate a f) (e : ∀ i, f i = g i) : Rate a g := funext e ▸ h

lemma neg (h : Rate a f) : Rate a (fun i => -f i) := ChargeAt.neg h

lemma add (h : Rate a f) (h' : Rate a g) : Rate a (fun i => f i + g i) := ChargeAt.add h h'

lemma sub (h : Rate a f) (h' : Rate a g) : Rate a (fun i => f i - g i) := ChargeAt.sub h h'

lemma pre (h : Rate 0 f) (hk : Rate a k) : Rate a (fun i => f i ≫ k i) :=
  ChargeAt.start0 h hk

lemma post (h : Rate a f) (hk : Rate 0 k) : Rate a (fun i => f i ≫ k i) :=
  ChargeAt.then0 h hk

lemma shift (h : Rate a f) : Rate a (fun i => f (i+1)) := ChargeAt.plus h 1

lemma level (hx : Calm X) (hy : Calm Y) (hf : ∀ i, (f i).mat.LevelId) : Rate 0 f :=
  ChargeAt.level hx.easy hy.easy hf

end Rate

structure Staff (s : ∀ i, SumFrame (X i) (Y i) (Z i)) : Prop where
  fst : Rate 0 (fun i => (s i).fst)
  snd : Rate 0 (fun i => (s i).snd)
  inl : Rate 0 (fun i => (s i).inl)
  inr : Rate 0 (fun i => (s i).inr)

namespace Staff

variable {s : ∀ i, SumFrame (X i) (Y i) (Z i)} (h : Staff s)
include h

lemma left : Calm X := h.inl.source
lemma right : Calm Y := h.inr.source
lemma pt : Calm Z := h.fst.source

lemma shift : Staff (fun i => s (i+1)) :=
  ⟨h.fst.shift,h.snd.shift,h.inl.shift,h.inr.shift⟩


lemma swap : Staff (fun i => (s i).swap) := ⟨h.snd,h.fst,h.inr,h.inl⟩

lemma shear {f : ∀ i, Y i ⟶ X i} (p : Rate 0 f) : Staff (fun i => (s i).shear (f i)) where
  fst := h.fst.sub (h.snd.pre p)
  snd := h.snd
  inl := h.inl
  inr := h.inr.add (p.pre h.inl)

variable {A B C : Lane P} {a : ℝ}

lemma lift {f : ∀ i, A i ⟶ X i} {g : ∀ i, A i ⟶ Y i}
    (p : Rate a f) (q : Rate a g) :
    Rate a (fun i => (s i).bin.lift (f i) (g i)) :=
  (p.post h.inl).add (q.post h.inr)

lemma desc {f : ∀ i, X i ⟶ A i} {g : ∀ i, Y i ⟶ A i}
    (p : Rate a f) (q : Rate a g) :
    Rate a (fun i => (s i).bin.desc (f i) (g i)) :=
  (h.fst.pre p).add (h.snd.pre q)

lemma map {t : ∀ i, SumFrame (A i) (B i) (C i)}
    {f : ∀ i, X i ⟶ A i} {g : ∀ i, Y i ⟶ B i} (k : Staff t)
    (p : Rate a f) (q : Rate a g) :
    Rate a (fun i => (s i).bin.map (t i).bin (f i) (g i)) :=
  k.lift (h.desc p (.zero h.right k.left)) (h.desc (.zero h.left k.right) q)

lemma assoc {l : ∀ i, SumFrame (A i) (B i) (X i)}
    {r : ∀ i, SumFrame (B i) (Y i) (C i)} (j : Staff l) (k : Staff r) :
    Staff (fun i => (s i).assoc (l i) (r i)) where
  fst := h.fst.pre j.fst
  snd := k.lift (h.fst.pre j.snd) h.snd
  inl := j.inl.pre h.inl
  inr := k.desc (j.inr.pre h.inl) h.inr

end Staff

/-! ## Row-coordinate legs

These don't automatically have positive delays, but after archimedean
comparison they emit and fold because each row is a projection.
They also let us deduce thinness of the total.
-/

structure Clean {x y z : Strong P} (s : SumFrame x y z) : Prop where
  fst : s.fst.mat.RowCoord
  snd : s.snd.mat.RowCoord
  inl : s.inl.mat.RowCoord
  inr : s.inr.mat.RowCoord

lemma Clean.staff {s : ∀ i, SumFrame (X i) (Y i) (Z i)}
    (h : ∀ i, Clean (s i)) (hx : Calm X) (hy : Calm Y) (hz : Calm Z) : Staff s where
  fst := .level hz hx (fun i => (h i).fst.levelId)
  snd := .level hz hy (fun i => (h i).snd.levelId)
  inl := .level hx hz (fun i => (h i).inl.levelId)
  inr := .level hy hz (fun i => (h i).inr.levelId)

abbrev load (v : Lat P) : ℝ≥0∞ := .ofReal v.dim

abbrev LeanLanes (X : Lane P) := ThinLanes load (fun i => (X i).seq)

namespace Clean

variable {x y z : Strong P}

private abbrev inner (b : ℝ) (x : Strong P) (i : x.seq.ι) : ℝ≥0∞ :=
  if |(x.seq.d i : ℝ)| ≤ b then load (x.seq.obj i) else 0

open Classical in
private def share (b : ℝ) (f : z ⟶ x) (i : z.seq.ι) : ℝ≥0∞ :=
  ∑' j, if f.mat j i = 0 then 0 else inner b z i

private lemma share_or (b : ℝ) (f : z ⟶ x) (i) (g : x ⟶ z) :
    inner b z i ≤ share b f i ∨ (f ≫ g).mat i i = 0 := by
  classical
  by_cases e : ∀ j, f.mat j i = 0
  · right
    change (f.mat.comp g.mat) i i = 0
    simp [Mat.comp_apply, e]
  · left
    push Not at e
    obtain ⟨j,h⟩ := e
    unfold share
    exact le_trans (by rw [_root_.ite_eq_right h]) (ENNReal.le_tsum j)


private lemma share_le (b : ℝ) (f : z ⟶ x) (hf : f.mat.RowCoord) :
    ∑' i, share b f i ≤ radiusRank load x.seq b := by
  unfold share
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rcases hf.cases j with h|⟨i,d,⟨e,_⟩,hh⟩
  · simp [h]
  · rw [tsum_eq_single i (fun i' ne => _root_.ite_eq_left (hh i' ne))]
    unfold inner
    rw [congrArg load e, d]
    split
    · exact zero_le
    · exact le_rfl

lemma radius_le {s : SumFrame x y z} (h : Clean s) (b : ℝ) :
    radiusRank load z.seq b ≤ radiusRank load x.seq b + radiusRank load y.seq b := by
  refine le_trans ?_ (add_le_add (share_le b _ h.fst) (share_le b _ h.snd))
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rcases share_or b s.fst i s.inl with e|e
  · exact e.trans le_self_add
  rcases share_or b s.snd i s.inr with k|k
  · exact k.trans le_add_self
  have g := congrArg (fun m : z ⟶ z => m.mat i i) s.total
  change _ + _ = Mat.id z.seq i i at g
  rw [e,k] at g
  have zero : 𝟙 (z.seq.obj i) = 0 := by simpa using g.symm
  simp [load, ← Lat.rank_id (z.seq.obj i), zero]

end Clean


lemma Clean.lean {s : ∀ i, SumFrame (X i) (Y i) (Z i)}
    (h : ∀ i, Clean (s i)) (hx : LeanLanes X) (hy : LeanLanes Y) : LeanLanes Z :=
  (hx.sum hy).of_le fun i _ _ => (h i).radius_le _ |>.trans (radiusRank_sum ..).ge

/-! ## Stabilizing frames

Use integral binary sums of the objects (they are all integral).
-/

abbrev hard (x : Strong P) : ICat T .H :=
  .of x.seq x.iseq

@[instance_reducible]
def tie (x y : Strong P) : BinSum x y :=
  (RCat.bin (hard x) (hard y)).image (ICat.strong T .H)

lemma tie_clean (x y : Strong P) : Clean (tie x y).fixed :=
  let h := RowFrame.bin (hard x) (hard y)
  ⟨h.fst,h.snd,h.inl,h.inr⟩

lemma tie_calm (hx : Calm X) (hy : Calm Y) : Calm (fun i => (tie (X i) (Y i)).pt) :=
  hx.easy.bin hy.easy


structure Breezy (X : Lane P) : Prop where
  calm : Calm X
  lean : LeanLanes X
  warm (i x) : 0 ≤ (X i).seq.d x

lemma Breezy.tie (hx : Breezy X) (hy : Breezy Y) : Breezy (fun i => (tie (X i) (Y i)).pt) where
  calm := tie_calm hx.calm hy.calm
  lean := Clean.lean (fun _ => tie_clean ..) hx.lean hy.lean
  warm := by
    rintro i ⟨(_|_),x⟩
    · exact hx.warm i x
    · exact hy.warm i x

abbrev harness (X : Lane P) : Slots (Strong P) :=
  ⟨X,fun _ => tie ..⟩

/-! ## Seed slots -/

namespace Seed

variable {M N : ℤ → Seed P}

lemma breezy (hm : Smooth intParam M) (hd : LaneDecay (fun i => load (M i).out)) :
    Breezy (fun i => (M i).under) where
  calm := smooth_iff.mp hm
  lean := (LaneDecay.thin (V := fun i => (M i).out)) hd (fun _ => ENNReal.ofReal_ne_top)
  warm _ _ := le_rfl

lemma sum_load (x y : Seed P) : load (sum x y).out = load x.out + load y.out := by
  have e := Ban.dim_pi (X := fun b => (vals x y b).arch) (fun _ => Lat.finite _)
  rw [Fintype.sum_bool] at e
  have d (z : Seed P) : 0 ≤ z.out.dim := by
    rw [← Lat.rank_id]
    exact Lat.Hom.rank_nonneg _
  exact (congrArg ENNReal.ofReal e).trans (ENNReal.ofReal_add (d x) (d y))

lemma sum_breezy (hm : Breezy (fun i => (M i).under)) (hn : Breezy (fun i => (N i).under)) :
    Breezy (fun i => (sum (M i) (N i)).under) :=
  breezy ((smooth_iff.mpr hm.calm).sum (smooth_iff.mpr hn.calm))
    ((hm.lean.laneDecay.add hn.lean.laneDecay).of_le fun _ => (sum_load ..).le)

abbrev joined (x y : Seed P) : BinSum x.under y.under :=
  (x.bin y).image (plant P)

lemma joined_firm (x y : Seed P) : Firm (joined x y).fixed :=
  let l : Unit → Label := fun _ => .basic
  ⟨(x.smooth.pi y.smooth l true).int (),
   (x.smooth.pi y.smooth l false).int (),
   (x.smooth.iota y.smooth l true).int (),
   (x.smooth.iota y.smooth l false).int ()⟩

lemma joined_staff (hm : Calm (fun i => (M i).under)) (hn : Calm (fun i => (N i).under)) :
    Staff (fun i => (joined (M i) (N i)).fixed) :=
  let p := smooth_iff.mpr hm; let q := smooth_iff.mpr hn
  let l : ℤ → Label := fun _ => .basic
  ⟨.by_rw (l := .basic) le_rfl (p.pi q l true).strong,
   .by_rw (l := .basic) le_rfl (p.pi q l false).strong,
   .by_rw (l := .basic) le_rfl (p.iota q l true).strong,
   .by_rw (l := .basic) le_rfl (p.iota q l false).strong⟩

abbrev bench (M : ℤ → Seed P) : Slots (Seed P) := ⟨M, fun _ => bin ..⟩

lemma bench_firm (M : ℤ → Seed P) : FirmSlots (raised (bench M)) := fun _ => joined_firm ..

end Seed

/-! ## Blocks -/

structure Rated (d : ℝ) (x : Blocks X) : Prop where
  a : Rate d x.a
  b : Rate d x.b
  c : Rate d x.c
  p : Rate d x.p


lemma Calm.shift (hx : Calm X) : Calm (fun i => X (i+1)) :=
  (Rate.id hx).shift.source

lemma Rated.basic (hx : Calm X) : Rated 0 (.basic X) :=
  ⟨.zero hx hx.shift,.zero hx hx.shift.shift,.zero hx hx.shift,.id hx⟩

lemma Rated.of_dev {x : Blocks X} (h : Rated 1 (x - .basic _)) : Rated 0 x := by
  let k := Rated.basic h.p.source
  rw [← sub_add_cancel x (Blocks.basic _)]
  exact ⟨(h.a.weaken zero_le_one).add k.a,(h.b.weaken zero_le_one).add k.b,
    (h.c.weaken zero_le_one).add k.c,(h.p.weaken zero_le_one).add k.p⟩

lemma Rate.out {M N : ℤ → Seed P} (f : ∀ i, M i ⟶ N i) {a : ℝ}
    (h : Rate a (fun i => (Seed.plant P).map (f i))) :
    Lat.Tame intParam (fun i => (Seed.forget P).map (f i)) :=
  let ⟨_,_,g⟩ := h
  Seed.tame g

lemma Seed.slim {M : Slots (Seed P)} {x : Blocks (Seed.raised M).lane} (hx : IsDiff x)
    (hm : LeanLanes (Seed.raised M).lane) (h : Rated 0 x) :
    Slim ((Seed.rootPair x hx).map (Seed.forget P)) where
  controlled := Seed.controlled h.p.source
  decay := hm.laneDecay
  a := Rate.out (Seed.root x).a h.a
  b := Rate.out (Seed.root x).b h.b
  c := Rate.out (Seed.root x).c h.c
  p := Rate.out (Seed.root x).p h.p


/-! ## Flights -/

namespace Flight

variable {S N : Lane P}

/-- The estimates to transport graph elimination through realization.
Further specializations in use: F, Z and N are cores. -/
structure Economy (G : Flight X S N) : Prop where
  port : Breezy G.D
  resi : Breezy G.F
  initial : Breezy X
  aux : Breezy G.Z
  stable : Breezy S
  final : Breezy N
  legs (i) : Clean (G.base i)
  extn (i) : Clean (G.plus i)
  core : Staff G.core
  A : Rate 1 (fun i => (G.A i).hom - 𝟙 _)
  back : Rate 0 (fun i => (G.A i).inv)
  jump (i y x) : ((G.A i).hom - 𝟙 _).mat y x ≠ 0 → (G.D i).seq.d x < (G.D i).seq.d y
  u : Rate 1 G.u
  v : Rate 1 G.v

namespace Economy

variable {G : Flight X S N} (h : G.Economy)
include h

lemma base : Staff G.base := Clean.staff h.legs h.port.calm h.resi.calm h.initial.calm
lemma plus : Staff G.plus := Clean.staff h.extn h.initial.calm h.aux.calm h.stable.calm
lemma both : Staff G.both := h.plus.assoc h.base h.core

lemma back_dev : Rate 1 (fun i => (G.A i).inv - 𝟙 _) :=
  (h.back.pre h.A).neg.congr fun i => by simp

lemma head : Staff G.head :=
  (h.both.swap.shear ((h.u.weaken zero_le_one).post h.core.inr)).swap

lemma echo : Staff G.echo :=
  h.both.shear (h.core.snd.pre (h.v.weaken zero_le_one))

lemma stable_rate {x : Blocks X} (hx : Rated 0 x) : Rated 0 (G.stable x) :=
  let k := Rated.basic h.aux.calm
  ⟨h.plus.map h.plus.shift hx.a k.a,
   h.plus.map h.plus.shift.shift hx.b k.b,
   h.plus.map h.plus.shift hx.c k.c,
   h.plus.map h.plus hx.p k.p⟩

lemma rate_h : Rate 0 (fun i => (G.schur.lane i).h) :=
  h.echo.fst.pre (h.back.pre h.head.inl)

lemma schur_rate {y : Blocks S} (hy : Rated 0 y) : Rated 0 (G.schur.out y) :=
  let r := h.rate_h
  ⟨h.echo.inr.pre ((hy.a.sub (hy.a.pre (r.shift.pre hy.p.shift))).pre h.echo.snd.shift),
   h.echo.inr.pre ((hy.b.sub (hy.a.pre (r.shift.pre hy.c.shift))).pre h.head.snd.shift.shift),
   h.head.inr.pre ((hy.c.sub (hy.p.pre (r.pre hy.c))).pre h.head.snd.shift),
   h.head.inr.pre ((hy.p.sub (hy.p.pre (r.pre hy.p))).pre h.echo.snd)⟩

lemma red_rate {x : Blocks X} (hx : Rated 0 x) : Rated 0 (G.red x) :=
  h.schur_rate (h.stable_rate hx)

end Economy
end Flight


/-! ## Reading integrality -/

lemma x_int (x : Strong P) : ((fog).obj x).Integral := x.iseq.int ()

lemma firm_iff {x y z : Strong P} (s : SumFrame x y z) :
    Firm s ↔ IntFrame (s.image fog) :=
  ⟨fun h => ⟨x_int _,x_int _,x_int _,h.fst,h.snd,h.inl,h.inr⟩,
   fun h => ⟨h.fst,h.snd,h.inl,h.inr⟩⟩

lemma firmSlots_iff (A : Slots (Strong P)) :
    FirmSlots A ↔ IntSlots (A.image fog) :=
  ⟨fun h => ⟨fun i => (firm_iff _).mp (h i)⟩,
   fun h i => (firm_iff _).mpr (h.sum i)⟩

end BSD.P4.Graph

/-!
# Arithmetic reduction

Input: `Pre` with `Ready`, the residue slots being seeds, and a
`Sleeve`, choosing seed models to get the right reference lattices.
Output: `Reduction`. In particular `Reduction.net` is slim.
-/

namespace BSD.P4.Graph

open _root_.CategoryTheory CategoryTheory Limits
open Depth P3.Vol P3.Paired Rec _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {P : Probe.{0}} [P.Saturated]

namespace Pre

variable {R : Slots (Strong P)} (a : Pre R)

def x : Blocks a.X.lane := .ofD _ a.d

lemma isDiff : IsDiff a.x := Blocks.isDiff_ofD _ _ a.sq

lemma d_eq (i : ℤ) : a.d i = a.x.d a.X.sum i := (Blocks.d_ofD ..).symm

def drift (i : ℤ) : a.D.lane i ⟶ a.D.lane i :=
  (a.base.lane i).inl ≫ a.x.p i ≫ (a.base.lane i).fst - 𝟙 _

structure Ready : Prop where
  deep (i) : i ≤ 0 → IsZero (a.D.lane i)
  low : Nonneg R.lane
  firm : FirmSlots a.D
  port : Breezy a.D.lane
  seed : Breezy R.lane
  warm (i x) : 0 ≤ (a.X.lane i).seq.d x
  legs (i) : Clean (a.base.lane i)
  dev : Rated 1 (a.x - .basic _)
  int (i) : (a.drift i).mat.Integral


namespace Ready

variable {a} (h : a.Ready)
include h

lemma initial : Breezy a.X.lane :=
  ⟨h.dev.p.source,Clean.lean h.legs h.port.lean h.seed.lean,h.warm⟩

lemma base : Staff a.base.lane :=
  Clean.staff h.legs h.port.calm h.seed.calm h.initial.calm

lemma rate : Rate 1 a.drift :=
  (h.base.inl.pre (h.dev.p.post h.base.fst)).congr fun i => by
    change _ ≫ (a.x.p i - 𝟙 _) ≫ _ = _
    simp [drift]

end Ready
end Pre

variable {R : Slots (Seed P)}

/-- Data of a graph stabilization over the pre-complex. -/
structure Kit (a : Pre (Seed.raised R)) where
  Z : Slots (Seed P)
  S : Slots (Strong P)
  N : Slots (Seed P)
  plus : Layers a.X (Seed.raised Z) S
  core : Layers (Seed.raised R) (Seed.raised Z) (Seed.raised N)
  A : ∀ i, a.D.lane i ≅ a.D.lane i
  u : ∀ i, a.D.lane i ⟶ (Seed.raised Z).lane i
  v : ∀ i, (Seed.raised Z).lane i ⟶ a.D.lane i

variable {a : Pre (Seed.raised R)}

@[instance_reducible]
def Kit.hangar (k : Kit a) :
    Hangar a.D (Seed.raised R) a.X (Seed.raised k.Z) k.S (Seed.raised k.N) :=
  ⟨a.base,k.plus,k.core,k.A,k.u,k.v⟩


open Landing

/-- The residue model to use for the reduced lanes: representatives of
the same depth-zero objects via isomorphisms at rate zero. Their actual
lattices will become the references for the delivery price. -/
structure Sleeve (R : Slots (Seed P)) where
  lane : ℤ → Seed P
  iso : ∀ i, (lane i).under ≅ (Seed.raised R).lane i
  rate : Rate 0 (fun i => (iso i).hom)
  back : Rate 0 (fun i => (iso i).inv)

namespace Sleeve

variable (s : Sleeve R)

/-- Change representative of the left summand. -/
def shift {x y z a : Strong P} (r : x ≅ a) (t : SumFrame x y z) : SumFrame a y z where
  fst := t.fst ≫ r.hom
  snd := t.snd
  inl := r.inv ≫ t.inl
  inr := t.inr
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := t.inr_snd
  total := by simp

lemma shift_staff {Y Z : Lane P} {t : ∀ i, SumFrame (s.lane i).under (Y i) (Z i)}
    (h : Staff t) :
    Staff (fun i => shift (s.iso i) (t i)) :=
  ⟨h.fst.pre s.rate, h.snd, s.back.pre h.inl, h.inr⟩

lemma breezy (h : Breezy (Seed.raised R).lane) :
    Breezy (fun i => (s.lane i).under) :=
  Seed.breezy (Seed.smooth_iff.mpr s.rate.source) <|
    h.lean.laneDecay.of_le fun i =>
      let e := s.iso i
      let l : s.lane i ≅ R.lane i := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
      (congrArg _ (Ban.dim_iso ((Seed.forget P ⋙ Lat.archFunctor P).mapIso l))).le

variable {p : Nat.Primes} (K : Fleet P p .H)

/-- Reference lane lattice. -/
def ref : K.toKeel.Floor (Seed.raised R).lane :=
  fun i => (K.wt (s.lane i).under).push (K.rev.map (s.iso i).hom)

/-- Reference slot lattice. -/
def thread : K.toKeel.Floor (Seed.raised R).term :=
  fun i => (((Seed.raised R).image K.rev).sum i).subobj (s.ref K (i-1)) (s.ref K i)

lemma seam (i : ℤ) {y z : Strong P} {t : SumFrame (s.lane i).under y z} (h : Firm t) :
    K.wt z = ((shift (s.iso i) t).image K.rev).bin.subobj (s.ref K i) (K.wt y) := by
  refine (h.sober K).wt_eq.trans ?_
  change _ = (s.ref K i).push (K.rev.map ((s.iso i).inv ≫ t.inl)) ⊔ _
  rw [ref, ← Subobject.push_comp, ← K.rev.map_comp, Iso.hom_inv_id_assoc]
  rfl

end Sleeve

structure Reduction (a : Pre (Seed.raised R)) (s : Sleeve R) extends Kit a where
  ready : a.Ready
  fit : toKit.hangar.run.Fits a.x
  start : toKit.hangar.run.AtStart
  economy : toKit.hangar.run.Economy
  firm : toKit.hangar.FirmFit
  seam : ∀ {p} (K : Fleet P p .H) (i),
    K.wt ((Seed.raised N).lane i) =
      ((core.image K.rev).lane i).bin.subobj (s.ref K i) (K.wt ((Seed.raised Z).lane i))

namespace Reduction

variable {s : Sleeve R} (k : Reduction a s)

abbrev flight := k.hangar.run
abbrev move := k.hangar.move _ a.isDiff k.fit
abbrev after := k.hangar.after _ a.isDiff k.fit
abbrev net := k.hangar.net _ a.isDiff k.fit

theorem slim : Slim k.net :=
  Seed.slim _ k.economy.final.lean (k.economy.red_rate k.ready.dev.of_dev)

end Reduction

/-! ## Existence -/

namespace Rudder

variable (r : Rudder (P := P))


abbrev D (i : ℤ) : Strong P := SCat.of (r.X i) (r.rw.bound i).source

abbrev bud (i) := Seed.ofControlled (r.Z i) (r.z_ctrl.single i)

lemma bud_breezy (hx : LeanLanes r.D) : Breezy (fun i => (r.bud i).under) :=
  Seed.breezy (Seed.smooth_iff.mpr r.ease) (r.thin hx)

lemma bud_zero (i) (hx : IsZero (r.D i)) : IsZero (r.bud i).under := by
  rw [IsZero.iff_id_eq_zero] at hx ⊢
  have := r.vacant i (congrArg MatSystem.Hom.mat hx)
  apply MatSystem.hom_ext
  apply Mat.ext
  intro _ _
  exact this.eq_of_src ..

def disturbance (i) : r.D i ⟶ r.D i := ⟨_, (r.rw.strong.bound i).isSRMap⟩

def climb (i) : r.D i ⟶ r.D i := ⟨_, (r.tilt_cost.strong.bound i).isSRMap⟩

def pivot (i) : r.D i ≅ r.D i :=
  MatSystem.geomIso (r.climb i) (r.raises i) (r.level_back.strong.bound i).isSRMap

lemma A_dev (i) : (r.pivot i).hom - 𝟙 _ = -r.climb i := by
  change 𝟙 _ - _ - _ = _
  abel

lemma A_rate : Rate 1 (fun i => (r.pivot i).hom - 𝟙 _) := by
  simp_rw [A_dev]
  exact Rate.neg (Rate.by_rw r.delay r.tilt_cost.strong)


lemma A_back : Rate 0 (fun i => (r.pivot i).inv) :=
  Rate.by_rw (l := .basic) le_rfl r.level_back.strong

lemma jump (i y x) (h : ((r.pivot i).hom - 𝟙 _).mat y x ≠ 0) :
    (r.X i).d x < (r.X i).d y := by
  rw [A_dev] at h
  have hh := r.tilt_jump (i := i) (y := y) (x := x) (fun e => h (neg_eq_zero.mpr e))
  have := r.warm i x
  omega

def U (i) : r.D i ⟶ (r.bud i).under := ⟨_, (r.u_rw.strong.bound i).isSRMap⟩

def V (i) : (r.bud i).under ⟶ r.D i := ⟨_, (r.v_rw.strong.bound i).isSRMap⟩

lemma separate (i) :
    r.disturbance i + 𝟙 _ = (r.pivot i).hom + r.U i ≫ r.V i := by
  have h : r.U i ≫ r.V i = r.disturbance i + r.climb i := MatSystem.hom_ext (r.factor i)
  rw [h]
  change _ = (𝟙 _ - r.climb i) + _
  abel

end Rudder

namespace Pre.Ready

variable (h : a.Ready) (s : Sleeve R)

@[instance_reducible]
def rudder : Rudder (P := P) where
  X i := (a.D.lane i).seq
  f i := (a.drift i).mat
  l := h.rate.choose
  delay := h.rate.choose_spec.1
  rw := h.rate.choose_spec.2.toRWt.integral h.port.calm.int h.port.calm.int h.int
  warm := h.port.warm

@[instance_reducible]
def kit : Kit a where
  Z := Seed.bench h.rudder.bud
  S := harness (fun i => (tie (a.X.lane i) (h.rudder.bud i).under).pt)
  N := Seed.bench (fun i => Seed.sum (s.lane i) (h.rudder.bud i))
  plus := ⟨fun _ => (tie ..).fixed⟩
  core := ⟨fun i => Sleeve.shift (s.iso i) (Seed.joined ..).fixed⟩
  A := h.rudder.pivot
  u := h.rudder.U
  v := h.rudder.V

lemma fit : (h.kit s).hangar.run.Fits a.x := fun i =>
  (sub_add_cancel _ _).symm.trans (h.rudder.separate i)

lemma start : (h.kit s).hangar.run.AtStart :=
  ⟨h.deep,fun i e => h.rudder.bud_zero _ (h.deep i e),h.low⟩


lemma breezy : Breezy (fun i => (h.rudder.bud i).under) :=
  h.rudder.bud_breezy h.port.lean

lemma economy : (h.kit s).hangar.run.Economy where
  port := h.port
  resi := h.seed
  initial := h.initial
  aux := h.breezy
  stable := h.initial.tie h.breezy
  final := Seed.sum_breezy (s.breezy h.seed) h.breezy
  legs := h.legs
  extn _ := tie_clean ..
  core := s.shift_staff (Seed.joined_staff s.rate.source h.breezy.calm)
  A := h.rudder.A_rate
  back := h.rudder.A_back
  jump := h.rudder.jump
  u := .by_rw (l := .single 1 1 one_pos) le_rfl h.rudder.u_rw.strong
  v := .by_rw (l := .single 1 1 one_pos) le_rfl h.rudder.v_rw.strong

lemma firmFit : (h.kit s).hangar.FirmFit where
  port := h.firm
  aux := Seed.bench_firm _
  A := h.rudder.level_back.int
  u := h.rudder.u_rw.int
  v := h.rudder.v_rw.int

@[instance_reducible]
def reduction : Reduction a s :=
  ⟨h.kit s,h,h.fit s,h.start s,h.economy s,h.firmFit s,
    fun K i => s.seam K i (Seed.joined_firm ..)⟩

end Pre.Ready

/-! ## Weak checks on slots -/

local notation "fog" => SCat.forget (Lat.tameSys P) Regime.H

lemma rate_of_dev {M : Slots (Strong P)} {x : Blocks M.lane} {a : ℝ}
    (k : EasySlots (M.image fog))
    (h : ChargedLo a (fun i => (fog).map (x.d M.sum i))) : Rated a x := by
  let X := M.image fog
  let d : ∀ i, X.term i ⟶ X.term (i+1) := fun i => (fog).map (x.d M.sum i)
  have e : x.map fog = Blocks.ofD X.sum d := by
    simpa only [Blocks.ofD_d] using! Blocks.map_ofD M.sum (fog) (x.d M.sum)
  constructor
  · change ChargedLo a (x.map fog).a
    rw [e]
    exact k.echo.start0 ((h.plus 1).then0 (k.πecho.plus 1))
  · change ChargedLo a (x.map fog).b
    rw [e]
    exact k.echo.start0 ((h.plus 1).then0 ((k.snd.plus 1).plus 1))
  · change ChargedLo a (x.map fog).c
    rw [e]
    exact k.inr.start0 (h.then0 (k.snd.plus 1))
  · change ChargedLo a (x.map fog).p
    rw [e]
    exact k.inr.start0 (h.then0 k.πecho)


namespace Pre

variable {F : Slots (Strong P)} (b : Pre F)

abbrev fx := b.X.image fog
abbrev fd (i) := (fog).map (b.d i)
abbrev fb := b.base.image fog

lemma rate_dev (k : EasySlots b.fx)
    (h : ChargedLo 1 (fun i => b.fd i - b.fx.d0 i)) : Rated 1 (b.x - .basic _) :=
  rate_of_dev k (h.congr fun i => by
    rw [Blocks.sub_d, ← b.d_eq, Functor.map_sub]
    exact congrArg (b.fd i - ·) (b.X.map_d0 (fog) i).symm)

lemma probe_p {C : Type*} [Category C] [Preadditive C] {D R X : Slots C}
    (L : Layers D R X) (d : ∀ i, X.term i ⟶ X.term (i+1)) (i) :
    (L.lane i).inl ≫ (Blocks.ofD X.sum d).p i ≫ (L.lane i).fst =
      (D.sum i).inr ≫ ((L.seat i).inl ≫ d i ≫ (L.seat (i+1)).fst) ≫ πecho D.sum i := by
  rw [Blocks.ofD_p, Layers.seat_inl, Layers.seat_fst, Slots.dia, Slots.dia]
  simp only [Category.assoc, map_πecho, BinSum.inr_map_assoc]


lemma drift_int (k : IntSlots (b.D.image fog)) (i)
    (h : Whole ((b.fb.seat i).inl ≫ b.fd i ≫ (b.fb.seat (i+1)).fst)) :
    (b.drift i).mat.Integral := by
  have w : Whole ((b.fb.lane i).inl ≫ (b.x.map fog).p i ≫ (b.fb.lane i).fst) := by
    have e : b.x.map fog = Blocks.ofD b.fx.sum b.fd := Blocks.map_ofD b.X.sum (fog) _
    rw [e, probe_p]
    have f : Whole (πecho (b.D.image fog).sum i) :=
      (k.fst _).comp (.cast (k.lane _) _)
    exact (k.inr _).comp (h.comp f)
  exact (w.sub (.id (k.lane i))).integral

end Pre
end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
