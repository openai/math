module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Console
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Ray
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling
public import OAI.NumberTheory.Langlands.Opp

/-!
# Literal lag rays

For any sampling on a tower lock, these are the low readings.
Orientation: the input pack `M` and low lantern are AJ,
the stage, ray and output clouds are V (opposite).
A passive cut reads directly through the recording, then is carried
into low. Read an arbitrary active cut using a choice of angle-independent
exposure.

`Sky.FFV` says that in the prescribed order of angles and stations
there is an embedding given by these readings.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve ArithmeticIntersections

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {B : Base} [B.R.NeutralTensor]

/-- Spool weight for the stage. -/
def UnitWeight (σ : SpoolData B.R.N.op) : Prop :=
  ∀ X, σ.mass X = len B.R.N X.unop

variable {σ : SpoolData B.R.N.op} {T : Tower B} [T.ProductLaws] [Evaluators T.K]
  {L : T.Lock} {S : Store.{0}} {Book : ChartBook S} {M : PackOn Book B.R.N}
  {J : Type} [Finite J]
  {G H : Stock B.R.N.op S}
  (g : Console M.op (L.prod (Option J)).op G)

namespace Sampling

open CategoryTheory.Langlands

variable {I : Type} {U : UFrame I} (s : Sampling L M J U)

/-- Target at one lag point. -/
abbrev room (i : I) : Cloud :=
  (s.lamp i).raw.op.scale (s.Q i) (s.pos i)

/-- Wires at one lag point. -/
abbrev route (i : I) : TFun B.R.N.op (s.room i).N :=
  (s.lamp i).F.op

theorem route_rank (i : I) (X : B.R.N.op) :
    (s.room i).W.rank (s.route i X) = len B.R.N X.unop := by
  calc
    _ = ((s.lamp i).raw.R.port zero_lt_one).rank ((s.lamp i).F X.unop) :=
        ((s.lamp i).raw.R.port_rank zero_lt_one ((s.lamp i).F X.unop)).symm
    _ = (Low.port s.song.V zero_lt_one).rank X.unop := by
      have h := ((s.lamp i).amp zero_lt_one).base.mass_eq X.unop
      rw [Porthole.mass_eq, Porthole.mass_eq] at h
      exact h.symm
    _ = Low.rank s.song.V X.unop := Low.port_rank ..
    _ = len (FG _) (gen _ (s.song.V X.unop)) := (len_gen _).symm
    _ = (s.song.V.seq (genT _)).wireSys.mass X.unop := ((len _).sb_top _).symm
    _ = L.unary.mass X.unop := (s.song.r.still.mass_eq _).symm
    _ = (L.prod Bool).mass X.unop := (L.axis false).mass_eq _
    _ = (T.prod Bool).mass X.unop := (L.prodSub Bool).incl.mass_eq _
    _ = _ := Tower.ProductLaws.mass ..

/-- AJ generic realization from the recording and solo. -/
def pickup (i : I) {X} (p : (L.prod (Option J)).pred X) :
    Sb (gen _ (s.song.V X)) :=
  s.song.r.duo.rep ((s.solo (s.index i)).sp p) (s.z i)

/-- Read at width d in passive AJ. -/
def read (i : I) (d : ℝ) {X} (p : (L.prod (Option J)).pred X) :
    Sb (win (s.Q i * d) (s.song.V X)) :=
  genRed _ (s.pickup i p)

/-- Bare reading through lag. -/
def vbare (i : I) {d} (hd : 0 < d) {X : B.R.N.op}
    (p : (L.prod (Option J)).op.pred X) :
    Sb ((s.room i).W.eval d (s.route i X)) :=
  ((s.lamp i).bare (mul_pos (s.pos i) hd)
    (s.read i d (((L.prod (Option J)).toOp X.unop).symm p))).op

/-- Amplified reading using one presentation. -/
def vchart (i : I) {d} (hd : 0 < d) {X : B.R.N.op} (c)
    (p : (L.prod (Option J)).op.pred (M.op.bat c ⊗ₒ X)) :
    Sb ((s.room i).W.eval d (s.route i X)) :=
  let q := ((L.prod (Option J)).toOp (M.bat c ⊗ₒ X.unop)).symm p
  let a : Sb ((s.lamp i).raw.W.eval (s.Q i * d) ((s.lamp i).F X.unop)) :=
    ((s.lamp i).amp (mul_pos (s.pos i) hd)).close c (s.read i d q)
  a.op

variable (wt : UnitWeight σ)

/-- Ray: proposed pointwise readings, using fixed presentations for active. -/
@[instance_reducible] def ray (s : Sampling L M J U)
    (g : Console M.op (L.prod (Option J)).op G)
    (wt : UnitWeight σ) (i : I) : Ray σ G where
  B := s.room i
  F := s.route i
  rank X := (s.route_rank i X).trans (wt X).symm
  region := (s.lamp i).hop.region
  move := (s.lamp i).hop.move
  live d _ p := if hd : 0 < d then g.expose (s.vbare i hd) (s.vchart i hd) p else ⊥

theorem live_base (i : I) {d} (hd : 0 < d) {X}
    (p : (L.prod (Option J)).op.pred X) :
    (s.ray g wt i).live d (g.amp.base p) = s.vbare i hd p :=
  (dite_eq_left hd).trans (g.expose_base ..)

end Sampling

variable {s : Stage σ S}

/-- Schedule of sampling after angles. -/
@[instance_reducible] def Stage.fogLight (s : Stage σ S)
    (g : Console M.op (L.prod (Option J)).op G) (wt : UnitWeight σ)
    {I : s.I → Type} {U : ∀ i, UFrame (I i)}
    (z : ∀ i, Sampling L M J (U i)) :
    Light s G (s.U.bind U) where
  here i := i.1
  tends := (s.U.bindFst U).tendsto
  ray i := (z i.1).ray g wt i.2

variable [Serre.Available.{0}] [Brew]

/-- Low FFV specialization. -/
def Sky.FFV (k : Sky s G H) (g : Console M.op (L.prod (Option J)).op G)
    (wt : UnitWeight σ) (A : T.Atlas) (x : Option J) (y : J) : Prop :=
  ∀ {I : s.I → Type} {U : ∀ i, UFrame (I i)}
    (z : ∀ i, Sampling L M J (U i)),
    (∀ i, (z i).Good A x y) →
    ∃ e, k.Read (s.fogLight g wt z) e

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
