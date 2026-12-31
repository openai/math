module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Leg
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Ice
public import OAI.CategoryTheory.Langlands.PiQLinear
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Console

/-!
# Davits for the two horizontal environments

Horizontal: a ranked dress on K itself. Also, a pontoon on
a larger category than K (used at a horizon). Both recipes keep an alternative
lab on exactly those internal wires.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications WireSys
open scoped Ac

variable {K L : Ac.{0}} [Tensor K] [Tensor L] {S : Store.{0}}

section

variable {P : WireSys K} {b : ChartBook S} {M : PackOn b K}
  (h : Couture.RankDress P M)

abbrev stockOf := h.console.w.pull h.m.wire

@[instance_reducible]
def suit : Davit K where
  L := K
  core := TFun.id K
  a := h.armor
  inc := h.expand
  bij := h.expand_bijective
  wire := h.expand
  through := TFun.TIso.idSeq _
  cab _ := roof (stockOf h)
  c _ := Gauge.ofEmb h.fromPort
  good _ := Gauge.good_ofEmb _ (fun _ q => ⟨q,rfl⟩) (fun _ _ => Iff.rfl)

theorem suit_read {X} (p : h.sys.pred X) :
    (suit h).read () (X := X) p = p :=
  (h.armor.port ()).sys.pre_aid (X := h.expand X) p

@[instance_reducible]
def yachtOf : Pontoon K S where
  N := h.m.cat
  w := h.console.w
  sound := h.console.sound
  scales := h.console.scales
  t := h.m.wire
  tight := h.tight

variable [Reamp.{0}] (seed test : S.Region)

/-- Horizontal specialization through an additional passive specialization.
In particular one may take the identity (original horizontal setting). -/
@[instance_reducible]
def tied {Q : WireSys K} (k : Q.Spec P) : Boat Q where
  toDavit := suit h
  seed := seed
  test := test
  special _ := h.special.comp k

theorem tied_signal {Q : WireSys K} (k : Q.Spec P) {X} (p : Q.pred X) :
    ((tied h seed test k).signal ()).sp p = h.amp.base (k.sp p) :=
  suit_read h _

/-- Vanilla horizontal boat; specialization definitional. -/
@[instance_reducible]
def fitted : Boat P where
  toDavit := suit h
  seed := seed
  test := test
  special _ := h.special

theorem fitted_signal {X} (p : P.pred X) :
    ((fitted h seed test).signal ()).sp p = h.amp.base p :=
  suit_read h _

end

namespace Pontoon

variable [QLinear L] (p : Pontoon L S) (z : TFun K L)

@[instance_reducible]
def canoe : Davit K where
  L := L
  core := z
  a := p.armor
  inc := p.t.expand
  bij := p.t.expand_bijective
  wire := z.seq p.t.expand
  through := TI.refl _
  cab _ := p.raft
  c _ := Gauge.ofEmb p.ofPort
  good _ := Gauge.good_ofEmb _ (fun _ q => ⟨q,rfl⟩) (fun _ _ => Iff.rfl)

theorem canoe_read {X} (q : p.raft.sys.pred (z X)) :
    (p.canoe z).read () (X := X) q = q :=
  (p.armor.port ()).sys.pre_aid (X := p.t.expand (z X)) q

end Pontoon

section

open Diagonal

variable [QLinear K] {σ : SpoolData K} {s : Stage σ S}
    {M : Type} {A : UFrame M}
    {P Q : WireSys K} {b : ChartBook S} {L : PackOn b K}
    [Reamp.{0}] {h : Couture.RankDress P L}
    (v : Pier s (yachtOf h) A)
    (seed test : S.Region)
    (k : Q.Spec P)

scoped instance (s : Stage σ S) : QLinear s.D.N :=
  inferInstanceAs (QLinear (s.U.spool fun _ => σ))

/-- The horizon boat. -/
@[instance_reducible]
def snow : Boat Q where
  toDavit := v.up.canoe (yacht s A)
  seed := reef s A seed
  test := reef s A test
  special _ := (v.up.canoe _).written ()
    ((v.outlook.anchor.comp h.amp.base).spec.comp k)

theorem snow_signal {X} (p : Q.pred X) :
    ((snow v seed test k).signal ()).sp p =
    v.outlook.anchor (h.amp.base (k.sp p)) :=
  (v.up.canoe (yacht s A)).read_written () _ p

theorem snow_special {X} (p : Q.pred X) :
    ((snow v seed test k).special ()).sp p =
    v.outlook.anchor (h.amp.base (k.sp p)) :=
  ((v.up.canoe_read _ _).symm.trans (snow_signal v seed test k p))

end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

/-!
# Chamber adapter: lower syntax

We fix the two horizontal dresses, tie, stage and sky, and a
choice of pier at every horizon. These records (not their proofs)
determine all chamber actors and active movement recipes. Here we
package criteria for using them, starting with the actors other than
the cloud and the two land-side movements.

-/



namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open LatticeModifications

open Filter Diagonal
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}}
    {B : ChartBook S} {M : PackOn B K} {P Q : WireSys K} {σ : SpoolData K}

@[instance_reducible]
def radioConsole [Reamp.{0}] (g : Couture.RankDress P M) :
    Console M P (stockOf g) :=
  ⟨g.amp, g.full, g.dances⟩

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]

structure Harbor (M : PackOn B K) (P Q : WireSys K) (σ : SpoolData K) where
  seed : S.Region
  test : S.Region
  g : Couture.RankDress P M
  h : Couture.RankDress Q M
  k : P.Spec Q
  i : Q.Emb P
  s : Stage σ S
  sky : Sky s (stockOf g) (stockOf h)
  pier {L : Type} (A : UFrame L) : Pier s (yachtOf h) A

end

namespace Harbor

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Reamp.{0}]
    [QLinear K] (d : Harbor M P Q σ)

abbrev G := stockOf d.g
abbrev H := stockOf d.h
abbrev t := (radioConsole d.g).tie (radioConsole d.h) d.k d.i
abbrev amp := d.g.amp.base

structure Ready : Prop where
  sky : d.sky.Laws d.t
  tie : d.t.Laws
  built {L : Type} (A : UFrame L) : (d.pier A).Built

omit [Reamp] [QLinear K] in
theorem south_sound : d.G.Sound := (yachtOf d.g).sound_hull

omit [Reamp] [QLinear K] in
theorem north_sound : d.H.Sound := (yachtOf d.h).sound_hull

@[instance_reducible]
def south : Ship S P :=
  ⟨fitted d.g d.seed d.test,id⟩

@[instance_reducible]
def north : Ship S P :=
  ⟨tied d.h d.seed d.test d.k,id⟩

variable {L : Type} (A : UFrame L)

@[instance_reducible]
def polar : Ship S P :=
  ⟨snow (d.pier A) d.seed d.test d.k,reef d.s A⟩

omit [QLinear K] in section

theorem south_signal {X} (p : P.pred X) :
    (d.south.signal ()).sp p = d.amp p :=
  fitted_signal ..

theorem turn {X} (p : P.pred X) :
    d.h.amp.base (d.k.sp p) = d.t.res.sb (d.amp p) :=
  (WireSys.Amplifier.liftSpec_base d.g.full _ _ _).symm

theorem north_signal {X} (p : P.pred X) :
    (d.north.signal ()).sp p = d.t.res.sb (d.amp p) :=
  (tied_signal ..).trans (d.turn p)

end

abbrev entry := (d.pier A).outlook.anchor

theorem polar_signal {X} (p : P.pred X) :
    ((d.polar A).signal ()).sp p = d.entry A (d.t.res.sb (d.amp p)) :=
  (snow_signal ..).trans (congrArg (d.entry A).app (d.turn p))

variable {I : Type} (U : UFrame I)

@[instance_reducible]
def enter : Leg d.north () (d.polar A) (fun _ : I => ()) :=
  ⟨(d.pier A).enter U⟩

@[instance_reducible]
def land (a : I → interval d.s (M := L)) :
    Leg (d.polar A) () d.north (fun _ : I => ()) :=
  ⟨(d.pier A).land U a⟩

theorem enter_line {X} (p : Sb (d.H.F X)) :
    (d.enter A U).Line p (fun _ => d.entry A p) :=
  Pier.enter_line ..

theorem enter_safe (h : d.Ready) :
    (d.enter A U).SelfSafe U where
  fresh := Pier.enter_fresh _ (h.built A)
  signal p := by
    simp_rw [d.polar_signal,d.north_signal]
    exact enter_line ..

omit [Reamp] [QLinear K] in
abbrev Row (L : Type) (X : K) :=
  interval d.s (M := L) → d.H.sys.pred X

def row {X} (p : d.Row L X) : ((d.polar A).lab ()).pred X :=
  (d.pier A).cards.cls p

theorem row_surjective {X} : Function.Surjective (d.row A (X := X)) :=
  (d.pier A).cards.surj

theorem row_constant {X} (p : d.H.sys.pred X) :
    d.row A (fun _ => p) = d.entry A p := rfl

theorem land_line {X} (a) (p : d.Row L X) :
    (d.land A U a).Line (d.row A p) (fun i => p (a i)) :=
  Pier.land_line ..

variable {d A U}

theorem land_safe (h : d.Ready) {a} (ha : Tendsto a U.f (extent d.s A).f) :
    (d.land A U a).SelfSafe U where
  fresh := Pier.land_fresh (h.built A) ha
  signal p := by
    simp_rw [d.polar_signal,d.north_signal]
    exact land_line _ _ _ _ (fun _ => d.t.res.sb (d.amp p))

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
