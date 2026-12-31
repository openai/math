module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Inspection
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Caravel.Plan

/-!
# Caravel plan at a raw harbor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open Filter LatticeModifications
open scoped _root_.Topology

structure Regatta where
  Y : Type
  y : UFrame Y
  M : Type
  m : UFrame M
  N : Type
  n : UFrame N
  width : M → SpanWidth

abbrev Regatta.Brisk (r : Regatta) := Tendsto (rates r.width) r.m.f (𝓝[>] 0)

namespace Harbor

variable {B : Backdrop} {P Q : WireSys B.N}
    {Ω : Store.{0}} {D : ChartBook Ω} {M : PackOn D B.N.op}
    {σ : SpoolData B.N.op}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}
    [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
    [Reamp.{0}] [QLinear B.N.op]
    (d : Harbor M P.op Q.op σ) (z : g.Shop) (r : Regatta)

/-- Geometric width vessel (the width parameter
is convenient here but underlying gear is constant). -/
@[instance_reducible]
def vessel (w : SpanWidth) : Caravel.Vessel d.s (B.script S P) :=
  let y := (d.vert.actor z).year w
  ⟨y.gear,y.rolesSeed,y.rolesTest,y.regionTest,y.stampAux⟩

abbrev tide := Caravel.tide r.y r.m d.s.U r.n r.y
abbrev east := d.polar (d.tide r).tail

@[instance_reducible]
def plan : Caravel.Plan d.s where
  Y := r.Y
  y := r.y
  M := r.M
  m := r.m
  N := r.N
  n := r.n
  width := r.width
  g := B.script S P
  seed := d.seed
  V := d.vessel z
  home := (d.north.actor z).year ()
  east := ((d.east r).actor z).year ()
  vKey := (d.vert.actor z).buttons
  homeKey := (d.north.actor z).buttons ()
  eastKey := ((d.east r).actor z).buttons ()

abbrev slowW (k : (d.tide r).Slow) := r.width k.2
abbrev lateW (k : (d.tide r).Late) := r.width k.2.1

abbrev topThin := d.ferryEddy (d.tide r).thin (d.slowW r)

abbrev topReplay :=
  d.ferrySpin (d.tide r).replay (d.slowW r) (d.lateW r) (d.tide r).angle

abbrev botDrop := d.ferryDrop (d.tide r).tail (.id r.y)

abbrev botIntern :=
  d.ferryDive (d.tide r).tail (d.tide r).blade (d.lateW r) (·.2)

abbrev blade := d.ferryEddy (d.tide r).blade (d.lateW r)

/-- Ferry shifts, definitionally. No intermediate change of year's tray. -/
@[instance_reducible]
def helm : (d.plan z r).Helm where
  thin := (d.topThin r).cruise.shift z
  replay := (d.topReplay r).cruise.shift z
  drop := (d.botDrop r).cruise.shift z
  intern := (d.botIntern r).cruise.shift z
  blade := (d.blade r).cruise.shift z


omit [Reamp] [QLinear B.N.op] in section

theorem brisk_thin (hb : r.Brisk) : Thin (d.tide r).thin (d.slowW r) :=
  .of_forall fun _ _ ht => hb ht

theorem brisk_wrap :
    d.Wrap (d.tide r).replay (d.slowW r) (d.lateW r) (d.tide r).angle :=
  .of_forall fun i => ⟨(d.tide r).fork i |>.tendsto,
    ((d.tide r).replay.back i).mono fun _ h => congrArg (fun j => (d.slowW r j).val) h⟩

theorem brisk_cold (hb : r.Brisk) :
    Cold (d.tide r).tail (d.tide r).blade (d.lateW r) (·.2) := by
  apply Eventually.of_forall
  intro i
  constructor
  · exact (show Tendsto (rates (d.slowW r)) ((d.tide r).thin.over i).f _ from
      (fun _ ht => hb ht)).comp ((d.tide r).replay.tendsto_after _)
  · exact fun _ ht => ht

end

structure Armed : Prop where
  thin : (d.topThin r).OK
  replay : (d.topReplay r).OK
  blade : (d.blade r).OK
  drop : (d.botDrop r).OK
  intern : (d.botIntern r).OK

variable {d z r}

theorem armed (h : d.Ready) (hb : r.Brisk) : d.Armed r where
  thin := okEddy h (d.brisk_thin _ hb)
  replay := okSpin h (d.brisk_wrap _)
  blade := okEddy h ((d.brisk_cold _ hb).mono fun _ hc => hc.1)
  drop := okDrop h
  intern := okDive h (d.brisk_cold _ hb)

theorem helm_chains [TicketKit] [RankQuotients.{0}]
    (h : d.Register z) (hb : r.Brisk) :
    (d.helm z r).Chains := by
  have ha := armed h.ready hb
  have hy := h.fair .north .vert ha.blade
  have ht : (d.topThin r).Triangle (d.topReplay r) (d.blade r) :=
    eddy_spin h.ready (d.brisk_wrap _)
  have hm : (d.botDrop r).Triangle (d.botIntern r) (d.blade r) :=
    drop_dive h.ready
  exact
    { top := ht.chains (h.fair .north .vert ha.thin) (h.fair .vert .vert ha.replay) hy
      bottom := hm.chains (h.fair .north (.polar _) ha.drop) (h.fair (.polar _) .vert ha.intern) hy }

end Harbor
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
