module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Cheer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Endorse
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Winder.Inspector
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.TradeLow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RayLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Trade.AirInspection
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.PromoStationPlate
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.RPromo.RDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.GPromo.GDay

/-!
# Executing the horizontal year

Local stitching to the full street, from passive, actual and
ambient kit. The radiance step delegates the one-slot test to the
actual FaceValue input via both kinds of promotion; this happens
only after Cheers ingress and does not itself feed maturity or
air.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Filter Supply

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

/-- Ground credentials. To be supplied by passive passport. -/
structure Ground : Prop where
  runway : W.Runway
  access : W.Access
  rCharter : W.Rgov.bureau.RCharter
  gCharter {S} : g.S₀ ⊆ S → ∀ s, (W.G S s).bureau.GCharter s
  audit {S} (ss : g.S₀ ⊆ S) (s : Stage g.d.N) :
    ∃ (r : Micron), r.Pullable ∧ ∃ D, (W.traffic S s).winder.Inspected S
      (W.G S s).bureau W.Rgov.bureau r D
  enlarge {S S'} (ss : g.S₀ ⊆ S) (inc : S ⊆ S')
    {s} {I : Type} {U : UFrame I} {x} {D : Deck U} :
    g.Variegated s U x → D.Under x.shape →
    ((W.upgrade S S' s inc).inc U).cable.Passage (.id U) D
      ((W.G S s).gPatch x) ((W.G S' s).gPatch x)

variable {W}

theorem Ground.upgrade (gnd : W.Ground) (σ : W.Seal)
    {S S'} (ss : g.S₀ ⊆ S) (inc : S ⊆ S') (s : Stage g.d.N) :
    (W.upgrade S S' s inc).OK S' (W.traffic S s) (W.traffic S' s) where
  ignited U := (σ.enlarge s inc (.id U)).ignited
  goes U := fun {x} hx => by
    have eq : (fun _ : Face => (1 : ℝ)) = (fun f => ∏ _i ∈ f.slots, (1 : ℝ)) := by
      funext f; simp
    rw [eq]
    exact Emission.Shift.Goes.of_fuel (p := fun _ => 1)
      (W.gFuel U S s x) (W.gFuel U S' s x)
      (Schedule.Briefing.refl _ (.id U) _).quotients
      (fun _ => gnd.enlarge ss inc hx)
  chains _ _ := σ.chain_upgrade ss inc

omit [Reamp] in
lemma theta (W : Hanger g) [ScopeAPI W.T] (d hd) : (W.Q d hd).scope.theta = g.frob d.F :=
  g.scope_theta W.P d hd

variable [ScopeAPI W.T]

omit [Reamp] in
lemma Hearth.standing (h : W.Hearth) (v : Rush.tempo.Valid) (d hd) :
    (W.Q d hd).Standing d (W.bg.fuel g.setup) := by
  obtain ⟨_, -, k⟩ := h d hd
  exact ⟨k.funded rfl v, W.theta d hd⟩

theorem execute [W.T.ProductLaws] [W.Equipped] [W.Installed]
    [HasDonors g W.T.K] [CableKit] [RankQuotients.{0}] [TicketKit] [RayLaw]
    (law : W.street.D.Law) (plus : W.street.D.Plus)
    (v : Rush.tempo.Valid) (gnd : W.Ground)
    (heat : W.Hearth) (value : ∀ d hd, (W.Q d hd).FaceValue g W.street.D) :
    W.Executed := by
  have standing := heat.standing v
  have σ := gnd.runway.endorse
  have grow := σ.grow gnd.access heat
  have rUp := grow.rUp gnd.rCharter
  have rOv := fun d hd => (σ.rPromo d hd gnd.access).ovation (standing d hd) rUp
  refine ⟨grow, σ, standing, value, ?_, gnd.upgrade σ⟩
  refine ⟨W.theta, law, plus, rUp, ?_, rOv, ?_⟩
  · exact fun ok => RayLaw.regular law rUp
      (fun d hd => ⟨_, _, standing d hd, rOv d hd, value d hd⟩) ok
  · intro S ss s
    have gUp := grow.gUp ss (gnd.gCharter ss s)
    have gOv := fun d hd =>
      (σ.gPromo d hd gnd.access ss s).ovation (standing d hd).toFunded gUp
    obtain ⟨_, pull, _, audit⟩ := gnd.audit ss s
    refine ⟨gUp, ?_, (σ.trade ss s).open_of_inspection rUp gUp pull audit,
      fun d hd => gOv d (at_base ss hd), fun d hd => σ.relay ss d (at_base ss hd)⟩
    exact fun U => RayLaw.generic W.T.K S law gUp (fun d hd =>
      have m := at_base ss hd
      ⟨_, _, standing d m, gOv d m, value d m⟩) U

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
