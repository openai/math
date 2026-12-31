module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Harbormaster
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Inlet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Buoy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.Excursion
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Capsule
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus.Lighthouse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Excursion.ExcursionOps
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Schedule.Briefing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.ReadLag
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Award

/-!
# The static passenger list

Schedule is the very same in a chamber or abroad. Accordingly
passage for its patches already gives the corresponding fare item.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Roster

open LatticeModifications Emission Supply Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {S : Finset Nat.Primes} (p : Roster g)
    {I J : Type} {U : UFrame I} {V : UFrame J}

theorem variegated (s : Stage g.d.N) (U : UFrame I) :
    g.Variegated s U (p.ramp I) :=
  ⟨p.ne, fun a _ => ⟨_, tendsto_const_nhds, (p.short a).range.regular.packets _⟩⟩

theorem eligible {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    (s : Stage g.d.N) (U : UFrame I) {e : Donor K} (he : e.p ∉ S) :
    (Excursion.straight g s I e).Eligible S U (p.ramp I) where
  ok := Excursion.straight_ok he
  nonempty := p.ne
  all a _ := Excursion.straight_color.mpr
    ⟨p.colors a, tendsto_const_nhds,
      (p.short a).range.mono (Lists.half_le_log e.p.property.one_lt)⟩

abbrev schedule : Schedule g.clock :=
  ⟨fun _ => false, p.colors,0,0⟩

variable [Serre.Available.{0}]

theorem goes {L : Ac.{0}} [Tensor L] {A : Theme I} {B : Theme J}
    {x : Years L A} {y : Years L B} {b : U.Branch V} {k : Shift x b y}
    {P : A.Patch} {Q : B.Patch} {q : Fuel}
    (hx : P.Fueled U q (fun _ => p.schedule))
    (hy : Q.Fueled V q (fun _ => p.schedule))
    (pass : ∀ d : Deck U, d.Under p.face → k.cable.Passage b d P Q) :
    k.Goes P Q p.face (fun _ => 1) := by
  have eq : (fun _ : Face => (1 : ℝ)) = (fun f => ∏ _i ∈ f.slots, (1 : ℝ)) := by
    funext f; simp
  rw [eq]
  exact Shift.Goes.of_fuel hx hy (Schedule.Briefing.refl _ b _).quotients pass

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [VelocityKit.{0}]

omit [Serre.Available] in
theorem earth (W : Agora g) (e : Donor W.T.K) (he)
    {s : Stage g.d.N} {Ang : Type} (y : s.Packet) (B : Vice.Book s Ang e.p I)
    (U : UFrame I) :
    ((W.Q e he).film.patch (p.sites (W.Q e he) y B)).Fueled U (W.bg.fuel g.setup)
      (fun _ => p.schedule) :=
  .of_forall fun _ => rfl

variable [Brew] [Blend] [Reamp.{0}]

theorem air (W : Hanger g) (S s) (U : UFrame I) :
    (p.patch (W.G S s)).Fueled U (W.bg.fuel g.setup) (fun _ => p.schedule) :=
  .of_forall fun _ => rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Roster

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}] [VelocityKit.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
    {hs : h.size < g.d.N}
    (c : Cumulus W S h hs)

theorem desk [W.T.SecantLaws] [RankQuotients.{0}] [HasDonors g W.T.K]
    (test : W.LaneTest W.grove)
    (inlet : W.Inlet)
    (cover : g.S₀ ⊆ S) :
    c.Desk where
  inland := by
    intro I J E R x y v w b f p
    apply p.goes (p.air W S (h.next hs) E) (p.air W S (h.next hs) R)
    intro D hD
    have t := Pallas.LaneTest.diagonal (W := W.toPallas) (trees := W.grove)
      test (W.τ (h.next hs)) cover b (W.bg.fuel g.setup) (p.variegated (h.next hs) E) hD
    exact t
  abroad := by
    let := c.can
    intro I J E R x v w b e he ha B leg p hsnd
    apply p.goes (p.air W S (h.next hs) E)
      (p.earth W.toAgora e he (py h hs) B R)
    intro D hD
    have t := Pallas.LaneTest.coast (W := W.toPallas) (trees := W.grove)
      test (W.τ (h.next hs)) cover b (W.bg.fuel g.setup)
      (T := p.sites (W.Q e he) (py h hs) B)
      (hd := he) (hs := ha) (x := p.ramp I)
      (e := Excursion.straight g (h.next hs) I e)
      (k := fun i => (c.dispatch e he ha B).cross (b.over i))
      (Q := (W.Q e he).film.patch (p.sites (W.Q e he) (py h hs) B))
      (inlet.coast (d := e) he ha hsnd (p.eligible _ _ ha)
        (X := fun _ => p.colors) (.of_forall fun _ => rfl)) hD rfl
    exact t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cumulus

/-!
# Era stock closure setup
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
    [Serre.Available.{0}] [Brew] [Blend] [Reamp.{0}]
    [RankQuotients.{0}]
    {g : Config F} {W : Hanger g} {S : Finset Nat.Primes} {h : Stage g.d.N}
    {hs : h.size < g.d.N}
    [W.T.SecantLaws]

namespace Cumulus

theorem audible (c : Cumulus W S h hs) (e : Donor W.T.K) (he ha) : c.Audible e he ha := by
  let := c.can
  intro J R B hs
  exact (W.mic e he S ha).r.tide_valid hs

variable [VelocityKit.{0}] [TicketKit] [HasDonors g W.T.K] [W.Installed] [W.Equipped]

theorem Front.atmos {A : W.T.Atlas} {c : Cumulus W S h hs}
    (front : c.Front A) (cover : g.S₀ ⊆ S)
    (good : ∀ e he ha, (W.rxAudio e he S ha).Good A)
    (pass : c.Desk) :
    c.Atmos where
  covers := cover
  axes := front.axes
  back := front.winter.back
  mass := front.mass
  register := front.register
  daylight := by
    obtain ⟨e, ha,_⟩ := HasDonors.exists g W.T.K 1 S 0
    exact front.daylight (good e (fun he => ha (cover he)) ha)
  scored := front.winter.scored
  prediction := fun e he ha => front.forecast (good e he ha)
  shore := rent_aligned W.toAgora
  key e he := haven_key W.toAgora e he
  sail := pass.sail front.register
  receipt e he ha := pass.receipt (consul front.register (haven_key W.toAgora e he)
    (c.audible e he ha) (front.beacon (good e he ha)))

end Cumulus

variable [VelocityKit.{0}] [TicketKit] [HasDonors g W.T.K] [W.Installed] [W.Equipped]

theorem weatherproof [Diagonal.API] [Stock.StepLaw]
    [W.B.Valid] [W.T.Valid] [SecondCountableTopology W.T.K]
    (test : W.LaneTest W.grove) (inlet : W.Inlet)
    (fold : ∀ S, (W.lock S).CanFold)
    (A : W.T.Atlas) [A.Valid] [A.Unit]
    (good : ∀ S e he ha, (W.rxAudio e he S ha).Good A) :
    Weatherproof W := by
  intro S h hs cover
  let := fold S
  obtain ⟨c, f⟩ := Cumulus.exists_front W S h hs A
  exact ⟨c,(f.atmos cover (good S) (c.desk test inlet cover)).capsule⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest
