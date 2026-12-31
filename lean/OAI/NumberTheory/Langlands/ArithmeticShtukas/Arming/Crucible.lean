module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arming.Itinerary
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pot
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BarePlan.BareUse
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Harvest
import OAI.NumberTheory.Langlands.LatticeModifications.SummerMeter

/-!
# Firing a bronze

Arming the contraction argument: access to aperture tasks and their
estimates. The activation is for charges of both donors on both
sides; these are the charges whose difference the contraction argument
is to control.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arming

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Supply Emission Tempest VHS Mountain Sleeve

section

open Cuisine Stereo

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K]
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I} {t : Twin}
  {m : S.Records} {p : x.Buttons} {s : ℕ → ℕ}
  {Z : Type} [GeneralizedBooleanAlgebra Z]

private lemma listed {o : Thermo t} {h : Cache.Perch x U t.fx t.fy m}
    {τ : Mountain.Task Z} {g : Grant Z x U m}
    (pm : o.Permit p s h g τ) (rd : Tide.Ready U p s t m)
    (ac : Tide.Active (o.strait τ.a) m g.recipe) :
    h.Listed p s (o.strait τ.a) g.recipe where
  toReady := rd
  valid := pm.validAt
  sound := pm.ready.sound pm.pos
  live := ac.live
  bountyX := BarePlan.Lasts.bounty ac.kept.left rd.l Finset.subset_union_left
  bountyY := BarePlan.Lasts.bounty ac.kept.right rd.r Finset.subset_union_right

end

open Sweep in
private lemma smaller {M : Type} {X Y : Dial} {gift : Gift M X Y} {bul}
    {house home} {τ y ξ}
    (h : gift.Door bul house τ y ξ) (le : ∀ s, home s ⊆ house s) :
    gift.Door bul home τ y ξ := by
  intro c hc s z b k η ε q a w e
  obtain ⟨g, ok, cost, tiny⟩ := h c hc s z b k η ε q a w e
  exact ⟨g, ok, cost, fun hv => tiny ⟨le s hv.1, hv.2⟩⟩

/-! ### Arming -/

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend]
  [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes}
  {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs}
  {I : Type} {U : UFrame I}
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]

namespace Itinerary

variable (d : Itinerary c U)

abbrev rig : Sweep.Rigging where
  meter := d.P.t.meter d.P.D
  bulletin := d.P.t.bulletin d.P.D

abbrev plaque := d.bronze d.rig

structure Armed : Prop extends d.Standing where
  pot : d.P.Pot c d.b d.B d.C
  pos : 0 < g.clock.totalDim

open _root_.CategoryTheory in
omit [MintLaw] [DG.RoofLaw] in
private lemma home (ι) (f) (w) (s) : (d.plaque ι f).X.home w s ⊆
    (d.P.temp d.b ι).X.wideHome (wideDrawer c plan.X) (fun _ => w) U d.i.data s := by
  let x := (d.plaque ι f).X
  rintro _ ⟨v, post, l, le, rfl⟩
  let z := (x.gen l).obj v
  refine ⟨_, _, WidthRatio.const le, z, ?_, ⟨Iso.refl _⟩⟩
  have ev : v = (v.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
  refine ⟨v.1, post.1, ⟨?_⟩⟩
  exact eqToIso (congrArg (x.gen l).obj ev)

namespace Armed

variable {d} (a : d.Armed) (ι : Bool) (f : ℂ →L[ℝ] ℝ)
include a

lemma rig [Sweep.PinionAPI] : d.rig.OK :=
  ⟨a.pot.ready.ordered.meter a.pos, a.pot.ready.ordered.bulletin a.pos⟩

lemma offers (τ) (priced : (d.plaque ι f).attend τ) : (d.plaque ι f).Offers τ := by
  obtain ⟨bid, -, hall⟩ := a.pot.awards
  have buoy := fun w => (hall ι d.i a.stem w).1.afloat τ priced
  have permit := fun w => Thermo.Permit.of_license (c := VHS.shift c w)
    (buoy w).alpine.toLicense plan_sound.toFits
  exact {
    permit w := by
      have h := permit (fun _ => w)
      exact h
    released w := by
      have h := (buoy (fun _ => w)).right plan plan_sound
      exact h
    listed w := by
      have q := permit (fun _ => w)
      have cur := a.pot.floats.current U .vert (fun _ => w)
      have rd := cur.ready a.stem ι
      have ac := cur.active a.stem ι q.pos
      have h := Arming.listed q rd ac
      exact h
  }

lemma fuel [BurnLaw] : (d.plaque ι f).Fuel := by
  let b := d.plaque ι f
  intro w t
  refine ⟨Mountain.tab g.setup, le_tab _, ?_⟩
  intro δ pos k _
  obtain ⟨bid, good, hall⟩ := a.pot.awards
  obtain ⟨price, B, C⟩ := hall ι d.i a.stem (fun _ => w)
  have harvest : Harvest g.setup d.P.t (b.parcel w) bid (b.feeX w) (b.feeY w) := by
    have h := price.afloat.harvest price.radiant (a.pot.ready.ordered.meter a.pos)
      plan_sound rfl (d.P.t.le_summerGrid_g (S := g.setup) d.P.D) good
      (B (fun _ => d.ν)) (C (fun _ => d.ν)) f
    exact h
  obtain ⟨τ, y, ξ, tick, wants, high, ap, off, er, wind⟩ := harvest t δ pos k
  have h := price.alert plan plan_sound τ y ξ wants
  have door := smaller (home := b.X.home w) h (d.home ι f w)
  exact ⟨τ, y, ξ, {
    tick := tick
    attend := wants.1
    high := high
    aperture := ap
    offset := off
    erosion := er
    door := door
    drift := wind.drift
    toast := wind.toast
  }⟩

end Armed
end Itinerary
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arming
