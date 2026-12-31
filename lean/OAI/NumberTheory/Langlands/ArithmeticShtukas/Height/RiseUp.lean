module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Height.Reaches
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clearance.Entrance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Flat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Matinee
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Booked.Confirm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Clears
import OAI.NumberTheory.Langlands.ArithmeticShtukas.YTravel.Sky.Flying
import OAI.NumberTheory.Langlands.WireSys.AttainedSub

/-!
# Installing mixer geometry

Year execution makes solo visits viable; zero lag means that even the
ERA booking has these same flat terrains as in the solo visit. Hence
`flat_claim` applies directly to the voucher.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Height

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig Plaza
open Windrose Regional

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  (W : Hanger g) (D : Daylight g.setup) (R : Wall.Reservoir)

section

variable (m : Windrose.Mixer g W.T.K)
variable (ℓ : lot m.b m.a m.w)
variable (hq : m.v.clear.p ∉ g.S₀)
variable (sd : g.setup.Strong m.v.clear.p)
variable (s : Clearance.Shelf g (W.scope m.v.clear hq))
variable (i : W.Rgov.Pad mainU)

variable (α : (seat W m i).Dancer)

local notation "H" => locate W D m ℓ hq sd s i α

private lemma offset : (box W m hq sd).offset = m.v.r :=
  W.levelVisit_offset _ _ _ ⟨m.v, []⟩ _ _

private lemma kappa : (H).κ = gain m.b := by
  change g.clock.kappa (box W m hq sd).offset
    (g.clock.speed (m.pass.fold m.hue ℓ.sign.left)) = _
  have e : m.pass.fold m.hue = m.w.color := Fare.fold ..
  rw [offset, e]
  change g.clock.kappa _ (g.clock.speed (m.w.color (m.a.box m.b).hub)) = _
  rw [ℓ.center_left]
  exact box_gain ..

private lemma basis : (H).p.CoversPanel (H).F := by
  refine Clearance.painted_basis _ _ ?_
  exact polarized (m.a.box m.b).twin (x := m.w.y) ℓ.extensions.2

private lemma degree : (H).m = g.clock.totalDim / 2 := by
  let a := g.arcRise (W.scope m.v.clear hq)
  have d : (g.arcForm (W.scope m.v.clear hq)).dim = g.clock.totalDim := by
    simpa using a.dim a.base
  have f : (g.arcForm (W.scope m.v.clear hq)).dim = 2 * (H).m := s.salon.flare.dim
  omega

private lemma rainbow (copies : Nonempty m.w.Collimation) :
    Sponge.Rainbow (H).t (H).θ :=
  let c := copies.some
  Sponge.Rainbow.of_equiv c.pair (fun _ => rfl) c.colors

include ℓ in
omit [VelocityKit] [Reamp] in
private lemma sky : ∀ x ∈ m.w.xy.shape, YTravel.Sky g m.v.clear.p (m.w.color x) :=
  fun x hx => YTravel.Sky.of_porch (ℓ.all x hx)

private lemma coveY : Moray.Cove (H).g (H).K (H).t (H).G (H).θ.pair.x :=
  YTravel.cove _ (sky W m ℓ) Finset.subset_union_left ℓ.xslot

private lemma coveX : Moray.Cove (H).g (H).K (H).t (H).F (H).θ.pair.y :=
  YTravel.cove _ (sky W m ℓ) Finset.subset_union_right ℓ.yslot

private lemma harmonious (pre : s.Prepared R) : (H).plans.Harmonious D R :=
  have c := coveY W D m ℓ hq sd s i α
  have hp := s.pantry.rate_pos D (H).K
  { stock := pre.stock
    stamp := c.pins
    belt := c.belt
    colors := fun x hx => ⟨x, hx, rfl⟩
    j_pos := zero_lt_one
    pos := half_pos hp
    lt := half_lt_self hp }

private lemma tier_eq :
    (H).σ = tier m.b m.w m.t.card := by
  let c := m.t.card
  change Cuisine.Tide.Strait.mk _ _ ((c.g : ℝ) * ↑(1 : ℚ)) = _
  rw [Rat.cast_one, mul_one]
  rfl

omit [VelocityKit] [Reamp] in
private lemma level :
    (m.pass.v.hover m.ramp (W.scope m.v.clear hq)).base = fun _ => ground W m hq :=
  Regional.flat (W := W.toPallas) (p := m.pass) hq rfl (fun _ => rfl)

include ℓ in
private lemma viable (v : m.a.Valid m.b) (e : W.Executed) :
    (box W m hq sd).Viable := by
  let p : AbsPlan g W.T.K := ⟨m.v, []⟩
  have fit (x) (hx : x ∈ m.w.xy.shape) : p.Fits (m.w.color x) :=
    ⟨porch_fits (ℓ.all x hx), fun y hy => (List.not_mem_nil hy).elim⟩
  have θ := e.sunny.theta m.v.clear hq
  have on := lot.on ℓ v
  have b := Hanger.Booked.level W m.v.clear hq p _ _ θ List.mem_cons_self on.ok
    on.nonempty fit
  exact b.viable sd θ e.rUp (e.sunny.rOvation _ hq).promo

private lemma room (v : m.a.Valid m.b) (mast : Mast W.Rgov m.v m.w i) :
    RRoom W m.county m.ramp {i.card} i.data ℓ.sign 1 := by
  have on := lot.on ℓ v
  obtain ⟨u, c⟩ := sight_under on mast.1
  exact ⟨on, u, mast.1.works, c, zero_lt_one⟩

end

variable [W.T.ProductLaws]

omit [VelocityKit] [Reamp] in
private lemma attained : W.rsys.Attained := by
  apply (W.T.axis ()).attained
  intro _ p _
  exact W.T.axis_surjective () p

lemma reaches (A : AmberLaw W D) (e : W.Executed) : Reaches W D R := by
  intro m ℓ hq sd s i α H v copies mast pre sparks book voucher punch
  have r := room W m ℓ i v mast
  have w := (A.rvenue r book).toWindow
  have l := level W m hq
  have site : H.Site D R := {
    fair := ⟨w.flat_sky l _, harmonious W D R m ℓ hq sd s i α pre,
      rainbow W D m ℓ hq sd s i α copies, @sparks⟩
    viable := viable W m ℓ hq sd v e
    attained := attained W
    apt := mast.1
    ci := (mast.1.valid.tempo _ (Finset.mem_singleton_self _)).ci }
  have prep : H.Prepared D R := {
    toSite := site
    booked := {
      rank := site.rank
      ci := site.ci
      claim := w.flat_claim sd H.P.ask H.P.sched H.P.offset (offset W m hq sd) l voucher } }
  have band : H.σ = tier m.b m.w m.t.card :=
    tier_eq W D m ℓ hq sd s i α
  rw [← band] at punch
  exact {
    office := ⟨prep, punch⟩
    coveY := coveY W D m ℓ hq sd s i α
    coveX := coveX W D m ℓ hq sd s i α
    basis := basis W D m ℓ hq sd s i α
    kappa := kappa W D m ℓ hq sd s i α
    degree := degree W D m ℓ hq sd s i α }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Height
