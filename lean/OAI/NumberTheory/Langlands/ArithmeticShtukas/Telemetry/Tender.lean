module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Shore.Cash
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.GoldMint
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Badger.Lantern
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Clear

/-!
# Getting the wage from actual-money credentials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry

set_option autoImplicit false

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup _root_.Filter _root_.Topology
open Supply Emission Mountain Latitude Cache Probe Clearance

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
    {W : Hanger g} {I J : Type} {U : UFrame I} {V : UFrame J}
    {α : Preamble W}

variable {L : Daylight g.setup} {e : Ephemeris α}

lemma Shore.Lit.dawn {s : Shore α L U} (lit : s.Lit e) (d) :
    ∀ᶠ j in (Draw.frame U).f,
      Badger.Dawn (g := g) ((s.hearth.song d).site (s.hearth.ep.T j)).s.q.tag := by
  have ae : ∀ᶠ i in U.f, ∀ k, 0 ≤ s.w.y.visit.k i k :=
    eventually_all.mpr (fun k => (lit.ok.right.primary.visit.tendsto k).eventually
      (eventually_ge_atTop 0))
  filter_upwards [(Draw.after U).tendsto.eventually ae] with j hj
  exact Badger.dawn_tags ((g.d.highFold (s.w.y.visit.k j.1)).turn)
    (fun | .inl _ => le_rfl | .inr k => hj k)


open scoped Flume Shuttles
variable [HaveLocale] [Flume] [Shuttles]
  [∀ R : Wall.Roster, Wall.WTProgram R]
variable [g.ValidBig] [MintLaw] {C : Census} {p : Townhall W.toAgora C}

/-- Marketer for cleared masks. -/
def Tender (e : Ephemeris α) (L : Daylight g.setup) (p : Townhall W.toAgora C) (r : ℝ) : Prop :=
  ∀ {I : Type} {U : UFrame I} (s : Shore α L U), s.Lit e →
    ∀ (A : Set (MGL.AutoSpace g.setup.n F)) (V : Set (Offset g.setup.n F)), V ∈ 𝓝 1 →
    IsCompact (closure A) →
    (∀ Ω : Worth.Mask g.setup, (Ω : Set (Offset g.setup.n F)) ⊆ V → Gold.Clear s.l A Ω) →
    ∀ d, Merchant (α.dial d) (α.rCrew I) U s.i.data (s.bids e d) (g.setup.outlook A V)
      r (s.money p d) (s.money p (!d))


lemma Tender.wage [W.toPalace.Installed]
    {r} (tender : Tender e L p r) (gala : Gig.Gala W.toPalace L)
    (ex : e.Exposed L) : e.Wage p := by
  classical
  choose! V nb clear using fun A hc => Gold.uniform_clear (S := g.setup) (A := A) hc
  refine ⟨r, V, nb, ?_⟩
  intro I U q w i c ok seat
  obtain ⟨t, treat⟩ := ex.sea (q := q) ok (Preamble.lit seat)
  let s : Shore α L U := ⟨gala, q, w, t, i, c⟩
  have lit : s.Lit e := ⟨ok, seat, treat⟩
  exact ⟨s.money p, s.money_native p seat, fun A hc =>
    tender s lit A (V A) (nb A hc) hc (clear A hc s.l)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
