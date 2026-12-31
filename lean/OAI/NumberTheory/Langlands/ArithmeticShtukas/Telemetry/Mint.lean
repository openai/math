module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Ephemeris.Shiny
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Bronze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Quotes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Transmit
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Breeze

/-! # Minting the generic hall payload -/


noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {α : Preamble W}

open Emission Cuisine Tide PIT Supply

section resize
variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I} {S : Theme I}
  {x : Years K S} {m : S.Records} {E : Face}
  {p : x.Buttons} {s : ℕ → ℕ} {b : Bay E}

omit [HaveSun] [GenericKit] [Wires.ExtensionKit] [Brew] [Blend] [VelocityKit] [Reamp]

omit [Serre.Available] in
private lemma prime (h : Primed U p s E m)
    (a : x.Layouts) (v : ∀ᶠ i in U.f, (a i).Valid) :
    Primed (x := x.resize a) U p s E m :=
  ⟨h.age.imp (fun _ g => g.resize a v), h.fluid, h.wide, h.onTokens⟩

private lemma lamp {r : Recipe U (x.lamp m) (Set Unit)}
    (h : ULit b m r) (a : x.Layouts) :
    ULit (x := x.resize a) b m r :=
  ⟨h.live, h.kept, h.wavy⟩
end resize

variable {e : Ephemeris α} [Camera.BronzeLaw] [Bear.TransmitLaw]

public lemma mint
    (ready : ∀ d, Ready mainU (α.G.coupon _) g.dimensions (α.pair d) α.hall.data)
    (lamps : α.Sunny → ∀ d j, 0 < j → ∀ f, (α.origin j).Valid f →
      ULit (α.strait d j).right α.hall.data ((e.hall d j).y f))
    (quotes : e.Quoted) (clear : e.Clear) : e.Shiny := by
  constructor
  intro _ d j pos sun t L ok Ω q collar
  let port := Arch.outlet W.hall _ t
  let p := e.hall d j
  change Camera.Press port _ _ _ _ _ _ p.k q
  have price := (quotes.hall sun d j pos 0).toPriced
  let layouts (A : Galley.Layout W.store) : (α.G.years MainIdx).Layouts := fun _ => A
  have snd := α.strait_sound d pos
  have bay : (α.strait d j).right.Sound :=
    ⟨snd.right,snd.good.right,snd.nonneg⟩
  have rd := ready d
  have : mainU.CI := by unfold mainU; infer_instance
  refine Camera.BronzeLaw.press (o := α.origin j) (rx := p.x) (ry := p.y)
    (fee := α.fee d j) ?_ collar
  refine
    ⟨ok, (fun A v => ⟨_,_,(prime rd.l (layouts A) (.of_forall fun _ => v)).age⟩),
      (fun A v => ⟨_,_,(prime rd.r (layouts A) (.of_forall fun _ => v)).age⟩),
      (rd.onTokens.and rd.split).mono (fun _ h => Graded.soloSlot h.1 h.2),
      snd, price.fee, ?_, (fun _ => price.left), (fun _ => price.right), price.tiles,
      price.tiles', clear.hall sun d j pos, ?_⟩
  · intro w _ c h
    simpa only [zero_mul] using h.mul_const (α.rate d j w)
  · intro f hf
    exact (Bear.TransmitLaw.broadcasts (c := .direct) trivial
      (prime rd.r (layouts L) (.of_forall fun _ => ok)) bay
      (lamp (lamps sun d j pos f hf) (layouts L))).every
