module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.DrumLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Pin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Wash
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.VHS.Pact.Float

/-!
# Jubilee award: Wax pledge for a drum

`JubileeLaw` awards a badge on the drum's income,
testing arrows presented by playing leases. Acceptance via
`Shell.Accept` in `Isle`; `Regalia` is the extra setup
(the agreement/crossing uses the pact; vertically we always wear Y
on its native layout, which is why we replace Y in the knapsack).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac
open _root_.CategoryTheory LatticeModifications Emission Supply PIT

namespace Quay

open Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Diagonal.Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s}

structure Award (x : Quay y) (u : x.Fee) (A : x.Test) : Prop where
  valid (w) : (x.pier w).Valid (u w)
  wind (w) : (x.pier w).Wind
  badge : x.Badge u A

theorem Award.washed {x : Quay y} {u : x.Fee} {A : x.Test}
    (h : x.Award u A) (P : K) {B} (z : ∀ w, x.Signal w B)
    (hz : ∀ w, A w (z w).sight) :
    Kerf.Washed fun w => (z w).mark u P :=
  h.badge.washed h.valid h.wind P z hz

end Quay

open ArithmeticIntersections Arith FundamentalCurve GlobalLanglandsGroup
open Supply Latitude Mountain Clearance
open Tempest VHS

section
variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {W : Hanger g} {S : Finset Nat.Primes}
  {h : Stage g.d.N} {hs : h.size < g.d.N}
  {c : Cumulus W S h hs}
  {I : Type} {U : UFrame I}

structure Regalia (d : Drum c) where
  p : Pact W S (h.next hs)
  a : ℚ
  Ω : Worth.Mask g.setup
  k : Knapsack
  ξ : Qty
  r : ℝ
  rX : ℝ

namespace Regalia
variable {d : Drum c} (r : Regalia d)

abbrev pin : Pin c :=
  ⟨⟨d.b, d.ι, r.p.t, r.a, d.ζ, r.ξ, r.rX, r.Ω, d.z, d.zone, r.r, r.k⟩, r.p⟩

abbrev test (i : Node d.G U) : (d.quay i).Test := r.pin.test i

/-- License to mount the diadem. -/
structure Crown : Prop where
  floats : r.p.Floats d.b c.d
  pos : 0 < r.a
  small : r.r < 1 / 8
  sound : (Pin.wear r.k).Sound
  wide : Cache.Open (VHS.strait d.b d.ι r.p.t r.a).left r.ξ

end Regalia

end

class JubileeLaw : Prop where
  award {F : Type} [Field F] [NumberField F] {g : Config F}
      [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
      [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
      {W : Hanger g} {S : Finset Nat.Primes}
      {h : Stage g.d.N} {hs : h.size < g.d.N}
      {c : Cumulus W S h hs}
      {I : Type} {U : UFrame I} {d : Drum c} :
      d.Offer → ∀ {i : Node d.G U}, Stem d.b d.G i → d.Cabinet i →
      ∀ {r : Regalia d}, r.Crown → ∀ f,
      (d.quay i).Award (d.income f i) (r.test i)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
