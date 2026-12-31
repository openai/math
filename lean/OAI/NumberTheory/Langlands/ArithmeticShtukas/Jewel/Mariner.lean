module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Isle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Buoy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Sonar

/-! # Desired passage through a Year sample -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications Emission Supply PIT Cuisine Stereo Cache Caravel

open Diagonal

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M] {g : Game M} {o : Isle s}
  {L : Lock (o.yard g)} {m : L.Officers} {h : Shell g L.years L.U m}


namespace Mariner

variable {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ j, UFrame (H j)}
  (π : (W.bind Z).Reindex L.U)

open Buoy

abbrev Table (m : L.Officers) :=
  ∀ j, Recipe (Z j) ((row π j).years.lamp (officer π m j)) M

variable (h) (rs : Table π m)

abbrev bit (j : J) : Shell g (row π j).years (Z j) (officer π m j) :=
  ⟨h.cfg.pull (π.piece j), rs j⟩

abbrev Grown (v : h.h.seed) (j : J) :=
  (bit h π rs j).h.hedgeX.Grown (echoGrain (π.piece j) v.grain)

/-- Literal-unit caméo at a station. -/
abbrev Gem (a : Aglet L.I) (v : h.h.seed) :=
  Luff (h.cart a) v (unitX h.h)

abbrev cameo {a} {v} (l : Gem h a v) : h.Cameo :=
  ⟨_, _, _, l⟩

/-- A station campaign's literal-unit sample comparison. -/
def Passage : Prop :=
  ∀ {u : (L.pier m).Rate} {v : ∀ j, (pier π m j).Rate},
    Floats π u v →
    ∀ {a x} (l : Gem h a x) (gr : ∀ j, Grown h π rs x j)
      (ls : ∀ j, Gem (bit h π rs j) (echoMoon (π.piece j) a) ⟨_, gr j⟩),
    ∀ q P,
    (∀ᶠ j in W.f, (cameo _ (ls j)).Bright (v j) q P) →
    (cameo _ l).Bright u q P

end Mariner

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
