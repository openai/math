module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Seats
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Exchange
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Headline

/-!
# Seat epoch URI vows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I : Type} {W : I → WireSys B.N} {U : UFrame I}
variable [GenericKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}

variable (L : Daylight S) (d : Oasis.Dial l a) (ρ : ℝ)
variable (deck : Deck U)
variable (r q : Mission.Run W o l (fun _ => a))
variable (K : Career s U W)
variable (x : ℕ) {D : Face} (b : Bay D)

def VistaYear (V : UFrame I) (t : Terrain l (fun _ => a)) : Prop :=
  Terrain.Climate (r.during V) d.pair.face r.site t ∧ Terrain.Fits d.pair.face t

/-- Complete year-angle ceremonies for a unary face at the dial. -/
def SunPort : Prop :=
  ∀ k : Sticker I, k.Focal (K.m.station U D) → b.Wide k.fare →
    ∀ᶠ i in U.f, ∃ A : Badges,
      let V := deck.epoch.inn i
      let z := fun j => (deck.tray j).badgeZoom
      (∀ᶠ j in V.f, K.word k j = A.withZoom (z j)) ∧
      ∀ G, d.pair.face ⊆ G → ∀ t, VistaYear d r V t →
        (origin d ρ).Dawn x r V G t L b.hub A z


structure Promenade : Prop where
  left : SunPort L d ρ deck r K d.pair.x (level d).left
  right : SunPort L d ρ deck r K d.pair.y (level d).right

variable [VelocityKit.{0}]

def Ballroom : Prop :=
  ∀ᶠ i in U.f, ∃ G, d.pair.face ⊆ G ∧
    ∃ t t', (origin d ρ).Seats r q (deck.epoch.inn i) G t t'

variable [Serre.Available.{0}]

structure Gowns : Prop where
  left (f) : (origin d ρ).Valid f → (origin d ρ).Gown K r q d.pair.x (level d).left f
  right (f) : (origin d ρ).Valid f → (origin d ρ).Gown K r q d.pair.y (level d).right f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
