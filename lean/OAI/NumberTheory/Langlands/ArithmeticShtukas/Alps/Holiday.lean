module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Chorus
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Hearth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Baton

/-!
# Paid sampling criterion under discount
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.CategoryTheory _root_.Filter DG
open LatticeModifications Place Supply PIT Cart
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

section

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}

open Wall Rise
variable {f : Face} {Flt : Fleet B.rates p}
variable {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
variable {R : Roster} {K : Wall.Shape R} {Q : Counter K f}

namespace Maze

variable {w : m.Warranty s l Flt} (M : Maze t w z L Q)

abbrev Floor.flurry (k : Floor z (U.bindConst V)) (e : I → Deck V) (i : I) : Floor z V :=
  ⟨e i,k.cabin,k.H ∘ rowIn J i⟩

/-- The hutch at this height, discounted to base. -/
abbrev sledding (k : Floor z U) (r : k.x.Forms t) (rd : k.x.RawD s r)
    (v : t.Valid) (α : k.x.Reads) :
    Tyrol.Stall Q (center (rd.station v U f k.x.W₀ α)) :=
  ⟨M.hutch k r rd v α, rd.drain v U f k.H k.x.W₀ α⟩

abbrev Snowballs (k : Floor z (U.bindConst V)) (r : k.x.Forms t) (rd : k.x.RawD s r)
    (e : I → Deck V) (v : t.Valid) (α : k.x.Reads) :=
  (M.sledding k r rd v α).Spray U (fun i =>
    M.sledding (k.flurry e i) (k.x.form r (rowIn J i)) (rd.sprig i) v (α.pre (rowIn J i)))
    ((rd.sleigh v U V f k.x.W₀ α).scan f.cone)

end Maze

variable [JacketKit]
variable (μ : Mist l y t) (c : t.DayRights s l y Flt)

structure Holiday : Prop where
  spray {I J : Type} {U : UFrame I} {V : UFrame J} {f : Face}
      {z : Island l y} {Z : Finset ℕ} {σ : Type} {L : Legend l y Z σ}
      {R : Roster} {K : Wall.Shape R} {Q : Counter K f}
      {M : Maze t c.mood z L Q} (pay : M.Finance c.amber.valid)
      (k : Maze.Floor z (U.bindConst V)) {r : k.x.Forms t}
      {e : I → Deck V} (rd : k.x.RawD s r) (α : k.x.Reads) :
    k.Tower μ f r → U.CI →
    (∀ᶠ i in U.f, (k.flurry e i).Tower μ f (k.x.form r (rowIn J i))) →
    M.Snowballs k r rd e c.amber.valid α

end

class HolidayKit : Prop where
  holiday [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
      [GenericKit.{0}] [VelocityKit.{0}] [JacketKit]
      {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {B : Backdrop} [QLinear B.N] {p : Nat.Primes}
      {l : S.Scope p} {y : ℕ → S.QuakeShape}
      {m : Actual B p} {t : Timbral m}
      {g : Foundry B S} {s : g.Shop}
      {Flt : Fleet B.rates p} {μ : Mist l y t} {c : t.DayRights s l y Flt} :
    Snowman c μ → (∀ a, Display.Separable a t.pod) → Holiday μ c

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
