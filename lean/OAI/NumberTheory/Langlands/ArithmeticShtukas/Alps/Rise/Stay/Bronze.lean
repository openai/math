module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Prize.Rims
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Maze.Podium
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Chime

/-!
# Bare rights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open _root_.Filter LatticeModifications Supply PIT
open scoped Ac

open Place Wall Lander Mitten
variable [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face}
variable {Flt : Fleet B.rates p}
variable {x : Rise l y I}

namespace Rise.Stay
variable {c : t.DayRights s l y Flt} {d : Deck U} {r : x.Forms t} {H : I → ℝ}

variable [JacketKit]
open Forge
variable [BurstLaw] [WheelLaw] [DialLaw]

theorem bronze (h : x.Stay t f d r)
    {β : (h.bare c H).Ballot}
    (basic : ((h.bare c H).edict β).Basic) (nx : (h.bare c H).Nickel β) :
    Prize ((h.bare c H).edict β) (f.light (dims S)) f.cone := by
  have : ((h.bare c H).edict β).st.U.CI := by
    obtain ⟨t, ht⟩ := h.nonempty
    exact (h.valid.tempo t ht).ci
  refine Prize.bare basic rfl h.face _ (fun w p => ⟨_, ⟨rfl, nx.bright p, nx.stock w⟩, rfl⟩)

end Rise.Stay
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
