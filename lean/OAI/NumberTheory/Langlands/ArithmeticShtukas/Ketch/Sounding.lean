module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Hoist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch.Pay
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate

/-!
# Finishing a trajectory

`Sounding` is a witness that an endpoint charge on the old station
is realized by a specified bare movement to a landing pad and then the
fixed terminal procedure. It also certifies wear along that movement,
tracking concrete tags of pairs in a record-independent helix.

We let `x : Deck` specify a **family** of stations by varying its
records (`x.reload`). For motion data (`Cruise`, `Helix`) the records
only enter the index, so we use the same convention. This permits
the raw actuator to reason yearwise without dependence on the records
chosen for the charge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch

open _root_.CategoryTheory LatticeModifications Supply Emission Rush

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I}

variable {F : Type} [Field F] [NumberField F]
  {g : FieldSetup F} {p : Nat.Primes} {l : g.Scope p} {y : ℕ → g.QuakeShape}
  {s : Script}

abbrev shore (P : Lander.Plate l E s) (V : UFrame J) (W : J → ℝ) :
    Deck E (s.theme (StageIdx J)) (stage V) :=
  ⟨P.actors _, P.views (W ∘ Sigma.fst), fun _ => default⟩

variable {x : Deck E S U}
  {b : U.Branch (stage V)} {W : J → ℝ} [Serre.Available.{0}]
  {σ : Seal.Mode}

structure Sounding (P : Lander.Plate l E s) (k : Helix x b (shore P V W))
    (a : P.film.Tariff (bareDepot K σ))
    (f : Face) (T : J → Terrain l y) (i : S.Pad U)
    (φ : ((x.reload i.data).venue σ f).C.Obj → ℂ) where
  n : (s.theme (StageIdx J)).Records
  apt : (P.film.finalPatch T).Apt f f (i.roll b n)
  tight : ∀ j, n.tray j = ({(i.roll b n).card} : Supply.Deck (stage V)).tray j
  sound : ∀ j, (n j).Sound
  move : ((x.reload i.data).venue σ f).C ⟶ (((shore P V W).reload n).venue σ f).C
  hoist : (k.reload i.data n).Hoist σ f move
  paid : φ = pay V a f T W (i.roll b n) move

/-- Comparison goal for a pair of trajectories. This only asks about
payouts witnessed by the moves and lift certificates in `Sounding`. -/
def TwinPay (P : Lander.Plate l E s)
    (k₀ k₁ : Helix x b (shore P V W))
    (a : P.film.Tariff (bareDepot K σ))
    (f : Face) (T₀ T₁ : J → Terrain l y) (i : S.Pad U) : Prop :=
  ∀ ⦃φ₀ φ₁⦄, Nonempty (Sounding P k₀ a f T₀ i φ₀) →
    Nonempty (Sounding P k₁ a f T₁ i φ₁) → φ₀ = φ₁

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Ketch
