module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet.Request
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tagged
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Cube

@[expose] public section
noncomputable section

/-!
Packets are stocks with integral-valued lane symbols.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H

open NumberField

variable {F K : Type} [Field F] [NumberField F] [Places F] [Field K] [NumberField K]

/-- Packaging for a stock with finitely many lanes (nonempty). -/
structure Packet (F K : Type) [Field F] [NumberField F] [Places F] [Field K] where
  Lane : Type
  [finite : Finite Lane]
  [nonempty : Nonempty Lane]
  stock : Stock F (Lane → 𝓞 K)

namespace Packet

attribute [instance] finite nonempty

abbrev Coord (K : Type) [Field K] [NumberField K] :=
  Module.Free.ChooseBasisIndex ℤ (𝓞 K)

/-- An integral basis, indexed like mathlib `RingOfIntegers.basis`. -/
abbrev Basis (K : Type) [Field K] [NumberField K] :=
  Module.Basis (Coord K) ℤ (𝓞 K)

variable {L : Type}

/-- A good packet fulfills the cube, sector, and band requests. -/
structure Fits (b : Basis K) (g : K →ₐ[ℚ] F) (r : Request) (X : Stock F (L → 𝓞 K)) : Prop where
  ready : X.Ready r.sector.axis
  free (d) : d ∈ r.sector.dirs → X.entropy d = 0
  cube : ∀ a ∈ X.values, ∀ i, InCube b r.side (a i)
  tagged (i : L) : X.Tagged r.sector.axis g r.stamp.band r.stamp.m (fun a => a i)

/-- Packet values per lane. -/
def val (e : Axis) (X : Stock F (L → 𝓞 K)) : Quote :=
  ⟨X.entropy e.val / Nat.card L, X.height / Nat.card L⟩

/-- Possible quote. -/
def Possible (b : Basis K) (g : K →ₐ[ℚ] F) (r : Request) (q : Quote) : Prop :=
  ∃ p : Packet F K, Fits b g r p.stock ∧ val r.sector.axis p.stock = q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Packet
