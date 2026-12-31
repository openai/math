module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Charged.Charge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Powered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Sailing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Song
public import OAI.NumberTheory.Langlands.BlochKato.TP.Palace.Paired

/-!
# Input to MX: injection from copies of the scalar wire

Given a yoke (see `Yoke.Sound`), get independent columns
in the actual solution object, from the tame module of
`B.keys.cloud T 0`. More precisely `Played` specifies how each
column maps to solutions (`Wired`: concerns its actual entries,
here read out by `chord`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX

set_option autoImplicit false

open Studio Gait Palace
open scoped NNReal ENNReal

attribute [local instance] ACloud.real

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Streamer (R : Rates K) : Prop where
  play :
    ∀ {D : Cadre K} {dye : D.Pigment} {W : D.Swivel dye}
      {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
      {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J] {rot : Rotor K p J},
      Powered R → Charged R W ℓ S → Sailing rot ℓ → rot.rate = 1 / 2 →
      ∀ (B : Braid D dye) (T : TanShift D.E) {A : Finset ℕ},
        A.Nonempty → (∀ x ∈ A, D.b x = 1) → (∃ z ∉ A, D.b z = 1) →
        (D.baseline S).Valid → Place.infinite default ∈ S →
        ∀ {d : Type} [Fintype d] (χ : Chime K d) (_ : Song B χ R)
          {H : Type} [Fintype H] (y : H → Bard K d J), Yoke.Sound y χ rot.U →
            Played (B.keys.cloud T 0).tame ((D.baseline S).chord B T (rot.radar R S) A) y

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.MX
