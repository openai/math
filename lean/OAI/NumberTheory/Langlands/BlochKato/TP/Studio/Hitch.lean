module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderPalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LongBlocks
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Chop

/-!
# Wind probe attachment API

The hypotheses here must later be discharged by a geometry implementation.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open HB (cubeFee natScale invScale)

variable {I : Batch}

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A chopped pin payment, with a consistent spoke prime and legal frequency on each row. -/
def Ratchet (π : I.Blocks) (S : Finset (Place ℚ)) (E F : HS I K) (Q a : HP I K) : Prop :=
  Chop π Q a ∧ ∃ q j h, Tick S q ∧ Follows E F q j ∧ 0 ≤ h ∧ a = HP.tagPrime q h

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- Guard by premium plus a ratchet payment. -/
def Hitch (π : I.Blocks) (S : Finset (Place ℚ)) (p : Panel K)
    (x y : ℕ) (E F : HS I K) (b : HD I K) : Prop :=
  E.Apart F ∧ ∃ Q a, Ratchet π S E F Q a ∧
    ∀ {R : Type} [Ring R] {G : Fabric R (HD I K)}, p.Use G →
      G.Guard {seam x y E, seam x y F} (b + mark x Q)

variable (K) in
class HitchAPI : Prop where
  pencil {I : Batch} {π : I.Blocks} {S : Finset (Place ℚ)} {p : Panel K}
      {x y : ℕ} {E F : HS I K} {b : HB I} :
    Pencil π p.P E → Pencil π p.P F →
    x ≠ y → (∀ v, Place.infinite v ∈ S) → LongBlocks π →
    cubeFee ^ 2 * natScale ^ 3 ≤ b →
    Hitch π S p x y E (turn F) (mark y (HP.stamp S b))
  noise {I : Batch} {π : I.Blocks} {S : Finset (Place ℚ)} {p : Panel K}
      {x y : ℕ} {E F : HS I K} {b : HB I} :
    Noise E → Trial p.P F →
    x ≠ y → (∀ v, Place.infinite v ∈ S) → LongBlocks π →
    invScale ^ 150 ≤ b →
    Hitch π S p x y (turn E) (turn F) (mark x (HP.stamp S b))

variable [HitchAPI K]
variable {π : I.Blocks} {S : Finset (Place ℚ)} {p : Panel K}
variable {x y : ℕ} {E F : HS I K} {b : HB I}

lemma Pencil.hitch (he : Pencil π p.P E) (hf : Pencil π p.P F)
    (hxy : x ≠ y) (hS : ∀ v, Place.infinite v ∈ S) (hl : LongBlocks π)
    (hb : cubeFee ^ 2 * natScale ^ 3 ≤ b) :
    Hitch π S p x y E (turn F) (mark y (HP.stamp S b)) :=
  HitchAPI.pencil he hf hxy hS hl hb

lemma Noise.hitch (he : Noise E) (hf : Trial p.P F)
    (hxy : x ≠ y) (hS : ∀ v, Place.infinite v ∈ S) (hl : LongBlocks π)
    (hb : invScale ^ 150 ≤ b) :
    Hitch π S p x y (turn E) (turn F) (mark x (HP.stamp S b)) :=
  HitchAPI.noise he hf hxy hS hl hb

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
