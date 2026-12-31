module

public import OAI.NumberTheory.Langlands.AG.Wing.Stem.Petals
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.OpenDefs
public import OAI.NumberTheory.Langlands.AG.Limits

/-! # Clean cutters via ambient charts -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing
open QC

variable {k : Type} [CommRing k] {X Y Z : Space k} {ι : Type}

open Space

/-- A single affine-space chart globally. Includes empty opens. -/
def Plain (X : Space k) (d : ℕ) : Prop :=
  ∃ (I : Type), Finite I ∧ Nat.card I = d ∧
    ∃ f : X ⟶ AffSpace (pt k) I, OpenImm f

namespace Stem

variable (u : Stem X ι) {d : ℕ}

/-- Ambient open in affine space; near center, there is one chart
using the given cutters as the last coordinates. -/
structure Clean (d : ℕ) : Prop where
  finite : Finite ι
  nonempty : Nonempty ι
  le : Nat.card ι ≤ d
  plain : Plain X d
  chart : ∃ (U : Space k) (i : U ⟶ X) (c : u.C ⟶ U), OpenImm i ∧ c ≫ i = u.c ∧
    ∃ (B : Space k) (g : U ⟶ B), Plain B (d-Nat.card ι) ∧
      OpenImm (AffSpace.lift g (fun j => (u.x j).pull i))

end Stem
end OAI.NumberTheory.Langlands.AG.Wing
