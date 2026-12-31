module

public import OAI.NumberTheory.Langlands.AG.Slices
public import OAI.NumberTheory.Langlands.AG.Orientation
public import OAI.NumberTheory.Langlands.AG.Expansion

/-!
# Expansion of Grassmannian orientation

API statement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X : Space k} {M : QC X} {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {K : Type 1} [Field K] {φ : A X →+* K}

/-- Grassmannian Euler factor. -/
def stripe (z : ι → K) (I : Finset ι) : K :=
  ∏ i ∈ I, ∏ j ∈ Iᶜ, (z i - z j)

def Slices.Weight (s : Slices M ι) (φ : A X →+* K) (z : ι → K) : Prop :=
  (∀ i, φ (chern (s.line i) 1) = z i) ∧ Function.Injective z

variable (k) in
class GrassExpansionAPI : Prop where
  expansion {X : Space k} {M : QC X} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type 1} [Field K] {φ : A X →+* K}
    {s : Slices M ι} {z : ι → K} (h : s.Weight φ z)
    {r : ℕ} (hr : r ≤ Fintype.card ι) :
    Op.Expansion φ (flatOp (Grass.π M r)) s.grass s.grass_π
      (fun I => (stripe z I.1)⁻¹)

namespace Slices

variable {s : Slices M ι} {z : ι → K}

omit [Fintype ι] [DecidableEq ι] in
lemma Weight.out (h : s.Weight φ z) (I : Pieces ι r) :
    (s.out I).Weight φ (fun i => z i) :=
  ⟨fun i => h.1 i, h.2.comp Subtype.val_injective⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Weight.rest (h : s.Weight φ z) (I : Pieces ι r) :
    (s.rest I).Weight φ (fun i => z i) :=
  ⟨fun i => h.1 i, h.2.comp Subtype.val_injective⟩

lemma Weight.grass [GrassExpansionAPI k] (h : s.Weight φ z) (hr : r ≤ Fintype.card ι) :
    Op.Expansion φ (flatOp (Grass.π M r)) s.grass s.grass_π
      (fun I => (stripe z I.1)⁻¹) :=
  GrassExpansionAPI.expansion h hr

end Slices

end OAI.NumberTheory.Langlands.AG
