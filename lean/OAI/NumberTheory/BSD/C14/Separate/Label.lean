module

public import OAI.NumberTheory.ShaFiniteness.Base
public import OAI.NumberTheory.BSD.Dyad

/-!
# Labels of outer grid points
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Param

open RankCircuits.EC

variable (u : Param)

lemma grid_le_dyad : grid u.D ≤ BSD.dyad := by
  rw [u.D_dyadic]; exact BSD.grid_le_dyad _

/-- Torsion label of an element of `u.Γ`. -/
def asDyad : u.Γ →+ BSD.Dyad :=
  (AddSubgroup.inclusion u.grid_le_dyad).comp Grid.ofPair.toAddMonoidHom

lemma asDyad_apply (x : u.Γ) : (u.asDyad x : Pt) = Grid.ofPair x := rfl

lemma asDyad_mem (x : u.Γ) : (u.asDyad x : Pt) ∈ grid u.D := (Grid.ofPair x).prop

lemma asDyad_killed (x : u.Γ) : u.D • u.asDyad x = 0 :=
  (BSD.Dyad.grid_iff_smul ..).mp (u.asDyad_mem x)

lemma asDyad_injective : Function.Injective u.asDyad :=
  fun _ _ h => Grid.ofPair.injective
    (Subtype.ext (congrArg (fun z : BSD.Dyad => (z : Pt)) h))

lemma exists_asDyad {y : BSD.Dyad} (hy : (y : Pt) ∈ grid u.D) :
    ∃ x, u.asDyad x = y := by
  refine ⟨Grid.ofPair.symm ⟨y, hy⟩, Subtype.ext ?_⟩
  rw [asDyad_apply, Grid.ofPair.apply_symm_apply]

end OAI.NumberTheory.ShaFiniteness.Param
