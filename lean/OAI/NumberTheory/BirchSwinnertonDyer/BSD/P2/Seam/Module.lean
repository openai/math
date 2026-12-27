module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Upper

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Seam

instance : SMulFlip ℝ Seam where
  rev_smul r p := toProfile_injective (p.transpose_smul r)

instance : SMulMass ℝ Seam where
  mass_smul r p := Seam.mass_smul p r

instance : SMulNulls ℝ Seam where
  smul_mem_nulls r _ h := Seam.smul_mem_nulls r h

instance : IsDirectedOrder Seam where
  directed p q := ⟨p.upper + q.upper,
    p.le_upper.trans (le_add_of_nonneg_right q.upper_nonneg),
    q.le_upper.trans (le_add_of_nonneg_left p.upper_nonneg)⟩

instance {I : Type} {u : I → ℝ} : IsDirectedOrder (Ctrl u Seam) where
  directed p q := ⟨⟨_, p.controlled.upper.add q.controlled.upper⟩,
    fun i => (p i).le_upper.trans (le_add_of_nonneg_right (q i).upper_nonneg),
    fun i => (q i).le_upper.trans (le_add_of_nonneg_left (p i).upper_nonneg)⟩

end Seam

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
