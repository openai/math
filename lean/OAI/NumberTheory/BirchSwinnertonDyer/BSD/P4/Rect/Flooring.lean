module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Plates

/-!
# Floors for observations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

class Flooring (p : Cfg) where
  value : ℝ → ℝ
  cutoff : ℝ
  bounded : ∀ i, value i ≤ cutoff

variable {p : Cfg} (f : Flooring p)

namespace Flooring

abbrev level := @Flooring.value p f
abbrev cap := @Flooring.cutoff p f
lemma bound (i : ℝ) : f.level i ≤ f.cap := @Flooring.bounded p f i

instance : Preorder (Flooring p) where
  le f g := f.level ≤ g.level
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans

abbrev constant (c : ℝ) : Flooring p := ⟨fun _ ↦ c,c,fun _ ↦ le_rfl⟩

end Flooring

namespace Cfg
variable (p)

abbrev topWeight : Flooring p := .constant p.floor

variable [fl : Flooring p]

abbrev flooring := fl
abbrev level := p.flooring.level
abbrev cap := p.flooring.cap
lemma level_le (i : ℝ) : p.level i ≤ p.cap := p.flooring.bound i

end Cfg

namespace TopWeight
attribute [scoped instance] Cfg.topWeight
end TopWeight

abbrev Slabs := ℝ → Slab

abbrev Slabs.lo (U : Slabs) : ℝ → ℝ := fun i ↦ (U i).lo
abbrev Slabs.hi (U : Slabs) : ℝ → ℝ := fun i ↦ (U i).hi

def Slabs.plate (U : Slabs) (F : Finset ℝ) (h : F.Nonempty) : Plate := ⟨F,h,U⟩

abbrev Slab.flat (I : Slab) : Slabs := fun _ ↦ I

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
