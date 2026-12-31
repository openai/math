module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Symmetric formal partial derivative data
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- An infinite formal jet. The coefficient at `w` represents the iterated
partial derivative `pds w` (no factorial normalization). -/
structure Jet (ι R : Type) where
  coeff : List ι → R
  perm {u v} : u.Perm v → coeff u = coeff v

namespace Jet

variable {ι R S : Type}

@[ext]
theorem ext {f g : Jet ι R} (h : ∀ w, f.coeff w = g.coeff w) : f = g := by
  cases f; cases g; cases funext h; rfl

def diff (i : ι) (f : Jet ι R) : Jet ι R where
  coeff w := f.coeff (w ++ [i])
  perm h := f.perm (h.append_right _)

@[simp]
theorem coeff_diff (f : Jet ι R) (i : ι) (w : List ι) :
    (f.diff i).coeff w = f.coeff (w ++ [i]) := rfl

def map (φ : R → S) (f : Jet ι R) : Jet ι S where
  coeff w := φ (f.coeff w)
  perm h := congrArg φ (f.perm h)

@[simp]
theorem coeff_map (f : Jet ι R) (φ : R → S) (w : List ι) :
    (f.map φ).coeff w = φ (f.coeff w) := rfl

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Matches (k : ℕ∞) (x : E) (j : Jet ι F) (f : E → F) : Prop where
  reg : CAt k f x
  eq (w : List ι) (_ : w.length ≤ k) : pds w f x = j.coeff w

end Jet

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
