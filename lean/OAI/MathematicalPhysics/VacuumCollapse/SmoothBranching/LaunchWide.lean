module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideNorm

/-!
# The Wide topology

The relative topology on smooth data satisfying the vacuum constraints, with
squared norm as in Launch.WideNorm. We do not impose completeness separately:
automatic at the high levels in use, by uniform positive definiteness (see WideAPI).
`WideOpen` is our explicit predicate for openness in this topology.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

structure Wide (j : ℕ) (d : Data) : Prop extends d.SmoothVac where
  finite : wideSq j (d - Data.euclidean) < ⊤

structure WideOpen (j : ℕ) (s : Set Data) : Prop where
  wide : ∀ d ∈ s, Wide j d
  isOpen : ∀ d ∈ s, ∃ ε > 0, ∀ e, Wide j e → wideSq j (e - d) < ε → e ∈ s

variable {j : ℕ} {s t : Set Data}

lemma WideOpen.inter (hs : WideOpen j s) (ht : WideOpen j t) : WideOpen j (s ∩ t) where
  wide d hd := hs.wide d hd.1
  isOpen d hd := by
    obtain ⟨ε, he, h⟩ := hs.isOpen d hd.1
    obtain ⟨δ, hd, h'⟩ := ht.isOpen d hd.2
    refine ⟨min ε δ, lt_min he hd, fun e he he' => ?_⟩
    obtain ⟨h1,h2⟩ := lt_min_iff.mp he'
    exact ⟨h e he h1, h' e he h2⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
