module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Patch regularity

A variant of `SmoothZ` for the algebra of local operators in the reflecting
construction.

* `SmoothZ`: representative-liftable on the thickening by **some** uniform
  width, and holomorphic at that width.
* `PatchZ`: `SmoothZ` on every compact subset of the domain.

We use internal compactness `CompactZ` (the closed-bounded paradigm; in
particular no compactness of balls in the metric topology is intended).
This gives an easy-to-use calculus, with composition and inversion whenever
one has the pointwise mapping condition on the stated domain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

open ZoomCalc

variable [Zoom] {A R B S : Type}
variable [Reps A R] [Arcs A] [KClose A] [Reps B S] [Arcs B]

def PatchZ (f : A → B) (s : Set A) : Prop :=
  ∀ ⦃t⦄, CompactZ t → t ⊆ s → SmoothZ f t

variable {f : A → B} {s t : Set A}

theorem SmoothZ.patchZ (h : SmoothZ f s) : PatchZ f s :=
  fun _ _ ht => h.mono ht

theorem RegularZ.patchZ {r : ℝ} (h : RegularZ r f s) : PatchZ f s :=
  h.smoothZ.patchZ

namespace PatchZ

theorem mono (h : PatchZ f s) (hs : t ⊆ s) : PatchZ f t :=
  fun _ c ht => h c (ht.trans hs)

theorem smoothZ (h : PatchZ f s) (hs : CompactZ s) : SmoothZ f s :=
  h hs .rfl

theorem congr (h : PatchZ f s) {g : A → B} {r : ℝ}
    (he : Set.EqOn f g (kThick r s)) : PatchZ g s := by
  intro u cu hu
  obtain ⟨q, h⟩ := h cu hu
  refine ⟨max r q, (h.weaken (le_max_right ..)).congr (he.mono ?_)⟩
  exact (kThick_anti (le_max_left ..)).trans (kThick_mono hu)

theorem const (b : B) : PatchZ (fun _ : A => b) s :=
  (RegularZ.const (r := 0) b).patchZ

theorem id : PatchZ (fun x : A => x) s :=
  (RegularZ.id' (r := 0)).patchZ

end PatchZ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
