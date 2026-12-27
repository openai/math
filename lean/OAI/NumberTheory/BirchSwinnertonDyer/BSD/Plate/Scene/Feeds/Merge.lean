module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.MergeProof

/-!
# Push for added points
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene

open Sing Topology Filter

variable {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
  [AddCommGroup E] [IsTopologicalAddGroup E]
variable {A : Scene X} {B : Scene E} {C : Scene Y} {t : ℕ}
variable {f : Y → E} {g : X → E} {M : Type} [AddCommGroup M]
variable {ι : Type} [Fintype ι]

/-- A pointwise sum formula in the target induces a cohomological formula,
even integrally, with pull across the correspondence and pour into the curve.
Constant positive total size ensures finite covering maps. -/
theorem Feeds.pour_merge (hf : C.Feeds B t 0 f) (hg : A.Feeds B t 0 g)
    {p : ι → Y → X} (hol : ∀ i, C.Hol A (p i))
    (loc : ∀ i y, ∃ k, C.LocalIso A (p i) k y)
    (hn : ∃ n : ℕ, ∀ x, Nat.card (Σ i, {y // p i y = x}) = n ∧ n ≠ 0)
    {z : ℤ} (hz : ∀ x, ∑ᶠ jy : (Σ i, {y // p i y = x}), f jy.2.val = z • g x)
    (a : Betti X M) :
    ∑ i, hf.pour M (bPull (hol i).continuous M a) = z • hg.pour M a := by
  exact hf.pour_merge_impl hg hol loc hn hz a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
