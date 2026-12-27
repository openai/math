module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.MHBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Sums
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Tensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Hodge.Shift

/-!
# Small set of mixed Hodge results used by Realize
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Function

namespace MHBridge

variable {M : Type} [AddCommGroup M] [Module ℂ M]
  {N : Type} [AddCommGroup N] [Module ℂ N]
  {H : Hodge M} {K : Hodge N}

theorem strict (h : H.Good) (k : K.Good)
    {f : M →ₗ[ℂ] N} (hf : H.Filtered K f) : H.Strict K f := by
  exact hf.strict h k

theorem stable_map (h : H.Good) (k : K.Good)
    {f : M →ₗ[ℂ] N} (hf : H.Filtered K f)
    {p : Submodule ℂ M} (hp : H.Stable p) : K.Stable (p.map f) := by
  exact hf.stable_map h k hp

theorem stable_comap (h : H.Good) (k : K.Good)
    {f : M →ₗ[ℂ] N} (hf : H.Filtered K f)
    {p : Submodule ℂ N} (hp : K.Stable p) : H.Stable (p.comap f) := by
  exact hf.stable_comap h k hp

theorem map (h : H.Good) (f : M →ₗ[ℂ] N) (surj : Surjective f)
    (hk : H.Stable f.ker) : (H.map f).Good := by
  exact h.map_of_stable f surj hk

theorem comap (h : H.Good) (f : N →ₗ[ℂ] M) (inj : Injective f)
    (hr : H.Stable f.range) : (H.comap f).Good := by
  exact h.comap_of_stable f inj hr

theorem prod (h : H.Good) (k : K.Good) : (H.prod K).Good := by
  exact h.prod k

theorem tensor (h : H.Good) (k : K.Good) : (H.tensor K).Good := by
  exact h.tensor k

theorem twist (h : H.Good) (m : ℤ) : (H.twist m).Good := by
  exact h.twist m

theorem tate (m : ℤ) : (Hodge.tate M m).Good := by
  exact Hodge.good_tate ..

theorem pi {ι : Type} [Finite ι] {A : ι → Type}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    {H : ∀ i, Hodge (A i)} (h : ∀ i, (H i).Good) :
    (Hodge.pi H).Good := by
  exact Hodge.Good.pi h

end MHBridge

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
