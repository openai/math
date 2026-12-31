module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Splittings of topological groups
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ContinuousMonoidHom
open scoped _root_.ContinuousMonoidHom
open Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G]
  (f : G →ₜ* H) (s : H →ₜ* G) (hs : ∀ y, f (s y) = y)

set_option backward.isDefEq.respectTransparency.types false in
/-- Product splitting. -/
def splitEquiv (hc : ∀ y x, x ∈ f.ker → Commute (s y) x) :
    f.ker × H ≃ₜ* G where
  toFun x := x.1 * s x.2
  invFun x := (⟨x / s (f x), by show f _ = _; simp [hs]⟩, f x)
  left_inv := by
    rintro ⟨x, y⟩
    have hx : f x = 1 := x.property
    simp [hx, hs]
  right_inv x := div_mul_cancel _ _
  map_mul' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    change x.val * x'.val * s (y * y') = x.val * s y * (x'.val * s y')
    rw [map_mul, ← mul_assoc, mul_assoc x.val, ← (hc y _ x'.property).eq]
    simp only [mul_assoc]
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
    (s.continuous.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prodMk ?_ f.continuous
    apply Continuous.subtype_mk
    exact continuous_id.div' (s.continuous.comp f.continuous)

variable (hc : ∀ y x, x ∈ f.ker → Commute (s y) x)

theorem splitEquiv_apply (x : f.ker × H) :
    f.splitEquiv s hs hc x = x.1 * s x.2 := rfl

theorem splitEquiv_symm_fst (x : G) :
    ((f.splitEquiv s hs hc).symm x).1.val = x / s (f x) := rfl

@[simp] theorem splitEquiv_symm_snd (x : G) :
    ((f.splitEquiv s hs hc).symm x).2 = f x := rfl

@[simp] theorem apply_splitEquiv (x : f.ker × H) :
    f (f.splitEquiv s hs hc x) = x.2 := by
  rw [splitEquiv_apply, map_mul, hs, show f x.1 = 1 from x.1.property, one_mul]

end OAI.NumberTheory.Langlands.ContinuousMonoidHom
