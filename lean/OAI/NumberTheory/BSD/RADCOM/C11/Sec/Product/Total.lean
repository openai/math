module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Scalar.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-! Total degree in a binary grid product. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid.IsProd
open Sheet C11EC OAI.NumberTheory.HeckeWeil.AR Set

variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {V₁ V₂ V : C.Ob}
variable [C.Linear KB]
  {I₁ I₂ I Λ₁ Λ₂ Λ : Type} [Fintype I₁] [Fintype I₂] [Fintype I]
  {g₁ : Grid V₁ I₁ Λ₁} {g₂ : Grid V₂ I₂ Λ₂} {g : Grid V I Λ}
  {e : I₁ ⊕ I₂ ≃ I} {l : Λ ≃ Λ₁ × Λ₂} {f : C.Arr}
  (hg : g.IsProd g₁ g₂ e l f)
  {A₁ : Atlas I₁ Λ₁} {A₂ : Atlas I₂ Λ₂} {A : Atlas I Λ}
  (hA : A = A₁.prod A₂ e l)
  (x : I → ℤ)

local notation "x₁" => (x ∘ e ∘ Sum.inl)
local notation "x₂" => (x ∘ e ∘ Sum.inr)


include hg

omit [C.Length] [Fintype I₁] [Fintype I₂] [Fintype I] in
lemma lane_pair (i : Λ₁) (j : Λ₂) :
    g.lane.cut {l.symm (i,j)} = f.map (g₁.lane.cut {i} * g₂.lane.cut {j}) := by
  classical
  have eq : (g.lane {l.symm (i,j)}).arr ⊚ f =
      f ⊚ ((g₁.lane {i}).arr * (g₂.lane {j}).arr) := by
    let u (w : GridBase I₁ Λ₁) : KB := ({i} : Set Λ₁).indicator 1 w.1
    let v (w : GridBase I₂ Λ₂) : KB := ({j} : Set Λ₂).indicator 1 w.1
    refine Eq.trans ?_ (hg.B u v)
    rw [lane_apply, color_apply]
    congr 3
    funext w
    simp [u,v, Set.indicator_apply, l.eq_symm_apply, Prod.ext_iff]
    by_cases h : (l w.1).2 = j <;> simp [h]
  unfold Selector.cut
  rw [← hg.iso.epi.im_comp (by simp [hg.on.tgt]), eq, Arr.im_comp, Arr.im_mul]

variable [Fintype Λ₁] [Fintype Λ₂] [Fintype Λ] [C.Reg] [C.Complete] [CodeFacts] [C.ProductLength]

include hA in
lemma total :
    (g.delta A x).deg V.full =
      (g₁.delta A₁ x₁).deg V₁.full * V₂.rk + V₁.rk * (g₂.delta A₂ x₂).deg V₂.full := by
  rw [(delta_full ..).2, (delta_full ..).2, (delta_full ..).2,
    ← g₁.lane.sum_len_cut, ← g₂.lane.sum_len_cut,
    ← l.symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi := g₁.lane.cut_le_full {i}
  have hj := g₂.lane.cut_le_full {j}
  rw [hg.lane_pair, hg.iso.mono.len_map, Cut.len_mul hi hj,
    hA, Atlas.prod_width, l.apply_symm_apply, Int.cast_add]
  · ring
  · rw [hg.on.src, Ob.full_mul]
    exact mul_le_mul' hi hj

end OAI.NumberTheory.BSD.RADCOM.C11.Grid.IsProd
