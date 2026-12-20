module

public import OAI.NumberTheory.BSD.FParts
public import OAI.NumberTheory.BSD.AG.Widths.Restrict
public import OAI.NumberTheory.BSD.AG.FMat.Order

/-!
# Widths on a partition

Helpers for block sums (widths and substitutions). Used for exterior products.
-/

@[expose] public section

noncomputable section
open scoped ComplexOrder
open OAI.NumberTheory.BSD.FMat
namespace OAI.NumberTheory.BSD

variable {ι : Type*} [Fintype ι]

namespace FParts
variable {s s' : ι → Scope} {t t' : Scope} {W V A : ι → Width}

theorem sumRows (h : FParts s t) (hA : ∀ i, (A i).Rows (s i)) :
    (∑ i, A i).Rows t :=
  .sum fun i _ => (hA i).mono (h.sub i)

theorem sumCols (h : FParts s t) (hA : ∀ i, (A i).Cols (s i)) :
    (∑ i, A i).Cols t :=
  .sum fun i _ => (hA i).mono (h.sub i)

theorem sumOn (h : FParts s t) (g : FParts s' t') (hA : ∀ i, (A i).On (s i) (s' i)) :
    (∑ i, A i).On t t' :=
  .sum fun i _ => (hA i).mono (h.sub i) (g.sub i)

theorem sumIn (h : FParts s t) (hW : ∀ i, (W i).In (s i)) :
    (∑ i, W i).In t :=
  h.sumOn h hW

theorem sumRows_apply (h : FParts s t) (hA : ∀ i, (A i).Rows (s i))
    {i : ι} {a : Axis} (ha : a ∈ s i) (b : Axis) :
    (∑ j, A j) a b = A i a b := by
  rw [FMat.sum_apply]
  refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
  exact fun j _ ne => hA j (fun hj => ne (h.unique hj ha))

theorem proj_mul_sum (h : FParts s t) (hA : ∀ i, (A i).Rows (s i)) (i : ι) :
    projW (s i) * (∑ j, A j) = A i := by
  ext1 a b
  rw [proj_mul_apply]
  split
  · exact h.sumRows_apply hA ‹_› _
  · exact (hA i ‹_›).symm

theorem restrict_sum (h : FParts s t) (hW : ∀ i, (W i).In (s i)) (i : ι) :
    (∑ j, W j).restrict (s i) (s i) = W i := by
  rw [FMat.restrict, h.proj_mul_sum fun j => (hW j).1]
  exact (hW i).2.mul_proj

theorem sum_inj (h : FParts s t) (hW : ∀ i, (W i).In (s i)) (hV : ∀ i, (V i).In (s i))
    (e : ∑ i, W i = ∑ i, V i) : W = V :=
  funext fun i => by rw [← h.restrict_sum hW, e, h.restrict_sum hV]

theorem sumPD (h : FParts s t) (hW : ∀ i, (W i).PD (s i)) :
    (∑ i, W i).PD t :=
  h.union ▸ PD.sum_union fun i _ => hW i

theorem sumGoodWidthIn (h : FParts s t) (hW : ∀ i, GoodWidthIn (s i) (W i)) :
    GoodWidthIn t (∑ i, W i) :=
  .sum fun i _ => (hW i).mono (h.sub i)

theorem sumRealWidthIn (h : FParts s t) (hW : ∀ i, RealWidthIn (s i) (W i)) :
    RealWidthIn t (∑ i, W i) :=
  .sum fun i _ => (hW i).mono (h.sub i)

theorem sumGoodSubst (h : FParts s t) (hA : ∀ i, GoodSubst (A i))
    (hr : ∀ i, (A i).Rows (s i)) :
    GoodSubst (∑ i, A i) := by
  refine .glue fun a => ?_
  by_cases ha : a ∈ t
  · obtain ⟨i, hi⟩ := (h.mem _).mp ha
    exact ⟨_, hA i, h.sumRows_apply hr hi⟩
  · exact ⟨0, .zero, fun _ => h.sumRows hr ha⟩

theorem sum_pullW (h : FParts s t) (hA : ∀ i, (A i).Rows (s i)) (hW : ∀ i, (W i).In (s i)) :
    ∑ i, pullW (A i) (W i) = pullW (∑ i, A i) (∑ i, W i) := by
  rw [pullW_sum]
  exact Finset.sum_congr rfl fun i _ =>
    ((hW i).pullW_congr (fun _ ha => h.sumRows_apply hA ha)).symm

theorem sum_diag (h : FParts s t) (d : Axis → ℂ) :
    (∑ i, FMat.diag (s i) d) = FMat.diag t d :=
  h.union ▸ (Finset.sum_biUnion (fun _ _ _ _ ne => h.disj ne)).symm

theorem sum_proj (h : FParts s t) :
    (∑ i, projW (s i)) = projW t :=
  h.sum_diag _

theorem sum_restrict_diag (h : FParts s t) {D : Width} (hD : D.In t)
    (hoff : ∀ a b : Axis, a ≠ b → D a b = 0) :
    (∑ i, D.restrict (s i) (s i)) = D := by
  have hr : ∀ i, (D.restrict (s i) (s i)).In (s i) := fun _ => .restrict
  refine (h.sumIn hr).ext hD ?_
  intro a ha b _
  obtain ⟨i, hi⟩ := (h.mem _).mp ha
  rw [h.sumRows_apply (fun i => (hr i).1) hi, restrict_apply]
  split
  · rfl
  · rename_i hh
    exact (hoff a b (fun e => hh ⟨hi, e ▸ hi⟩)).symm

theorem sum_mul_block (h : FParts s t) (hA : ∀ i, (A i).Cols (s i)) (hW : ∀ i, (W i).Rows (s i)) :
    ∑ i, A i * W i = (∑ i, A i) * ∑ i, W i := by
  rw [FMat.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← h.proj_mul_sum hW i, ← mul_assoc, (hA i).mul_proj]

end FParts

namespace FParts₂
variable {s r s' r' t t' : Scope} {U V A B : Width}

theorem addRows (h : FParts₂ s r t) (hu : U.Rows s) (hv : V.Rows r) :
    (U + V).Rows t :=
  .add (hu.mono h.left) (hv.mono h.right)

theorem addCols (h : FParts₂ s r t) (hu : U.Cols s) (hv : V.Cols r) :
    (U + V).Cols t :=
  .add (hu.mono h.left) (hv.mono h.right)

theorem addOn (h : FParts₂ s r t) (g : FParts₂ s' r' t')
    (hu : U.On s s') (hv : V.On r r') :
    (U + V).On t t' :=
  .add (hu.mono h.left g.left) (hv.mono h.right g.right)

theorem addIn (h : FParts₂ s r t) (hu : U.In s) (hv : V.In r) :
    (U + V).In t :=
  h.addOn h hu hv

theorem addRows_apply_left (h : FParts₂ s r t) (U : Width) (hv : V.Rows r)
    {a : Axis} (ha : a ∈ s) (b : Axis) :
    (U + V) a b = U a b := by
  rw [FMat.add_apply, hv (Finset.disjoint_left.mp h.disj ha), add_zero]

theorem addRows_apply_right (h : FParts₂ s r t) (hu : U.Rows s) (V : Width)
    {a : Axis} (ha : a ∈ r) (b : Axis) :
    (U + V) a b = V a b := by
  rw [add_comm]
  exact h.swap.addRows_apply_left V hu ha b

theorem proj_mul_add_left (h : FParts₂ s r t) (hu : U.Rows s) (hv : V.Rows r) :
    projW s * (U + V) = U := by
  ext1 a b
  rw [proj_mul_apply]
  split
  · exact h.addRows_apply_left U hv ‹_› b
  · exact (hu ‹_›).symm

theorem proj_mul_add_right (h : FParts₂ s r t) (hu : U.Rows s) (hv : V.Rows r) :
    projW r * (U + V) = V := by
  rw [add_comm]
  exact h.swap.proj_mul_add_left hv hu

theorem restrict_add_left (h : FParts₂ s r t) (hu : U.In s) (hv : V.In r) :
    (U + V).restrict s s = U := by
  rw [FMat.restrict, h.proj_mul_add_left hu.1 hv.1]
  exact hu.2.mul_proj

theorem restrict_add_right (h : FParts₂ s r t) (hu : U.In s) (hv : V.In r) :
    (U + V).restrict r r = V := by
  rw [add_comm]
  exact h.swap.restrict_add_left hv hu

theorem add_inj (h : FParts₂ s r t) (hu : U.In s) (hv : V.In r)
    (ha : A.In s) (hb : B.In r) (e : U + V = A + B) : U = A ∧ V = B :=
  ⟨by rw [← h.restrict_add_left hu hv, e, h.restrict_add_left ha hb],
   by rw [← h.restrict_add_right hu hv, e, h.restrict_add_right ha hb]⟩

theorem addPD (h : FParts₂ s r t) (hu : U.PD s) (hv : V.PD r) :
    (U + V).PD t :=
  h.union ▸ hu.add_union hv

theorem addGoodWidthIn (h : FParts₂ s r t) (hu : GoodWidthIn s U) (hv : GoodWidthIn r V) :
    GoodWidthIn t (U + V) :=
  .add (hu.mono h.left) (hv.mono h.right)

theorem addRealWidthIn (h : FParts₂ s r t) (hu : RealWidthIn s U) (hv : RealWidthIn r V) :
    RealWidthIn t (U + V) :=
  .add (hu.mono h.left) (hv.mono h.right)

theorem addGoodSubst (h : FParts₂ s r t) (hu : GoodSubst U) (hv : GoodSubst V)
    (hs : U.Rows s) (hr : V.Rows r) :
    GoodSubst (U + V) :=
  hu.add_disjoint hv hs hr h.disj

theorem add_pullW (h : FParts₂ s r t) (ha : A.Rows s) (hb : B.Rows r)
    (hu : U.In s) (hv : V.In r) :
    pullW A U + pullW B V = pullW (A+B) (U+V) := by
  rw [pullW_add, hu.pullW_congr (fun _ => h.addRows_apply_left A hb),
    hv.pullW_congr (fun _ => h.addRows_apply_right ha B)]

theorem add_diag (h : FParts₂ s r t) (d : Axis → ℂ) :
    diag s d + diag r d = diag t d :=
  h.union ▸ (Finset.sum_union h.disj).symm

theorem add_proj (h : FParts₂ s r t) :
    projW s + projW r = projW t :=
  h.add_diag _

theorem add_restrict_diag (h : FParts₂ s r t) {D : Width} (hD : D.In t)
    (hoff : ∀ a b : Axis, a ≠ b → D a b = 0) :
    D.restrict s s + D.restrict r r = D := by
  have g : FParts (fun b : Bool => bif b then r else s) t := bool_iff.mpr h
  rw [add_comm]
  have e := g.sum_restrict_diag hD hoff
  rw [Fintype.sum_bool] at e
  exact e

theorem add_mul_block (h : FParts₂ s r t) (ha : A.Cols s) (hb : B.Cols r)
    (hu : U.Rows s) (hv : V.Rows r) :
    A * U + B * V = (A + B) * (U + V) := by
  rw [_root_.add_mul]
  congr 1
  · conv_lhs => rw [← h.proj_mul_add_left hu hv, ← mul_assoc, ha.mul_proj]
  · conv_lhs => rw [← h.proj_mul_add_right hu hv, ← mul_assoc, hb.mul_proj]

end FParts₂
end OAI.NumberTheory.BSD
