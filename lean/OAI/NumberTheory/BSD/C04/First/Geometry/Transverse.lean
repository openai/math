module
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.BSD.C04.Col
import Mathlib.GroupTheory.CosetCover
import OAI.NumberTheory.ShaFiniteness.Green.Defined

/-!
## Choosing transverse point shifts

We will move an entire grid (and with it all of its preimages on a chart)
by a single shift to ensure avoidance of wall equations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC
open Function Finset ShaFiniteness
open scoped Pointwise

lemma algInfinite (E : Geo) : Infinite (ShaFiniteness.Algebraic E) := by
  choose f hf using fun n : ℕ => exists_order (n+1) (Nat.succ_pos _)
  have ha (n) : f n ∈ ShaFiniteness.Algebraic E :=
    grid_algebraic E (n+1) (mem_grid.mpr (by rw [← hf, addOrderOf_nsmul_eq_zero]))
  refine Infinite.of_injective (fun n => (⟨f n, ha n⟩ : ShaFiniteness.Algebraic E)) (fun a b h => ?_)
  have e : f a = f b := congrArg Subtype.val h
  exact Nat.succ.inj ((hf a).symm.trans (e ▸ hf b))

lemma zsmul_algebraic (E : Geo) {d : ℤ} (hd : d ≠ 0) (x : Pt) :
    d • x ∈ ShaFiniteness.Algebraic E ↔ x ∈ ShaFiniteness.Algebraic E := by
  have : NeZero d.natAbs := ⟨by simp [hd]⟩
  rcases Int.natAbs_eq d with e | e
  · rw [e, natCast_zsmul, nsmul_mem_algebraic]
  · rw [e, neg_smul, natCast_zsmul, neg_mem_iff, nsmul_mem_algebraic]

private lemma avoid {W G H : Type} [Finite W] [AddCommGroup G] [AddCommGroup H]
    (f : W → G →+ H) (hf : ∀ w, Infinite (f w).range) (q : W → H) :
    ∃ g, ∀ w, f w g ≠ q w := by
  classical
  have := Fintype.ofFinite W
  by_contra! hc
  let x := fun w => invFun (f w) (q w)
  have cover : (⋃ w ∈ univ, x w +ᵥ ((f w).ker : Set G)) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨w, h⟩ := hc g
    have h' : f w (x w) = q w := invFun_eq ⟨g, h⟩
    apply Set.mem_biUnion (mem_univ w)
    refine ⟨g - x w, ?_, by simp [vadd_eq_add]⟩
    show f w (g - x w) = 0
    rw [map_sub, h, h', sub_self]
  obtain ⟨w, _, hw, _⟩ := AddSubgroup.exists_index_le_card_of_leftCoset_cover cover
  rw [AddSubgroup.finiteIndex_iff, AddSubgroup.index_ker, Nat.card_eq_zero_of_infinite] at hw
  exact hw rfl

variable {ι : Type} [Fintype ι]

private lemma separating_vector (u v : Col ι) (h : ¬ u.Parallel v) :
    ∃ a : ι → ℤ, ∑ i, a i * v i = 0 ∧ ∑ i, a i * u i ≠ 0 := by
  classical
  by_contra! H
  obtain ⟨r, hr⟩ : ∃ r : ι → ℤ, ∑ i, r i * v i = 1 :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (show (1 : ℤ) ∈ Ideal.span (Set.range v.val) by rw [v.prim]; trivial)
  let k := ∑ i, r i * u i
  have eq (j) : u j = v j * k := by
    specialize H (fun i => (if i = j then 1 else 0) - v j * r i)
    simpa [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hr, sub_eq_zero] using H
  have top := u.prim_le (Ideal.span {k}) (fun j => by
    rw [eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  apply h
  rcases Int.isUnit_iff.mp (Ideal.span_singleton_eq_top.mp top) with e | e
  · left
    ext j
    rw [eq, e, mul_one]
  · right
    ext j
    rw [eq, e, mul_neg_one, Col.neg_apply]

lemma transverse (E : Geo) (v : Col ι)
    {W : Type} [Finite W] (u : W → Col ι) (q : W → Pt)
    (hu : ∀ w, ¬ (u w).Parallel v) (L : ℕ) (hL : 0 < L) :
    ∃ x : ι → Pt, (∀ i, x i ∈ ShaFiniteness.Algebraic E) ∧
      ∑ i, v i • x i = 0 ∧
      ∀ w, L • (∑ i, u w i • x i) ≠ q w := by
  let ev (b : Col ι) : (ι → ShaFiniteness.Algebraic E) →+ Pt :=
    { toFun := fun p => ∑ i, b i • (p i : Pt)
      map_zero' := by simp
      map_add' := by simp [smul_add, sum_add_distrib] }
  let f (w) : (ev v).ker →+ Pt :=
    { toFun := fun p => L • ev (u w) p
      map_zero' := by simp
      map_add' := by simp [smul_add] }
  have hf (w) : Infinite (f w).range := by
    have := algInfinite E
    suffices hs : ShaFiniteness.Algebraic E ≤ (f w).range from
      Infinite.of_injective _ (AddSubgroup.inclusion_injective hs)
    obtain ⟨a, ha, h⟩ := separating_vector _ _ (hu w)
    intro p hp
    let d := (L : ℤ) * ∑ i, a i * u w i
    have hd : d ≠ 0 := mul_ne_zero (by positivity) h
    let y := DivisibleBy.div p d
    have hy : d • y = p := DivisibleBy.div_cancel p hd
    have hy' : y ∈ ShaFiniteness.Algebraic E := (zsmul_algebraic E hd _).mp (hy.symm ▸ hp)
    let z (i) : ShaFiniteness.Algebraic E := ⟨a i • y, (ShaFiniteness.Algebraic E).zsmul_mem hy' _⟩
    have hz (b : Col ι) : ev b z = (∑ i, a i * b i) • y := by
      rw [sum_smul]
      exact sum_congr rfl fun i _ => (mul_comm (a i) (b i) ▸ (mul_smul (b i) (a i) y).symm)
    have h0 : ev v z = 0 := by rw [hz, ha, zero_smul]
    refine ⟨⟨z, h0⟩, ?_⟩
    show L • ev (u w) z = p
    rw [hz, ← natCast_zsmul, ← mul_smul, hy]
  obtain ⟨x, hx⟩ := avoid f hf q
  exact ⟨fun i => x.1 i, fun i => (x.1 i).2, x.2, hx⟩

end OAI.NumberTheory.BSD.C04.First.GeoInj
