module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Coord
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Large
import OAI.NumberTheory.BSD.C04.Herm.Schur
import Mathlib.Algebra.Order.Star.Real

/-!
# Coordinate capacities

Single-color `Face.cap_coord`: product of positive thicknesses times
delta on the remaining submatrix. Also two-color coordinate capacity
and largeness (controlled by diagonal widths).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD
namespace Face

variable {ι : Type*} [Finite ι] {t : ι → ℝ}

open Matrix

theorem cost_coord (t : ι → ℝ) :
    (coord t).cost = Herm.diag (fun i => max 0 (t i)) := by
  classical
  let := Fintype.ofFinite ι
  rw [cost, support_coord, Finset.sum_map, Herm.diag_eq_sum]
  simp only [Wall.coordEmb_apply, thick_coord, Wall.sq_coord, Col.sq_eq, Col.vec_axis]
  refine Finset.sum_subset (Finset.filter_subset ..) ?_
  intro i _ hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
  rw [max_eq_left hi, zero_smul]

theorem cost_coord_nonneg (ht : ∀ i, 0 ≤ t i) :
    (coord t).cost = Herm.diag t :=
  (cost_coord _).trans (congrArg Herm.diag (funext fun i => max_eq_right (ht i)))

theorem isTangent_coord [DecidableEq ι] (t : ι → ℝ) :
    (coord t).IsTangent ((1 : Matrix ι ι ℝ).submatrix
      (Subtype.val : {i // t i ≤ 0} → ι) id) := by
  let := Fintype.ofFinite ι
  refine (isTangent_iff ..).mpr ⟨?_, ?_, (dim_coord _).symm⟩
  · have h : LinearIndependent ℝ (1 : Matrix ι ι ℝ).row :=
      row_indep_iff.mpr fun x => ⟨x, one_mulVec _⟩
    exact h.comp _ Subtype.val_injective
  · intro w hw
    obtain ⟨j, hj, rfl⟩ := (mem_support_coord ..).mp hw
    suffices e : ((1 : Matrix ι ι ℝ).submatrix
        (Subtype.val : {i // t i ≤ 0} → ι) id) *ᵥ (Col.axis j).vec ℝ = 0 by
      rcases Wall.col_coord j with h | h
      · rwa [h]
      · rw [h, Col.vec_neg, mulVec_neg, e, neg_zero]
    rw [Col.vec_axis, mulVec_single_one]
    funext i
    have h : i.val ≠ j := fun he => hj.not_ge (he ▸ i.prop)
    simp [h]

theorem eff_eq_coord {A B : Herm ι ℝ} :
    (coord t).eff A = (coord t).eff B ↔
      A.res (Subtype.val : {i // t i ≤ 0} → ι) = B.res Subtype.val := by
  classical
  rw [(isTangent_coord t).eff_eq_iff, Herm.res_eq_push, Herm.res_eq_push]

theorem pd_coord (A : Herm ι ℝ) :
    (coord t).PD A ↔ (A.res (Subtype.val : {i // t i ≤ 0} → ι)).PD := by
  classical
  rw [(isTangent_coord t).pd_iff, Herm.res_eq_push]

theorem val_coord_eq_b (t : ι → ℝ) (A : Herm ι ℝ) :
    (coord t).val A = (coord t).b * (A.res (Subtype.val : {i // t i ≤ 0} → ι)).det := by
  classical
  rw [(isTangent_coord t).val_eq, gramDet, ← Herm.res_eq_push, ← Herm.res_eq_push,
      Herm.res_one Subtype.val_injective, Herm.det_one, div_one]

theorem cap_coord_eq_b (t : ι → ℝ) (A : Herm ι ℝ) :
    (coord t).cap A = (coord t).b * (A.res (Subtype.val : {i // t i ≤ 0} → ι)).delta := by
  classical
  rw [(isTangent_coord t).cap_eq, gramDet, ← Herm.res_eq_push, ← Herm.res_eq_push,
      Herm.res_one Subtype.val_injective, Herm.det_one, div_one]

end Face

namespace Face

variable {ι : Type*} [Fintype ι] {t : ι → ℝ}

theorem b_coord (t : ι → ℝ) :
    (coord t).b = ∏ i with 0 < t i, t i := by
  let s i := if 0 < t i then t i else 1
  have hs (i) : 0 ≤ s i := by
    by_cases h : 0 < t i
    · simpa [s,h] using h.le
    · simp [s, h]
  have he : (coord t).Subset (coord s) := coord_subset_coord (fun _ h => ite_eq_left h)
  have he' : s ∘ (Subtype.val : {i // t i ≤ 0} → ι) = 1 :=
    funext fun i => ite_eq_right i.prop.not_gt
  have h := he.val_cost
  rw [cost_coord_nonneg hs, val_coord_eq_b, Herm.res_diag _ Subtype.val_injective,
    he', Herm.diag_one, Herm.det_one, mul_one, Herm.det_diag] at h
  rw [h, Finset.prod_filter]

theorem cap_coord (t : ι → ℝ) (A : Herm ι ℝ) :
    (coord t).cap A =
      (∏ i with 0 < t i, t i) * (A.res (Subtype.val : {i // t i ≤ 0} → ι)).delta := by
  rw [cap_coord_eq_b, b_coord]

theorem val_coord (t : ι → ℝ) (A : Herm ι ℝ) :
    (coord t).val A =
      (∏ i with 0 < t i, t i) * (A.res (Subtype.val : {i // t i ≤ 0} → ι)).det := by
  rw [val_coord_eq_b, b_coord]

theorem b_coord_pos (ht : ∀ i, 0 < t i) : (coord t).b = ∏ i, t i := by
  simp [b_coord, ht]

theorem dim_coord_pos (ht : ∀ i, 0 < t i) : (coord t).dim = 0 := by
  have : IsEmpty {i // t i ≤ 0} := ⟨fun i => (ht i.val).not_ge i.prop⟩
  simp [dim_coord]

theorem cap_coord_pos (ht : ∀ i, 0 < t i) (A : Herm ι ℝ) :
    (coord t).cap A = ∏ i, t i := by
  rw [cap_dim_zero (dim_coord_pos ht), b_coord_pos ht]

variable {i : ι} (hi : t i ≤ 0) (ht : ∀ j, j ≠ i → 0 < t j)
include hi ht

@[implicit_reducible] private def unique : Unique {j // t j ≤ 0} where
  default := ⟨i, hi⟩
  uniq j := Subtype.ext (by_contra fun h => (ht j.val h).not_ge j.prop)

theorem dim_coord_except_one : (coord t).dim = 1 := by
  let := unique hi ht
  simp [dim_coord]

theorem pd_coord_except_one (A : Herm ι ℝ) :
    (coord t).PD A ↔ 0 < A i i := by
  let := unique hi ht
  rw [pd_coord, Herm.pd_iff_unique, Herm.det_of_unique]; rfl

variable [DecidableEq ι]

theorem b_coord_except_one : (coord t).b = ∏ j ∈ Finset.univ.erase i, t j := by
  rw [b_coord]; refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext j
  by_cases h : j = i
  · simp [h, hi]
  · simp [h, ht _ h]

theorem val_coord_except_one (A : Herm ι ℝ) :
    (coord t).val A = (∏ j ∈ Finset.univ.erase i, t j) * A i i := by
  let := unique hi ht
  rw [val_coord_eq_b, b_coord_except_one hi ht, Herm.det_of_unique]; rfl

theorem cap_coord_except_one (A : Herm ι ℝ) :
    (coord t).cap A = (∏ j ∈ Finset.univ.erase i, t j) * max (A i i) 0 := by
  rcases lt_or_ge 0 (A i i) with h | h
  · rw [((pd_coord_except_one hi ht A).mpr h).cap_eq_val,
      val_coord_except_one hi ht, max_eq_left h.le]
  · rw [cap_of_not ((pd_coord_except_one hi ht A).not.mpr h.not_gt),
      max_eq_right h, mul_zero]

end Face

theorem Face.pd_erase_coord {ι : Type*} [Finite ι] {t : ι → ℝ}
    (ht : ∀ i, 0 < t i) (i) (A : Herm ι ℝ) :
    ((coord t).erase (.coord i)).PD A ↔ 0 < A i i := by
  classical
  let := Fintype.ofFinite ι
  let s := Function.update t i 0
  have hi : s i ≤ 0 := (Function.update_self ..).le
  have he (j : ι) (hne : j ≠ i) : t j = s j :=
    (Function.update_of_ne hne ..).symm
  rw [erase_coord hi he, pd_coord_except_one hi (fun j h => (ht j).trans_eq (he j h))]

namespace C05

variable {ι : Bool → Type}

theorem DWall.cost_coord_diag (b) (i : ι b) :
    (coord (ι := ι) b i).cost b i i = 1 := by
  classical
  rw [cost_coord, DWidth.single_same, Col.sq_eq, Col.vec_axis, Herm.outer_apply]
  simp

namespace DFace
section

variable [∀ b, Finite (ι b)] {s t : ∀ b, ι b → ℝ}

theorem cost_coord (t : ∀ b, ι b → ℝ) :
    (coord t).cost = DWidth.diag (fun b i => max 0 (t b i)) :=
  funext fun _ => Face.cost_coord _

theorem cost_coord_nonneg (ht : ∀ b i, 0 ≤ t b i) :
    (coord t).cost = DWidth.diag t :=
  funext fun b => Face.cost_coord_nonneg (ht b)

theorem critical_coord {W : DWidth ι}
    (ht : ∀ b i, 0 < t b i)
    (hs : ∀ b i, 0 < s b i → t b i = s b i)
    (he : ∀ b i j, s b i ≤ 0 → s b j ≤ 0 → W b i j = (Herm.diag (t b)) i j) :
    (coord s).Critical W (coord t) := by
  refine ⟨coord_subset_coord hs, point_coord.mpr ht, ?_⟩
  rw [cost_coord_nonneg (fun b i => (ht b i).le)]
  refine funext fun b => Face.eff_eq_coord.mpr ?_
  ext i j
  exact he b i.val j.val i.prop j.prop

theorem pd_erase_coord (ht : ∀ b i, 0 < t b i) (b) (i) (W) :
    ((coord t).erase (.coord b i)).PD W ↔ 0 < W b i i := by
  have hp :
      (((coord t).erase (.coord b i)) b).PD (W b) ↔ 0 < W b i i := by
    rw [DWall.coord, erase_mk, coord_apply, Face.pd_erase_coord (ht b)]
  refine ⟨fun h => hp.mp (h b), fun h c => ?_⟩
  by_cases he : c = b
  · exact he.symm ▸ hp.mpr h
  · rw [erase_ne _ he]
    exact (point_coord.mpr ht).pd W c

private theorem nil_erase_coord (ht : ∀ b i, 0 < t b i) (b) (i) (W) :
    ((coord t).erase (.coord b i)).cap
      (W - (coord t).thick (.coord b i) • (DWall.coord (ι := ι) b i).cost) = 0 ↔
      W b i i ≤ t b i := by
  rw [cap_eq_zero_iff, pd_erase_coord ht, not_lt, thick_coord, max_eq_right (ht b i).le]
  change W b i i - t b i * (DWall.coord (ι := ι) b i).cost b i i ≤ 0 ↔ _
  rw [DWall.cost_coord_diag, mul_one, sub_nonpos]

theorem large_coord_iff {f : DFace ι} {W} (hs : f.Subset (coord t))
    (ht : ∀ b i, 0 < t b i) :
    f.Large W (coord t) ↔
      ∀ b i, .coord b i ∉ f.support → W b i i ≤ t b i :=
  ⟨fun h b i hi => (nil_erase_coord ht b i W).mp
      (h.nil _ (coord_mem_coord.mpr (ht b i)) hi),
    fun h => ⟨hs, point_coord.mpr ht, fun w hw hn => by
      obtain ⟨b,i,_,rfl⟩ := mem_support_coord.mp hw
      exact (nil_erase_coord ht b i W).mpr (h b i hn)⟩⟩

theorem large_coord {W : DWidth ι}
    (ht : ∀ b i, 0 < t b i)
    (hs : ∀ b i, 0 < s b i → t b i = s b i)
    (hd : ∀ b i, s b i ≤ 0 → W b i i ≤ t b i) :
    (coord s).Large W (coord t) :=
  (large_coord_iff (coord_subset_coord hs) ht).mpr fun b i hi =>
    hd b i (not_lt.mp (coord_mem_coord.not.mp hi))

end

section

variable [∀ b, Fintype (ι b)] {t : ∀ b, ι b → ℝ}

theorem b_coord (t : ∀ b, ι b → ℝ) :
    (coord t).b =
      (∏ i with 0 < t false i, t false i) * (∏ i with 0 < t true i, t true i) :=
  congrArg₂ (· * ·) (Face.b_coord _) (Face.b_coord _)

theorem b_coord_pos (ht : ∀ b i, 0 < t b i) :
    (coord t).b = (∏ i, t false i) * (∏ i, t true i) :=
  congrArg₂ (· * ·) (Face.b_coord_pos (ht false)) (Face.b_coord_pos (ht true))

theorem cap_coord_pos (ht : ∀ b i, 0 < t b i) (W) :
    (coord t).cap W = (∏ i, t false i) * (∏ i, t true i) := by
  rw [(point_coord.mpr ht).cap, b_coord_pos ht]

end
end DFace

theorem DWidth.exists_cost_diag [∀ b, Finite (ι b)]
    {t : ∀ b, ι b → ℝ} (ht : ∀ b i, 0 < t b i) :
    ∃ p : DFace ι, p.Point ∧ p.cost = diag t :=
  ⟨_, DFace.point_coord.mpr ht, DFace.cost_coord_nonneg (fun b i => (ht b i).le)⟩

end C05
end OAI.NumberTheory.BSD

/-! ## Coordinate splits -/

namespace OAI.NumberTheory.BSD

namespace Face

variable {ι κ : Type*} [Finite ι] [Finite κ]

theorem eq_coord {F : Face ι ℝ} {t : ι → ℝ}
    (ht : ∀ i, F.thick (.coord i) = max 0 (t i))
    (hw : ∀ w ∈ F.support, w ∈ Set.range Wall.coord) :
    F = coord t := by
  ext w
  by_cases h : w ∈ Set.range Wall.coord
  · obtain ⟨i, rfl⟩ := h; rw [ht, thick_coord]
  · rw [thick_coord_out _ h]
    by_contra hn
    exact h (hw w (mem_support.mpr hn))

theorem pad_coord (e : ι ↪ κ) {s : ι → ℝ} {t : κ → ℝ}
    (hin : ∀ i, t (e i) = s i) (hout : ∀ j, j ∉ Set.range e → t j ≤ 0) :
    (coord s).pad e = coord t := by
  have hs (w) (hw : w ∈ ((coord s).pad e).support) :
      ∃ i, Wall.coord (e i) = w := by
    obtain ⟨u,hu,rfl⟩ := mem_support_pad.mp hw
    obtain ⟨i,_,rfl⟩ := (mem_support_coord ..).mp hu
    exact ⟨i, (Wall.pad_coord ..).symm⟩
  refine eq_coord (fun j => ?_) (fun w hw => (hs w hw).elim fun i hi => ⟨_,hi⟩)
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    rw [← Wall.pad_coord, pad_apply, thick_coord, hin]
  rw [max_eq_left (hout j h)]
  by_contra hn
  obtain ⟨i,hi⟩ := hs _ (mem_support.mpr hn)
  exact h ⟨i, Wall.coord_injective hi⟩

theorem block_coord (s : ι → ℝ) (t : κ → ℝ) :
    (coord s).block (coord t) = coord (Sum.elim s t) := by
  apply eq_coord
  · rintro (i|j)
    · rw [show Sum.inl i = Function.Embedding.inl i from rfl,
          ← Wall.pad_coord, block_apply_left, thick_coord]
      rfl
    · rw [show Sum.inr j = Function.Embedding.inr j from rfl,
          ← Wall.pad_coord, block_apply_right, thick_coord]
      rfl
  · intro w hw
    rcases (mem_support_block ..).mp hw with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · obtain ⟨i,_,rfl⟩ := (mem_support_coord ..).mp hu
      exact ⟨_, (Wall.pad_coord ..).symm⟩
    · obtain ⟨i,_,rfl⟩ := (mem_support_coord ..).mp hu
      exact ⟨_, (Wall.pad_coord ..).symm⟩

end Face

namespace C05

variable {ι κ σ : Bool → Type} [∀ b, Finite (ι b)] [∀ b, Finite (κ b)]
variable [∀ b, Finite (σ b)] {s : ∀ b, ι b → ℝ} {t : ∀ b, κ b → ℝ}

namespace DFace

theorem pad_coord (e : DInc ι κ)
    (hin : ∀ b i, t b (e b i) = s b i) (hout : ∀ b j, j ∉ Set.range (e b) → t b j ≤ 0) :
    (coord s).pad e = coord t :=
  funext fun b => Face.pad_coord (e b) (hin b) (hout b)

theorem block_coord (s : ∀ b, ι b → ℝ) (t : ∀ b, κ b → ℝ) :
    (coord s).block (coord t) = coord (fun b => Sum.elim (s b) (t b)) :=
  funext fun b => Face.block_coord (s b) (t b)

end DFace

open DFace

theorem DEquiv.lift_coord (e : DEquiv ι κ) (hin : ∀ b i, t b (e b i) = s b i) :
    (coord s).lift e.toIso.toEmb = coord t :=
  pad_coord e.toInc hin (fun b j h => (h ((e b).surjective j)).elim)

theorem DEquiv.joinFace_coord (e : DEquiv (DSum ι κ) σ)
    {u : ∀ b, σ b → ℝ}
    (hl : ∀ b i, u b (e b (.inl i)) = s b i)
    (hr : ∀ b j, u b (e b (.inr j)) = t b j) :
    e.toIso.joinFace (coord s) (coord t) = coord u := by
  rw [DIso.joinFace_eq, block_coord]
  apply e.lift_coord
  rintro b (i|j)
  · exact hl b i
  · exact hr b j

end C05
end OAI.NumberTheory.BSD
