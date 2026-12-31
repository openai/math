module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Bins
public import OAI.NumberTheory.Langlands.BlochKato.TP.Separation
public import OAI.NumberTheory.Langlands.BlochKato.TP.Label
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# From switched columns to a quiet binning
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Label Bins

def third (m : ℤ) : Fin 3 := ⟨(m % 3).toNat, by omega⟩

lemma cover {m n : ℤ} (lt : m < n) (h : third m = third n) (k) :
    farther false m k ∨ farther true n k := by
  have : (m % 3).toNat = (n % 3).toNat := congrArg Fin.val h
  change m+2 ≤ k ∨ k+2 ≤ n
  omega

def mid : Band := ⟨1/4,1/2,by norm_num, by norm_num, by norm_num⟩

variable {R : Type} [CommRing R]

theorem small_if_mid_zero (A : Spectrum R) {x : A.Trunc}
    (h : IsIdempotentElem x) (z : A.slice mid x.val = 0) :
    A.cut (1 / 2) x.val = x.val := by

  let B := A.onTrunc
  let y := B.cut (1/2) x
  have cut : y = B.cut (1/4) x := Spectrum.Trunc.ext (sub_eq_zero.mp z)
  have lo : B.cut (1/2) (y*y) = y*y := by
    rw [cut, show (1/2 : ℝ) = 1/4+1/4 by norm_num]
    exact (B.below_cut ..).mul (B.below_cut ..)
  have hy : y*y = y := by
    rw [← lo]
    dsimp [y]
    rw [B.cut_mul_cut_cut, h.eq]
  have up : B.Above (1/2) (x-y) := by
    change B.cut _ (x-B.cut _ x) = 0
    rw [map_sub, B.cut_cut, min_self, sub_self]
  have through (t) : B.cut 1 t = t := Spectrum.Trunc.ext t.below
  have hh : (x-y)*(x-y) = 0 := by
    rw [← through ((x-y)*(x-y)), show (1:ℝ) = 1/2+1/2 by norm_num]
    exact B.mul_above_nonneg (by norm_num) (by norm_num) up up
  have eq : y = x := by
    -- (x-y)^3=x−y
    linear_combination (x + 1 - 3*y) * h.eq - (y+1-3*x) * hy - (x-y) * hh
  exact congrArg Spectrum.Trunc.val eq

private lemma cell_image {R α β : Type} [CommRing R] [DecidableEq β]
    (x : Label R α) (f : α → β) {s : Finset α}
    (hs : ∀ p, x p ∈ s) (b : β) :
    cell (x.map f) b = ∑ a ∈ s with f a = b, cell x a := by
  rw [cell_lookup]
  change lookup R (x.map fun a => if f a = b then 1 else 0) = _
  rw [lookup_map x _ hs, Finset.sum_filter]
  simp [mul_ite]

variable {U d α : Type} [Fintype α] [Fintype d] [AddCommGroup U] [Lattice U] [IsReduced R]

theorem ternary {B : Budget R U}
    (x : Label B.Trunc α) (f : α → ℤ)
    (he : Panel B.inside (cell x))
    (orth : B.Orth mid)
    (scr : ∀ m ∈ Set.range f, ∀ u, Screens B.inside d (cell x)
      ({a | f a = m}) (fun a => farther u m (f a)))
    (third_zero : ∀ b, B.slice mid (cell ((x.map f).map third) b).val = 0)
    (m : ℤ) :
    B.cut (1/2) (cell (x.map f) m).val = (cell (x.map f) m).val := by
  refine small_if_mid_zero _ (cell_idem ..) ?_
  let σ : B.Trunc →+ R := (B.slice mid).comp B.truncVal
  let z m := σ (cell (x.map f) m)
  let s := Finset.univ.image f
  have hs p : (x.map f) p ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)

  by_cases hm : m ∈ s
  swap
  · have : cell (x.map f) m = 0 := by
      refine cell_eq_zero .. |>.mpr ?_
      rintro ⟨p,hp⟩; exact hm (hp ▸ hs p)
    change σ (cell (x.map f) m) = 0
    rw [this, map_zero]
  have pair {i j} (hi : i ∈ s) (hj : j ∈ s) (lt : i < j) (eq : third i = third j) :
      z i * z j = 0 := by
    have r (k) (hk : k ∈ s) : k ∈ Set.range f :=
      let ⟨_, _, h⟩ := Finset.mem_image.mp hk; ⟨_,h⟩
    unfold z
    rw [cell_image x _ (s := Finset.univ) (fun _ => Finset.mem_univ _),
        cell_image x _ (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    exact Screens.slice_zero he orth le_rfl
      (scr i (r _ hi) false) (scr j (r _ hj) true) (fun k => cover lt eq _)
  have sum : ∑ i ∈ s with third i = third m, z i = 0 := by
    unfold z
    rw [← map_sum, ← cell_image _ _ hs]
    exact third_zero _
  refine IsNilpotent.eq_zero ⟨2, ?_⟩
  change z m ^ 2 = 0
  have mul := congr_arg (· * z m) sum
  rw [Finset.sum_mul, Finset.sum_eq_single m] at mul
  · rw [sq, mul, zero_mul]
  · intro i hi ne
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    rcases ne.lt_or_gt with lt | gt
    · exact pair hi hm lt h
    · rw [mul_comm]; exact pair hm hi gt h.symm
  · simp [hm]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
