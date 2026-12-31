module

public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# Gap scaling

An unbundled predicate for lattice homomorphisms scaling rank
differences. Includes restriction to an independent mask.
-/

@[expose] public section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

variable {α β γ : Type*} [Lattice α] [Ranked α] [Lattice β] [Ranked β] [Lattice γ] [Ranked γ]

/-- Scales all gaps by the factor `s`. -/
structure ScalesGap (s : ℝ) (f : α → β) : Prop where
  map_gap (x y : α) : gap (f x) (f y) = gap x y * s

namespace ScalesGap

variable {s t u : ℝ} {f : α → β} (hf : ScalesGap s f)
include hf

lemma mono : Monotone f := by
  intro x y h
  rw [← gap_eq_zero, hf.map_gap, gap_eq_zero.mpr h, zero_mul]

lemma map_rdist (x y : α) : rdist (f x) (f y) = rdist x y * s := by
  rw [rdist, hf.map_gap, hf.map_gap, rdist, add_mul]

lemma map_diff (x y : α) : rk (f x) - rk (f y) = (rk x - rk y) * s := by
  have h : gap (f x) (f y) - gap (f y) (f x) = (gap x y - gap y x) * s := by
    rw [hf.map_gap, hf.map_gap, sub_mul]
  rwa [gap, gap, inf_comm, sub_sub_sub_cancel_right, gap, gap, inf_comm,
    sub_sub_sub_cancel_right] at h

lemma inf (x y : α) : f (x ⊓ y) = f x ⊓ f y := by
  refine eq_of_le_of_rk_ge (le_inf (hf.mono inf_le_left) (hf.mono inf_le_right)) ?_
  rw [← sub_le_sub_iff_left (rk (f x)), hf.map_diff, ← gap, ← gap, hf.map_gap]

lemma sup (x y : α) : f (x ⊔ y) = f x ⊔ f y := by
  refine (eq_of_le_of_rk_ge (sup_le (hf.mono le_sup_left) (hf.mono le_sup_right)) ?_).symm
  rw [← sub_le_sub_iff_right (rk (f y)), hf.map_diff, ← gap_eq, ← gap_eq, hf.map_gap]

lemma le_iff (hs : s ≠ 0) (x y : α) : f x ≤ f y ↔ x ≤ y := by
  rw [← gap_eq_zero, hf.map_gap, mul_eq_zero, or_iff_left hs, gap_eq_zero]

lemma comp {g : γ → α} (hg : ScalesGap t g) : ScalesGap (t * s) (f ∘ g) :=
  ⟨fun x y => by rw [Function.comp_apply, Function.comp_apply, hf.map_gap, hg.map_gap, mul_assoc]⟩

omit hf in
lemma of_inf (hi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hd : ∀ x y, rk (f x) - rk (f y) = (rk x - rk y) * s) :
    ScalesGap s f :=
  ⟨fun x y => by rw [gap, gap, ← hi, hd]⟩

omit hf in
lemma of_sup (hs : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hd : ∀ x y, rk (f x) - rk (f y) = (rk x - rk y) * s) :
    ScalesGap s f :=
  ⟨fun x y => by rw [gap_eq, gap_eq, ← hs, hd]⟩

lemma restrict (k : β) (h : ∀ x, rk (f x ⊓ k) = rk x * t) :
    ScalesGap t (fun x => f x ⊓ k) :=
  of_inf (fun x y => by rw [hf.inf, inf_inf_distrib_right])
    (fun x y => by rw [h, h, sub_mul])

variable {k l : β}

lemma union (h : ScalesGap t (fun x => f x ⊓ k)) :
    ScalesGap (s - t) (fun x => f x ⊔ k) := by
  refine of_sup (fun x y => by rw [hf.sup, sup_sup_distrib_right]) ?_
  intro x y
  have hd (z : α) : rk (f z ⊔ k) = rk (f z) + rk k - rk (f z ⊓ k) :=
    eq_sub_iff_add_eq.mpr (rk_sup_add_rk_inf ..)
  rw [hd, hd, mul_sub, ← hf.map_diff, ← h.map_diff]
  rw [sub_sub_sub_comm, add_sub_add_right_eq_sub]

omit hf in
lemma layer (hk : ScalesGap t (fun x => f x ⊓ k)) (hl : ScalesGap u (fun x => f x ⊓ l))
    (h : k ≤ l) :
    ScalesGap (u - t) (fun x => f x ⊓ l ⊔ k) :=
  hl.union (by simpa only [inf_assoc, inf_of_le_right h] using hk)

end ScalesGap

end OAI.Combinatorics.Langlands
