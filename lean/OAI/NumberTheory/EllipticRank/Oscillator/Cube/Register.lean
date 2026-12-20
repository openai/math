module
public import OAI.NumberTheory.EllipticRank.Oscillator.Cube.Worst

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {m n d i j : ℕˢ}

@[internal] def lo (m j : ℕˢ) : ℕˢ := ★(j % 2^m)
@[internal] def hi (m j : ℕˢ) : ℕˢ := ★(j / 2^m)

theorem lo_lt (m j : ℕˢ) : lo m j < 2^m := by
  standardize; norm_num; exact Nat.mod_lt _ (by positivity)

theorem hi_lt (h : j < 2^(m+n)) : hi m j < 2^n := by
  standardize with h; norm_num at *
  rwa [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]

theorem lo_join (h : i < 2^m) (j : ℕˢ) : lo m (i+2^m*j) = i := by
  standardize with h; norm_num at *; exact Nat.mod_eq_of_lt h

theorem hi_join (h : i < 2^m) (j : ℕˢ) : hi m (i+2^m*j) = j := by
  standardize with h; norm_num at *
  rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]

variable {A : Arena topS} {V : A.Obj} [Oven V]

theorem bake_zip (a : m+n ≤ full) (f : ℕˢ → ℕˢ → V.Pt) (lf : Legal f) :
    bake (m+n) (fun j => f (lo m j) (hi m j)) =
      bake m (fun i => bake n (f i)) := by
  rw [bake_append a (by legal)]
  refine bake_congr (by legal) (by legal) (fun i h => ?_)
  simp only [lo_join h,hi_join h]

theorem bake_pad (a : d ≤ full) (b : m ≤ d) {f : ℕˢ → V.Pt} (lf : Legal f) :
    bake d (fun j => f (lo m j)) = bake m f := by
  obtain ⟨n,rfl⟩ : ∃ n, d = m+n := by standardize with b; exact ⟨d-m,by omega⟩
  have h : n ≤ full := by standardize with a; omega
  simpa only [bake_const h] using bake_zip a (fun i _ => f i) (by legal)

theorem bake_stutter (a : m+n ≤ full) {f : ℕˢ → V.Pt} (lf : Legal f) :
    bake (m+n) (fun j => f (hi m j)) = bake n f :=
  (bake_zip a (fun _ j => f j) (by legal)).trans
    (bake_const (by standardize with a; omega) _)
