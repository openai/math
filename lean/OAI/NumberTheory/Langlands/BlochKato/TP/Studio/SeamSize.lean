module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.SeamSymm

/-!
# Seminorm operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem cone_mono {a b : ℝ} (h : a ≤ b) : cone a ≤ cone b :=
  fun _ => mul_le_mul_of_nonneg_right h (abs_nonneg _)

namespace Seam

variable (p q : Seam G) {a : ℝ}

theorem size_bound (ha : a ≤ 4) (j : ℕ) :
    Across (cone a) j p.bal (p.size a j) := by
  have h : Set.Nonempty { C | Across (cone a) j p.bal C} :=
    ⟨_, fun g => (p.bound j g).relax (cone_mono ha)⟩
  intro g
  exact ⟨(p.rapid g).smooth, fun hk x => le_csInf h (fun _ hd => (hd g).est hk x)⟩

theorem size_nonneg (ha : a ≤ 4) (j : ℕ) : 0 ≤ p.size a j :=
  (p.size_bound ha j 1).nonneg

theorem size_mono {b : ℝ} (hab : a ≤ b) (hb : b ≤ 4) {j k : ℕ} (h : j ≤ k) :
    p.size a j ≤ p.size b k :=
  size_le (fun g => ((p.size_bound hb k g).relax (cone_mono hab)).lower h)

theorem weight_mono : Monotone p.weight := fun _ _ h => p.size_mono le_rfl le_rfl h

theorem size_le_weight (ha : a ≤ 4) (j : ℕ) : p.size a j ≤ p.weight j :=
  p.size_mono ha le_rfl le_rfl

theorem size_add_le (ha : a ≤ 4) (j : ℕ) :
    (p + q).size a j ≤ p.size a j + q.size a j := by
  apply size_le
  intro g
  rw [map_add, map_add]
  exact (p.size_bound ha j g).add (q.size_bound ha j g)

theorem size_zero (ha : a ≤ 4) (j : ℕ) : (0 : Seam G).size a j = 0 := by
  refine le_antisymm (size_le ?_) (size_nonneg _ ha _)
  intro g
  rw [map_zero, map_zero]
  exact JetBound.zero

theorem size_neg (ha : a ≤ 4) (j : ℕ) : (-p).size a j = p.size a j := by
  have h (q : Seam G) : (-q).size a j ≤ q.size a j := by
    apply size_le
    intro g
    rw [map_neg, map_neg]
    exact (q.size_bound ha j g).neg
  exact le_antisymm (h p) (by simpa using h (-p))

theorem size_smul_le (ha : a ≤ 4) (r : ℝ) (j : ℕ) :
    (r • p).size a j ≤ |r| * p.size a j := by
  apply size_le
  intro g
  rw [map_smul, map_smul]
  exact (p.size_bound ha j g).smul r

theorem weight_add_le (j : ℕ) :
    (p + q).weight j ≤ p.weight j + q.weight j :=
  p.size_add_le q le_rfl j

@[simp]
theorem weight_neg (j : ℕ) : (-p).weight j = p.weight j := p.size_neg le_rfl j

@[simp]
theorem weight_zero (j : ℕ) : (0 : Seam G).weight j = 0 := size_zero le_rfl j

theorem weight_sub_le (j : ℕ) :
    (p - q).weight j ≤ p.weight j + q.weight j := by
  simpa [sub_eq_add_neg] using weight_add_le p (-q) j

theorem weight_smul_le (r : ℝ) (j : ℕ) :
    (r • p).weight j ≤ |r| * p.weight j := p.size_smul_le le_rfl r j

theorem size_flip (ha : a ≤ 4) (j : ℕ) : p.flip.size a j = p.size a j := by
  have h (q : Seam G) : q.flip.size a j ≤ q.size a j := by
    apply size_le
    rw [bal_flip]
    exact fun g => (q.size_bound ha j g⁻¹).reflect (by simp [cone])
  exact le_antisymm (h p) (by simpa using h p.flip)

end Seam
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
