module

public import OAI.NumberTheory.HeckeWeil.AR.Arith
public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.HeckeWeil.AR.Shift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

universe u v

variable {ι : Type v} {ν : ι → ℝ}

/-- Core specialization and angle inequality. -/
class AngleAPI : Prop where
  isSpec {ι : Type v} {ν : ι → ℝ} (A : Arith.{u} ν) (i) : IsSpec (A.spec i)
  ht_bot {ι : Type v} {ν : ι → ℝ} (A : Arith.{u} ν) : A.ht ⊥ = 0
  ht_top {ι : Type v} {ν : ι → ℝ} (A : Arith.{u} ν) : A.ht ⊤ = 0
  angle {ι : Type v} {ν : ι → ℝ} (A : Arith.{u} ν)
      (x y : A.L) (s : Finset ι) (t : ι → ℝ) (ht₀ : ∀ i ∈ s, 0 ≤ t i) :
    A.ht (x ⊓ y) + A.ht (x ⊔ y) + (↑(∑ i ∈ s, ν i * defect (A.spec i) x y (t i) : ℝ) : WithTop ℝ) ≤
      A.ht x + A.ht y

namespace IsSpec

variable {L X : Type*} [RankLat L] [ShiftLat X] {S : L → ℝ → X} (h : IsSpec S) {t : ℝ}
include h

theorem nonneg (x : L) (t) : 0 ≤ S x t := (h.bot t).ge.trans (h.mono bot_le t)

theorem cap (x : L) (ht : 0 ≤ t) : InCap 0 t (S x t) :=
  ⟨by simpa using h.nonneg x t, (h.mono le_top t).trans (h.top ht).le⟩

theorem capped (x : L) (t) : Capped (S x t) := by
  rcases le_total 0 t with hp | hn
  · exact (h.cap x hp).capped
  · simp [h.nonpos x hn]

theorem mono_time (x : L) : Monotone (S x) := by
  intro s t hst
  rcases le_total 0 s with hp | hn
  · exact (h.inf_anchor x hp hst).ge.trans inf_le_left
  · exact (h.nonpos x hn).le.trans (h.nonneg x t)

theorem defect_gap (x y : L) (ht : 0 ≤ t) :
    defect S x y t = t * gap x y - gap (S x t) (S y t) := by
  rw [defect, gap, gap, h.len x ht]
  ring

theorem defect_inf (x y : L) (ht : 0 ≤ t) :
    defect S x y t = gap (S x t ⊓ S y t) (S (x ⊓ y) t) := by
  rw [defect, gap, ← h.len _ ht, inf_eq_right.mpr
    (le_inf (h.mono inf_le_left _) (h.mono inf_le_right _))]

theorem defect_sup (x y : L) (ht : 0 ≤ t) :
    defect S x y t = gap (S (x ⊔ y) t) (S x t ⊔ S y t) := by
  rw [defect, gap, inf_eq_right.mpr (sup_le (h.mono le_sup_left _) (h.mono le_sup_right _)),
    h.len _ ht]
  have hv := len_val (S x t) (S y t)
  rw [h.len x ht, h.len y ht] at hv
  linear_combination hv - t * len_val x y

theorem defect_nonneg (x y : L) (ht : 0 ≤ t) : 0 ≤ defect S x y t := by
  rw [h.defect_inf _ _ ht]
  exact gap_nonneg ..

theorem gap_le (x y : L) (ht : 0 ≤ t) : gap (S x t) (S y t) ≤ t * gap x y :=
  sub_nonneg.mp ((h.defect_gap x y ht) ▸ h.defect_nonneg x y ht)

theorem d1_le (x y : L) (ht : 0 ≤ t) : d1 (S x t) (S y t) ≤ t * dist x y := by
  rw [dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (h.gap_le x y ht) (h.gap_le y x ht)

end IsSpec

namespace Arith

variable (A : Arith.{u} ν)

theorem ht_nonneg (x : A.L) : 0 ≤ A.ht x := A.arith.nonneg _

export AngleAPI (isSpec angle ht_bot ht_top)

variable [AngleAPI.{u, v}]

theorem ht_submod : Submod A.ht := by
  intro x y
  simpa using A.angle x y ∅ 0 (by simp)

theorem ht_inf_le (x y : A.L) : A.ht (x ⊓ y) ≤ A.ht x + A.ht y :=
  (le_add_of_nonneg_right (A.ht_nonneg _)).trans (A.ht_submod x y)

theorem ht_sup_le (x y : A.L) : A.ht (x ⊔ y) ≤ A.ht x + A.ht y :=
  (le_add_of_nonneg_left (A.ht_nonneg _)).trans (A.ht_submod x y)

theorem defect_le (x y : A.L) (s : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) :
    (↑(∑ i ∈ s, ν i * defect (A.spec i) x y (t i) : ℝ) : WithTop ℝ) ≤ A.ht x + A.ht y :=
  (le_add_of_nonneg_left (add_nonneg (A.ht_nonneg _) (A.ht_nonneg _))).trans (A.angle x y s t ht)

variable {x y : A.L} {a b t : ℝ}

theorem gap_bound (hx : A.ht x ≤ ↑a) (hy : A.ht y ≤ ↑b)
    (i : ι) (hi : 0 < ν i) (ht : 0 ≤ t) :
    t * gap x y ≤ gap (A.spec i x t) (A.spec i y t) + (a + b) / ν i := by
  rw [add_comm, ← sub_le_iff_le_add, ← (A.isSpec i).defect_gap _ _ ht, le_div_iff₀' hi]
  have := (A.defect_le x y {i} (fun _ => t) (fun _ _ => ht)).trans (add_le_add hx hy)
  rwa [Finset.sum_singleton, ← WithTop.coe_add, WithTop.coe_le_coe] at this

theorem dist_bound (hx : A.ht x ≤ ↑a) (hy : A.ht y ≤ ↑b)
    (i : ι) (hi : 0 < ν i) (ht : 0 ≤ t) :
    t * dist x y ≤ d1 (A.spec i x t) (A.spec i y t) + 2 * ((a + b) / ν i) := by
  have h := A.gap_bound hy hx i hi ht
  rw [add_comm b a] at h
  rw [dist_eq_d1, d1, d1]
  linarith [A.gap_bound hx hy i hi ht]

end Arith
end OAI.NumberTheory.HeckeWeil.AR
