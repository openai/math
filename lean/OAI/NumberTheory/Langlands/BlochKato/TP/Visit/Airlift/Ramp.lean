module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Capacity

/-!
# Polynomial costs

Take the cut/round scale as a fourth power of big depth `l`.
At volume linear in l, price at most 1/l² per operation,
so even after O(l) operations the price tends to zero.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Filter
open scoped Topology

def lever (l : ℕ) := (l:ℝ)^4
def pad (k l : ℕ) := (k:ℝ)^2 * lever l ^ k
def coupon (l : ℕ) := 1 / (l:ℝ)^2
def Broad (k l : ℕ) (v : ℝ) := k*v ≤ (l:ℝ)^2

variable {k l : ℕ}

lemma lever_two (hl : 2 ≤ l) : 2 ≤ lever l :=
  (show (2:ℝ) ≤ l from by exact_mod_cast hl).trans
    (le_self_pow₀ (by exact_mod_cast (hl.trans' (by decide : 1 ≤ 2))) (by decide))

lemma pad_large (hk : 1 ≤ k) : lever l ^ k ≤ pad k l :=
  le_mul_of_one_le_left (by unfold lever; positivity) (one_le_pow₀ (by exact_mod_cast hk))

lemma pad_one (hk : 1 ≤ k) (hl : 2 ≤ l) : 1 ≤ pad k l :=
  (one_le_pow₀ (by linarith [lever_two hl] : 1 ≤ lever l)).trans (pad_large hk)

lemma coupon_nonneg : 0 ≤ coupon l := by unfold coupon; positivity

lemma Broad.price {v : ℝ} (h : Broad k l v) (hl : 2 ≤ l) :
    k*v / lever l ≤ coupon l := by
  have : 0 < (l:ℝ) := by positivity
  unfold coupon lever
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (by field_simp; exact le_rfl)

/-- (Three x cuts and l y cuts) plus (two roundings). -/
def toll (j l : ℕ) := (j:ℝ) * ((1+3)*coupon l + (1+l)*coupon l)

lemma toll_small (j : ℕ) : Tendsto (toll j) atTop (𝓝 0) := by
  have h : Tendsto (fun l : ℕ => (l:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have g := (((h.pow 2).const_mul (5:ℝ)).add h).const_mul (j:ℝ)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  unfold toll coupon
  field_simp
  ring

lemma eventually_broad (k : ℕ) (v : ℝ) : ∀ᶠ l in atTop, Broad k l v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (max 1 (k*v)))] with l h
  obtain ⟨a,b⟩ := max_le_iff.mp h
  exact b.trans (le_self_pow₀ a (by decide))


open Gait

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

open Studio

lemma broad_sun {b} (hb : ∀ i, 0 < b i) (k : ℕ) (d : Desk K) (eb : d.b = b) (x : ℕ) :
    ∀ᶠ l in atTop, ∀ h : ℕ, h ≤ l → Broad k l (boxVol b (d.sun x h)) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (k * boxVol b (d.sun x 1)))] with l hl h he
  unfold Broad
  rw [sun_capacity hb eb (by positivity), mul_left_comm, sq]
  exact mul_le_mul_of_nonneg (by exact_mod_cast he) hl (by positivity) (by positivity)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
