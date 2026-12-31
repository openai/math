module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Stack
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Provision

/-!
# Concrete readings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {I J : Type} {X U : C} {Y : I → C} {V : J → C}

variable {r : Rank C} {q : Rank D} {F : TFun C D}

namespace Stock

variable (S : Stock r)

/-- Weight a at scale c. -/
def target (c a : ℝ) : unitInterval :=
  ⟨max (min (a / c) 1) 0, le_max_right .., max_le (min_le_right ..) zero_le_one⟩

def bid (c a : ℝ) : Scalars C := S.coin (target c a)

@[simp] lemma bid_zero (c) : S.bid c 0 = 0 := by
  rw [bid, show target c 0 = 0 by ext; simp [target], S.zero]

lemma bid_top {c} (hc : 0 < c) : S.bid c c = 1 := by
  rw [bid, show target c c = 1 by ext; simp [target, hc.ne'], S.one]

lemma cost_coin (x) : cost r (S.coin x) = (x : ℝ) := S.value x

lemma cost_bid {c a} (hc : 0 < c) (ha : a ≤ c) :
    c * cost r (S.bid c a) = max a 0 := by
  rw [bid, S.cost_coin]
  change c * max (min (a / c) 1) 0 = _
  rw [min_eq_left ((div_le_one hc).mpr ha), mul_max_of_nonneg _ _ hc.le,
    mul_div_cancel₀ _ hc.ne', mul_zero]

lemma multiple {a b} (h : a ≤ b) : ∃ s, S.coin a = s * S.coin b := by
  by_cases hb : (b : ℝ) = 0
  · have : a = b := h.antisymm (show (b : ℝ) ≤ a by rw [hb]; exact a.2.1)
    exact ⟨1, by simp [this]⟩
  let x : unitInterval := ⟨(a : ℝ) / b, div_nonneg a.2.1 b.2.1,
    (div_le_one (lt_of_le_of_ne b.2.1 (Ne.symm hb))).mpr h⟩
  exact ⟨S.coin x, ((congrArg S.coin (show x * b = a from Subtype.ext
    (div_mul_cancel₀ _ hb))).symm.trans (S.mul ..))⟩

lemma supply {c a b} (hc : 0 < c) (h : a ≤ b) (f : Mor X U) :
    Supplied (byScalar (S.bid c a) f) (byScalar (S.bid c b) f) := by
  have le : target c a ≤ target c b :=
    max_le_max (min_le_min (div_le_div_of_nonneg_right h hc.le) le_rfl) le_rfl
  obtain ⟨s, e⟩ := S.multiple le
  rw [bid, e, mul_scalar]
  exact supplied_scalar ..

end Stock

variable [Finite I] {A : Rows X Y} {z : I → ℝ}

lemma bid_reading (h : r.Keeps q F) (S : Stock q) (A : Rows X Y)
    {c : ℝ} (hc : 0 < c) (hz : ∀ i, z i ≤ c) :
    Reading r A z (c * height q (color (travel F A) (fun i => S.bid c (z i)))) :=
  .eval h _ hc.le (fun i => S.cost_bid hc (hz i))

lemma exists_cap (z : I → ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ i, z i ≤ c := by
  obtain ⟨b, h⟩ := (Set.finite_range z).bddAbove
  exact ⟨max b 1, zero_lt_one.trans_le (le_max_right ..),
    fun i => (h (Set.mem_range_self i)).trans (le_max_left ..)⟩

lemma both_cap [Finite J] (z : I → ℝ) (w : J → ℝ) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, z i ≤ c) ∧ ∀ j, w j ≤ c := by
  obtain ⟨a, pa, za⟩ := exists_cap z
  obtain ⟨b, _, wb⟩ := exists_cap w
  exact ⟨max a b, pa.trans_le (le_max_left ..), fun i => (za i).trans (le_max_left ..),
    fun j => (wb j).trans (le_max_right ..)⟩

lemma entropy_reading (r : Rank C) (A : Rows X Y) (z) :
    Reading r A z (entropy r A z) := by
  obtain ⟨_, _, _, _, h, ⟨S⟩⟩ := provision r
  obtain ⟨_, p, l⟩ := exists_cap z
  exact Classical.epsilon_spec ⟨_, bid_reading h S A p l⟩

lemma Reading.nn {v} (h : Reading r A z v) : 0 ≤ v := by
  cases h with
  | eval _ _ hc _ => exact mul_nonneg hc (height_nn ..)

lemma entropy_nn (r : Rank C) (A : Rows X Y) (z) :
    0 ≤ entropy r A z := (entropy_reading ..).nn

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
