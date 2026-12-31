module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Intrinsic
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Change
import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Fold

/-!
# Basic laws of row entropy
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {I J : Type} {X U : C} {Y : I → C} {V : J → C}
variable [Finite I] [Finite J]

lemma entropy_cts (r : Rank C) (A : Rows X Y) : Continuous (entropy r A) :=
  entropy_joint_cts A (fun _ => r) (fun _ => continuous_const) _ continuous_id

lemma entropy_mono (r : Rank C) (A : Rows X Y) : Monotone (entropy r A) :=
  fun _ _ le => entropy_order A (sup_le_sup le le_rfl) (fun _ => le_rfl)

lemma entropy_clamp (r : Rank C) (A : Rows X Y) (z) :
    entropy r A (z ⊔ 0) = entropy r A z :=
  le_antisymm (entropy_order A (by simp) (fun _ => le_rfl))
    (entropy_mono r A le_sup_left)

variable {r : Rank C} {q : Rank D} {F : TFun C D}

/-- Compute in an extension. -/
lemma entropy_read (h : r.Keeps q F) (A : Rows X Y) {z : I → ℝ}
    (s : I → Scalars D) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ i, c * cost q (s i) = max (z i) 0) :
    entropy r A z = c * height q (color (travel F A) s) :=
  (Reading.eval h s hc hs).eq.symm

lemma entropy_bid (h : r.Keeps q F) (S : Stock q) (A : Rows X Y) {z : I → ℝ}
    {c : ℝ} (hc : 0 < c) (hz : ∀ i, z i ≤ c) :
    entropy r A z = c * height q (color (travel F A) (fun i => S.bid c (z i))) :=
  (bid_reading h S A hc hz).eq.symm

lemma entropy_cash (r : Rank C) (A : Rows X Y) {z : I → ℝ}
    (s : I → Scalars C) (hs : ∀ i, cost r (s i) = z i) :
    entropy r A z = height r (color A s) := by
  have h : r.Keeps r (TFun.id C) := fun _ _ _ => rfl
  rw [entropy_read h A s zero_le_one, one_mul]
  · rfl
  · intro i
    rw [one_mul, ←hs, max_eq_left (cost_nonneg ..)]

lemma entropy_natural (h : r.Keeps q F) (A : Rows X Y) (z) :
    entropy q (travel F A) z = entropy r A z := by
  obtain ⟨_, _, p, G, h', ⟨S⟩⟩ := provision q
  have k : r.Keeps p (F.seq G) := fun _ _ f => (h' _).trans (h f)
  obtain ⟨_, hc, hz⟩ := exists_cap z
  rw [entropy_bid h' S _ hc hz, entropy_bid k S _ hc hz]
  rfl

lemma entropy_scale (r : Rank C) (A : Rows X Y) {a : ℝ} (ha : 0 ≤ a) (z) :
    entropy r A (a • z) = a * entropy r A z := by
  obtain ⟨_, _, _, _, h, ⟨S⟩⟩ := provision r
  obtain ⟨c, hc, hz⟩ := exists_cap z
  rw [entropy_bid h S _ hc hz, ←mul_assoc]
  apply entropy_read h _ _ (mul_nonneg ha hc.le)
  intro i
  rw [mul_assoc, S.cost_bid hc (hz i), mul_max_of_nonneg _ _ ha, mul_zero]
  rfl

lemma entropy_joint (r : Rank C) (A : Rows X Y) (B : Rows U V)
    {z w} (hz : 0 ≤ z) (hw : 0 ≤ w) :
    entropy r (joint A B) (grid z w) = entropy r A z * entropy r B w := by
  obtain ⟨_, _, _, _, h, ⟨S⟩⟩ := provision r
  obtain ⟨c, hc, l, m⟩ := both_cap z w
  rw [entropy_bid h S A hc l, entropy_bid h S B hc m,
    mul_mul_mul_comm, ←colored_joint]
  apply entropy_read h _ _ (mul_nonneg hc.le hc.le)
  intro p
  rw [cost_mul, mul_mul_mul_comm, S.cost_bid hc (l _), S.cost_bid hc (m _),
    max_eq_left (show 0 ≤ grid z w p from grid_nonneg hz hw p)]
  exact congrArg₂ (· * ·) (max_eq_left (hz _)) (max_eq_left (hw _))

lemma entropy_sub (r : Rank C) (A : Rows X Y) (z w) :
    entropy r A (z ⊓ w) + entropy r A (z ⊔ w) ≤ entropy r A z + entropy r A w := by
  obtain ⟨_, _, _, _, h, ⟨S⟩⟩ := provision r
  obtain ⟨c, hc, l, m⟩ := both_cap z w
  have lc (i) : (z ⊓ w) i ≤ c := inf_le_of_left_le (l _)
  have mc (i) : (z ⊔ w) i ≤ c := sup_le (l _) (m _)
  rw [entropy_bid h S A hc lc, entropy_bid h S A hc mc,
    entropy_bid h S A hc l, entropy_bid h S A hc m, ←mul_add, ←mul_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply height_split
  · exact fun i => S.supply hc (min_le_left (z i) (w i)) _
  · exact fun i => S.supply hc (min_le_right (z i) (w i)) _
  · intro i
    rcases le_total (w i) (z i) with a|a
    · exact Or.inl (S.supply hc (max_le le_rfl a) _)
    · exact Or.inr (S.supply hc (max_le a le_rfl) _)

lemma entropy_shape (r : Rank C) (A : Rows X Y) : Shape (entropy r A) where
  cont := entropy_cts ..
  nn := entropy_nn r A
  mono := entropy_mono ..
  scale := entropy_scale r A
  sub := entropy_sub r A
  add z w := by
    rw [← entropy_clamp r A z, ← entropy_clamp r A w]
    have l : z + w ≤ (z ⊔ 0) + (w ⊔ 0) := add_le_add le_sup_left le_sup_left
    refine (entropy_mono r A l).trans ?_
    exact fold_subadd _ (entropy_cts ..) (fun _ => entropy_scale r A)
      (entropy_sub r A) _ _ le_sup_right le_sup_right

lemma entropy_le (r : Rank C) {A : Rows X Y} {B : Rows U V}
    {z : I → ℝ} {w : J → ℝ} (t : Mor X U)
    (h : ∀ i, z i = 0 ∨ ∃ j, z i = w j ∧ Supplied (A i) (t ≫ₐ B j)) :
    entropy r A z ≤ entropy r B w := by
  obtain ⟨_, _, _, F, k, ⟨S⟩⟩ := provision r
  obtain ⟨c, hc, l, m⟩ := both_cap z w
  rw [entropy_bid k S A hc l, entropy_bid k S B hc m]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply height_le _ (F.map t)
  intro i
  rcases h i with e|⟨j, e, g, h⟩
  · left; simp [color, e]
  · right
    exact ⟨j, F.map g, by
      rw [color, color, travel, travel, e, h, AF.map_seq, AF.map_seq, seq_scalar, scalar_seq]⟩

lemma entropy_same (r : Rank C) {A : Rows X Y} {B : Rows U V}
    {z : I → ℝ} {w : J → ℝ} (e : I ≃ J) (t : IsoA X U)
    (p : ∀ i, IsoA (Y i) (V (e i)))
    (h : ∀ i, A i ≫ₐ (p i).hom = t.hom ≫ₐ B (e i)) (l : ∀ i, z i = w (e i)) :
    entropy r A z = entropy r B w := by
  obtain ⟨_, _, _, F, k, ⟨S⟩⟩ := provision r
  obtain ⟨c, hc, l', m⟩ := both_cap z w
  rw [entropy_bid k S A hc l', entropy_bid k S B hc m]
  apply congrArg (c * ·)
  refine height_same _ e (F.iso t) (fun i => F.iso (p i)) (fun i => ?_)
  simp only [color, travel, AF.iso, l, scalar_seq, seq_scalar, ←AF.map_seq, h]

lemma entropy_color (r : Rank C) (A : Rows X Y) (s : I → Scalars C) (z) :
    entropy r (color A s) z = entropy r A (fun i => z i * cost r (s i)) := by
  obtain ⟨_, _, _, F, k, ⟨S⟩⟩ := provision r
  obtain ⟨c, hc, l⟩ := exists_cap z
  rw [entropy_bid k S _ hc l]
  have e : color (travel F (color A s)) (fun i => S.bid c (z i)) =
      color (travel F A) (fun i => S.bid c (z i) * F.mapUnit (s i)) := by
    funext i
    simp [color, travel, map_scalar, mul_scalar]
  rw [e]
  symm
  apply entropy_read k _ _ hc.le
  intro i
  rw [cost_mul, cost_mapUnit k, ←mul_assoc, S.cost_bid hc (l i),
    max_mul_of_nonneg _ _ (cost_nonneg ..), zero_mul]

lemma height_le_sum [Fintype I] (r : Rank C) (A : Rows X Y) :
    height r A ≤ ∑ i, cost r (A i) := by
  classical
  let B (j : I) : Rows X Y := fun i => if i = j then A i else 0
  have e : ∑ j, B j = A := by funext i; simp [B]
  refine ((show height r A ≤ ∑ j, height r (B j) from
    (congrArg _ e).symm.le.trans (height_sum ..))).trans (Finset.sum_le_sum ?_)
  intro j _
  apply height_le_cost
  intro i
  unfold B
  split
  · subst i; exact .refl _
  · exact supplied_zero _

lemma entropy_row (r : Rank C) (A : Rows X Y) (z : I → ℝ) (i) :
    max (z i) 0 * cost r (A i) ≤ entropy r A z := by
  obtain ⟨_, _, q, F, k, ⟨S⟩⟩ := provision r
  obtain ⟨c, hc, l⟩ := exists_cap z
  rw [entropy_bid k S _ hc l]
  have e := height_row q (color (travel F A) (fun i => S.bid c (z i))) i
  rw [← S.cost_bid hc (l i), mul_assoc, ←cost_map k, ←cost_scalar]
  exact mul_le_mul_of_nonneg_left e hc.le

lemma entropy_le_sum [Fintype I] (r : Rank C) (A : Rows X Y) (z) :
    entropy r A z ≤ ∑ i, max (z i) 0 * cost r (A i) := by
  obtain ⟨_, _, q, F, k, ⟨S⟩⟩ := provision r
  obtain ⟨c, hc, l⟩ := exists_cap z
  rw [entropy_bid k S _ hc l]
  refine (mul_le_mul_of_nonneg_left (height_le_sum ..) hc.le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [color, travel, cost_scalar, cost_map k, ←mul_assoc, S.cost_bid hc (l i)]

lemma entropy_delta (r : Rank C) (A : Rows X Y) (z w) :
    |entropy r A z - entropy r A w| ≤ entropy r A (fun i => |z i - w i|) := by
  refine abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
  · refine le_trans ?_ ((entropy_shape r A).add ..)
    exact entropy_mono r A (fun i => sub_le_iff_le_add.mp (le_abs_self _))
  · refine le_trans ?_ ((entropy_shape r A).add ..)
    apply entropy_mono
    intro i
    change w i ≤ |z i - w i| + z i
    rw [abs_sub_comm]
    exact sub_le_iff_le_add.mp (le_abs_self _)

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
