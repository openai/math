module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Laws

/-!
# Comparing to a scalar row
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {X Y Z W : C}

lemma probe_cash (r : Rank C) (f : Mor X Y) (s t : Scalars C) :
    entropy r (probe f) (duo (cost r s) (cost r t)) =
      cost r (bip.lift (tScalar s X) (byScalar t f)) := by
  rw [entropy_cash _ _ (duo s t) (by rintro (_|_) <;> rfl), height_pair]
  rw [←scalar_id]
  rfl

lemma probe_top (r : Rank C) (f : Mor X Y) :
    entropy r (probe f) (duo 1 1) = (r.dim X : ℝ) := by
  rw [← cost_one r, probe_cash, one_scalar, Mor.one_def, tScalar_aid]
  exact le_antisymm (r.le_dim_dom _) ((supplied_fst _ _).le r)

lemma probe_val (r : Rank C) (f : Mor X Y) :
    entropy r (probe f) (duo 0 1) = cost r f := by
  rw [←cost_one r, ←cost_zero r (tUnit C) (tUnit C), probe_cash,
    one_scalar, tScalar_zero]
  exact le_antisymm (((supplied_zero _).lift (.refl _)).le r)
    ((supplied_snd _ _).le r)

lemma probe_cap (r : Rank C) (f : Mor X Y) {a b c : ℝ} (hc : 0 ≤ c)
    (ha : a ≤ c) (hb : b ≤ c) :
    entropy r (probe f) (duo a b) ≤ c * (r.dim X : ℝ) := by
  rw [←probe_top r f, ←entropy_scale _ _ hc, duo_scale, mul_one]
  exact entropy_mono _ _ (duo_le ha hb)

lemma probe_high (r : Rank C) (f : Mor X Y) {a b : ℝ} (hb : 0 ≤ b)
    (h : b ≤ a) :
    entropy r (probe f) (duo a b) = a * (r.dim X : ℝ) := by
  refine (probe_cap _ _ (hb.trans h) le_rfl h).antisymm ?_
  have l := entropy_row r (probe f) (duo a b) false
  rw [duo_f, max_eq_left (hb.trans h)] at l
  exact l

lemma probe_id (r : Rank C) (X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entropy r (probe (aid X)) (duo a b) = max a b * (r.dim X : ℝ) := by
  rcases le_total b a with h|h
  · rw [max_eq_left h, probe_high _ _ hb h]
  rw [max_eq_right h]
  refine (probe_cap _ _ hb h le_rfl).antisymm ?_
  have l := entropy_row r (probe (aid X)) (duo a b) true
  rw [duo_t, max_eq_left (ha.trans h)] at l
  exact l

lemma probe_scalar (r : Rank C) (s : Scalars C) (f : Mor X Y) (a b) :
    entropy r (probe (byScalar s f)) (duo a b) =
      entropy r (probe f) (duo a (b * cost r s)) := by
  have e : probe (byScalar s f) = color (probe f) (duo 1 s) :=
    funext (by rintro (_|_); exact (one_scalar _).symm; rfl)
  rw [e, entropy_color]
  congr 1
  exact funext (by rintro (_|_) <;> simp [cost_one])

variable {r : Rank C} {q : Rank D} {F : TFun C D}

lemma probe_natural (k : r.Keeps q F) (f : Mor X Y) (z) :
    entropy q (probe (F.map f)) z = entropy r (probe f) z := by
  rw [← entropy_natural k]
  let p : ∀ i, IsoA (duo (F X) (F Y) i) (F (duo X Y i))
    | false => .refl _
    | true => .refl _
  refine entropy_same q (.refl _) (.refl _) p ?_ (fun _ => rfl)
  rintro (_|_)
  · change aid (F X) ≫ₐ aid _ = aid _ ≫ₐ F.map (aid X)
    simp
  · change F.map f ≫ₐ aid _ = aid _ ≫ₐ F.map f
    simp

lemma tail_natural (k : r.Keeps q F) (f : Mor X Y) (a) :
    tail q (F.map f) a = tail r f a := by
  rw [tail, probe_natural k, k.dim]
  rfl

lemma tail_zero (r : Rank C) (f : Mor X Y) : tail r f 0 = cost r f := by
  rw [tail, probe_val, zero_mul, sub_zero]

lemma tail_high (r : Rank C) (f : Mor X Y) {a} (h : 1 ≤ a) : tail r f a = 0 := by
  rw [tail, probe_high _ _ zero_le_one h, sub_self]

lemma tail_cont (r : Rank C) (f : Mor X Y) : Continuous (tail r f) :=
  ((entropy_cts ..).comp (duo_cont continuous_id continuous_const)).sub
    (continuous_id.mul continuous_const)

lemma tail_cash (r : Rank C) (f : Mor X Y) (s : Scalars C) :
    tail r f (cost r s) = cost r (bip.lift (tScalar s X) f) - cost r (tScalar s X) := by
  rw [tail, ←cost_one r, probe_cash, one_scalar]
  have e := cost_scalar r s (aid X)
  rw [scalar_id] at e
  rw [e]
  rfl

lemma diamond_tail_cash (r : Rank C) (s : Scalars C) :
    Diamond (fun f => tail r f (cost r s)) := by
  simp only [tail_cash]
  exact (diamond r).condition _ (tScalar_nat s)

lemma diamond_tail (r : Rank C) {a} (ha : 0 ≤ a) : Diamond (fun f => tail r f a) := by
  rcases le_total 1 a with h|h
  · exact ⟨fun _ _ => tail_high _ _ h, by intros; simp [tail_high _ _ h]⟩
  obtain ⟨_, _, q, F, k, ⟨S⟩⟩ := provision r
  let s := S.coin ⟨a, ha, h⟩
  have d := (diamond_tail_cash q s).pull F.toAF
  simpa only [show cost q s = a from S.value _, tail_natural k] using d

lemma tail_witness (r : Rank C) (f : Mor X Y) {a} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ (D : Ac.{0}) (_inst : Tensor D) (q : Rank D) (F : TFun C D) (s : Scalars D),
      r.Keeps q F ∧ cost q s = a ∧
      cost q (bip.lift (tScalar s _) (F.map f)) = a * (r.dim X : ℝ) + tail r f a := by
  obtain ⟨D, _, q, F, k, ⟨S⟩⟩ := provision r
  let s := S.coin ⟨a, ha, ha'⟩
  have e : cost q s = a := S.value _
  refine ⟨_, _, _, _, s, k, e, ?_⟩
  rw [tail, add_sub_cancel, ←probe_natural k]
  have h := probe_cash q (F.map f) s 1
  rw [e, cost_one, one_scalar] at h
  exact h.symm

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
