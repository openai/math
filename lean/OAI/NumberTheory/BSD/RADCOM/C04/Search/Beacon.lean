module
public import OAI.NumberTheory.BSD.RADCOM.C04.Search.Path
import OAI.NumberTheory.HeckeWeil.Money

/-! Detecting a hit.

The scores used here are the standardized ones for candidate targets
of one transcript. Their high events form the bin hit event. Also have
marker observations to distinguish this bin. Chernoff estimates for
observables on the hit; conditional signal walk argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Find.Search

open Real OAI.NumberTheory.HeckeWeil.M OAI.NumberTheory.HeckeWeil.M.Gauss MeasureTheory Set

abbrev Offset (g n : ℕ) := Fin (grids g n)
abbrev Bin (n : ℕ) := Fin n

structure Beacon (g n : ℕ) (ι : Type*) where
  z : ℝ
  score : Offset g n → RV ι
  bin : Bin n
  marker : Bin n → RV ι

variable {g n k : ℕ} {ι : Type*}

namespace Beacon
variable (B : Beacon g n ι)

def hit : Set (Sample ι) :=
  {ω | ∃ j, tz g n B.z ≤ B.score j ω}

def lit (b : Bin n) : Set (Sample ι) :=
  {ω | √(T g n) ≤ B.marker b ω}

def right (b : Bin n) : Set (Sample ι) :=
  {ω | B.bin ≤ b ↔ ω ∈ B.lit b}

def caught : Set (Sample ι) := B.hit ∩ ⋂ b, B.right b

lemma caught_meas {m : MeasurableSpace (Sample ι)}
    (s : ∀ j, Measurable[m] (B.score j)) (l : ∀ b, Measurable[m] (B.marker b)) :
    MeasurableSet[m] B.caught := by
  unfold caught hit
  rw [ofPred_exists]
  refine (.inter (.iUnion (fun j => measurableSet_le measurable_const (s j))) (.iInter ?_))
  intro b
  have h : MeasurableSet[m] (B.lit b) := measurableSet_le measurable_const (l b)
  by_cases e : B.bin ≤ b
  · simpa [right, e] using h
  · simp only [right, e, false_iff]; exact h.compl

structure Law (M : Model ι) (k : ℕ) (price : ℝ) : Prop where
  env : Env g n k
  threshold : |B.z| ≤ log k
  score (j) : M.c (B.score j) (B.score j) = 1
  marker (b) : M.c (B.marker b) (B.marker b) ≤ 1
  high (b) : B.bin ≤ b → ∀ j, T g n ^ (-0.3 : ℝ) ≤ M.c (B.marker b) (B.score j)
  low (b) : ¬ B.bin ≤ b → ∀ j, M.c (B.marker b) (B.score j) = 0
  mass : M.P.real B.hit = price
  lower : exp (-(T g n ^ 2) / 2) / T g n ^ 2 ≤ price

variable {B} {M : Model ι} {price : ℝ} {A : Set (Sample ι)}

namespace Law
variable (h : B.Law M k price)
include h

lemma nn : 0 ≤ price := h.mass ▸ measureReal_nonneg

lemma exception (sub : A ⊆ B.hit)
    {X : RV ι} (v : M.c X X ≤ 1)
    (bad : ∀ ω ∈ A, ∀ j, X ω ≤ T g n * M.c X (B.score j) - T g n ^ (0.1 : ℝ)) :
    M.P.real A ≤ T g n ^ (-20 : ℝ) * price := by
  let E j := A ∩ {ω | tz g n B.z ≤ B.score j ω}
  have one j : M.P.real (E j) ≤
      exp (-(T g n ^ 2) / 2) * exp (- B.z + 1/2 - T g n ^ (0.1 : ℝ)) := by
    rw [← exp_add]
    refine M.chernoff (T g n • B.score j - X) ?_
    rintro ω ⟨a, hi⟩
    have p : T g n ^ 2 + B.z ≤ T g n * B.score j ω := by
      calc
        _ = T g n * tz g n B.z := by
          have := T_pos g n
          unfold tz
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hi (T_pos ..).le
    simp only [Model.c_sub_left, Model.c_sub_right, Model.c_smul_left, Model.c_smul_right,
      M.symm (B.score j) X, h.score, RV.sub_eval, RV.smul_eval]
    linear_combination p + bad ω a j + v / 2
  have u : A ⊆ ⋃ j, E j := by
    intro ω a
    obtain ⟨j, hj⟩ := sub a
    exact mem_iUnion.mpr ⟨j, a, hj⟩
  apply (measureReal_mono u).trans
  apply (measureReal_iUnion_fintype_le E).trans
  apply (Finset.sum_le_sum fun j _ => one j).trans
  simp only [Finset.sum_const, Finset.card_univ, Offset, Fintype.card_fin, nsmul_eq_mul]
  money only [h.env.grids_hi, h.env.rich, h.threshold, h.lower]

lemma wrong (b) :
    M.P.real (B.hit \ B.right b) ≤ T g n ^ (-20 : ℝ) * price := by
  by_cases e : B.bin ≤ b
  · apply h.exception sdiff_subset (h.marker b)
    rintro ω ⟨_, fail⟩ j
    have not : ¬ √(T g n) ≤ B.marker b ω := fun le => fail (iff_of_true e le)
    money only [not, h.env.rich, h.high b e j]
  · apply h.exception (X := -B.marker b) sdiff_subset (by simpa using h.marker b)
    rintro ω ⟨_, fail⟩ j
    have le : √(T g n) ≤ B.marker b ω := by
      by_contra hn
      exact fail (iff_of_false e hn)
    rw [RV.neg_eval, Model.c_neg_left, h.low b e j]
    money only [le, h.env.rich]

lemma start :
    (1 - η k) * price ≤ M.P.real B.caught := by
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  have u : B.hit ⊆ B.caught ∪ ⋃ b, B.hit \ B.right b := by
    intro ω hw
    by_cases c : ∀ b, ω ∈ B.right b
    · exact Or.inl ⟨hw, mem_iInter.mpr c⟩
    · obtain ⟨b, hb⟩ := not_forall.mp c
      exact Or.inr (mem_iUnion.mpr ⟨b, hw, hb⟩)
  apply (le_of_eq h.mass.symm).trans
  apply (measureReal_mono u).trans
  apply (measureReal_union_le ..).trans
  refine add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun b _ => h.wrong b).trans ?_))
  simp only [Finset.sum_const, Finset.card_univ, Bin, Fintype.card_fin, nsmul_eq_mul]
  money only [h.nn, h.env.bank]

end Law

end Beacon

@[instance_reducible] def observe (S : Set (RV ι)) : MeasurableSpace (Sample ι) :=
  sees (fun x : S => x.val)

lemma observe_mem {S} {X : RV ι} (hx : X ∈ S) : Measurable[observe S] X :=
  sees_eval (fun x : S => x.val) ⟨X, hx⟩

namespace Route
variable (r : Route g n ι)

def perp (M : Model ι) (a : ℕ) : Set (RV ι) :=
  {X | ∀ i ∈ ticks a, M.c (r.step i) X = 0}

structure Signal (M : Model ι) (k : ℕ) (B : Beacon g n ι) : Prop where
  trial : Trial g n r.info
  coins : r.Coins M (horizon g n)
  same : ∀ i ∈ ticks (horizon g n), ∀ j j',
    M.c (r.step i) (B.score j) = M.c (r.step i) (B.score j')
  lower : ∀ i ∈ ticks (horizon g n), ∀ j,
    dt g n r.info ≤ (1 - η k) * (T g n * M.c (r.step i) (B.score j))

namespace Signal

variable {r} {M : Model ι} {B : Beacon g n ι} {price : ℝ}
    (s : r.Signal M k B)

include s

lemma same_S {a} (ha : a ∈ ticks (horizon g n)) (j j') :
    M.c (r.S a) (B.score j) = M.c (r.S a) (B.score j') := by
  simp only [S, Model.c_sum_left]
  exact Finset.sum_congr rfl fun _ hi => s.same _ (ticks_mono (tick_le ha) hi) j j'

lemma lower_S {a} (ha : a ∈ ticks (horizon g n)) (j) :
    r.time a ≤ (1 - η k) * (T g n * M.c (r.S a) (B.score j)) := by
  simp only [S, Model.c_sum_left, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun i hi => s.lower i (ticks_mono (tick_le ha) hi) j)
  simp [time, ticks]

lemma gain (h : B.Law M k price)
    {A : Set (Sample ι)} (sub : A ⊆ B.hit)
    (meas : MeasurableSet[observe (r.perp M (horizon g n) ∪ range B.score)] A) :
    (η k - 2 * η k ^ 2) * M.P.real A ≤
      M.P.real (r.pass k ∩ A) + T g n ^ (-20 : ℝ) * price := by
  -- Z = standardized endpoint
  let j0 : Offset g n := ⟨0, grids_pos g h.env.pos⟩
  let l := horizon g n
  have hl : l ∈ ticks (horizon g n) := Finset.mem_Icc.mpr ⟨horizon_pos .., le_rfl⟩
  let d := r.time l
  let z := (√d)⁻¹
  let Z := z • r.S l
  let f a := M.c (r.S a) (B.score j0)
  let c := z * f l
  have cross (j) : M.c Z (B.score j) = c := by
    rw [Model.c_smul_left, s.same_S hl j j0]
  have dl : T g n ^ (0.45 : ℝ) ≤ d := by
    unfold d time l
    money only [h.env.rich, s.trial]
  have dp : 0 < d := by money only [h.env.rich, dl]
  have var : M.c Z Z ≤ 1 := by
    rw [Model.c_smul_left, Model.c_smul_right, s.coins.cov le_rfl le_rfl]
    change z * (z * d) ≤ 1
    money only [dp]
  have big : T g n ^ (0.2 : ℝ) ≤ T g n * c := by
    have e : d ≤ (1 - η k) * (T g n * f l) := s.lower_S hl j0
    money only [h.env.rich, dl, e]
  have cp : 0 < c := by money only [h.env.rich, big]
  let z0 := T g n ^ (0.1 : ℝ)
  let z1 := T g n * c - z0
  have tail : M.P.real {ω | z0 < Z ω} ≤ η k ^ 2 := by
    have nn : 0 ≤ z0 := by money only [h.env.rich]
    refine (M.chernoff_at Z nn zero_lt_one var (fun _ hw => le_of_lt hw)).trans ?_
    money only [h.env.rich]
  have coef : η k - 2 * η k ^ 2 ≤
      1 - exp (-(η k - 0)) - M.P.real {ω | z0 < Z ω} := by
    rw [sub_zero]
    have small : |-η k| ≤ 1 := by money only [h.env.big]
    linear_combination tail + (le_abs_self _).trans (abs_exp_sub_one_sub_id_le small)
  let ratio a := f a / c
  have nn (a) (ha : a ∈ ticks (horizon g n)) : 0 ≤ ratio a := by
    apply div_nonneg _ cp.le
    have e := s.lower_S ha j0
    have p : 0 < r.time a := (r.walk s.trial).time_pos ha
    money only [e, p, h.env.rich]
  apply (mul_le_mul_of_nonneg_right coef measureReal_nonneg).trans
  refine (Walk.pass_signal (s.coins.brownian s.trial) _ meas Z z0 z1 ratio ?_ nn ?_).trans
    (add_le_add le_rfl ?_)
  · rintro a ha ⟨Y, hY⟩
    change M.c (r.S a) Y = ratio a * M.c Z Y
    rcases hY with per | ⟨j, rfl⟩
    · have zero q (hq : q ≤ horizon g n) : M.c (r.S q) Y = 0 := by
        rw [S, Model.c_sum_left]
        exact Finset.sum_eq_zero fun _ hi => per _ (ticks_mono hq hi)
      rw [zero a (tick_le ha), Model.c_smul_left, zero l le_rfl, mul_zero, mul_zero]
    · rw [cross, s.same_S ha j j0]
      exact (div_mul_cancel₀ _ cp.ne').symm
  · intro a ha
    rw [sub_zero]
    apply (s.lower_S ha j0).trans
    have e : 2 * z0 ≤ η k * (T g n * c) := by money only [big, h.env.rich]
    have cmp : (1 - η k) * (T g n * c) ≤ z1 - z0 := by
      unfold z1
      linear_combination e
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cmp (nn a ha))
    change (1 - η k) * (T g n * f a) ≤ _
    apply le_of_eq
    unfold ratio
    field_simp
  · refine h.exception (inter_subset_left.trans sub) var (fun ω hw j => ?_)
    rw [cross]
    exact le_of_lt hw.2

end Signal

lemma independent_fail {M : Model ι} {a : Duration g n}
    {A : Set (Sample ι)} (r : Route g n ι)
    (meas : MeasurableSet[observe (r.perp M a)] A) (k) :
    M.P.real (r.fail k a ∩ A) = M.P.real (r.fail k a) * M.P.real A :=
  M.independent (fun t : Tick a.val => r.step t.val) _
    (fun i j => j.prop _ i.prop)
    (r.fail_meas k (fun i hi => sees_eval (fun t : Tick a.val => r.step t.val) ⟨i, hi⟩)) meas

end Route
end OAI.NumberTheory.BSD.RADCOM.Find.Search
