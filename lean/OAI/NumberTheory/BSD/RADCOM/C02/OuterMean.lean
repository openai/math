module
public import OAI.NumberTheory.RankCircuits.Mean
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.OuterMean

open Filter OAI.NumberTheory.RankCircuits

variable {I J : Type*}

public abbrev Fiber (I : Type*) (u : Ultrafilter J) :=
  {v : Ultrafilter (J × I) // v.map Prod.fst = u}

variable (u : Ultrafilter J) (M : J → Mean I)

open Classical

def prob (A : Set (J × I)) (j : J) : ℝ :=
  (M j).avg fun i => if (j, i) ∈ A then 1 else 0

lemma ibdd (A : Set (J × I)) (j : J) :
    Mean.Bounded fun i => if (j, i) ∈ A then 1 else 0 := by
  refine ⟨1, fun i => ?_⟩
  dsimp
  split <;> norm_num

lemma prob_hi (A) (j) : prob M A j ≤ 1 :=
  (M j).le_const (ibdd ..) fun _ => by split <;> norm_num

lemma block_inc (e a b big : Set (J × I)) (hb : b ⊆ big) (he : e ⊆ big) (j) :
    prob M (a ∩ e) j + prob M b j ≤ prob M ((a ∩ b) ∩ e) j + prob M big j := by
  unfold prob
  rw [← Mean.add, ← Mean.add]
  refine Mean.mono _ ((ibdd ..).add (ibdd ..)) ((ibdd ..).add (ibdd ..)) fun i => ?_
  simp only [Set.mem_inter_iff]
  have h₁ : (j, i) ∈ b → (j, i) ∈ big := fun h => hb h
  have h₂ : (j, i) ∈ e → (j, i) ∈ big := fun h => he h
  split_ifs <;> norm_num1 <;> tauto

variable (e : ℕ → Set (J × I))

def Rich (a : Set (J × I)) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ᶠ n in atTop, ∀ᶠ j in u, d ≤ prob M (a ∩ e n) j

def block (t : Finset ℕ) : Set (J × I) := {x | ∃ m ∈ t, x ∈ e m}

variable {u M e}

lemma Rich.step {a} (ha : Rich u M e a) (k : ℕ) :
    ∃ t : Finset ℕ, (∀ n ∈ t, k ≤ n) ∧ Rich u M e (a ∩ block e t) := by
  obtain ⟨d, hd, ha⟩ := ha
  let s : Set ℝ := {x | ∃ t : Finset ℕ, (∀ n ∈ t, k ≤ n) ∧
    ∀ᶠ j in u, x ≤ prob M (block e t) j}
  have sne : s.Nonempty := by
    refine ⟨0, ∅, by simp, ?_⟩
    exact Eventually.of_forall fun j =>
      (M j).ge_const (ibdd ..) fun _ => by split <;> norm_num
  have sbdd : BddAbove s := by
    use 1
    rintro x ⟨t, _, h⟩
    obtain ⟨j, hj⟩ := h.exists
    exact hj.trans (prob_hi ..)
  obtain ⟨x, hx, hx'⟩ := exists_lt_of_lt_csSup sne
    (show sSup s - d / 2 < sSup s by linarith)
  obtain ⟨t, ht, hlo⟩ := hx
  refine ⟨t, ht, d / 2, by linarith,
    (ha.and_eventually (eventually_ge_atTop k)).mono ?_⟩
  rintro n ⟨hn, hkn⟩
  have hhi : ∀ᶠ j in u, prob M (block e (insert n t)) j < x + d / 2 := by
    by_contra h
    rw [not_eventually, Ultrafilter.frequently_iff_eventually] at h
    have : x + d / 2 ∈ s :=
      ⟨insert n t, by simpa [hkn] using ht, by simpa only [not_lt] using h⟩
    linarith [le_csSup sbdd this]
  filter_upwards [hn, hlo, hhi] with j hn hlo hhi
  have hb : block e t ⊆ block e (insert n t) := by
    rintro z ⟨m, hm, hz⟩
    exact ⟨m, Finset.mem_insert_of_mem hm, hz⟩
  have he : e n ⊆ block e (insert n t) :=
    fun z hz => ⟨n, Finset.mem_insert_self .., hz⟩
  linarith [block_inc M (e n) a _ _ hb he j]

lemma Rich.hit {a} (ha : Rich u M e a) : ∀ᶠ j in u, ∃ i, (j, i) ∈ a := by
  obtain ⟨d, hd, h⟩ := ha
  obtain ⟨n, hn⟩ := h.exists
  filter_upwards [hn] with j hj
  by_contra! hno
  exact hd.not_ge (hj.trans ((M j).le_const (ibdd ..) fun i => by simp [hno]))

lemma rich_extract {a} (ha : Rich u M e a) :
    ∃ v : Fiber I u, ∃ᶠ n in atTop, ∀ᶠ p in v.1, p ∈ e n := by
  choose t ht hr using
    fun (a : Subtype (Rich u M e)) (k : ℕ) => a.prop.step k
  let b : ℕ → Subtype (Rich u M e) := Nat.rec ⟨a, ha⟩ fun k a => ⟨_, hr a k⟩
  have dec : Antitone (fun k => (b k).val) :=
    antitone_nat_of_succ_le fun _ => Set.inter_subset_left
  choose i hi using fun k => (b k).prop.hit.choice
  let d := Ultrafilter.of (atTop (α := ℕ))
  let v := d.bind fun k => u.map (fun j => (j, i k j))
  have vfst : v.map Prod.fst = u := by
    ext s
    change (∀ᶠ (_ : ℕ) in d, s ∈ u) ↔ _
    exact eventually_const
  have von (k : ℕ) : ∀ᶠ p in v, p ∈ (b k).val := by
    change ∀ᶠ l in d, ∀ᶠ j in u, (j, i l j) ∈ _
    filter_upwards [(eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)] with l hl
    exact (hi l).mono fun _ hh => dec hl hh
  refine ⟨⟨v, vfst⟩, frequently_atTop.mpr (fun k => ?_)⟩
  by_contra h
  have hno : ∀ᶠ p in v, ∀ n ∈ t (b k) k, p ∉ e n := by
    refine (eventually_all_finset _).mpr fun n hn => ?_
    rw [← Ultrafilter.frequently_iff_eventually]
    exact not_eventually.mp fun h' => h ⟨n, ht (b k) k n hn, h'⟩
  obtain ⟨p, hp, hq⟩ := ((von (k+1)).and hno).exists
  obtain ⟨m, hm, hpm⟩ := hp.2
  exact hq m hm hpm

variable (u M)

def Test (b : Fiber I u → ℝ) : Prop :=
  ∃ (s : ℕ → J → I → ℝ) (C : ℝ),
    (∀ᶠ n in atTop, ∀ᶠ j in u, Mean.Bounded (s n j) ∧
      (∀ i, s n j i ≤ C) ∧ 0 ≤ (M j).avg (s n j)) ∧
    ∀ v x, b v < x → ∀ᶠ n in atTop, ∀ᶠ (p : J × I) in v.1, s n p.1 p.2 ≤ x

lemma test_zero : Test u M 0 := by
  refine ⟨fun _ _ _ => 0, 0, ?_, fun v x hx => ?_⟩
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      ⟨.const 0, fun _ => le_rfl, by simp⟩
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hx.le

lemma test_add (b c) (hb : Test u M b) (hc : Test u M c) :
    Test u M (b+c) := by
  obtain ⟨s, C, hb, h⟩ := hb
  obtain ⟨t, D, hc, g⟩ := hc
  refine ⟨fun n j i => s n j i + t n j i, C+D, ?_, fun v x hx => ?_⟩
  · filter_upwards [hb, hc] with n hn hn'
    filter_upwards [hn, hn'] with j hj hj'
    exact ⟨hj.1.add hj'.1, fun i => add_le_add (hj.2.1 i) (hj'.2.1 i), by
      rw [Mean.add]; exact add_nonneg hj.2.2 hj'.2.2⟩
  · change b v + c v < x at hx
    obtain ⟨y, hy, hy'⟩ := exists_between (show b v < x - c v by linarith)
    filter_upwards [h v y hy, g v (x-y) (by linarith)] with n hn hn'
    filter_upwards [hn, hn'] with p hp hp'
    linarith

lemma test_high (b) (hb : Test u M b) (d : ℝ) (hd : ∀ v, b v ≤ d) : 0 ≤ d := by
  by_contra! hneg
  obtain ⟨x, hx, hx'⟩ := exists_between hneg
  obtain ⟨s, C, hb, h⟩ := hb
  let e (n : ℕ) : Set (J × I) := {p | x < s n p.1 p.2}
  have hr : Rich u M e Set.univ := by
    let K := max C 0 - x
    have hk : 0 < K := sub_pos.mpr (hx'.trans_le (le_max_right ..))
    refine ⟨-x/K, div_pos (neg_pos.mpr hx') hk, (hb.mono ?_).frequently⟩
    intro n hn
    filter_upwards [hn] with j hj
    rw [Set.univ_inter, div_le_iff₀' hk, ← sub_nonneg, sub_neg_eq_add]
    unfold prob
    calc
      0 ≤ (M j).avg (s n j) := hj.2.2
      _ ≤ (M j).avg (fun i => K * (if (j, i) ∈ e n then 1 else 0) + x) := by
        refine Mean.mono _ hj.1 (((ibdd ..).const_mul _).add (.const _)) fun i => ?_
        split
        · rw [mul_one, show K+x=max C 0 from sub_add_cancel _ _]
          exact (hj.2.1 i).trans (le_max_left ..)
        · rename_i hi
          rw [mul_zero, zero_add]
          exact le_of_not_gt hi
      _ = _ := by rw [Mean.add, Mean.const_mul, Mean.const]
  obtain ⟨v, hv⟩ := rich_extract hr
  obtain ⟨n, hn, hn'⟩ := (hv.and_eventually (h v x ((hd v).trans_lt hx))).exists
  obtain ⟨p, hp, hp'⟩ := (hn.and hn').exists
  exact hp'.not_gt hp

/-- Outer mean with reverse Fatou property, for the fiber of ultrafilters above `u`.

The eventual finite bound in the first hypothesis is one-sided and
uniform (`C`). Absolute boundedness on each row need not be uniform.
All limit inequalities are phrased in terms of strict upper bounds
to permit extended limits. -/
public abbrev Fatou (N : Mean (Fiber I u)) : Prop :=
  ∀ (s : ℕ → J → I → ℝ) (b : Fiber I u → ℝ) (C : ℝ),
    (∀ᶠ n in atTop, ∀ᶠ j in u, Mean.Bounded (s n j) ∧ ∀ i, s n j i ≤ C) →
    Mean.Bounded b →
    (∀ v x, b v < x → ∀ᶠ n in atTop, ∀ᶠ (p : J × I) in v.1, s n p.1 p.2 ≤ x) →
    ∀ y, N.avg b < y → ∀ᶠ n in atTop, ∀ᶠ j in u, (M j).avg (s n j) ≤ y

public theorem exists_fatou : ∃ N, Fatou u M N := by
  obtain ⟨N, hN⟩ := Mean.exists_by_tests _ (test_zero u M)
    (test_add u M) (test_high u M)
  refine ⟨N, fun s b C hs hb h y hy => ?_⟩
  by_contra hbad
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  have htest : Test u M (fun v => b v - y) := by
    refine ⟨fun n j i => s (ψ n) j i - y, C - y, ?_, fun v x hx => ?_⟩
    · filter_upwards [hψ.tendsto_atTop.eventually hs] with n hn
      have g := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp (hbad n))
      filter_upwards [hn, g] with j hj hj'
      exact ⟨hj.1.sub (.const y), fun i => sub_le_sub_right (hj.2 i) _, by
        rw [Mean.sub, Mean.const]
        exact sub_nonneg.mpr (lt_of_not_ge hj').le⟩
    · filter_upwards [hψ.tendsto_atTop.eventually (h v (x+y) (by linarith))]
        with n hn
      exact hn.mono fun _ hp => by linarith
  have hle := hN _ htest (hb.sub (.const y))
  rw [Mean.sub, Mean.const] at hle
  linarith

/-- A property verified on every fiber element holds uniformly row-wise, eventually. -/
public theorem fiber_uniform {g : J → I → Prop}
    (h : ∀ v : Fiber I u, ∀ᶠ (p : J × I) in v.1, g p.1 p.2) :
    ∀ᶠ j in u, ∀ i, g j i := by
  by_contra he
  have hx : ∀ᶠ j in u, ∃ i, ¬ g j i := by
    simpa only [not_forall] using
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp he)
  obtain ⟨f, hf⟩ := hx.choice
  have hh := h ⟨u.map (fun j => (j, f j)), by
    rw [Ultrafilter.map_map]
    exact Ultrafilter.map_id u⟩
  change ∀ᶠ j in u, g j (f j) at hh
  obtain ⟨_, hj, hj'⟩ := (hf.and hh).exists
  exact hj hj'

end OAI.NumberTheory.BSD.RADCOM.C02.OuterMean
