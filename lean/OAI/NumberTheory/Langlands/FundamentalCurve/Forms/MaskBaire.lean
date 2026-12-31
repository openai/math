module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Mask
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Baire bound for packed lists

If a ring is covered by a sequence of sets closed in the measure topology
relative to a mask, one such set essentially generates any packed list,
using additive combinations of length proportional to cost. Cf Paper 2,
`fc:fm:pack` and the Baire arguments.

We give a direct fusion proof: assuming failure on each small ball, build a
sequence of overwrite moves avoiding successive closed sets. The packing
property gives an element realizing the sequence.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open MeasureTheory

variable {R : Type} [CommRing R] {ι : Type} {m : Mask R} {x : ι → R} {c : ι → ℝ}

namespace Mask

/-- Closed relative to change on small events. -/
@[expose]
def Closed (m : Mask R) (W : Set R) : Prop :=
  ∀ a, a ∉ W → ∃ δ : ℝ, 0 < δ ∧ ∀ s, mass s ≤ δ →
    ∀ y, m sᶜ * a = m sᶜ * y → y ∉ W

end Mask

lemma mass_mono : Monotone mass :=
  fun _ _ h => measureReal_mono h

namespace Mask

variable (m)

lemma restrict {s t} (h : s ≤ t) : m s * m t = m s := by
  rw [← m.inf, inf_eq_left.mpr h]

lemma restrict_eq {s t} (h : s ≤ t) {a b : R} (hab : m t * a = m t * b) :
    m s * a = m s * b := by
  rw [← m.restrict h, mul_assoc, mul_assoc, hab]

lemma stitch (s t) {a b : R} (hon : m (s ⊓ t) * a = m (s ⊓ t) * b)
    (hoff : m (s ⊓ tᶜ) * a = m (s ⊓ tᶜ) * b) :
    m s * a = m s * b := by
  have : m s = m (s ⊓ t) + m (s ⊓ tᶜ) := by rw [m.inf, m.inf, m.compl]; ring
  rw [this, add_mul, add_mul, hon, hoff]

lemma diff {s t} : m (s \ t) = m s - m (s ⊓ t) := by
  rw [sdiff_eq, m.inf, m.compl, mul_sub, mul_one, m.inf]

variable {m}

private lemma fusion (hp : m.Packs x c)
    (s : ℕ → Event) (l : ℕ → Option ι) (a : ℕ → R) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 ≤ δ n)
    (hstep : ∀ n, mass (s (n+1)) * (l (n+1)).elim 1 c + δ (n+1) ≤ δ n)
    (hs : s 0 = ⊤)
    (hon : ∀ n, m (s n) * a n = m (s n) * (l n).elim 0 x)
    (hoff : ∀ n, m (s (n+1))ᶜ * a (n+1) = m (s (n+1))ᶜ * a n) :
    ∃ y, ∀ n, ∃ t, mass t ≤ δ n ∧ m tᶜ * a n = m tᶜ * y := by
  let f n := mass (s n) * (l n).elim 1 c
  have hl (n) : 1 ≤ (l n).elim 1 c := by
    cases l n
    · exact le_rfl
    · exact hp.1 _
  have hf (n) : mass (s n) ≤ f n := le_mul_of_one_le_right (mass_nonneg _) (hl n)
  have hf0 (n) : 0 ≤ f n := (mass_nonneg _).trans (hf n)
  have hr n k : ∑ i ∈ Finset.range k, f (n+i+1) ≤ δ n - δ (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc]
      exact (add_le_add ih (le_sub_iff_add_le.mpr (hstep _))).trans (by ring_nf; exact le_rfl)
  have hr' n k : ∑ i ∈ Finset.range k, f (n+i+1) ≤ δ n :=
    (hr n k).trans (sub_le_self _ (hδ _))
  have hsumm n := summable_of_sum_range_le (fun _ => hf0 _) (hr' n)
  have hsum : Summable f := (summable_nat_add_iff 1).mp (by simpa using hsumm 0)
  let t (n : ℕ) : Event := ⟨⋃ k, (s (n+k+1)).val, .iUnion fun _ => (s _).2⟩
  have ht n : mass (t n) ≤ δ n := by
    apply le_trans _ ((hsumm n).tsum_le_of_sum_range_le (hr' n))
    apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => hf0 _)).mp
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => hf0 _) (hsumm n)]
    unfold mass
    rw [ofReal_measureReal]
    apply (measure_iUnion_le _).trans
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hf _)
  have hst {n j : ℕ} (h : n < j) : s j ≤ t n := by
    obtain ⟨k, hk⟩ : ∃ k, j = n+k+1 := ⟨j-n-1, by omega⟩
    subst j
    exact Set.subset_iUnion (fun k => (s (n+k+1)).val) k
  have hrec n : t n ≤ s (n+1) ⊔ t (n+1) := by
    refine Set.iUnion_subset fun k => ?_
    cases k with
    | zero => exact Set.subset_union_left
    | succ k => exact Set.Subset.trans (hst (n := n+1) (by omega)) Set.subset_union_right
  let u n := (t n)ᶜ ⊓ s n
  have hdis {i j} (hij : i < j) : Disjoint (u i) (u j) :=
    (disjoint_compl_left (a := t i)).mono inf_le_left (inf_le_right.trans (hst hij))
  have hu : Pairwise fun i j => Disjoint (u i) (u j) :=
    fun _ _ h => h.lt_or_gt.elim hdis (fun h => (hdis h).symm)
  have hl0 n := zero_le_one.trans (hl n)
  obtain ⟨y, hy⟩ := hp.2 u l hu
    (hsum.of_nonneg_of_le (fun n => mul_nonneg (mass_nonneg _) (hl0 n)) fun n =>
      mul_le_mul_of_nonneg_right (mass_mono inf_le_right) (hl0 n))
  have hbase n : m (u n) * a n = m (u n) * y :=
    (m.restrict_eq inf_le_right (hon n)).trans (hy n).symm
  refine ⟨y, fun n => ⟨_, ht n, ?_⟩⟩
  induction n with
  | zero => simpa only [u, hs, inf_top_eq] using hbase 0
  | succ n ih =>
    apply m.stitch _ _ (hbase (n+1))
    apply (m.restrict_eq inf_le_right (hoff n)).trans
    apply m.restrict_eq _ ih
    simpa only [compl_sup, inf_comm] using compl_le_compl (hrec n)

private structure Move (R ι : Type) where
  s : Event
  l : Option ι
  a : R
  δ : ℝ
  pos : 0 < δ

/-- Uniformity of a countable closed cover on packed lists. -/
lemma Packs.baire_small (hp : m.Packs x c) (W : ℕ → Set R)
    (hW : ∀ a, ∃ i, a ∈ W i) (hc : ∀ i, m.Closed (W i)) :
    ∃ i, ∃ δ : ℝ, 0 < δ ∧ ∀ j s, mass s * c j ≤ δ →
      ∃ a ∈ W i, ∃ b ∈ W i, m s * x j = a - b := by
  by_contra! hf
  have step (n : ℕ) (p : Move R ι) :
      ∃ q : Move R ι, mass q.s * q.l.elim 1 c + q.δ ≤ p.δ ∧
        m q.s * q.a = m q.s * q.l.elim 0 x ∧
        m q.sᶜ * q.a = m q.sᶜ * p.a ∧
        ∀ t, mass t ≤ q.δ → ∀ y, m tᶜ * q.a = m tᶜ * y → y ∉ W n := by
    obtain ⟨j, s, hs, hj⟩ := hf n _ (half_pos p.pos)
    let val (l : Option ι) := m s * l.elim 0 x + m sᶜ * p.a
    obtain ⟨l, hl, hv⟩ : ∃ l : Option ι, l.elim 1 c ≤ c j ∧ val l ∉ W n := by
      by_cases h : val none ∈ W n
      · refine ⟨some j, le_rfl, fun h' => hj _ h' _ h ?_⟩
        simp [val]
      · exact ⟨none, hp.1 j, h⟩
    obtain ⟨r, hr, h⟩ := hc n _ hv
    refine ⟨⟨s, l, val l, min (p.δ / 2) r, lt_min (half_pos p.pos) hr⟩,
      ?_, ?_, ?_, fun t ht => h t (ht.trans (min_le_right ..))⟩
    · exact (add_le_add ((mul_le_mul_of_nonneg_left hl (mass_nonneg _)).trans hs)
        (min_le_left ..)).trans (by rw [add_halves])
    · change m s * val l = _
      unfold val
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← m.inf, ← m.inf, inf_idem, inf_compl_eq_bot,
        m.bot, zero_mul, add_zero]
    · change m sᶜ * val l = _
      unfold val
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← m.inf, ← m.inf, inf_idem, compl_inf_eq_bot,
        m.bot, zero_mul, zero_add]
  let u : ℕ → Move R ι :=
    Nat.rec ⟨⊤, none, 0, 1, zero_lt_one⟩ (fun n p => (step n p).choose)
  obtain ⟨y, hy⟩ := fusion hp (fun n => (u n).s) (fun n => (u n).l) (fun n => (u n).a)
    (fun n => (u n).δ) (fun n => (u n).pos.le)
    (fun n => (step n (u n)).choose_spec.1) rfl
    (by
      rintro (_ | n)
      · rfl
      · exact (step n (u n)).choose_spec.2.1)
    (fun n => (step n (u n)).choose_spec.2.2.1)
  obtain ⟨n, hn⟩ := hW y
  obtain ⟨t, ht, ht'⟩ := hy (n+1)
  exact (step n (u n)).choose_spec.2.2.2 t ht y ht' hn

lemma equal_partition (m : Mask R) (n : ℕ) (hn : 0 < n) :
    ∃ s : Fin n → Event, (∀ i, mass (s i) = 1 / n) ∧ ∑ i, m (s i) = 1 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let t (i : ℕ) : Event := ⟨Set.Ioc 0 ((i : ℝ) / n), measurableSet_Ioc⟩
  have tm : Monotone t := fun _ _ h => Set.Ioc_subset_Ioc_right
    (div_le_div_of_nonneg_right (by exact_mod_cast h) hn'.le)
  have ht {i} (hi : i ≤ n) : mass (t i) = (i : ℝ) / n := by
    have h1 : (i : ℝ) / n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hi)
    simp [mass, t, probability, measureReal_def,
      Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right h1),
      StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal (show 0 ≤ (i : ℝ) / n by positivity)]
  have mt : m (t n) = 1 := by
    have h : mass (t n)ᶜ = 0 := by
      change probability.real (t n).valᶜ = 0
      rw [probReal_compl_eq_one_sub (t n).2]
      change 1 - mass (t n) = 0
      rw [ht le_rfl, div_self hn'.ne', sub_self]
    have hm := m.null h
    rw [m.compl] at hm
    exact (sub_eq_zero.mp hm).symm
  refine ⟨fun i => t (i+1) \ t i, ?_, ?_⟩
  · intro i
    calc
      _ = mass (t (i+1)) - mass (t i) := measureReal_sdiff (tm (Nat.le_succ _)) (t i).2
      _ = _ := by rw [ht i.isLt, ht i.isLt.le, Nat.cast_succ]; ring
  · have hz := m.null (show mass (t 0) = 0 from by rw [ht hn.le]; simp)
    simp only [m.diff, inf_eq_right.mpr (tm (Nat.le_succ _))]
    rw [Fin.sum_univ_eq_sum_range (fun i => m (t (i+1)) - m (t i)),
      Finset.sum_range_sub (fun i => m (t i)), mt, hz, sub_zero]

lemma Packs.baire (hp : m.Packs x c) (W : ℕ → Set R)
    (hW : ∀ a, ∃ i, a ∈ W i) (hc : ∀ i, m.Closed (W i)) :
    ∃ i, ∃ C : ℝ, 0 < C ∧ ∀ j, ∃ (n : ℕ) (a b : Fin n → R),
      n ≤ C * c j ∧ (∀ l, a l ∈ W i ∧ b l ∈ W i) ∧ x j = ∑ l, (a l - b l) := by
  obtain ⟨i, δ, hδ, h⟩ := hp.baire_small W hW hc
  refine ⟨i, 1/δ + 1, by positivity, fun j => ?_⟩
  let n := ⌈c j / δ⌉₊
  have cj := zero_lt_one.trans_le (hp.1 j)
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos cj hδ)
  obtain ⟨s, hs, hsum⟩ := m.equal_partition n hn
  have hb l : mass (s l) * c j ≤ δ := by
    rw [hs, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by exact_mod_cast hn), mul_comm δ]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  choose a ha b hb' heq using fun l => h j _ (hb l)
  refine ⟨n, a, b, ?_, fun l => ⟨ha l, hb' l⟩, ?_⟩
  · calc
      _ ≤ c j / δ + 1 := (Nat.ceil_lt_add_one (div_pos cj hδ).le).le
      _ ≤ _ := by rw [add_mul, div_mul_eq_mul_div, one_mul]; gcongr; exact hp.1 j
  · simp only [← heq, ← Finset.sum_mul, hsum, one_mul]

lemma Closed.iInter {I : Sort*} {W : I → Set R} (h : ∀ i, m.Closed (W i)) :
    m.Closed (⋂ i, W i) := by
  intro a ha
  rw [Set.mem_iInter] at ha
  obtain ⟨i, hi⟩ := not_forall.mp ha
  obtain ⟨δ, hδ, ht⟩ := h i a hi
  exact ⟨δ, hδ, fun s hs y hy h => ht s hs y hy (Set.mem_iInter.mp h i)⟩

lemma Packs.bounded_family (hp : m.Packs x c) {I : Type*} (f : I → R → ℝ)
    (hz : ∀ i, f i 0 ≤ 0)
    (hsub : ∀ i a b, f i (a - b) ≤ f i a + f i b)
    (hc : ∀ i (n : ℕ), m.Closed {a | f i a ≤ n})
    (hb : ∀ a, ∃ C, ∀ i, f i a ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, f i (x j) ≤ C * c j := by
  let W (n : ℕ) := ⋂ i, {a | f i a ≤ n}
  have hW a : ∃ n, a ∈ W n := by
    obtain ⟨C, hC⟩ := hb a
    exact ⟨⌈C⌉₊, Set.mem_iInter.mpr (fun i => (hC i).trans (Nat.le_ceil C))⟩
  obtain ⟨n, C, hC, h⟩ := hp.baire W hW (fun n => Closed.iInter fun i => hc i n)
  refine ⟨2*n*C, by positivity, fun i j => ?_⟩
  obtain ⟨k, a, b, hk, hw, he⟩ := h j
  have hall (s : Finset (Fin k)) :
      f i (∑ l ∈ s, (a l - b l)) ≤ 2*n*s.card := by
    induction s using Finset.induction_on with
    | empty => simpa using hz i
    | @insert l s hl ih =>
      rw [Finset.card_insert_of_notMem hl, Finset.sum_insert hl, add_comm (a l - b l),
        ← add_sub_assoc, ← sub_sub_eq_add_sub _ (b l) (a l)]
      refine (hsub _ _ _).trans ((add_le_add ih (hsub _ _ _)).trans ?_)
      have ha : f i (a l) ≤ n := Set.mem_iInter.mp (hw l).1 i
      have hb : f i (b l) ≤ n := Set.mem_iInter.mp (hw l).2 i
      push_cast
      linarith
  rw [he, mul_assoc]
  apply (hall _).trans
  rw [Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

lemma Packs.bounded (hp : m.Packs x c) (f : R → ℝ)
    (hz : f 0 ≤ 0)
    (hsub : ∀ a b, f (a - b) ≤ f a + f b)
    (hc : ∀ n : ℕ, m.Closed {a | f a ≤ n}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, f (x j) ≤ C * c j := by
  obtain ⟨C, hC, h⟩ := hp.bounded_family (I := Unit) (fun _ => f) (fun _ => hz)
    (fun _ => hsub) (fun _ => hc) (fun a => ⟨f a, fun _ => le_refl _⟩)
  exact ⟨C, hC, h ()⟩
