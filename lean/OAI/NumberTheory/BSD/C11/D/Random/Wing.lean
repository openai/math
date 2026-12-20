module

public import OAI.NumberTheory.BSD.C11.D.Random.Row
public import OAI.NumberTheory.BSD.C11.D.Random.Sites
public import Mathlib.Topology.Order.WithTop
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Twisting

Embeddings by poles and their effect on constraints;
removability of finitely many exceptions; comparison of scores.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness Filter
open scoped Topology

variable {T : Type} [AddCommGroup T]

/-- The twist of a reduced divisor. -/
def twistOf (I : Finset T) : ℤ × T := (I.card, ∑ t ∈ I, t)

@[simp] theorem twistOf_fst (I : Finset T) : (twistOf I).1 = (I.card : ℤ) := rfl

@[simp] theorem twistOf_empty : twistOf (∅ : Finset T) = 0 := by ext <;> simp [twistOf]

@[simp] theorem twistOf_singleton (t : T) : twistOf {t} = (1, t) := by simp [twistOf]

theorem twistOf_insert [DecidableEq T] {I : Finset T} {t : T} (ht : t ∉ I) :
    twistOf (insert t I) = twistOf I + (1, t) := by
  ext <;> simp [twistOf, ht, add_comm]

theorem exists_twist_avoiding [Sites T]
    {H K : ℤ × T} (h : H.1 + 2 ≤ K.1) (J : Finset T) :
    ∃ I : Finset T, K = H + twistOf I ∧ Disjoint I J := by
  have hd : 2 ≤ (K.1 - H.1).toNat := by omega
  obtain ⟨I, hc, hs, hi⟩ := Sites.exists_finset_sum hd (K.2 - H.2) J
  refine ⟨I, Prod.ext ?_ ?_, hi⟩
  · rw [Prod.fst_add, twistOf_fst]; omega
  · rw [Prod.snd_add, twistOf, hs]; exact (add_sub_cancel ..).symm

theorem exists_twist [Sites T]
    {H K : ℤ × T} (h : H.1 < K.1) : ∃ I : Finset T, K = H + twistOf I := by
  by_cases h' : H.1 + 2 ≤ K.1
  · obtain ⟨I, e, _⟩ := exists_twist_avoiding h' ∅
    exact ⟨I, e⟩
  · refine ⟨{K.2 - H.2}, ?_⟩
    rw [twistOf_singleton]
    exact Prod.ext (show K.1 = H.1 + 1 from by omega) (add_sub_cancel ..).symm

namespace Wing

variable {C : Stage} [C.Full] {V : C.Obj} (W : Wing T V)
  {H K : ℤ × T}

/-- Insert poles at distinct sites; image = sections vanishing there. -/
theorem poles (H : ℤ × T) (I : Finset T) :
    ∃ f, Row.IsEmbedding (W.row H) (W.row (H + twistOf I)) id (I : Set T)ᶜ f ∧
      f.range = (W.row (H + twistOf I)).test I ⊥ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [twistOf_empty, add_zero, Finset.coe_empty, Set.compl_empty]
    exact ⟨_, Row.IsEmbedding.refl _,
      by rw [Row.test_empty, Stage.Obj.Hom.range, Stage.Obj.Hom.id_map]⟩
  | insert t I ht ih =>
    obtain ⟨f, ef, rf⟩ := ih
    obtain ⟨g, eg, rg⟩ := W.pole (H + twistOf I) t
    rw [twistOf_insert ht, ← add_assoc]
    refine ⟨g.comp f, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.insert_eq, Set.compl_union]
      exact ef.trans eg
    · have h : ∀ s ∈ I, s ∈ ({t} : Set T)ᶜ := by
        intro s hs hst
        exact ht ((show s = t from hst) ▸ hs)
      rw [Stage.Obj.Hom.range, Stage.Obj.Hom.comp_map, f.map_top, rf, ← eg.comap_test h,
        g.map_comap, rg, Row.test_insert]
      rfl

/-- Compare with finite constraints after division. -/
theorem len_test_after_poles (H : ℤ × T) {I J : Finset T} (h : Disjoint I J)
    (Y : V.Cut) :
    len ((W.row (H + twistOf I)).test I ⊥ ⊓ (W.row (H + twistOf I)).test J Y)
      = len ((W.row H).test J Y) := by
  obtain ⟨f, e, r⟩ := W.poles H I
  have h' : ∀ t ∈ J, t ∈ (I : Set T)ᶜ :=
    fun _ ht h1 => Finset.disjoint_left.mp h h1 ht
  rw [← r, ← f.map_comap, e.len_map, e.comap_test h']

/-- Cost to impose zeros. -/
theorem gap_zeros_le (H : ℤ × T) (I : Finset T) (Z : (W.row H).W.Cut) :
    gap Z ((W.row H).test I ⊥) ≤ ∑ t ∈ I, len (((W.row H).eval t).map Z) := by
  simpa only [gap_eq, inf_bot_eq, len_bot, sub_zero] using
    (W.row H).gap_test_le_sum Z I ⊥

theorem gap_zeros_le_card_mul (H : ℤ × T) {I : Finset T}
    {Z : (W.row H).W.Cut} {Y : V.Cut} (h : Z ≤ (W.row H).test I Y) :
    gap Z ((W.row H).test I ⊥) ≤ I.card * len Y := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact (W.gap_zeros_le H I Z).trans
    (Finset.sum_le_sum fun t ht => len_mono ((W.row H).le_test.mp h t ht))

/-- Enlarging degree offsets test cost if one includes the new divisor
itself among the tests. -/
theorem score_le_after_poles (H : ℤ × T) {I J L : Finset T}
    (h : Disjoint I J) (hi : I ⊆ L) (hj : J ⊆ L) (Y : V.Cut) :
    W.score (H + twistOf I) L Y ≤ W.score H J Y := by
  have cost := W.gap_zeros_le_card_mul _ ((W.row (H + twistOf I)).test_anti hi Y)
  have mono := (W.row (H + twistOf I)).test_anti hj Y
  rw [gap_eq, inf_comm] at cost
  rw [score, score, Prod.fst_add, twistOf_fst, Int.cast_add, Int.cast_natCast,
    ← W.len_test_after_poles H h]
  have lm := len_mono (inf_le_inf
    (le_refl ((W.row (H + twistOf I)).test I ⊥)) mono)
  cash only [lm, cost]

variable [Sites T]

/-- Length of constrained sections is nondecreasing with degree. -/
theorem len_sec_le (h : H.1 < K.1) (U : T → V.Cut) :
    len ((W.row H).sec U) ≤ len ((W.row K).sec U) := by
  obtain ⟨I, rfl⟩ := exists_twist h
  obtain ⟨_, e, _⟩ := W.poles H I
  exact e.len_sec_le_id U

theorem len_test_le (h : H.1 < K.1) (J : Finset T) (Y : V.Cut) :
    len ((W.row H).test J Y) ≤ len ((W.row K).test J Y) := W.len_sec_le h _

theorem tau_le (h : H.1 < K.1) (Y : V.Cut) : W.tau H Y ≤ W.tau K Y :=
  W.len_sec_le h _

/-- Image comparison when twist difference has degree ≥2. -/
theorem image_le (h : H.1 + 2 ≤ K.1) (U : T → V.Cut) (t : T) :
    (W.row H).image U t ≤ (W.row K).image U t := by
  obtain ⟨I, rfl, hi⟩ := exists_twist_avoiding h {t}
  obtain ⟨_, e, _⟩ := W.poles H I
  exact e.image_le_id U t (by simpa using hi)

theorem image_le_except (I : Finset T)
    (h : H.1 + I.card + 2 ≤ K.1) {U U' : T → V.Cut}
    (hu : ∀ t ∉ I, U t ≤ U' t) (t : T) (ht : t ∉ I) :
    (W.row H).image U t ≤ (W.row K).image U' t := by
  obtain ⟨_, e, _⟩ := W.poles H I
  exact (e.image_le hu t ht).trans (W.image_le h U' t)

theorem image_le_shift_except (b : T) (I : Finset T)
    (h : H.1 + I.card + 2 ≤ K.1) {U U' : T → V.Cut}
    (hu : ∀ t ∉ I, U (t + b) ≤ U' t) (t : T) (ht : t ∉ I) :
    (W.row H).image U (t + b) ≤ (W.row K).image U' t := by
  obtain ⟨H', h', _, e⟩ := W.move H b
  rw [← h'] at h
  refine (e.image_le (U := U) (U' := fun s => U (s + b)) (fun _ _ => le_rfl)
    t (Set.mem_univ _)).trans ?_
  exact W.image_le_except I h hu t ht

theorem image_le_shift (b : T)
    (h : H.1 + 2 ≤ K.1) {U U' : T → V.Cut}
    (hu : ∀ t, U (t + b) ≤ U' t) (t : T) :
    (W.row H).image U (t + b) ≤ (W.row K).image U' t :=
  W.image_le_shift_except b ∅ (by simpa using h) (fun s _ => hu s) t (by simp)

/-- Finite omissions in a constant constraint are removable.

Fix one site t. Every finite test at a higher twist has excess
(over the full constant constraint) at least the excess of Z's
evaluation at t: translate t and the omitted sites simultaneously
to keep the omitted sites disjoint from those finitely many tests.
Then take all tests. -/
theorem le_thru_of_cofinite (I : Finset T)
    {Z : (W.row H).W.Cut} {Y : V.Cut}
    (h : ∀ s ∉ I, ((W.row H).eval s).map Z ≤ Y) :
    Z ≤ (W.row H).thru Y := by
  classical
  refine (W.row H).le_thru.mpr fun t => ?_
  let K : ℤ × T := (H.1 + 2, 0)
  have hK : H.1 + 2 ≤ K.1 := le_rfl
  let U := fun s => ((W.row H).eval s).map Z
  have hU : Z ≤ (W.row H).sec U := (W.row H).le_sec.mpr fun _ => le_rfl
  apply le_of_gap
  rw [← gap_self ((W.row K).thru Y)]
  refine ge_of_tendsto (((W.row K).tendsto_test Y).gap tendsto_const_nhds)
    (Eventually.of_forall fun J => ?_)
  obtain ⟨b, hb⟩ := Sites.exists_shift_avoiding J I
  have hle : U t ≤ ((W.row K).eval (t - b)).map ((W.row K).test J Y) := by
    calc
      U t ≤ (W.row H).image U (t - b + b) := by
        rw [sub_add_cancel]; exact ((W.row H).eval t).map_mono hU
      _ ≤ _ := by
        change _ ≤ (W.row K).image (fun s => if s ∈ J then Y else ⊤) (t - b)
        refine W.image_le_shift b hK ?_ _
        intro s
        split
        · next hs => exact h _ (hb s hs)
        · exact le_top
  exact (gap_mono_left hle Y).trans
    ((W.row K).gap_map_eval_le _ (fun _ => Y) (t - b))

/-- Constant constraints also reflected under twisting. -/
theorem comap_thru {I : Finset T} {f}
    (e : Row.IsEmbedding (W.row H) (W.row K) id (I : Set T)ᶜ f) (Y : V.Cut) :
    f.comap ((W.row K).thru Y) = (W.row H).thru Y :=
  le_antisymm
    (W.le_thru_of_cofinite I fun t ht =>
      (e.map_eval_comap_le t ht _).trans ((W.row K).map_eval_thru_le _ _))
    ((f.gc _ _).mp (e.map_thru_le Y))

theorem len_thru_after_poles (H : ℤ × T) (I : Finset T) (Y : V.Cut) :
    len ((W.row (H + twistOf I)).test I ⊥ ⊓ (W.row (H + twistOf I)).thru Y)
      = W.tau H Y := by
  obtain ⟨f, e, r⟩ := W.poles H I
  rw [← r, ← f.map_comap, e.len_map, W.comap_thru e]
  rfl

/-- Corrected ranks are nonincreasing. -/
theorem tau_sub_le (h : H.1 < K.1) (Y : V.Cut) :
    W.tau K Y - K.1 * len Y ≤ W.tau H Y - H.1 * len Y := by
  obtain ⟨I, rfl⟩ := exists_twist h
  have cost := W.gap_zeros_le_card_mul _ ((W.row (H + twistOf I)).thru_le_test I Y)
  rw [gap_eq, inf_comm, W.len_thru_after_poles] at cost
  rw [tau, Prod.fst_add, twistOf_fst, Int.cast_add, Int.cast_natCast]
  cash only [cost]

/-- Excess over a full constraint is nondecreasing. -/
theorem gap_thru_le (h : H.1 < K.1) (U : T → V.Cut) (Y : V.Cut) :
    gap ((W.row H).sec U) ((W.row H).thru Y) ≤
      gap ((W.row K).sec U) ((W.row K).thru Y) := by
  obtain ⟨I, rfl⟩ := exists_twist h
  obtain ⟨f, e, _⟩ := W.poles H I
  rw [← W.comap_thru e, ← f.gap_map]
  exact gap_mono_left (e.map_sec_le (U := U) (U' := U) (fun _ _ => le_rfl)) _

theorem test_excess_le (h : H.1 < K.1) (J : Finset T) (Y : V.Cut) :
    len ((W.row H).test J Y) - W.tau H Y ≤ len ((W.row K).test J Y) - W.tau K Y := by
  rw [tau, tau, ← gap_of_ge ((W.row H).thru_le_test J Y),
    ← gap_of_ge ((W.row K).thru_le_test J Y)]
  exact W.gap_thru_le h _ _

omit [Sites T] in
theorem pole_gain (H : ℤ × T) (t : T) (U : T → V.Cut) :
    len ((W.row H).sec U) + len ((W.row (H + (1,t))).image U t) ≤
      len ((W.row (H + (1,t))).sec U) := by
  obtain ⟨f, e, r⟩ := W.pole H t
  rw [← ((W.row (H + (1,t))).eval t).rank ((W.row _).sec U), ← r, add_comm]
  refine add_le_add le_rfl ?_
  rw [← e.len_map]
  exact len_mono (le_inf (e.map_sec_le (U := U) (U' := U) (fun _ _ => le_rfl))
    (f.map_mono le_top))

/-- Gain on increasing degree. -/
theorem len_sec_gain (h : H.1 < K.1) (U : T → V.Cut) (t : T) :
    len ((W.row H).sec U) + ((K.1 : ℝ) - H.1 - 1) * len ((W.row H).image U t)
      ≤ len ((W.row K).sec U) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, K.1 = H.1 + n + 1 := ⟨(K.1 - H.1 - 1).toNat, by omega⟩
  induction n generalizing K with
  | zero =>
    simpa [hn] using W.len_sec_le h U
  | succ n ih =>
    let L := K - (1,t)
    have hl : L.1 = K.1 - 1 := rfl
    have g := ih (K := L) (by omega) (by omega)
    rw [hl, Int.cast_sub, Int.cast_one] at g
    have g' := W.pole_gain L t U
    rw [show L + (1,t) = K from sub_add_cancel ..] at g'
    have g'' := len_mono (W.image_le (show H.1 + 2 ≤ K.1 from by omega) U t)
    cash only [g, g', g'']

/-- Upper Lipschitz bound, without finite support hypothesis.
When dividing sections vanishing along the new divisor we may
need to re-impose the tests there, but the two costs together at
a site are still at most the whole length. -/
theorem len_sec_sub_le (h : H.1 < K.1) (U : T → V.Cut) :
    len ((W.row K).sec U) - len ((W.row H).sec U) ≤
      ((K.1 : ℝ) - H.1) * total V.Cut := by
  obtain ⟨I, hI⟩ := exists_twist h
  obtain ⟨f, e, r⟩ : ∃ f, Row.IsEmbedding (W.row H) (W.row K) id (I : Set T)ᶜ f ∧
      f.range = (W.row K).test I ⊥ := by rw [hI]; exact W.poles H I
  have c1 : len ((W.row K).sec U) - len (f.comap ((W.row K).sec U)) ≤
      ∑ t ∈ I, len (U t) := by
    rw [← e.len_map, f.map_comap, r, inf_comm, ← gap_eq]
    exact (W.gap_zeros_le ..).trans
      (Finset.sum_le_sum fun t _ => len_mono ((W.row K).image_le U t))
  have c2 : len (f.comap ((W.row K).sec U)) - len ((W.row H).sec U) ≤
      ∑ t ∈ I, gap ⊤ (U t) :=
    (sub_le_gap ..).trans
      (((W.row H).gap_sec_le I fun t ht =>
        (e.map_eval_comap_le t ht _).trans ((W.row K).image_le U t)).trans
        (Finset.sum_le_sum fun _ _ => gap_mono_left le_top _))
  have he : (K.1 : ℝ) - H.1 = I.card := by simp [hI]
  simp only [gap_eq, top_inf_eq, len_top, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul] at c2
  rw [he]
  cash only [c1, c2]

end Wing


namespace Wing

variable {C : Stage} [C.Full] {V : C.Obj} (W : Wing T V)

theorem tau_nonneg (H : ℤ × T) (Y : V.Cut) : 0 ≤ W.tau H Y :=
  len_nonneg _

theorem tau_mono (H : ℤ × T) : Monotone (W.tau H) :=
  fun _ _ h => len_mono ((W.row H).thru_mono h)

theorem tau_top (H : ℤ × T) : W.tau H ⊤ = total (W.row H).W.Cut := by
  rw [tau, Row.thru_top, len_top]

theorem tau_super (H : ℤ × T) (Y Z : V.Cut) :
    W.tau H Y + W.tau H Z ≤ W.tau H (Y ⊓ Z) + W.tau H (Y ⊔ Z) :=
  (W.row H).len_thru_super Y Z

theorem value_le (H : ℤ × T) (Y : V.Cut) :
    W.value Y ≤ ↑(W.tau H Y - H.1 * len Y : ℝ) :=
  ciInf_le' (fun K => ((W.tau K Y - K.1 * len Y : ℝ) : WithBot ℝ)) H

theorem value_le_score (H : ℤ × T) (J : Finset T) (Y : V.Cut) :
    W.value Y ≤ ↑(W.score H J Y) :=
  (W.value_le H Y).trans (WithBot.coe_le_coe.mpr
    (sub_le_sub (len_mono ((W.row H).thru_le_test J Y)) le_rfl))

theorem le_value_iff {a : WithBot ℝ} {Y : V.Cut} :
    a ≤ W.value Y ↔ ∀ H, a ≤ ↑(W.tau H Y - H.1 * len Y : ℝ) :=
  ⟨fun h H => h.trans (W.value_le H Y), fun h => le_ciInf h⟩

theorem le_value_iff_score {a : WithBot ℝ} {Y : V.Cut} :
    a ≤ W.value Y ↔ ∀ H J, a ≤ ↑(W.score H J Y) := by
  refine ⟨fun h H J => h.trans (W.value_le_score H J Y),
    fun h => W.le_value_iff.mpr fun H => ?_⟩
  exact ge_of_tendsto ((WithBot.continuous_coe.tendsto _).comp
    (((W.row H).tendsto_test Y).len.sub_const (H.1 * len Y)))
    (Eventually.of_forall (h H))

@[fun_prop] theorem continuous_score (H : ℤ × T) (J : Finset T) :
    Continuous (W.score H J) :=
  ((W.row H).continuous_test J).len.sub (continuous_const.mul continuous_len)

theorem score_super (H : ℤ × T) (J : Finset T) (Y Z : V.Cut) :
    W.score H J Y + W.score H J Z ≤ W.score H J (Y ⊓ Z) + W.score H J (Y ⊔ Z) := by
  unfold score
  rw [sub_add_sub_comm, sub_add_sub_comm (len ((W.row H).test J (Y ⊓ Z))),
    ← mul_add, ← mul_add, len_val]
  exact sub_le_sub ((W.row H).len_test_super J Y Z) le_rfl

theorem score_anti (H : ℤ × T) {I J : Finset T} (h : I ⊆ J) :
    W.score H J ≤ W.score H I :=
  fun Y => sub_le_sub (len_mono ((W.row H).test_anti h Y)) le_rfl

theorem isClosed_value_ge (a : ℝ) :
    IsClosed {Y | (a : WithBot ℝ) ≤ W.value Y} := by
  simp only [W.le_value_iff_score, WithBot.coe_le_coe, Set.ofPred_forall]
  exact isClosed_iInter fun H => isClosed_iInter fun J =>
    isClosed_le continuous_const (W.continuous_score H J)

variable [Sites T]

theorem tendsto_value {ι : Type*} {f : Filter ι} {K : ι → ℤ × T}
    (h : Tendsto (fun i => (K i).1) f atTop) (Y : V.Cut) :
    Tendsto (fun i => ((W.tau (K i) Y - (K i).1 * len Y : ℝ) : WithBot ℝ))
      f (𝓝 (W.value Y)) := by
  refine tendsto_order.mpr
    ⟨fun _ ha => Eventually.of_forall fun i => ha.trans_le (W.value_le _ Y), ?_⟩
  intro b hb
  rw [gt_iff_lt, ← not_le, W.le_value_iff] at hb
  push Not at hb
  obtain ⟨H, hH⟩ := hb
  filter_upwards [h.eventually (eventually_gt_atTop H.1)] with i hi
  exact lt_of_le_of_lt (WithBot.coe_le_coe.mpr (W.tau_sub_le hi Y)) hH

/-- A sufficiently large finite test at a higher twist is better. -/
theorem eventually_score_le {H K : ℤ × T} (h : H.1 + 2 ≤ K.1) (J : Finset T) :
    ∀ᶠ L in atTop, W.score K L ≤ W.score H J := by
  obtain ⟨I, rfl, hi⟩ := exists_twist_avoiding h J
  filter_upwards [eventually_ge_atTop I, eventually_ge_atTop J] with L hl hl'
  exact W.score_le_after_poles H hi hl hl'

/-- A decreasing cofinal sequence of scores. The predicate allows one
to specify extra requirements (e.g., sufficiently high twist, trivial
point sum, injective joint evaluation). -/
theorem exists_seq_score
    (P : ℤ × T → Finset T → Prop)
    (hp : ∀ d : ℤ, ∃ K : ℤ × T, d ≤ K.1 ∧ ∃ᶠ J in atTop, P K J) :
    ∃ (K : ℕ → ℤ × T) (J : ℕ → Finset T),
      (∀ n, P (K n) (J n)) ∧ Tendsto (fun n => (K n).1) atTop atTop ∧
      Antitone (fun n => W.score (K n) (J n)) ∧
      ∀ H I, ∀ᶠ n in atTop, W.score (K n) (J n) ≤ W.score H I := by
  let := Sites.countable T
  let B := (ℤ × T) × Finset T
  obtain ⟨g, hg⟩ := exists_surjective_nat B
  have step (n : ℕ) (b : B) :
      ∃ c : B, P c.1 c.2 ∧ (n : ℤ) ≤ c.1.1 ∧
        W.score c.1 c.2 ≤ W.score b.1 b.2 ∧
        W.score c.1 c.2 ≤ W.score (g n).1 (g n).2 := by
    obtain ⟨K, hK, h⟩ := hp (max n (max (b.1.1 + 2) ((g n).1.1 + 2)))
    simp only [max_le_iff] at hK
    obtain ⟨h1,h2,h3⟩ := hK
    obtain ⟨J,hP,hJ⟩ := (h.and_eventually ((W.eventually_score_le h2 b.2).and
      (W.eventually_score_le h3 (g n).2))).exists
    exact ⟨(K,J),hP,h1,hJ⟩
  choose step' hstep using step
  let f : ℕ → B := Nat.rec (g 0) step'
  have ha : Antitone (fun n => W.score (f (n+1)).1 (f (n+1)).2) :=
    antitone_nat_of_succ_le fun n => (hstep (n+1) (f (n+1))).2.2.1
  refine ⟨fun n => (f (n+1)).1, fun n => (f (n+1)).2,
    fun n => (hstep n (f n)).1, ?_, ha, ?_⟩
  · exact tendsto_atTop_mono (fun n => (hstep n (f n)).2.1) tendsto_natCast_atTop_atTop
  intro H I
  obtain ⟨n,hn⟩ := hg (H,I)
  filter_upwards [eventually_ge_atTop n] with m hm
  refine (ha hm).trans ?_
  simpa only [hn] using (hstep n (f n)).2.2.2

omit [Sites T] in
theorem tendsto_score {ι : Type*} {f : Filter ι} {K : ι → ℤ × T} {J : ι → Finset T}
    (h : ∀ H I, ∀ᶠ i in f, W.score (K i) (J i) ≤ W.score H I)
    (Y : V.Cut) :
    Tendsto (fun i => (W.score (K i) (J i) Y : WithBot ℝ)) f (𝓝 (W.value Y)) := by
  refine tendsto_order.mpr
    ⟨fun _ ha => Eventually.of_forall fun i => ha.trans_le (W.value_le_score _ _ Y), ?_⟩
  intro b hb
  rw [gt_iff_lt, ← not_le, W.le_value_iff_score] at hb
  push Not at hb
  obtain ⟨H,I,hb⟩ := hb
  filter_upwards [h H I] with i hi
  exact lt_of_le_of_lt (WithBot.coe_le_coe.mpr (hi Y)) hb

end Wing
end OAI.NumberTheory.BSD.C11.D
