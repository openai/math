module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Scale

/-! The input-through filter factors exactly across any cut. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter Topology
variable {lens : Unit} [Observer lens]

open Scale
local notation "F" => (lex : Filter Scale)

/-- Compose two scales, the first for indices strictly before `n`. -/
def stitch (n : ℕ) (s t : Scale) : Scale :=
  fun i ↦ if i < n then s i else t i

private lemma at_succ (n : ℕ) (P : Scale → Prop) :
    (∀ᶠ s in (level (n+1) : Filter Scale), P s) ↔
    ∀ᶠ (k:ℕ) in (free : Filter ℕ), ∀ᶠ s in (level n : Filter Scale), P (s + (k:ℝ) • axis n) := by
  rw [level]
  rfl

private lemma ends (n : ℕ) :
    ∀ᶠ s in (level n : Filter Scale), ∀ i ≥ n, s i = 0 := by
  induction n with
  | zero => rw [level]; exact (fun _ _ ↦ rfl : ∀ i ≥ 0, (0:Scale) i = 0)
  | succ n ih =>
    rw [at_succ]
    refine Eventually.of_forall fun k ↦ ih.mono fun s hs i hi ↦ ?_
    simp [axis, show i ≠ n by omega, hs i (by omega)]

private lemma at_cut (n m : ℕ) (hm : n ≤ m) (P : Scale → Prop) :
    (∀ᶠ s in (level m : Filter Scale), P s) ↔
      ∀ᶠ t in (level m : Filter Scale), ∀ᶠ s in F, P (stitch n s t) := by
  induction m, hm using Nat.le_induction generalizing P with
  | base =>
    rw [← eventually_const (f := (level n : Filter Scale))
      (p := ∀ᶠ s in (level n : Filter Scale), P s)]

    apply eventually_congr
    filter_upwards [ends n] with t ht
    rw [eventually_lex (n:=n)]
    · apply eventually_congr
      filter_upwards [ends n] with s hs
      have e : stitch n s t = s := by
        ext i
        by_cases h : i < n
        · simp [stitch, h]
        · simp [stitch, h, ht i (not_lt.mp h), hs i (not_lt.mp h)]
      rw [e]
    · intro s u h
      exact congrArg P (funext fun i ↦ by by_cases hi : i < n <;> simp [stitch, hi, h i])
  | succ m hm ih =>
    rw [at_succ, at_succ]
    apply eventually_congr
    refine Eventually.of_forall fun k ↦ ?_
    rw [ih]
    apply eventually_congr
    refine Eventually.of_forall fun t ↦ ?_
    apply eventually_congr
    refine Eventually.of_forall fun s ↦ ?_
    have e : stitch n s t + (k:ℝ) • axis m = stitch n s (t + (k:ℝ) • axis m) := by
      ext i
      by_cases h : i < n
      · simp [stitch, axis, h, (h.trans_le hm).ne]
      · simp [stitch, h]
    rw [e]

theorem eventually_stitch (n : ℕ) (P : Scale → Prop) :
    (∀ᶠ s in F, P s) ↔ ∀ᶠ t in F, ∀ᶠ s in F, P (stitch n s t) := by
  change (∀ᶠ m in (free : Filter ℕ), ∀ᶠ s in (level m : Filter Scale), P s) ↔
    ∀ᶠ m in (free : Filter ℕ), ∀ᶠ t in (level m : Filter Scale), ∀ᶠ s in F, P (stitch n s t)
  exact eventually_congr (Scale.free_le_atTop ((eventually_ge_atTop n).mono fun m hm ↦
    at_cut n m hm P))

private def Pos (d : Scale →ₗ[ℝ] ℝ) (k : ℕ) :=
  0 < d (axis k) ∧ ∀ i < k, d (axis i) = 0

private lemma pos_level (d : Scale →ₗ[ℝ] ℝ) {k : ℕ} (hk : Pos d k) (m : ℕ) :
    (m ≤ k → ∀ᶠ s in (level m : Filter Scale), d s = 0) ∧
      (k < m → Tendsto d (level m) atTop) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ ?_, by omega⟩
    rw [level]
    exact map_zero d
  | succ m ih =>
    constructor
    · intro h
      rw [at_succ]
      refine Eventually.of_forall fun _ ↦ (ih.1 (by omega)).mono fun s hs ↦ ?_
      rw [map_add, hs, map_smul, hk.2 m h, smul_zero, add_zero]
    intro h
    refine tendsto_atTop.2 fun b ↦ ?_
    rw [at_succ]
    by_cases e : m = k
    · subst m
      have c : Tendsto (fun t : ℕ ↦ (t:ℝ)) free atTop :=
        tendsto_natCast_atTop_atTop.mono_left Scale.free_le_atTop
      filter_upwards [(c.atTop_mul_const hk.1).eventually (eventually_ge_atTop b)] with t ht
      filter_upwards [ih.1 le_rfl] with s hs
      rw [map_add, hs, zero_add, map_smul]
      exact ht
    refine Eventually.of_forall fun t ↦ ?_
    filter_upwards [(ih.2 (by omega)).eventually
      (eventually_ge_atTop (b - d ((t:ℝ) • axis m)))] with s hs
    rwa [map_add, ← sub_le_iff_le_add]

private lemma pos_lim (d : Scale →ₗ[ℝ] ℝ) {k : ℕ} (hk : Pos d k) :
    Tendsto d lex atTop := by
  intro S hS
  change ∀ᶠ m in (free : Filter ℕ), ∀ᶠ s in (level m : Filter Scale), d s ∈ S
  exact Scale.free_le_atTop
    ((eventually_gt_atTop k).mono fun m hm ↦ (pos_level d hk m).2 hm hS)

/-- Sign decided by first nonzero coefficient after ties. -/
theorem tendsto_atTop_iff_first (d : Scale →ₗ[ℝ] ℝ) :
    Tendsto d lex atTop ↔ ∃ k, 0 < d (axis k) ∧ ∀ i < k, d (axis i) = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hk⟩ ↦ pos_lim d hk⟩
  have p := h.eventually (eventually_gt_atTop 0)
  by_cases ex : ∃ k, d (axis k) ≠ 0
  · have lo : ∀ i < Nat.find ex, d (axis i) = 0 :=
      fun i hi ↦ not_not.mp (Nat.find_min ex hi)
    rcases lt_or_gt_of_ne (Nat.find_spec ex) with a|a
    · have q : Pos (-d) (Nat.find ex) := ⟨neg_pos.mpr a, fun i hi ↦ by simp [lo i hi]⟩
      obtain ⟨_, s, t⟩ := (p.and ((pos_lim _ q).eventually (eventually_gt_atTop 0))).exists
      exact (lt_asymm s (neg_pos.mp t)).elim
    exact ⟨_, a, lo⟩
  push Not at ex
  have z : ∀ᶠ s in F, d s = 0 := by
    change ∀ᶠ m in (free : Filter ℕ), ∀ᶠ s in (level m : Filter Scale), d s = 0

    refine Eventually.of_forall fun m ↦ ?_
    induction m with
    | zero => rw [level]; exact map_zero d
    | succ m ih =>
      rw [at_succ]
      refine Eventually.of_forall fun _ ↦ ih.mono fun s hs ↦ ?_
      rw [map_add, hs, map_smul, ex, smul_zero, add_zero]
  obtain ⟨_, u, v⟩ := (p.and z).exists
  exact (ne_of_gt u v).elim

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
