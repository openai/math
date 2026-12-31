module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Box filtration on an affine algebra. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]
  {ι : Type} [Fintype ι] (x : ι → L)

def mon (e : ι → ℕ) := ∏ i, x i ^ e i

def box (n : ℕ) : Submodule K L :=
  Submodule.span K {y | ∃ e : ι → ℕ, (∀ i, e i ≤ n) ∧ mon x e = y}

lemma box_mon {n} (e) (h : ∀ i, e i ≤ n) : mon x e ∈ box K x n :=
  Submodule.subset_span ⟨e, h, rfl⟩

instance box_finite (n) : FiniteDimensional K (box K x n) :=
  FiniteDimensional.span_of_finite K
    ((Set.Finite.pi' (fun _ : ι ↦ Set.finite_Iic n)).image (mon x))

variable {K x}

lemma box_mono {m n} (h : m ≤ n) : box K x m ≤ box K x n := by
  apply Submodule.span_mono
  rintro _ ⟨e, he, rfl⟩
  exact ⟨e, fun i ↦ (he i).trans h, rfl⟩

lemma box_mul {m n} {y z} (hy : y ∈ box K x m) (hz : z ∈ box K x n) :
    y * z ∈ box K x (m+n) := by
  suffices box K x m * box K x n ≤ box K x (m+n) from this (Submodule.mul_mem_mul hy hz)
  unfold box
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨f, hf, rfl⟩, rfl⟩
  exact ⟨e+f, fun i ↦ add_le_add (he i) (hf i), by simp [mon, pow_add, Finset.prod_mul_distrib]⟩

lemma adjoin_box {y} (hy : y ∈ Algebra.adjoin K (Set.range x)) : ∃ n, y ∈ box K x n := by
  classical
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    refine ⟨1, Submodule.subset_span ⟨fun j ↦ if j = i then 1 else 0, ?_, ?_⟩⟩
    · intro j; dsimp; split <;> simp
    · simp [mon, apply_ite]
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    apply Submodule.smul_mem
    simpa [mon] using box_mon K x (n := 0) 0 (by simp)
  | add y z _ _ a b =>
    obtain ⟨m, hm⟩ := a
    obtain ⟨n, hn⟩ := b
    exact ⟨max m n, add_mem (box_mono (le_max_left _ _) hm) (box_mono (le_max_right _ _) hn)⟩
  | mul y z _ _ a b =>
    obtain ⟨m, hm⟩ := a
    obtain ⟨n, hn⟩ := b
    exact ⟨_, box_mul hm hn⟩

variable (x)

lemma mon_mod (p : ℕ) (e : ι → ℕ) :
    mon x e = mon x (fun i ↦ e i / p) ^ p * mon x (fun i ↦ e i % p) := by
  unfold mon
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

variable {x}

lemma mon_span (hx : Algebra.adjoin K (Set.range x) = ⊤) {p : ℕ} (hp : 0 < p)
    (h : ∀ z : L, ∃ b, algebraMap K L b = z ^ p) :
    ⊤ ≤ Submodule.span K (Set.range fun e : ι → Fin p ↦ mon x (fun i ↦ (e i).val)) := by
  intro y _
  obtain ⟨n, hn⟩ := adjoin_box (show y ∈ Algebra.adjoin K (Set.range x) from hx ▸ Algebra.mem_top)
  refine SetLike.le_def.mp (Submodule.span_le.mpr ?_) hn
  rintro _ ⟨e, _, rfl⟩
  rw [mon_mod x p e, ← (h _).choose_spec, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun i ↦ ⟨_, Nat.mod_lt (e i) hp⟩, rfl⟩)

omit [Fintype ι] in
lemma clearDen (hx : adjoin K (Set.range x) = ⊤) (s : Finset L) :
    ∃ d ∈ Algebra.adjoin K (Set.range x), d ≠ 0 ∧
      ∀ y ∈ s, d * y ∈ Algebra.adjoin K (Set.range x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
  | @insert y s _ ih =>
    obtain ⟨d, hd, hn, hm⟩ := ih
    by_cases hy : y = 0
    · exact ⟨d, hd, hn, (Finset.forall_mem_insert _ _ _).mpr ⟨by simp [hy], hm⟩⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.mp
      (show y ∈ adjoin K (Set.range x) from hx ▸ mem_top)
    have ne : b ≠ 0 := by rintro rfl; simp at hy
    refine ⟨b * d, mul_mem hb hd, mul_ne_zero ne hn, (Finset.forall_mem_insert _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [mul_comm b, mul_assoc, mul_div_cancel₀ _ ne]
      exact mul_mem hd ha
    · intro z hz
      rw [mul_assoc]
      exact mul_mem hb (hm z hz)

lemma clearBox (hx : adjoin K (Set.range x) = ⊤) (s : Finset L) {r : ℕ} (hr : 0 < r) :
    ∃ (N : ℕ) (d : L), d ≠ 0 ∧ d ∈ box K x N ∧ ∀ y ∈ s, d ^ r * y ∈ box K x N := by
  obtain ⟨d, hd, hn, hm⟩ := clearDen hx s
  obtain ⟨m, ha⟩ := adjoin_box hd
  have h (y : s) : ∃ n, d ^ r * y.1 ∈ box K x n := by
    apply adjoin_box
    rw [← Nat.sub_add_cancel hr, pow_succ, mul_assoc]
    exact mul_mem (pow_mem hd _) (hm _ y.2)
  choose n hn' using h
  refine ⟨max m (Finset.univ.sup n), d, hn, box_mono (le_max_left _ _) ha, fun y hy ↦
    box_mono (le_max_of_le_right (Finset.le_sup (Finset.mem_univ _))) (hn' ⟨y, hy⟩)⟩

end OAI.AlgebraicGeometry.Langlands.Stability
