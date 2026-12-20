module
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.ColumnBasis

open scoped Classical
open Matrix Submodule

variable {m n l K V : Type} [Field K]

section span

variable [AddCommGroup V] [Module K V]

theorem choose_span (vec : n → V) (score : n → ℝ) (s : Finset n) :
    ∃ t : Set n, t ⊆ s ∧ LinearIndepOn K vec t ∧
      ∀ i ∈ s, vec i ∈ span K (vec '' {j | j ∈ t ∧ score i ≤ score j}) := by
  induction s using Finset.induction_on_min_value score with
  | empty => exact ⟨∅, Set.empty_subset _, linearIndepOn_empty K _, by simp⟩
  | insert i s _ hmin ih =>
    obtain ⟨t, ts, ind, gen⟩ := ih
    by_cases h : vec i ∈ span K (vec '' t)
    · rw [Finset.coe_insert]
      refine ⟨t, ts.trans (Set.subset_insert ..), ind, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · refine span_mono (Set.image_mono ?_) h
        exact fun k hk => ⟨hk, hmin k (ts hk)⟩
      · exact gen j hj
    · rw [Finset.coe_insert]
      refine ⟨insert i t, Set.insert_subset_insert ts, ind.insert h, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact subset_span ⟨_, ⟨Set.mem_insert _ _, le_rfl⟩, rfl⟩
      · refine span_mono (Set.image_mono ?_) (gen j hj)
        exact fun k hk => ⟨Set.mem_insert_of_mem _ hk.1, hk.2⟩

end span

theorem choose_matrix [Fintype n] (M : Matrix m n K) (score : n → ℝ) :
    ∃ (t : Set n) (R : Matrix t n K), LinearIndependent K (fun i : t => M.col i) ∧
      M.submatrix id (Subtype.val : t → n) * R = M ∧
      (∀ i j, R i j ≠ 0 → score j ≤ score i) := by
  obtain ⟨t, -, ind, gen⟩ := choose_span (K := K) M.col score Finset.univ
  have pick (j : n) : ∃ f : t → K, (∑ i, f i • M.col i) = M.col j ∧
      ∀ i, f i ≠ 0 → score j ≤ score i := by
    have : M.col j ∈ span K ((fun i : t => M.col i) '' {i : t | score j ≤ score i}) := by
      refine span_mono ?_ (gen j (Finset.mem_univ _))
      rintro _ ⟨i, ⟨hi, le⟩, rfl⟩
      exact ⟨⟨i,hi⟩, le, rfl⟩
    obtain ⟨l, hl, he⟩ := (Finsupp.mem_span_image_iff_linearCombination K).mp this
    refine ⟨l, ?_, ?_⟩
    · simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using he
    · exact fun i h => (Finsupp.mem_supported _ _).mp hl (Finsupp.mem_support_iff.mpr h)
  choose f hf low using pick
  refine ⟨t, of (fun i j => f j i), ind, ?_, fun i j => low j i⟩
  ext i j
  simpa [Matrix.mul_apply, Finset.sum_apply, mul_comm] using congrFun (hf j) i

/-- Left cancellation for an independent family of columns. -/
theorem cancel [Fintype n] {M : Matrix m n K} (h : LinearIndependent K M.col)
    {X Y : Matrix n l K} (eq : M * X = M * Y) : X = Y := by
  ext i j
  refine Fintype.linearIndependent_iffₛ.mp h (X.col j) (Y.col j) ?_ i
  ext k
  simpa [Matrix.mul_apply, Finset.sum_apply, mul_comm] using congrArg (fun Z => Z k j) eq

/-- Recombination of columns onto an independent subset. -/
theorem shear [Fintype n] [DecidableEq n] (M : Matrix m n K) (score : n → ℝ) :
    ∃ (t : Set n) (N : Matrix n n K),
      (∀ i j, N i j ≠ 0 → i ∈ t ∧ j ∉ t ∧ score j ≤ score i) ∧
      LinearIndependent K (fun i : t => M.col i) ∧
      (∀ i j, (M * ((1 : Matrix n n K) - N)) i j = if j ∈ t then M i j else 0) := by
  obtain ⟨t, R, ind, eq, low⟩ := choose_matrix M score
  let N := of fun i j => if h : i ∈ t then (if j ∈ t then 0 else R ⟨i,h⟩ j) else 0
  refine ⟨t, N, ?_, ind, ?_⟩
  · intro i j
    simp only [N, of_apply]
    split
    · split
      · simp
      · exact fun h => ⟨by assumption, by assumption, low _ _ h⟩
    · simp
  · intro i j
    rw [Matrix.mul_sub, Matrix.mul_one, sub_apply, Matrix.mul_apply]
    by_cases hj : j ∈ t
    · simp [N, hj]
    · rw [ite_eq_right hj, sub_eq_zero]
      conv_lhs => rw [←eq, Matrix.mul_apply]
      rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ t) (fun k => M i k * N k j)]
      simp [N, hj, show ∀ i : {i // i ∉ t}, (i:n) ∉ t from Subtype.property]

theorem shear_kernel [Fintype n] {M : Matrix m n K} {Z : Matrix n l K} {t : Set n}
    (h : LinearIndependent K (fun i : t => M.col i))
    (hm : ∀ i j, j ∉ t → M i j = 0) (eq : M * Z = 0) :
    ∀ i ∈ t, ∀ j, Z i j = 0 := by
  intro i hi j
  refine Fintype.linearIndependent_iff.mp h (fun k => Z k j) ?_ ⟨i,hi⟩
  ext a
  have h := congrArg (fun X => X a j) eq
  simp only [Matrix.mul_apply, zero_apply] at h
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ t)] at h
  have e (i : {i // i ∉ t}) : M a i = 0 := hm _ _ i.property
  simpa [e, mul_comm] using h


/-! ### Integral adjustment with polynomial bounds -/

def IntMat (M : Matrix m n ℚ) : Prop :=
  ∀ i j, ∃ z : ℤ, (z : ℚ) = M i j

theorem IntMat.lift {M : Matrix m n ℚ} (h : IntMat M) :
    ∃ Z : Matrix m n ℤ, Z.map (Int.castRingHom ℚ) = M := by
  choose z hz using h
  exact ⟨of z, Matrix.ext hz⟩

theorem IntMat.of_map (M : Matrix m n ℤ) : IntMat (M.map (Int.castRingHom ℚ)) :=
  fun i j => ⟨M i j, rfl⟩

/-- A filtration-preserving change matrix, with inverse and entry bound on both. -/
structure Change [Fintype n] [DecidableEq n] (score : n → ℝ) (L R : Matrix n n ℚ)
    (B : ℚ) : Prop where
  mul : L * R = 1
  mul' : R * L = 1
  low : ∀ i j, L i j ≠ 0 → score j ≤ score i
  low' : ∀ i j, R i j ≠ 0 → score j ≤ score i
  bound : ∀ i j, |L i j| ≤ B
  bound' : ∀ i j, |R i j| ≤ B

section change

variable [Fintype n] [DecidableEq n] {s : n → ℝ}
  {L R L' R' : Matrix n n ℚ} {B C : ℚ}

omit [DecidableEq n] in
private theorem bound_mul (h : ∀ i j, |L i j| ≤ B) (h' : ∀ i j, |L' i j| ≤ C)
    (i j : n) : |(L * L') i j| ≤ B * C * Fintype.card n := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, |L i k * L' k j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _k : n, B*C := Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (h i k) (h' k j) (abs_nonneg _) ((abs_nonneg _).trans (h i k))
    _ = _ := by simp [mul_comm]

omit [DecidableEq n] in
private theorem low_mul (h : ∀ i j, L i j ≠ 0 → s j ≤ s i)
    (h' : ∀ i j, L' i j ≠ 0 → s j ≤ s i)
    (i j : n) (hij : (L * L') i j ≠ 0) : s j ≤ s i := by
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (h' k j (right_ne_zero_of_mul hk)).trans (h i k (left_ne_zero_of_mul hk))

theorem Change.trans (h : Change s L R B) (h' : Change s L' R' C) :
    Change s (L * L') (R' * R) (B * C * Fintype.card n) where
  mul := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc L', h'.mul, Matrix.one_mul, h.mul]
  mul' := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, h.mul', Matrix.one_mul, h'.mul']
  low := low_mul h.low h'.low
  low' := low_mul h'.low' h.low'
  bound := bound_mul h.bound h'.bound
  bound' := by rw [mul_comm B]; exact bound_mul h'.bound' h.bound'

theorem Change.diag (d : n → ℚ) (hne : ∀ i, d i ≠ 0)
    (hd : ∀ i, |d i| ≤ B) (hd' : ∀ i, |(d i)⁻¹| ≤ B) :
    Change s (diagonal d) (diagonal (fun i => (d i)⁻¹)) B := by
  constructor
  · simp [hne]
  · simp [hne]
  · intro i j; by_cases h : i = j <;> simp [h]
  · intro i j; by_cases h : i = j <;> simp [h]
  · intro i j
    have := (abs_nonneg _).trans (hd i)
    by_cases h : i = j <;> simp [h, hd, this]
  · intro i j
    have := (abs_nonneg _).trans (hd i)
    by_cases h : i = j
    · subst j; rw [diagonal_apply_eq]; exact hd' i
    · simp [h, this]

theorem Change.scale (r : ℚ) (hr : 1 ≤ r) :
    Change s (r • (1 : Matrix n n ℚ)) (r⁻¹ • (1 : Matrix n n ℚ)) r := by
  have pos : 0 < r := one_pos.trans_le hr
  have eq (r : ℚ) : r • (1 : Matrix n n ℚ) = diagonal (fun _ => r) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [eq, eq]
  exact
    (diag (s := s) (fun _ => r) (fun _ => pos.ne')
      (fun _ => (abs_of_pos pos).le)
      (fun _ => (abs_of_pos (inv_pos.mpr pos)).trans_le ((inv_le_one_of_one_le₀ hr).trans hr)))

theorem Change.one : Change s 1 1 1 := by simpa using (scale (s := s) 1 le_rfl)

end change

private theorem nil [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
    (N : Matrix n n R) (t : Set n) (h : ∀ i j, N i j ≠ 0 → i ∈ t ∧ j ∉ t) :
    (1-N)*(1+N) = 1 ∧ (1+N)*(1-N) = 1 := by
  have sq : N * N = 0 := by
    ext i j
    rw [zero_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_contra hk
    exact (h i k (left_ne_zero_of_mul hk)).2 (h k j (right_ne_zero_of_mul hk)).1
  simp [mul_add, sub_mul, mul_sub, add_mul, sq]

private theorem Change.shear [Fintype n] [DecidableEq n] (N : Matrix n n ℚ)
    (s : n → ℝ) (t : Set n)
    (h : ∀ i j, N i j ≠ 0 → i ∈ t ∧ j ∉ t ∧ s j ≤ s i)
    {B : ℚ} (hB : 1 ≤ B) (bound : ∀ i j, |N i j| ≤ B) :
    Change s (1-N) (1+N) B := by
  have pair := nil N t fun i j hij => ⟨(h i j hij).1, (h i j hij).2.1⟩
  have diag i : N i i = 0 := by
    by_contra hi
    exact (h i i hi).2.1 (h i i hi).1
  refine ⟨pair.1, pair.2, ?_, ?_, ?_, ?_⟩
  · intro i j; by_cases e : i = j
    · simp [e]
    · simpa [e] using fun hij => (h i j hij).2.2
  · intro i j; by_cases e : i = j
    · simp [e]
    · simpa [e] using fun hij => (h i j hij).2.2
  · intro i j; by_cases e : i = j <;> simp [e, diag, bound, hB]
  · intro i j; by_cases e : i = j <;> simp [e, diag, bound, hB]

private theorem mod_shear [Fintype n] [DecidableEq n] (p : ℕ) [Fact p.Prime]
    (s : n → ℝ) (M : Matrix m n ℤ) (Z : Matrix n l ℤ)
    (hm : (M * Z).map (Int.castRingHom (ZMod p)) = 0) :
    ∃ (t : Set n) (N : Matrix n n ℤ),
      Change s (1 - N.map (Int.castRingHom ℚ)) (1 + N.map (Int.castRingHom ℚ)) p ∧
      (∀ i j, j ∉ t → (p:ℤ) ∣ (M * ((1 : Matrix n n ℤ) - N)) i j) ∧
      (∀ i j, i ∈ t → (p:ℤ) ∣ (((1 : Matrix n n ℤ) + N) * Z) i j) := by
  let k := Int.castRingHom (ZMod p)
  obtain ⟨t, A, supp, ind, eq⟩ := shear (M.map k) s
  let N := A.map (fun a => (a.val:ℤ))
  have lift : N.map k = A := by ext; simp [N, k]
  refine ⟨t, N, ?_, ?_, ?_⟩
  · apply Change.shear _ _ t
    · intro i j h
      apply supp
      intro he
      exact h (by simp [N, he])
    · exact_mod_cast (Fact.out : p.Prime).one_lt.le
    · intro i j
      change |(((A i j).val:ℤ):ℚ)| ≤ _
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (ZMod.val_lt (A i j)).le
  · intro i j hj
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    change ((M * ((1 : Matrix n n ℤ) - N)).map k) i j = 0
    rw [Matrix.map_mul, Matrix.map_sub, Matrix.map_one _ (map_zero k) (map_one k), lift,
      eq, ite_eq_right hj]
    exact map_sub k
  · intro i j hi
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    change ((((1 : Matrix n n ℤ) + N) * Z).map k) i j = 0
    rw [Matrix.map_mul, Matrix.map_add, Matrix.map_one _ (map_zero k) (map_one k), lift]
    apply shear_kernel (M := M.map k * ((1 : Matrix n n (ZMod p)) - A)) _ _ _ i hi
    · convert ind using 1
      funext x y
      exact (eq y x).trans (ite_eq_left x.property)
    · exact fun i j hj => (eq i j).trans (ite_eq_right hj)
    · have pair := nil A t fun i j h => ⟨(supp i j h).1, (supp i j h).2.1⟩
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - A), pair.1, Matrix.one_mul,
        ← Matrix.map_mul]
      exact hm
    · exact map_add k


private theorem step [Fintype n] [DecidableEq n] [DecidableEq m]
    (p d : ℕ) [Fact p.Prime]
    (s : n → ℝ) (U : Matrix m n ℚ) (V : Matrix n m ℚ)
    (eq : U * V = 1) (hu : IntMat U) (hv : IntMat (((p:ℚ) * d) • V)) :
    ∃ L R, Change s L R ((p:ℚ)*p*Fintype.card n) ∧ IntMat (U * L) ∧
      IntMat ((d:ℚ) • (R * V)) := by
  let k := Int.castRingHom ℚ
  obtain ⟨M, hM⟩ := hu.lift
  obtain ⟨Z, hZ⟩ := hv.lift
  have prod : M * Z = ((p:ℤ) * d) • (1 : Matrix m m ℤ) := by
    apply Matrix.map_injective (show Function.Injective k from Int.cast_injective)
    beta_reduce
    rw [Matrix.map_mul, hM, hZ, Matrix.mul_smul, eq]
    ext i j
    rw [map_apply, smul_apply, smul_apply]
    by_cases h : i = j
    · subst j; simp [k]
    · simp [k, h]
  have modp : (M * Z).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [prod]
    ext i j
    rw [map_apply, smul_apply]
    simp
  obtain ⟨t, N, shear, divM, divZ⟩ := mod_shear p s M Z modp
  have hp : 1 ≤ (p:ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have pos : 0 < (p:ℚ) := one_pos.trans_le hp
  let D (i : n) := if i ∈ t then 1 else (p:ℚ)⁻¹
  have dia : Change s (diagonal D) (diagonal (fun i => (D i)⁻¹)) p := by
    apply Change.diag
    · intro i; dsimp [D]; split
      · exact one_ne_zero
      · exact inv_ne_zero pos.ne'
    · intro i; dsimp [D]; split
      · rwa [abs_one]
      · rw [abs_inv, abs_of_pos pos]
        exact (inv_le_one_of_one_le₀ hp).trans hp
    · intro i; dsimp [D]; split
      · rwa [inv_one, abs_one]
      · rw [inv_inv, abs_of_pos pos]
  refine ⟨_, _, shear.trans dia, ?_, ?_⟩
  · have cast :
        (M * ((1 : Matrix n n ℤ) - N)).map k = U * ((1 : Matrix n n ℚ) - N.map k) := by
      rw [Matrix.map_mul, hM, Matrix.map_sub, Matrix.map_one _ (map_zero k) (map_one k)]
      exact map_sub k
    rw [← Matrix.mul_assoc, ← cast]
    intro i j
    rw [mul_diagonal, map_apply]
    by_cases hj : j ∈ t
    · rw [show D j = 1 from ite_eq_left hj, mul_one]
      exact ⟨_, rfl⟩
    · obtain ⟨z, hz⟩ := divM i j hj
      refine ⟨z, ?_⟩
      rw [hz, map_mul, map_natCast, show D j = (p:ℚ)⁻¹ from ite_eq_right hj]
      change (z:ℚ) = p * (z:ℚ) * (p:ℚ)⁻¹
      field_simp
  · have cast :
        (((1 : Matrix n n ℤ) + N) * Z).map k =
          (p:ℚ) • ((d:ℚ) • (((1 : Matrix n n ℚ) + N.map k) * V)) := by
      rw [Matrix.map_mul, hZ, Matrix.map_add, Matrix.map_one _ (map_zero k) (map_one k),
        Matrix.mul_smul, mul_smul]
      exact map_add k
    rw [Matrix.mul_assoc, ← Matrix.mul_smul, ← inv_smul_smul₀ pos.ne'
      ((d:ℚ) • (((1 : Matrix n n ℚ) + N.map k) * V)), ← cast]
    intro i j
    rw [diagonal_mul, smul_apply, map_apply, smul_eq_mul]
    by_cases hi : i ∈ t
    · obtain ⟨z, hz⟩ := divZ i j hi
      refine ⟨z, ?_⟩
      rw [hz, map_mul, map_natCast, show D i = 1 from ite_eq_left hi, inv_one, one_mul,
        inv_mul_cancel_left₀ pos.ne']
      rfl
    · rw [show D i = (p:ℚ)⁻¹ from ite_eq_right hi, inv_inv, mul_inv_cancel_left₀ pos.ne']
      exact ⟨_, rfl⟩

private theorem clean (d : ℕ) (hd : 0 < d) :
    ∃ (C : ℚ) (k : ℕ), 0 < C ∧
    ∀ {m n : Type} [Fintype n] [DecidableEq n] [DecidableEq m]
      (s : n → ℝ) (U : Matrix m n ℚ) (V : Matrix n m ℚ),
      U * V = 1 → IntMat U → IntMat ((d:ℚ) • V) →
      ∃ L R, Change s L R (C * (Fintype.card n : ℚ)^k) ∧ IntMat (U * L) ∧ IntMat (R * V) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 1
    · subst d
      refine ⟨1, 0, one_pos, ?_⟩
      intro m n _ _ _ s U V eq hu hv
      rw [pow_zero, mul_one]
      exact ⟨_, _, Change.one, by simpa, by simpa using hv⟩
    obtain ⟨p, hp, e, rfl⟩ := Nat.exists_prime_and_dvd h
    have he : 0 < e := Nat.pos_of_mul_pos_left hd
    have lt : e < p * e := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt he
    obtain ⟨C, k, hc, ih⟩ := ih e lt he
    have : Fact p.Prime := ⟨hp⟩
    have := hp.pos
    refine ⟨(p:ℚ)*p*C, k+2, by positivity, ?_⟩
    intro m n _ _ _ s U V eq hu hv
    rw [Nat.cast_mul] at hv
    obtain ⟨L, R, g, hu, hv⟩ := step p e s U V eq hu hv
    obtain ⟨L', R', g', hu, hv⟩ := ih s (U * L) (R * V)
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, g.mul, Matrix.one_mul, eq]) hu hv
    refine ⟨L * L', R' * R, ?_, by rwa [← Matrix.mul_assoc], by rwa [Matrix.mul_assoc]⟩
    convert g.trans g' using 1
    ring

/-- Integral cleanup for a rational scored column system. Given right inverse
`V` of `U` and common denominator `c`, change columns to make both matrices
integral. Both change matrices respect the filtration and are polynomially
bounded in the number of columns (constants depending only on `c`).
The statement also permits rectangular systems. -/
theorem cleanup (c : ℕ) (hc : 0 < c) :
    ∃ (C : ℚ) (k : ℕ), 0 < C ∧
    ∀ {m n : Type} [Fintype n] [DecidableEq n] [DecidableEq m]
      (s : n → ℝ) (U : Matrix m n ℚ) (V : Matrix n m ℚ),
      U * V = 1 → IntMat ((c:ℚ) • U) → IntMat ((c:ℚ) • V) →
      ∃ L R, Change s L R (C * (Fintype.card n : ℚ)^k) ∧ IntMat (U * L) ∧ IntMat (R * V) := by
  obtain ⟨C, k, hC, h⟩ := clean (c*c) (Nat.mul_pos hc hc)
  have pos : 1 ≤ (c:ℚ) := by exact_mod_cast hc
  have nz : (c:ℚ) ≠ 0 := by positivity
  refine ⟨c*C, k+1, by positivity, ?_⟩
  intro m n _ _ _ s U V eq hu hv
  obtain ⟨L, R, g, hu, hv⟩ := h s ((c:ℚ) • U) ((c:ℚ)⁻¹ • V)
    (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ nz, eq])
    hu (by rwa [Nat.cast_mul, mul_smul, smul_inv_smul₀ nz])
  have ch := (Change.scale _ pos).trans g
  rw [pow_succ, show ∀ n : ℚ, c*C*(n^k*n) = c*(C*n^k)*n from fun n => by ring]
  exact ⟨_, _, ch,
    by rwa [← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one],
    by rwa [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]⟩


/-- Square matrix version with integral witnesses. -/
theorem cleanup_square (c : ℕ) (hc : 0 < c) :
    ∃ (C : ℚ) (k : ℕ), 0 < C ∧
    ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] [DecidableEq m]
      (s : n → ℝ) (U : Matrix m n ℚ) (V : Matrix n m ℚ),
      U * V = 1 → V * U = 1 → IntMat ((c:ℚ) • U) → IntMat ((c:ℚ) • V) →
      ∃ (M : Matrix m n ℤ) (N : Matrix n m ℤ),
        M * N = 1 ∧ N * M = 1 ∧
        Change s (V * M.map (Int.castRingHom ℚ)) (N.map (Int.castRingHom ℚ) * U)
          (C * (Fintype.card n : ℚ)^k) := by
  obtain ⟨C, k, hc, h⟩ := cleanup c hc
  refine ⟨C, k, hc, ?_⟩
  intro m n _ _ _ _ s U V right left hu hv
  obtain ⟨L, R, g, hu, hv⟩ := h s U V right hu hv
  obtain ⟨M, hM⟩ := hu.lift
  obtain ⟨N, hN⟩ := hv.lift
  let k := Int.castRingHom ℚ
  have hi : Function.Injective k := Int.cast_injective
  refine ⟨M, N, Matrix.map_injective hi ?_, Matrix.map_injective hi ?_, ?_⟩
  · beta_reduce
    rw [Matrix.map_mul, hM, hN, Matrix.map_one _ (map_zero k) (map_one k),
      Matrix.mul_assoc, ← Matrix.mul_assoc L, g.mul, Matrix.one_mul, right]
  · beta_reduce
    rw [Matrix.map_mul, hM, hN, Matrix.map_one _ (map_zero k) (map_one k),
      Matrix.mul_assoc, ← Matrix.mul_assoc V, left, Matrix.one_mul, g.mul']
  · rwa [hM, hN, ← Matrix.mul_assoc V, Matrix.mul_assoc R, left,
      Matrix.one_mul, Matrix.mul_one]

end OAI.NumberTheory.BSD.C02.ColumnBasis
