module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie

open Filter
open scoped ENNReal


/-! ## Entries and common denominators -/

variable {I J : Type*}

namespace Entries

variable {R : Type*} [Ring R] {a b c : Type}
variable {S : Type*} [SetLike S R] [SubringClass S R] {s : S}
variable {X Y : Matrix a b R}

theorem zero : Entries (s : Set R) (0 : Matrix a b R) :=
  fun _ _ ↦ zero_mem _

theorem one [DecidableEq a] : Entries (s : Set R) (1 : Matrix a a R) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact one_mem s
  · exact zero_mem s

theorem add (hx : Entries s X) (hy : Entries s Y) : Entries s (X + Y) :=
  fun i j ↦ add_mem (hx i j) (hy i j)


theorem neg (hx : Entries s X) : Entries s (-X) :=
  fun i j ↦ neg_mem (hx i j)

theorem sub (hx : Entries s X) (hy : Entries s Y) : Entries s (X - Y) :=
  fun i j ↦ sub_mem (hx i j) (hy i j)

theorem mul [Fintype c] {X : Matrix a c R} {Y : Matrix c b R}
    (hx : Entries s X) (hy : Entries s Y) :
    Entries s (X * Y) :=
  fun i j ↦ sum_mem fun k _ ↦ mul_mem (hx i k) (hy k j)

omit [Ring R] [SubringClass S R] in
theorem smul {K : Type*} [SMul K R] [SMulMemClass S K R]
    (hx : Entries s X) (k : K) : Entries s (k • X) :=
  fun i j ↦ SMulMemClass.smul_mem k (hx i j)

theorem nsmul (hx : Entries s X) (k : ℕ) : Entries s (k • X) :=
  fun i j ↦ nsmul_mem (hx i j) _

theorem zsmul (hx : Entries s X) (k : ℤ) : Entries s (k • X) :=
  fun i j ↦ zsmul_mem (hx i j) _

theorem sum {t : Finset I} {f : I → Matrix a b R}
    (h : ∀ i ∈ t, Entries s (f i)) :
    Entries s (∑ i ∈ t, f i) := by
  intro r c
  rw [Matrix.sum_apply]
  exact sum_mem fun i hi ↦ h i hi _ _

theorem of_dvd {d e : ℕ} (h : Entries s (d • X)) (hde : d ∣ e) :
    Entries s (e • X) := by
  obtain ⟨k, rfl⟩ := hde
  rw [mul_comm, mul_smul]
  exact h.nsmul _

end Entries


namespace Clear

variable {R : Type*} [Ring R] {s : Subring R}
variable {a b c : I → Type} [∀ i, Fintype (c i)]
variable {X Y : ∀ i, Matrix (a i) (b i) R}

theorem reindex (hx : Clear s X) (f : J → I) :
    Clear s (fun j ↦ X (f j)) := by
  obtain ⟨d,hd,h⟩ := hx
  exact ⟨d,hd,fun _ ↦ h _⟩

theorem of_reindex (f : J → I) (hf : Function.Surjective f)
    (hx : Clear s (fun j ↦ X (f j))) : Clear s X := by
  obtain ⟨d,hd,h⟩ := hx
  exact ⟨d,hd,hf.forall.mpr h⟩

theorem of_entries (h : ∀ i, Entries s (X i)) : Clear s X :=
  ⟨1,one_pos,by simpa only [one_smul]⟩

theorem zero : Clear s (fun i ↦ (0 : Matrix (a i) (b i) R)) :=
  of_entries (fun _ ↦ Entries.zero)

theorem one [∀ i, DecidableEq (a i)] :
    Clear s (fun i ↦ (1 : Matrix (a i) (a i) R)) :=
  of_entries (fun _ ↦ Entries.one)

theorem add (hx : Clear s X) (hy : Clear s Y) :
    Clear s (fun i ↦ X i + Y i) := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  refine ⟨d*e,by positivity,fun i ↦ ?_⟩
  rw [smul_add]
  exact ((hx i).of_dvd (dvd_mul_right ..)).add ((hy i).of_dvd (dvd_mul_left ..))


theorem neg (hx : Clear s X) : Clear s (fun i ↦ -X i) := by
  obtain ⟨d,hd,h⟩ := hx
  refine ⟨d,hd,fun i ↦ ?_⟩
  rw [smul_neg]
  exact (h i).neg

theorem sub (hx : Clear s X) (hy : Clear s Y) :
    Clear s (fun i ↦ X i - Y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul {X : ∀ i, Matrix (a i) (c i) R} {Y : ∀ i, Matrix (c i) (b i) R}
    (hx : Clear s X) (hy : Clear s Y) :
    Clear s (fun i ↦ X i * Y i) := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  refine ⟨d*e,by positivity,fun i ↦ ?_⟩
  rw [mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact (hx i).mul (hy i)

theorem zsmul (hx : Clear s X) (f : I → ℤ) :
    Clear s (fun i ↦ f i • X i) := by
  obtain ⟨d,hd,h⟩ := hx
  refine ⟨d,hd,fun i ↦ ?_⟩
  rw [smul_comm]
  exact (h i).zsmul _

theorem nsmul (hx : Clear s X) (f : I → ℕ) :
    Clear s (fun i ↦ f i • X i) := by
  simpa only [Nat.cast_smul_eq_nsmul] using hx.zsmul (fun i ↦ f i)


theorem qsmul [Algebra ℚ R] (hx : Clear s X) (q : ℚ) :
    Clear s (fun i ↦ q • X i) := by
  obtain ⟨d,hd,h⟩ := hx
  refine ⟨d*q.den,Nat.mul_pos hd q.den_pos,fun i ↦ ?_⟩
  rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ q.den, ← mul_smul, Rat.den_mul_eq_num,
    Int.cast_smul_eq_zsmul, smul_comm]
  exact (h i).zsmul _

theorem sum {t : Finset J} {f : J → ∀ i, Matrix (a i) (b i) R}
    (h : ∀ j ∈ t, Clear s (f j)) :
    Clear s (fun i ↦ ∑ j ∈ t, f j i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun _ hm ↦ h _ (by simp [hm])))

theorem sum_fiber {K : I → Type*} [∀ i, Fintype (K i)]
    {X : ∀ i, K i → Matrix (a i) (b i) R}
    (h : Clear s (fun i : Sigma K ↦ X i.1 i.2)) :
    Clear s (fun i ↦ ∑ j, X i j) := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,fun i ↦ ?_⟩
  rw [Finset.smul_sum]
  exact Entries.sum fun j _ ↦ h ⟨i,j⟩


theorem common_pred [Finite J] (P : J → ℕ → Prop)
    (h : ∀ j, ∃ d : ℕ, 0 < d ∧ P j d)
    (hm : ∀ j d e, d ∣ e → P j d → P j e) :
    ∃ d : ℕ, 0 < d ∧ ∀ j, P j d := by
  classical
  cases nonempty_fintype J
  choose d hd h using h
  exact ⟨∏ j, d j, Finset.prod_pos (fun _ _ ↦ hd _), fun j ↦
    hm j _ _ (Finset.dvd_prod_of_mem d (Finset.mem_univ j)) (h j)⟩

theorem cases [Finite J] (f : I → J)
    (h : ∀ j, Clear s (fun i : {i // f i = j} ↦ X i.val)) :
    Clear s X := by
  obtain ⟨d,hd,h⟩ := common_pred
    (fun j d ↦ ∀ i : {i // f i = j}, Entries (s : Set R) (d • X i.val))
    h (fun _ _ _ hde h i ↦ (h i).of_dvd hde)
  exact ⟨d,hd,fun i ↦ h (f i) ⟨i,rfl⟩⟩

theorem choose [Finite J] {X : J → ∀ i, Matrix (a i) (b i) R}
    (h : ∀ j, Clear s (X j)) (f : I → J) :
    Clear s (fun i ↦ X (f i) i) := by
  obtain ⟨d,hd,h⟩ := common_pred (fun j d ↦ ∀ i, Entries (s : Set R) (d • X j i))
    h (fun _ _ _ hde h i ↦ (h i).of_dvd hde)
  exact ⟨d,hd,fun i ↦ h _ i⟩

end Clear


namespace Ops

variable {p : Nat.Primes} {O : Ops p}
variable {a b c : I → Type} [∀ i, Fintype (c i)]

theorem AI.finite [Laws O] {a b : Type} {X : Matrix a b O.A} (hx : O.AI X) :
    O.FI (O.Fm X) :=
  fun i j ↦ Laws.af_ai (hx i j)

theorem AClear.finite [Laws O] {X : ∀ i, Matrix (a i) (b i) O.A}
    (hx : O.AClear X) :
    O.PClear (fun i ↦ O.Fm (X i)) := by
  obtain ⟨d,hd,h⟩ := hx
  refine ⟨d,hd,fun i ↦ ?_⟩
  rw [← map_nsmul]
  exact AI.finite (h i)

variable {n : I → ℕ}

namespace Cong

variable {X Y : ∀ i, Matrix (a i) (b i) O.F}

theorem iff : O.Cong n X ↔ O.PClear (fun i ↦ (mord p (n i) : ℚ)⁻¹ • X i) :=
  Iff.rfl

theorem clear (hx : O.Cong n X) : O.PClear X := by
  have h := (iff.mp hx).nsmul (fun i ↦ mord p (n i))
  have he : ∀ i, mord p (n i) • ((mord p (n i) : ℚ)⁻¹ • X i) = X i := by
    intro i; rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast NeZero.ne _)]
  simp_rw [he] at h
  exact h

theorem reindex (hx : O.Cong n X) (f : J → I) :
    O.Cong (fun j ↦ n (f j)) (fun j ↦ X (f j)) :=
  (iff.mp hx).reindex f


theorem zero : O.Cong n (fun i ↦ (0 : Matrix (a i) (b i) O.F)) := by
  simp only [iff, smul_zero]
  exact Clear.zero

theorem add (hx : O.Cong n X) (hy : O.Cong n Y) :
    O.Cong n (fun i ↦ X i + Y i) := by
  simp only [iff, smul_add]
  exact (iff.mp hx).add (iff.mp hy)

theorem neg (hx : O.Cong n X) : O.Cong n (fun i ↦ -X i) := by
  simp only [iff, smul_neg]
  exact (iff.mp hx).neg

theorem sub (hx : O.Cong n X) (hy : O.Cong n Y) :
    O.Cong n (fun i ↦ X i - Y i) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem sum {t : Finset J} {f : J → ∀ i, Matrix (a i) (b i) O.F}
    (h : ∀ j ∈ t, O.Cong n (f j)) :
    O.Cong n (fun i ↦ ∑ j ∈ t, f j i) := by
  simp only [iff, Finset.smul_sum]
  exact Clear.sum fun j hj ↦ iff.mp (h j hj)

theorem qsmul (hx : O.Cong n X) (q : ℚ) :
    O.Cong n (fun i ↦ q • X i) := by
  rw [iff]
  simp_rw [smul_comm _ q]
  exact (iff.mp hx).qsmul q

end Cong

variable {S : ∀ i, Matrix (a i) (c i) O.F} {T : ∀ i, Matrix (c i) (b i) O.F}

theorem Cong.mul (hs : O.Cong n S) (ht : O.PClear T) :
    O.Cong n (fun i ↦ S i * T i) := by
  simp only [Cong.iff, ← Matrix.smul_mul]
  exact (Cong.iff.mp hs).mul ht


theorem PClear.mul_cong (hs : O.PClear S) (ht : O.Cong n T) :
    O.Cong n (fun i ↦ S i * T i) := by
  simp only [Cong.iff, ← Matrix.mul_smul]
  exact hs.mul (Cong.iff.mp ht)


theorem FI.of_unit [Laws O] {a b : Type} {X : Matrix a b O.F} {c : ℕ}
    (hx : O.FI (c • X)) (hc : ¬ p.val ∣ c) : O.FI X := by
  have hc' : (c : ℚ) ≠ 0 := by
    exact_mod_cast mt (fun h : c = 0 ↦ h ▸ dvd_zero _) hc
  intro i j
  have h := O.fi.mul_mem (Laws.fi_unit (O := O) c hc) (hx i j)
  change (c : ℚ)⁻¹ • (1 : O.F) * (c • X i j) ∈ O.fi at h
  rwa [smul_mul_assoc, one_mul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hc'] at h

theorem PClear.power [Laws O] {X : ∀ i, Matrix (a i) (b i) O.F}
    (hx : O.PClear X) : ∃ k : ℕ, ∀ i, O.FI ((p.val ^ k : ℕ) • X i) := by
  obtain ⟨d,hd,h⟩ := hx
  have hf : FiniteMultiplicity p.val d :=
    Nat.finiteMultiplicity_iff.mpr ⟨p.prop.ne_one,hd⟩
  obtain ⟨c,hc,hc'⟩ := hf.exists_eq_pow_mul_and_not_dvd
  refine ⟨multiplicity p.val d, fun i ↦ FI.of_unit ?_ hc'⟩
  rw [← mul_smul, mul_comm, ← hc]
  exact h i

end Ops
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie
