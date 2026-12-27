module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Badge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Fixed

/-!
# Fine error rules at p
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

variable {p : Nat.Primes} {O : Ops p} [O.Laws]
variable {I : Type*} {n : I → ℕ}

section
variable {a b c : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)] [∀ i, Fintype (c i)]
variable {X Y : ∀ i, Matrix (a i) (b i) O.F}
variable {S : ∀ i, Matrix (a i) (c i) O.F} {T : ∀ i, Matrix (c i) (b i) O.F}

theorem Badge.mord (h : ∀ i, O.FI (X i)) :
    O.Badge n (fun i => BSD.P5.Lie.mord p (n i) • X i) :=
  ⟨fun i => (h i).nsmul _,
   (Negligible.zero n).of_le (fun i => (Laws.len_pow (h i) _).le)⟩

theorem Cong.brief (h : O.Cong n X) : O.Brief n X := by
  obtain ⟨d,hd,h⟩ := h
  refine ⟨d,hd,?_⟩
  convert Badge.mord (n := n) h using 1
  funext i
  have H : (mord p (n i) : ℚ) ≠ 0 := (Nat.cast_pos.mpr (mord_pos ..)).ne'
  rw [smul_comm _ d,← Nat.cast_smul_eq_nsmul ℚ (mord ..), smul_inv_smul₀ H]

theorem Badge.zero : O.Badge n (fun i => (0 : Matrix (a i) (b i) O.F)) := by
  simpa only [smul_zero] using Badge.mord (O := O) (n := n) (a := a) (b := b) (fun _ => Entries.zero)

theorem Badge.add (hx : O.Badge n X) (hy : O.Badge n Y) :
    O.Badge n (fun i => X i + Y i) :=
  ⟨fun i => (hx.fi i).add (hy.fi i),
   (hx.small.add hy.small).of_le (fun i => Laws.len_add (hx.fi i) (hy.fi i) _)⟩

theorem Badge.left (hs : ∀ i, O.FI (S i)) (ht : O.Badge n T) :
    O.Badge n (fun i => S i * T i) :=
  ⟨fun i => (hs i).mul (ht.fi i),
   ht.small.of_le (fun i => (le_min_iff.mp (Laws.len_mul (hs i) (ht.fi i) _)).2)⟩

theorem Badge.mul (hs : O.Badge n S) (ht : ∀ i, O.FI (T i)) :
    O.Badge n (fun i => S i * T i) :=
  ⟨fun i => (hs.fi i).mul (ht i),
   hs.small.of_le (fun i => (le_min_iff.mp (Laws.len_mul (hs.fi i) (ht i) _)).1)⟩

theorem Badge.nsmul (hx : O.Badge n X) (k : ℕ) :
    O.Badge n (fun i => k • X i) := by
  induction k with
  | zero => simp only [zero_smul]; exact Badge.zero
  | succ _ ih => simp only [succ_nsmul]; exact ih.add hx

theorem Badge.of_dvd {d e : ℕ} (hx : O.Badge n (fun i => d • X i)) (h : d ∣ e) :
    O.Badge n (fun i => e • X i) := by
  obtain ⟨k,rfl⟩ := h
  rw [mul_comm]
  simpa only [mul_smul] using hx.nsmul k

theorem Badge.sum {J : Type*} {t : Finset J} {f : J → ∀ i, Matrix (a i) (b i) O.F}
    (h : ∀ j ∈ t, O.Badge n (f j)) :
    O.Badge n (fun i => ∑ j ∈ t, f j i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Badge.zero
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih (fun k hk => h k (by simp [hk])))

theorem Brief.add (hx : O.Brief n X) (hy : O.Brief n Y) :
    O.Brief n (fun i => X i + Y i) := by
  obtain ⟨d,hd,x⟩ := hx
  obtain ⟨e,he,y⟩ := hy
  refine ⟨d*e,by positivity,?_⟩
  simp only [smul_add]
  exact (x.of_dvd (dvd_mul_right ..)).add (y.of_dvd (dvd_mul_left ..))

omit [∀ i, Finite (a i)] [∀ i, Finite (b i)] [O.Laws] in
private lemma scale (d e : ℕ) (i : I) :
    (d*e) • (S i * T i) = (d • S i) * (e • T i) := by
  rw [mul_smul,← Matrix.mul_smul,← Matrix.smul_mul]

theorem Brief.mul (hs : O.Brief n S) (ht : O.PClear T) :
    O.Brief n (fun i => S i * T i) := by
  obtain ⟨d,hd,s⟩ := hs
  obtain ⟨e,he,t⟩ := ht
  refine ⟨d*e,by positivity,?_⟩
  simp_rw [scale (S := S) (T := T)]
  exact s.mul t

theorem PClear.mul_brief (hs : O.PClear S) (ht : O.Brief n T) :
    O.Brief n (fun i => S i * T i) := by
  obtain ⟨d,hd,s⟩ := hs
  obtain ⟨e,he,t⟩ := ht
  refine ⟨d*e,by positivity,?_⟩
  simp_rw [scale (S := S) (T := T)]
  exact Badge.left s t

end

variable {a b : Type}

omit [O.Laws] in
private theorem mark [DecidableEq a] [DecidableEq b] (i : a) (j : b) :
    O.FI (Matrix.single i j 1) := by
  intro r s
  rw [Matrix.single_apply]
  split
  · exact one_mem _
  · exact zero_mem _

variable [Finite a] [Finite b] {X : I → Matrix a b O.F}

theorem Badge.cells :
    O.Badge n X ↔ ∀ i j, O.Badge n (fun k => cell (X k i j)) := by
  classical
  let _ := Fintype.ofFinite a
  let _ := Fintype.ofFinite b
  constructor
  · intro h i j
    simp_rw [cell_get]
    exact (Badge.left (fun _ => mark _ _) h).mul (fun _ => mark _ _)
  · intro h
    rw [show X = fun k => ∑ i, ∑ j, Matrix.single i j (X k i j)
      from funext (fun _ => Matrix.matrix_eq_sum_single _)]
    refine Badge.sum fun i _ => Badge.sum fun j _ => ?_
    simp_rw [single_via_cell i j]
    exact (Badge.left (fun _ => mark _ _) (h i j)).mul (fun _ => mark _ _)

theorem Brief.cells :
    O.Brief n X ↔ ∀ i j, O.Brief n (fun k => cell (X k i j)) := by
  constructor
  · rintro ⟨d,pos,h⟩ i j
    exact ⟨d,pos,Badge.cells.mp h i j⟩
  · intro h
    obtain ⟨d,pos,g⟩ := Clear.common_pred
      (fun ij : a × b => fun d => O.Badge n (fun k => d • cell (X k ij.1 ij.2)))
      (fun ij => h ij.1 ij.2) (fun _ _ _ dvd x => x.of_dvd dvd)
    exact ⟨d,pos,Badge.cells.mpr (fun i j => g (i,j))⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
