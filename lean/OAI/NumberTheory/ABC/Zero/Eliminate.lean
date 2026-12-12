module

public import OAI.NumberTheory.ABC.Zero.Statement
public import OAI.NumberTheory.ABC.Zero.Tangent
import OAI.NumberTheory.ABC.Witt.TranslateBounds
import OAI.NumberTheory.ABC.Witt.Determinant
import OAI.NumberTheory.ABC.Zero.Wronskian

/-!
# Elimination

One step of §3's projection lemma: start at level `k`, with a nonzero
polynomial of degree `a * p^k` or less and index ≥ `p^k` at the points
of interest. End at level `k - 1`, with `a` changed to
`rise (Fintype.card σ) a`. We **keep the full Witt length**.

First obtain a polynomial killed by the derivations in slot `k`,
at controlled cost in index, and raise it to a power (`eliminate_all`).
Second, cheaply obtain a polynomial killed by the base
derivations (`kill_base`). This lets us take a p-th root and
conclude (`descend`).
-/

public section
noncomputable section
namespace OAI.NumberTheory.ABC.Zero
open OAI.NumberTheory.ABC.Witt

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {S : Set (σ → W p s K)} {f : WP σ s K} {d r : ℝ}

/-- Degree/index bounds on a nonzero polynomial, along `S`. -/
structure Good (S : Set (σ → W p s K)) (d r : ℝ) (f : WP σ s K) : Prop where
  ne : f ≠ 0
  deg : Deg (wt p) d f
  low : ∀ z ∈ S, Low (wt p) r (shift z f)

theorem Good.mono (hf : Good S d r f) {d' r' : ℝ} (hd : d ≤ d') (hr : r' ≤ r) :
    Good S d' r' f :=
  ⟨hf.ne, hf.deg.mono hd, fun z hz => (hf.low z hz).mono hr⟩

theorem Good.pow (hf : Good S d r f) (n : ℕ) : Good S (n * d) (n * r) (f ^ n) :=
  ⟨pow_ne_zero _ hf.ne, hf.deg.pow n, by
    intro z hz; rw [map_pow]; exact (hf.low z hz).pow n⟩

theorem Good.root [CharP K p] (hf : Good S (p * d) (p * r) (f ^ p)) :
    Good S d r f := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  refine ⟨(pow_ne_zero_iff hp).mp hf.ne, hf.deg.of_frobenius, fun z hz => ?_⟩
  have h := hf.low z hz
  rw [map_pow] at h
  exact h.of_frobenius

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

section
variable (i : σ) (k : Fin s)

private theorem degD (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) (d - n * P[k]) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)

private theorem degD' (hf : Deg (wt p) d f) (n : ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))

private theorem lowD {z : σ → W p s K} (hf : Low (wt p) r (shift z f)) (n : ℕ) :
    Low (wt p) (r - n * P[k]) (shift z ((D p i k)^[n] f)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub,
      D_apply, shift_invDeriv]
    simpa [Finsupp.weight_single, wt] using ih.invDeriv (Finsupp.single (i, k) 1)

private theorem preserve {j : σ} {l : Fin s} (hf : D p j l f = 0) (n : ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f, hf]
  exact Function.iterate_fixed (map_zero _) _

private theorem lastD (hf : f ≠ 0) {a : ℕ} (ha : (D p i k)^[a] f = 0) :
    ∃ n < a, (D p i k)^[n] f ≠ 0 ∧ ∀ m > n, (D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz : (D p i k)^[a] f = 0
    · obtain ⟨n, hn, h⟩ := ih hz
      exact ⟨n, by omega, h⟩
    refine ⟨a, by omega, hz, ?_⟩
    intro m hm
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply, ha]
    exact Function.iterate_fixed (map_zero _) _

private theorem vanishD {a : ℕ} (hf : Deg (wt p) (a * P[k]) f) :
    (D p i k)^[a + 1] f = 0 := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a + 1))
  rw [sub_neg]
  gcongr
  simp

end

variable [CharP K p] {k l : Fin s} {a : ℕ}

/-- Eliminate one tangent component by forming a Wronskian
with respect to the penultimate tangent component. Its columns are
successive top derivatives. Column zero (no top differentiation)
retains index at least the original minus the penultimate derivative costs,
so the determinant also does. No truncation of Witt vectors. -/
theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf : Good S (a * P[k]) r f) :
    ∃ g, Good S (jump a * P[k]) (r - a * P[l]) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf.ne (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, ⟨hne', ?_, ?_⟩, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * P[k]) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    refine (Deg.det (c := fun _ => _) hM).mono ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro z hz
    rw [AlgHom.map_det]
    refine Low.det_col (wt_nonneg p) 0 (fun x => (lowD i l (hf.low z hz) x.val).mono ?_)
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

theorem double_le_jump (a : ℕ) : a + a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf : Good S (a * P[k]) r f) (t : Finset σ) :
    ∃ g, Good S (jump^[t.card] a * P[k]) (r - jump^[t.card] a * P[l]) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, hkill⟩ := ih
    obtain ⟨q, hq, hqi, hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

local notation "b" => Fintype.card σ

theorem double_iterate_le_rise (n a : ℕ) : 2 * jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)

/-- Eliminate all and take a power to build in some room for
further losses of index. -/
theorem eliminate_all [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf : Good S (a * P[k]) P[k] f) :
    ∃ g, Good S (rise b a * P[k]) ((b + 1 : ℝ) * P[k]) g ∧
      ∀ i, D p i k g = 0 := by
  obtain ⟨q, hq, hkill⟩ := eliminate_set hkl hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_, (hq.pow (2 * (b + 1))).mono ?_ ?_, ?_⟩
  · simp [rise, mul_assoc]
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add_one, mul_comm 2, mul_assoc]
    gcongr
    rw [mul_sub, two_mul (P[k]), le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc, hkl, pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise b a).trans ha
  · intro i
    rw [Derivation.leibniz_pow, hkill i (Finset.mem_univ i), smul_zero, smul_zero]

variable [NeZero s]

/-- Kill the base derivations by taking cheap further derivatives.
The top kills ensure nilpotency with exponent at most `p ^ k`. -/
theorem kill_base (hf : Good S d r f) (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, Good S d (r - t.card * P[k]) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg.ne he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, ⟨hne, degD' i 0 hg.deg _, ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · intro z hz
      refine (lowD i 0 (hg.low z hz) n).mono ?_
      rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n

/-- The level descent. -/
theorem descend [PerfectRing K p] [Fintype σ] (hkl : k.val = l.val + 1)
    (ha : rise b a ≤ p) (hf : Good S (a * P[k]) P[k] f) :
    ∃ g, Good S (rise b a * P[l]) P[l] g := by
  obtain ⟨q, hq, hkill⟩ := eliminate_all hkl ha hf
  obtain ⟨u, hu, _, hbase⟩ := kill_base hq hkill Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ, add_mul, add_sub_cancel_left, one_mul, hkl,
    pow_succ', mul_left_comm] at hu
  exact ⟨g, hu.root⟩

end OAI.NumberTheory.ABC.Zero
