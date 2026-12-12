module

public import OAI.RingTheory.LogValuation.Basic
public import OAI.NumberTheory.ABC.Zero.Tangent
import OAI.NumberTheory.ABC.Effective.Line.Tangent
import OAI.NumberTheory.ABC.Witt.Bounds

/-!
# Greedy Frobenius extraction

`greedy` constructs a Frobenius power by cheap operations that also
avoid losing much in **one chosen log valuation** (kernel allowed).
This serves both as

* a way of dropping a level in the valued zero estimate;
* a way of restoring the degree without losing nonvanishing.

This replaces uses of Lemma `lem:frob-coeff`. We need only a suitable
extraction, not a reconstruction as a sum of terms.

Each step applies

`f ↦ D^[p-1](f X^a)`,   `0 ≤ a ≤ p-1`,

where `X` is a slot variable and `D` the corresponding invariant tangent.
It removes dependence in the sense of killing that tangent: `D^p`
is the tangent on the next level, which we have arranged to kill
the input; also it kills `X`. At the end, `ABC.Zero.root_of_D` yields
a Frobenius root.

To choose `a`, use
`(n+1)D^[n](g) = D^[n+1](g X) - D^[n+1](g) X`.
Take either `g X` or `g` as next input.

The sequence of operations is recorded as `Reach`; in particular it
will bound the cost in a **second** log valuation.
-/

public section
namespace OAI.NumberTheory.ABC.Effective.Line.Root
open ABC.Zero ABC.Witt OAI.RingTheory MvPolynomial

variable {σ K Γ : Type} [Field K]
variable [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {p s : ℕ} [Fact p.Prime]

local notation "S" => WP σ s K

variable (p) in
/-- A string of Frobenius extraction operations, of total cost at most the
given integer. The cost bounds both differentiation weight and the degree
of the multiplying monomials. -/
inductive Reach : ℕ → S → S → Prop
  | refl (c f) : Reach c f f
  | trans {c d f g h} : Reach c f g → Reach d g h → Reach (c + d) f h
  | op (f) (i : σ) (j : Fin s) (n a : ℕ) (ha : a ≤ n) :
      Reach (n * p ^ j.val) f ((D p i j)^[n] (f * X (i, j) ^ a))

section
private lemma iter_degree {f : S} {d : ℝ} (h : Deg (wt p) d f)
    (i : σ) (j : Fin s) (n : ℕ) :
    Deg (wt p) (d - n * (p : ℝ) ^ j.val) ((D p i j)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact D_degree p ih i j

theorem Reach.degree {c : ℕ} {f g : S} (r : Reach p c f g)
    {d : ℝ} (h : Deg (wt p) d f) : Deg (wt p) d g := by
  induction r with
  | refl => exact h
  | trans _ _ u v => exact v (u h)
  | op f i j n a ha =>
    rw [← add_sub_cancel_right d (n * (p : ℝ) ^ j.val)]
    exact iter_degree (h.mul (((Deg.X le_rfl).pow a).mono
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (wt_nonneg p _)))) i j n

variable (p) [CharP K p]

private lemma v_cast (v : LogValuation S Γ) (m : ℕ) (hm : 0 < m) (h : m < p) :
    v (m : S) = 0 := by
  have hp := (Fact.out (p := p.Prime)).one_lt
  have h0 : (m : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    exact fun hd => h.not_ge (Nat.le_of_dvd hm hd)
  have he : (m : S) ^ (p - 1) = 1 := by
    apply mul_right_cancel₀ h0
    rw [← pow_succ, Nat.sub_add_cancel hp.le, ← frobenius_def, map_natCast, one_mul]
  change v.toValuation (m : S) = 1
  have he' : v.toValuation (m : S) ^ (p - 1) = 1 := by rw [← map_pow, he, map_one]
  exact (pow_eq_one_iff.mp he').resolve_right (by omega)

private lemma choose_power (i : σ) (j : Fin s) (v : LogValuation S Γ) {t : WithBot Γ}
    (ht : 0 ≤ t) (hx : v (X (i, j)) ≤ t) (f : S) (n : ℕ) (hn : n < p) :
    ∃ a ≤ n, v f ≤ v ((D p i j)^[n] (f * X (i, j) ^ a)) + n • t := by
  let δ := D (R := K) p i j
  let x : S := X (i, j)
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha, h⟩ := ih (by omega)
    let g := f * x ^ a
    have eq : ((n + 1 : ℕ) : S) * δ^[n] g =
        δ^[n + 1] (g * x) - δ^[n + 1] g * x := by
      rw [eq_sub_iff_add_eq, add_comm, Nat.cast_add_one]
      exact (iterate_D_mul_X p i j g n).symm
    have h' := v.map_sub (δ^[n + 1] (g * x)) (δ^[n + 1] g * x)
    rw [← eq, v.map_mul, v_cast p v _ (by omega) hn, zero_add, v.map_mul] at h'
    rcases le_max_iff.mp h' with h' | h'
    · refine ⟨a + 1, Nat.succ_le_succ ha, ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact h.trans (add_le_add h' (nsmul_le_nsmul_left ht (Nat.le_succ n)))
    · refine ⟨a, ha.trans (Nat.le_succ n), ?_⟩
      rw [succ_nsmul', ← add_assoc]
      exact h.trans (add_le_add_left (h'.trans (add_le_add_right hx _)) _)

end

private lemma chain {x y z t : WithBot Γ} {a b : ℕ}
    (hx : x ≤ y + a • t) (hy : y ≤ z + b • t) : x ≤ z + (a + b) • t := by
  rw [add_comm a b, add_smul, ← add_assoc]
  exact hx.trans (add_le_add_left hy _)

variable (p) in
private def Killed (k : ℕ) (f : S) : Prop :=
  ∀ i (j : Fin s), j.val = k → D p i j f = 0

variable (p)

private lemma kept_mult {g : S} (a : ℕ) {i i' : σ} {j j' : Fin s}
    (hle : j ≤ j') (hne : (i, j) ≠ (i', j')) (hz : D p i' j' g = 0) :
    D p i' j' (g * X (i, j) ^ a) = 0 := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, D_X_zero p _ _ _ _ hle hne, hz]
  simp only [smul_zero, add_zero]

private lemma kept {g : S} (a n : ℕ) {i i' : σ} {j j' : Fin s}
    (hle : j ≤ j') (hne : (i, j) ≠ (i', j')) (hz : D p i' j' g = 0) :
    D p i' j' ((D p i j)^[n] (g * X (i, j) ^ a)) = 0 := by
  rw [(commute_D p _ _ _ _).iterate_right, kept_mult p _ hle hne hz, iterate_map_zero]

variable [CharP K p]

private lemma removed {g : S} (a : ℕ) (i : σ) (j : Fin s) (h : Killed p (j.val + 1) g) :
    D p i j ((D p i j)^[p - 1] (g * X (i, j) ^ a)) = 0 := by
  rw [← Function.iterate_succ_apply' (D p i j) (p - 1),
    show (p - 1).succ = p from Nat.sub_add_cancel (Fact.out (p := p.Prime)).pos]
  by_cases hj : j.val + 1 < s
  · let k : Fin s := ⟨_, hj⟩
    have hlt : j < k := Nat.lt_succ_self _
    rw [iterate_D p i j k rfl]
    exact kept_mult p _ hlt.le (fun e => hlt.ne (Prod.ext_iff.mp e).2) (h i k rfl)
  · exact iterate_D_last p i j (by omega) _

variable (v : LogValuation (WP σ s K) Γ) {t : WithBot Γ}
variable (ht : 0 ≤ t) (hx : ∀ j : σ × Fin s, v (X j) ≤ p ^ j.2.val • t)
include ht hx

private lemma layer (f : S) (j : Fin s) (hf : Killed p (j.val + 1) f) (I : Finset σ) :
    ∃ g,
      (Reach p (I.card * ((p - 1) * p ^ j.val)) f g) ∧
      v f ≤ v g + (I.card * ((p - 1) * p ^ j.val)) • t ∧
      Killed p (j.val + 1) g ∧
      ∀ i ∈ I, D p i j g = 0 := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨f, .refl _ _, by simp, hf, by simp⟩
  | @cons i I hi ih =>
    obtain ⟨g, r, hfg, kg, hg⟩ := ih
    obtain ⟨a, ha, hv⟩ := choose_power p i j v (nsmul_nonneg ht _) (hx (i, j)) g
      (p - 1) (Nat.sub_lt (Fact.out (p := p.Prime)).pos (by decide))
    rw [Finset.card_cons, add_mul, one_mul]
    refine ⟨_, r.trans (.op g i j _ a ha), ?_, ?_, ?_⟩
    · apply chain hfg
      rw [mul_smul]
      exact hv
    · intro i' j' hj
      have hlt : j < j' := by omega
      exact kept p _ _ hlt.le (fun e => hlt.ne (Prod.ext_iff.mp e).2) (kg i' j' hj)
    · intro i' hi'
      rcases Finset.mem_cons.mp hi' with (rfl | h)
      · exact removed p _ _ _ kg
      · have hne : i ≠ i' := by rintro rfl; contradiction
        exact kept p _ _ le_rfl (fun e => hne (Prod.ext_iff.mp e).1) (hg i' h)

variable [Fintype σ] [PerfectRing K p] [NeZero s]

/-- Cheap extraction preserving one large valuation. -/
theorem greedy (k : ℕ) (hk : k ≤ s) (f : S)
    (hf : ∀ i (j : Fin s), j.val = k → D p i j f = 0) :
    ∃ g, Reach p (Fintype.card σ * p ^ k) f (g ^ p) ∧
      v f ≤ v (g ^ p) + (Fintype.card σ * p ^ k) • t := by
  induction k generalizing f with
  | zero =>
    obtain ⟨g, rfl⟩ := root_of_D p f (fun i => hf i 0 rfl)
    exact ⟨g, .refl _ _, le_add_of_nonneg_right (nsmul_nonneg ht _)⟩
  | succ k ih =>
    let j : Fin s := ⟨k, hk⟩
    obtain ⟨f', r, h, -, kd⟩ := layer p v ht hx f j hf Finset.univ
    obtain ⟨g, r', h'⟩ := ih (by omega) f' fun i j' hj => by
      rw [show j' = j from Fin.ext hj]
      exact kd i (Finset.mem_univ i)
    have eq : p ^ (k + 1) = (p - 1) * p ^ k + p ^ k := by
      nth_rw 2 [← one_mul (p ^ k)]
      rw [← add_mul, Nat.sub_add_cancel (show 1 ≤ p from (Fact.out (p := p.Prime)).pos), pow_succ']
    rw [eq, mul_add]
    exact ⟨g, r.trans r', chain h h'⟩

end OAI.NumberTheory.ABC.Effective.Line.Root
