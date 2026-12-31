module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Reg
import OAI.ArithmeticGeometry.Langlands.Adic.AdicRegular

/-!
## Principal adic completeness via recurrence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open ArithmeticGeometry.Langlands

variable {R : Type*} [CommRing R]

/-- Adic completeness, in recurrence form. -/
structure Closed (a : R) : Prop where
  sep : Separated a
  solve (x : ℕ → R) : ∃ y : ℕ → R, ∀ i, y i = x i + a * y (i + 1)

namespace Closed

variable {a : R}

lemma of_mem {I : Ideal R} [h : IsAdicComplete I R] (ha : a ∈ I) : Closed a := by
  refine ⟨separated_of_mem ha, fun x => ?_⟩
  have hc := isPrecomplete_iff.mp h.toIsPrecomplete
  have hs := isHausdorff_iff.mp h.toIsHausdorff
  simp only [smul_eq_mul, Ideal.mul_top, SModEq.zero] at hc hs
  let f (i n : ℕ) := ∑ j ∈ Finset.range n, a ^ j * x (i + j)
  have compat i {m n} (le : m ≤ n) : f i m ≡ f i n [SMOD I ^ m] := by
    induction n, le using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      refine ih.trans (SModEq.symm ?_)
      unfold f
      rw [SModEq.sub_mem, Finset.sum_range_succ, add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ ((Ideal.pow_le_pow_right le) (Ideal.pow_mem_pow ha _))
  choose y hy using fun i => hc _ (compat i)
  refine ⟨y, fun i => sub_eq_zero.mp (hs _ fun n => SModEq.sub_mem.mp ?_)⟩
  refine (((hy i n).symm.trans (compat i (Nat.le_succ n))).trans ?_)
  have e : f i (n + 1)=x i + a * f (i + 1) n := by
    unfold f
    rw [Finset.sum_range_succ', Finset.mul_sum]
    rw [add_comm, pow_zero, one_mul, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ', mul_assoc, add_assoc, add_comm j]
  rw [e]
  exact SModEq.add rfl (SModEq.mul rfl (hy _ _))

lemma lim (h : Closed a) (x : ℕ → R) (hx : ∀ n, a ^ n ∣ x (n + 1) - x n) :
    ∃ y, ∀ n, a ^ n ∣ y - x n := by
  choose b hb using hx
  obtain ⟨w, hw⟩ := h.solve b
  refine ⟨x 0 + w 0, fun n => ⟨w n, ?_⟩⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hw n] at ih
    rw [← sub_add_sub_cancel _ (x n), ih, ← neg_sub (x (n + 1)), hb, mul_add,
      pow_succ, mul_assoc]
    abel

lemma complete (h : Closed a) : IsAdicComplete (Ideal.span {a}) R := by
  rw [isAdicComplete_iff, Adic.isHausdorff_iff_dvd, Adic.isPrecomplete_iff_dvd]
  refine ⟨h.sep, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := h.lim x (fun n => dvd_sub_comm.mp (hx (Nat.le_succ n)))
  exact ⟨y, fun _ => dvd_sub_comm.mp (hy _)⟩

lemma dvd (h : Closed a) {b : R} (hd : a ∣ b) : Closed b :=
  letI := h.complete
  of_mem (Ideal.mem_span_singleton.mpr hd)

end Closed

lemma Separated.unique {a : R} (h : Separated a) (y z : ℕ → R)
    (e : ∀ n, y n - a * y (n + 1) = z n - a * z (n + 1)) (n) : y n = z n := by
  apply sub_eq_zero.mp
  apply h
  intro k
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', show y n - z n=a * (y (n + 1) - z (n + 1)) by
      rw [mul_sub, sub_eq_sub_iff_sub_eq_sub]; exact e n]
    exact mul_dvd_mul_left _ (ih _)

lemma Pair.dvd_of_approx {a b : R} (h : Pair a b) (hc : Closed a)
    (x : R) (hx : ∀ n, ∃ y, a ^ n ∣ x - b * y) : b ∣ x :=
  letI := hc.complete
  Adic.RegularPair.dvd_of_approx ⟨h.fst, fun _ => h.cancel⟩ x hx

/-- Lift adic completeness from the quotient by a transversal parameter. -/
lemma Closed.lift {a t : R} (ht : Closed t)
    (cancel : ∀ x, t ∣ a * x → t ∣ x)
    (rt : IsRegular t)
    (sep : ∀ x, (∀ n : ℕ, ∃ y, t ∣ x - a ^ n * y) → t ∣ x)
    (solve : ∀ x : ℕ → R, ∃ y : ℕ → R, ∀ i, t ∣ x i + a * y (i + 1) - y i) :
    Closed a := by
  constructor
  · have cd (x : R) {n : ℕ} : t ∣ a ^ n * x → t ∣ x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc]; exact fun h => ih (cancel _ h)
    intro x hx
    refine ht.sep _ fun k => ?_
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      obtain ⟨y, rfl⟩ := sep x (fun n => (hx n).elim fun z h => ⟨z, by rw [h, sub_self]; exact dvd_zero _⟩)
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih y (fun n => ?_))
      obtain ⟨u, hu⟩ := hx n
      obtain ⟨w, rfl⟩ := cd u (n := n) (by rw [← hu]; exact dvd_mul_right ..)
      rw [mul_left_comm _ t] at hu
      exact ⟨_, rt.left hu⟩
  · choose b hb using solve
    choose next hnext using hb
    intro x
    let u : ℕ → ℕ → R := Nat.rec x (fun _ => next)
    choose y hy using fun i => ht.solve (fun k => b (u k) i)
    refine ⟨fun i => y i 0, fun i => ?_⟩
    exact ht.sep.unique (y i) (fun k => u k i + a * y (i + 1) k) (fun k => by
      rw [hy i k, add_sub_cancel_right, hy (i + 1) k, mul_add, mul_left_comm a t, mul_add]
      rw [show u (k + 1)=next (u k) from rfl, ← hnext]
      abel) 0


lemma Closed.of_pow {a : R} {n : ℕ} (h : Closed (a ^ n)) (hn : 0 < n) : Closed a := by
  have : IsAdicComplete (Ideal.span {a}) R := by
    rw [isAdicComplete_iff, Adic.isHausdorff_iff_dvd, Adic.isPrecomplete_iff_dvd]
    refine ⟨fun x hx => h.sep _ (by simpa only [← pow_mul] using
      (fun k => hx (n * k))), fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := h.lim (fun k => x (n * k)) (fun k => by
      rw [← pow_mul];exact dvd_sub_comm.mp (hx (by gcongr; omega)))
    refine ⟨y, fun k => ?_⟩
    have le : k ≤ n * k := Nat.le_mul_of_pos_left _ hn
    rw [← sub_add_sub_cancel (x k) (x (n * k))]
    exact dvd_add (hx le) ((pow_dvd_pow a le).trans
      (dvd_sub_comm.mp (by rw [pow_mul]; exact hy k)))
  exact .of_mem (Ideal.mem_span_singleton.mpr dvd_rfl)

lemma Closed.unit {a : R} (h : Closed a) : IsUnit (1 - a) := by
  have := h.complete
  have := Ideal.mem_jacobson_bot.mp
    (IsAdicComplete.le_jacobson_bot (Ideal.span {a}) (Ideal.mem_span_singleton.mpr dvd_rfl)) (-1)
  simpa [sub_eq_add_neg, add_comm] using this

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
