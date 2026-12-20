module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.WDefs
public import Mathlib.LinearAlgebra.Matrix.Trace
import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentSeries.Basic
import Mathlib.Tactic.Ring

/-!
# Traces by affine monoid

The matrix of a window Frobenius at finite precision is a sum
of affine shifts of exponents. We couple it with evaluation matrices
at all unit arguments, and observe the coupling relation survives
powering. Summing traces over roots of unity reduces to one affine
shift. All identities here are algebraic, including over rings.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Index.Affine

open La

variable {I R : Type} [Fintype I] [CommRing R]
    {M c q r : ℕ} {k l : ℤ}

private abbrev WW (I : Type) (M : ℕ) (R : Type) :=
  Matrix (I × win M) (I × win M) R

private abbrev EE (I R : Type) [CommRing R] := Rˣ → Matrix I I R

private def shift (q : ℕ) (k : ℤ) (A : Matrix I I R) : WW I M R :=
  Matrix.of fun x y => if x.2.val = k+q*y.2.val then A x.1 y.1 else 0

private def term (k : ℤ) (A : Matrix I I R) (a : Rˣ) :=
  ((a^k : Rˣ):R) • A

private inductive Coupled (c q : ℕ) : WW I M R → EE I R → Prop where
| atom (k : ℤ) (A : Matrix I I R) (h : |k| ≤ (q-1:ℤ)*c) :
    Coupled c q (shift q k A) (term k A)
| zero : Coupled c q 0 0
| plus {A E B F} : Coupled c q A E → Coupled c q B F → Coupled c q (A+B) (E+F)

private lemma mem_back (mk : c < M) (pos : 0 < q) (h : |k| ≤ (q-1:ℤ)*c)
    {t : ℤ} (ht : k + q*t ∈ win M) : t ∈ win M := by
  have h' : |k| ≤ (q-1:ℤ)*M :=
    h.trans (mul_le_mul_of_nonneg_left (by omega) (by omega))
  rw [sub_mul, one_mul, abs_le] at h'
  rw [win,Set.mem_Ioo] at ht ⊢
  have q0 : (0:ℤ) < q := by omega
  constructor <;> rw [← mul_lt_mul_iff_right₀ q0] <;> try rw [mul_neg]
  all_goals omega

private lemma shift_mul (mk : c < M) (pos : 0 < q) (hk : |k| ≤ (q-1:ℤ)*c)
    (r : ℕ) (l : ℤ) (A B : Matrix I I R) :
    (shift q k A : WW I M R) * shift r l B =
      shift (q*r) (k+q*l) (A*B) := by
  ext x y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type,shift,Matrix.of_apply,Nat.cast_mul]
  rw [mul_assoc,add_assoc, ← mul_add, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : x.2.val = k + q*(l+r*y.2.val)
  · let t : win M := ⟨l+r*y.2.val,mem_back mk pos hk (e ▸ x.2.property)⟩
    rw [ite_eq_left e, Finset.sum_eq_single t]
    · simp [t,e]
    · intro u _ hu
      have ne : u.val ≠ l+r*y.2.val := fun h => hu (Subtype.ext h)
      simp [ne]
    · simp
  · rw [ite_eq_right e]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases e' : t.val = l+r*y.2.val
    · simp [e',e]
    · simp [e']

private lemma Coupled.mul (mk : c < M) (pos : 0 < q)
    {A B : WW I M R} {E F : EE I R}
    (h : Coupled c q A E) (g : Coupled c r B F) :
    Coupled c (q*r) (A*B) (fun a => E a * F (a^q)) := by
  induction h with
  | zero => simp; exact .zero
  | plus _ _ ih jh =>
    simp only [Pi.add_apply,add_mul]
    exact ih.plus jh
  | atom k A hk =>
    induction g with
    | zero => simp; exact .zero
    | plus _ _ ih jh =>
      simp only [Pi.add_apply,mul_add]
      exact ih.plus jh
    | atom l B hl =>
      rw [shift_mul mk pos hk,
        show (fun a => term k A a * term l B (a^q)) = term (k+q*l) (A*B) from by
          funext a
          rw [term,term,term,zpow_add,zpow_mul,zpow_natCast,Units.val_mul]
          rw [smul_mul_assoc,mul_smul_comm,smul_smul]]
      refine .atom _ _ ?_
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg q), Nat.cast_mul]
      exact (add_le_add hk (mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg _))).trans_eq (by ring)

private lemma trace_shift (mk : c < M) (pos : 1 < q) (hk : |k| ≤ (q-1:ℤ)*c)
    (A : Matrix I I R) :
    (shift q k A : WW I M R).trace = if (q:ℤ)-1 ∣ k then A.trace else 0 := by
  simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply, shift, Matrix.of_apply]
  rw [Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rename_i hd
    obtain ⟨t,rfl⟩ := hd
    have q1 : 0 < (q:ℤ)-1 := by omega
    rw [abs_mul,abs_of_pos q1, mul_le_mul_iff_right₀ q1, abs_le] at hk
    rw [Finset.sum_eq_single (⟨-t,by rw [win,Set.mem_Ioo];omega⟩ : win M)]
    · exact ite_eq_left (show -t = (q-1)*t + (q:ℤ)* -t by ring)
    · intro y _ ne
      refine ite_eq_right fun h => ne (Subtype.ext (show y.val = -t from ?_))
      apply mul_left_cancel₀ q1.ne'
      rw [mul_neg, sub_mul, one_mul]
      omega
    · simp
  · rename_i nd
    exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h => nd ⟨-y.val,by rw [mul_neg,sub_mul,one_mul]; omega⟩

variable {ι : Type} [Fintype ι]

private lemma Coupled.trace {A : WW I M R} {E : EE I R}
    (mk : c < M) (pos : 1 < q) (h : Coupled c q A E)
    (t : ι → Rˣ) (orth : ∀ k : ℤ, ∑ i, ((t i ^ k : Rˣ):R) =
      if (q:ℤ)-1 ∣ k then (q:R)-1 else 0) :
    ∑ i, (E (t i)).trace = (q-1 : R) * A.trace := by
  induction h with
  | zero => simp
  | plus _ _ ih jh => simp [Finset.sum_add_distrib, ih, jh,mul_add]
  | atom k B hk =>
    simp only [term, Matrix.trace_smul,smul_eq_mul]
    rw [← Finset.sum_mul, orth, trace_shift mk pos hk]
    split <;> simp

variable [DecidableEq I]

private lemma Coupled.pow {A : WW I M R} {E : EE I R}
    (mk : c < M) (pos : 0 < q) (h : Coupled c q A E) {d : ℕ} (hd : 0 < d) :
    Coupled c (q^d) (A^d)
      (fun a => ((List.range d).map (fun i => E (a^(q^i)))).prod) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases d.eq_zero_or_pos with rfl|hd'
    · simpa
    rw [pow_succ,pow_succ,List.range_succ]
    simp only [List.map_append,List.map_cons,List.map_nil,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one]
    exact (ih hd').mul mk (pow_pos pos d) h

open LaurentPolynomial

theorem trace_formula {S : Type} [CommRing S]
    (mk : c < M) (pos : 1 < q)
    (V : Matrix I I (LaurentPolynomial S))
    (hs : ∀ i j k, c < Int.natAbs k → (V i j).coeff k = 0)
    (f : S →+* R)
    (A : Matrix (I × win M) (I × win M) R)
    (ha : ∀ x y, A x y = f ((V x.1 y.1).coeff (x.2.val - q*y.2.val)))
    (d : ℕ) (hd : 0 < d)
    (t : ι → Rˣ) (orth : ∀ k : ℤ, ∑ i, ((t i ^ k : Rˣ):R) =
      if ((q^d:ℕ):ℤ)-1 ∣ k then ((q^d:ℕ):R)-1 else 0) :
    ∑ i, (((List.range d).map (fun r => V.map (eval₂ f (t i^(q^r))))).prod).trace =
      (((q^d:ℕ):R)-1) * (A^d).trace := by
  suffices h : Coupled c q A (fun a => V.map (eval₂ f a)) from
    (h.pow mk (by omega) hd).trace mk (one_lt_pow₀ pos hd.ne') t orth
  let s := Finset.Icc (-(c:ℤ)) c
  let B (k : ℤ) := Matrix.of fun i j => f ((V i j).coeff k)
  have tail i j k (hk : k ∉ s) : (V i j).coeff k = 0 :=
    hs i j k (by unfold s at hk; rw [Finset.mem_Icc] at hk; omega)
  have a : A = ∑ k ∈ s, shift q k (B k) := by
    ext x y
    rw [Matrix.sum_apply, Finset.sum_eq_single (x.2.val-q*y.2.val)]
    · simp [shift,B,ha]
    · intro k _ ne
      exact ite_eq_right (by omega)
    · intro out
      simp [shift,B,tail _ _ _ out]
  have e : (fun a => V.map (eval₂ f a)) = ∑ k ∈ s, term k (B k) := by
    ext a i j
    have eq : V i j = ∑ k ∈ s, AddMonoidAlgebra.single k ((V i j).coeff k) :=
      (AddMonoidAlgebra.sum_coeff_single _).symm.trans (Finset.sum_subset
        (fun k hk => by
          by_contra out
          exact Finsupp.mem_support_iff.mp hk (tail i j k out)) (by
            intro k _ h
            rw [Finsupp.notMem_support_iff.mp h, AddMonoidAlgebra.single_zero]))
    rw [Matrix.map_apply,Finset.sum_apply,Matrix.sum_apply,eq,map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [eval₂_single,mul_comm]; rfl
  rw [a,e]
  suffices hs : ∀ u ⊆ s, Coupled (M:=M) c q (∑ k ∈ u, shift q k (B k)) (∑ k ∈ u, term k (B k))
      from hs s (Finset.Subset.refl s)
  intro u
  induction u using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact fun _ => .zero
  | insert k u ne ih =>
    rw [Finset.sum_insert ne,Finset.sum_insert ne,Finset.insert_subset_iff]
    rintro ⟨hk,hu⟩
    refine .plus (.atom _ _ ?_) (ih hu)
    exact (abs_le.mpr (Finset.mem_Icc.mp hk)).trans (le_mul_of_one_le_left
      (Int.natCast_nonneg _) (by omega))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Index.Affine
