module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Matrix
import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Bounds
import OAI.NumberTheory.RankCircuits.Place.Basic

/-!
# Operations and bounds on internal matrices
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First.IMat
open Tape OAI.NumberTheory.RankCircuits Filter
open scoped Classical

variable {M : WeightPlan} {d e f g r s : Dim M} {A A' : IMat d e} {K : NF} {a b : ℝ}

section Algebra

@[simp] lemma mul_zero (A : IMat d e) : A.mul (0 : IMat e f) = 0 :=
  funext fun _ => Matrix.mul_zero _

@[simp] lemma zero_mul (A : IMat e f) : mul (0 : IMat d e) A = 0 :=
  funext fun _ => Matrix.zero_mul _

@[simp] lemma one_mul (A : IMat d e) : (one d).mul A = A :=
  funext fun _ => Matrix.one_mul _

@[simp] lemma mul_one (A : IMat d e) : A.mul (one e) = A :=
  funext fun _ => Matrix.mul_one _

lemma mul_assoc (A : IMat d e) (B : IMat e f) (C : IMat f g) :
    (A.mul B).mul C = A.mul (B.mul C) :=
  funext fun _ => Matrix.mul_assoc _ _ _

lemma mul_add (A : IMat d e) (B C : IMat e f) :
    A.mul (B + C) = A.mul B + A.mul C :=
  funext fun _ => Matrix.mul_add _ _ _

lemma add_mul (A B : IMat d e) (C : IMat e f) :
    mul (A + B) C = A.mul C + B.mul C :=
  funext fun _ => Matrix.add_mul _ _ _

@[simp] lemma mul_neg (A : IMat d e) (B : IMat e f) :
    A.mul (-B) = -(A.mul B) :=
  funext fun _ => Matrix.mul_neg _ _

@[simp] lemma neg_mul (A : IMat d e) (B : IMat e f) :
    mul (-A) B = -(A.mul B) :=
  funext fun _ => Matrix.neg_mul _ _

variable (x y : ℕ → KB)

lemma mul_scalar_apply (A : IMat d e) (i : ℕ) :
    A.mul (scalar e x) i = x i • A i := by
  simp [mul, scalar, one]

lemma scalar_mul_apply (A : IMat d e) (i : ℕ) :
    (scalar d x).mul A i = x i • A i := by
  simp [mul, scalar, one]

lemma scalar_comm (A : IMat d e) :
    (scalar d x).mul A = A.mul (scalar e x) :=
  funext fun i => by rw [mul_scalar_apply, scalar_mul_apply]

lemma scalar_mul_scalar :
    (scalar d x).mul (scalar d y) = scalar d (fun i => x i * y i) :=
  funext fun i => by rw [scalar_mul_apply]; exact (mul_smul ..).symm

lemma scalar_one : scalar d (fun _ => 1) = one d :=
  funext fun _ => one_smul _ _

lemma scalar_apply (i : ℕ) [DecidableEq (d.idx i)] (j k : d.idx i) :
    scalar d x i j k = if j = k then x i else 0 := by
  have h : one d i = 1 := by
    unfold one
    congr
    exact Subsingleton.elim ..
  simp [scalar, h, Matrix.one_apply]

end Algebra

section Transfer

/-- The entries of C are taken from the entries of A or B. -/
@[expose] def Covers (A : IMat d e) (B : IMat f g) (C : IMat r s) : Prop :=
  ∀ᶠ i in limFilter, ∀ j k,
    (∃ j' k', C i j k = A i j' k') ∨ ∃ j' k', C i j k = B i j' k'

variable {B : IMat f g} {C : IMat r s} {p : Nat.Primes}

lemma Covers.of_eq (h : ∀ᶠ i in limFilter, A i = A' i) : Covers A A A' :=
  h.mono fun _ hi j k => .inl ⟨j,k,by rw [hi]⟩

lemma Covers.eventually (hc : Covers A B C) {P : ℕ → KB → Prop}
    (hA : ∀ᶠ i in limFilter, ∀ j k, P i (A i j k))
    (hB : ∀ᶠ i in limFilter, ∀ j k, P i (B i j k)) :
    ∀ᶠ i in limFilter, ∀ j k, P i (C i j k) := by
  filter_upwards [hc, hA, hB] with i hc' hA' hB' j k
  rcases hc' j k with ⟨_,_,h⟩ | ⟨_,_,h⟩
  · exact h ▸ hA' _ _
  · exact h ▸ hB' _ _

lemma Covers.over (hc : Covers A B C)
    (hA : A.Over K) (hB : B.Over K) : C.Over K :=
  hc.eventually (P := fun _ x => x ∈ K) hA hB

lemma Covers.integral (hc : Covers A B C)
    (hA : A.Integral K) (hB : B.Integral K) : C.Integral K :=
  ⟨hc.over hA.over hB.over, hc.eventually (P := fun _ => IsIntegral ℤ) hA.integ hB.integ⟩

lemma Covers.integralAt (hc : Covers A B C)
    (hA : A.IntegralAt K p) (hB : B.IntegralAt K p) : C.IntegralAt K p := by
  refine ⟨hc.over hA.over hB.over, ?_⟩
  filter_upwards [hc, hA.local_le, hB.local_le] with i hc' ha hb v j k
  rcases hc' j k with ⟨_,_,h⟩ | ⟨_,_,h⟩
  · rw [h]; exact ha ..
  · rw [h]; exact hb ..

lemma Covers.bound (hc : Covers A B C)
    (hA : A.ArchBound a) (hB : B.ArchBound a) : C.ArchBound a := by
  intro ε hε
  filter_upwards [hc, hA ε hε, hB ε hε] with i hc' ha hb σ j k
  rcases hc' j k with ⟨_,_,h⟩ | ⟨_,_,h⟩
  · rw [h]; exact ha ..
  · rw [h]; exact hb ..

lemma Covers.small (hc : Covers A B C)
    (hA : A.Small K a) (hB : B.Small K a) : C.Small K a :=
  ⟨hc.integral hA.toIntegral hB.toIntegral, hc.bound hA.bound hB.bound⟩

lemma Over.congr (hA : A.Over K) (h : ∀ᶠ i in limFilter, A i = A' i) : A'.Over K :=
  (Covers.of_eq h).over hA hA

lemma Integral.congr (hA : A.Integral K) (h : ∀ᶠ i in limFilter, A i = A' i) : A'.Integral K :=
  (Covers.of_eq h).integral hA hA

lemma ArchBound.congr (hA : A.ArchBound a) (h : ∀ᶠ i in limFilter, A i = A' i) : A'.ArchBound a :=
  (Covers.of_eq h).bound hA hA

lemma Small.congr (hA : A.Small K a) (h : ∀ᶠ i in limFilter, A i = A' i) : A'.Small K a :=
  (Covers.of_eq h).small hA hA

lemma IntegralAt.congr (hA : A.IntegralAt K p) (h : ∀ᶠ i in limFilter, A i = A' i) : A'.IntegralAt K p :=
  (Covers.of_eq h).integralAt hA hA

end Transfer

lemma Over.add (hA : A.Over K) (hA' : A'.Over K) : Over K (A + A') := by
  filter_upwards [hA, hA'] with i ha hb j k using add_mem (ha j k) (hb j k)

lemma Over.neg (hA : A.Over K) : Over K (-A) := by
  filter_upwards [hA] with i ha j k using neg_mem (ha j k)

lemma Over.mul {B : IMat e f} (hA : A.Over K) (hB : B.Over K) : (A.mul B).Over K := by
  filter_upwards [hA, hB] with i ha hb j k
  exact sum_mem (fun l _ => mul_mem (ha j l) (hb l k))

lemma Integral.add (hA : A.Integral K) (hA' : A'.Integral K) : Integral K (A + A') := by
  refine ⟨hA.over.add hA'.over, ?_⟩
  filter_upwards [hA.integ, hA'.integ] with i ha hb j k using (ha j k).add (hb j k)

lemma Integral.neg (hA : A.Integral K) : Integral K (-A) := by
  refine ⟨hA.over.neg, ?_⟩
  filter_upwards [hA.integ] with i ha j k using (ha j k).neg

lemma Integral.mul {B : IMat e f} (hA : A.Integral K) (hB : B.Integral K) :
    (A.mul B).Integral K := by
  refine ⟨hA.over.mul hB.over, ?_⟩
  filter_upwards [hA.integ, hB.integ] with i ha hb j k
  exact IsIntegral.sum _ (fun l _ => (ha j l).mul (hb l k))

lemma Integral.integralAt (hA : A.Integral K) (p : Nat.Primes) : A.IntegralAt K p := by
  refine ⟨hA.over, ?_⟩
  filter_upwards [hA.integ] with i ha v j k using finEmb_norm_le_one v ⟨_,ha j k⟩

section At
variable {p : Nat.Primes}

lemma IntegralAt.add (hA : A.IntegralAt K p) (hA' : A'.IntegralAt K p) :
    IntegralAt K (A + A') p := by
  refine ⟨hA.over.add hA'.over, ?_⟩
  filter_upwards [hA.local_le, hA'.local_le] with i ha hb v j k
  rw [Pi.add_apply, Matrix.add_apply, map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (ha ..) (hb ..))

lemma IntegralAt.neg (hA : A.IntegralAt K p) : IntegralAt K (-A) p := by
  refine ⟨hA.over.neg, ?_⟩
  filter_upwards [hA.local_le] with i ha v j k
  simpa using ha v j k

lemma IntegralAt.mul {B : IMat e f} (hA : A.IntegralAt K p) (hB : B.IntegralAt K p) :
    (A.mul B).IntegralAt K p := by
  refine ⟨hA.over.mul hB.over, ?_⟩
  filter_upwards [hA.local_le, hB.local_le] with i ha hb v j k
  change v ((A i * B i) j k) ∈ cpInt p
  rw [Matrix.mul_apply, map_sum]
  refine sum_mem fun l _ => ?_
  rw [map_mul]
  exact mul_mem (ha v j l) (hb v l k)

end At

lemma ArchBound.mono (hA : A.ArchBound a) (hab : a ≤ b) : A.ArchBound b := by
  intro ε hε
  filter_upwards [hA ε hε] with i ha σ j k using
    (ha ..).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add_left hab ε) (by positivity)))

lemma ArchBound.add (hA : A.ArchBound a) (hA' : A'.ArchBound a) :
    ArchBound a (A + A') := by
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  filter_upwards [hA _ hε', hA' _ hε', Growth.const 2 _ hε'] with i ha hb hc σ j k
  rw [Pi.add_apply, Matrix.add_apply, map_add]
  apply (norm_add_le ..).trans ((add_le_add (ha ..) (hb ..)).trans ?_)
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

lemma ArchBound.neg (hA : A.ArchBound a) : ArchBound a (-A) := by
  intro ε hε
  filter_upwards [hA ε hε] with i ha σ j k
  simpa using ha σ j k

lemma ArchBound.mul {B : IMat e f} (hA : A.ArchBound a) (hB : B.ArchBound b) :
    (A.mul B).ArchBound (a+b) := by
  intro ε hε
  have hε' : 0 < ε / 3 := by positivity
  filter_upwards [hA _ hε', hB _ hε', e.growth _ hε'] with i ha hb hc σ j k
  simp only [IMat.mul, Matrix.mul_apply, map_sum]
  refine (norm_sum_le ..).trans ?_
  let r := Real.exp (n i * (a + ε/3)) * Real.exp (n i * (b + ε/3))
  apply (Finset.sum_le_sum (g := fun _ => r) fun l _ => ?_).trans
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hc (by unfold r; positivity)).trans
    unfold r
    rw [← Real.exp_add, ← Real.exp_add]
    exact le_of_eq (congrArg Real.exp (by ring))
  · rw [map_mul, norm_mul]
    exact mul_le_mul (ha ..) (hb ..) (norm_nonneg _) (Real.exp_pos _).le

lemma archBound_of_const {c : ℝ} (h : ∀ᶠ i in limFilter, ∀ (σ : Arch KB) j k, ‖σ (A i j k)‖ ≤ c) :
    A.ArchBound 0 := by
  intro ε hε
  filter_upwards [h, Growth.const c ε hε] with i hi hc σ j k using (hi ..).trans hc

lemma Small.mono (hA : A.Small K a) (hab : a ≤ b) : A.Small K b :=
  ⟨hA.toIntegral, hA.bound.mono hab⟩

lemma Small.add (hA : A.Small K a) (hA' : A'.Small K a) : Small K a (A + A') :=
  ⟨hA.toIntegral.add hA'.toIntegral, hA.bound.add hA'.bound⟩

lemma Small.neg (hA : A.Small K a) : Small K a (-A) :=
  ⟨hA.toIntegral.neg, hA.bound.neg⟩

lemma Small.mul {B : IMat e f} (hA : A.Small K a) (hB : B.Small K b) :
    (A.mul B).Small K (a+b) :=
  ⟨hA.toIntegral.mul hB.toIntegral, hA.bound.mul hB.bound⟩

lemma small_zero : Small K a (0 : IMat d e) :=
  ⟨⟨.of_forall fun _ _ _ => zero_mem _, .of_forall fun _ _ _ => isIntegral_zero⟩,
   fun _ _ => .of_forall fun _ _ _ _ => by simpa using (Real.exp_pos _).le⟩

lemma integral_zero : Integral K (0 : IMat d e) :=
  (small_zero (a := 0)).toIntegral

lemma small_of_binary (h : ∀ᶠ i in limFilter, ∀ j k, A i j k = 0 ∨ A i j k = 1) :
    A.Small K 0 := by
  refine ⟨⟨?_, ?_⟩, archBound_of_const (c := 1) ?_⟩
  · filter_upwards [h] with i hi j k
    rcases hi j k with h' | h' <;> rw [h']
    exacts [zero_mem _, one_mem _]
  · filter_upwards [h] with i hi j k
    rcases hi j k with h' | h' <;> rw [h']
    exacts [isIntegral_zero, isIntegral_one]
  · filter_upwards [h] with i hi σ j k
    rcases hi j k with h' | h' <;> simp [h']

lemma small_one : (one d).Small K 0 := by
  apply small_of_binary
  exact .of_forall fun i j k => by by_cases h : j = k <;> simp [one, Matrix.one_apply, h]

lemma integral_one : (one d).Integral K := small_one.toIntegral

lemma small_scalar {x : ℕ → KB}
    (h : ∀ᶠ i in limFilter, x i ∈ K ∧ IsIntegral ℤ (x i))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in limFilter,
      ∀ σ : Arch KB, ‖σ (x i)‖ ≤ Real.exp (n i * (a + ε))) :
    (scalar d x).Small K a := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · filter_upwards [h] with i hi j k
    rw [scalar_apply]; split
    exacts [hi.1, zero_mem _]
  · filter_upwards [h] with i hi j k
    rw [scalar_apply]; split
    exacts [hi.2, isIntegral_zero]
  · intro ε hε
    filter_upwards [hb ε hε] with i hi σ j k
    rw [scalar_apply]; split
    · exact hi σ
    · rw [map_zero, norm_zero]
      positivity

end OAI.NumberTheory.BSD.RADCOM.First.IMat
