module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market

/-! Derived market rules, including `Compatible` API. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market

open Filter
open scoped Topology

variable {N L K : Type} [VerticalSystem] [Nontrivial N] {B : Samples N}
  (M : Market B) [M.Law] [Finite L] [Finite K]

theorem regular_score (a : Apt N) (v : Plane) (f : L → K) (s : K → ℝ) :
    M.Regular (B.score (a.site v) f s) := by
  simpa using (M.dil_score a v f s).regular (show (0 : ℝ) ≤ 1 by exact zero_le_one)

theorem dil_record (a : Apt N) (v : Plane) (f : L → K) :
    M.Dil (fun t => B.record (a.site (t • v)) f) := by
  simpa [Samples.record, Pi.zero_def] using M.dil_score a v f (fun _ => 0)

theorem compare_score_avg (E : Finset Nat.Primes)
    (a : Apt N) (v : Plane) (u : Nat.Primes → Plane) (f : L → K)
    (s : K → ℝ) (t : Nat.Primes → K → ℝ)
    (hv : ∑ p ∈ E, u p = (E.card : ℝ) • v)
    (hs : ∀ k, ∑ p ∈ E, t p k = E.card * s k) :
    M.Compare E (fun _ => B.score (a.site v) f s)
      (B.mix fun p => B.score (a.site (u p)) f (t p)) 0 := by
  simpa using M.compare_score E a v u f s (fun _ => 0) t hv (by simpa)

theorem compare_record (E : Finset Nat.Primes)
    (a : Apt N) (v : Plane) (u : Nat.Primes → Plane) (f : L → K)
    (hv : ∑ p ∈ E, u p = (E.card : ℝ) • v) :
    M.Compare E (fun _ => B.record (a.site v) f)
      (B.mix fun p => B.record (a.site (u p)) f) 0 :=
  M.compare_score_avg _ a v u f 0 (fun _ => 0) hv (by simp)

theorem compatible_one (R : ℝ) :
    M.Compatible R (fun _ => (1 : B.Pack L)) (fun _ => 1) :=
  ⟨M.dil_one, M.dil_one, fun E _ _ _ _ => M.compare_one E⟩

theorem compatible_score (R : ℝ) (a : Apt N) (v : Plane) (f : L → K) (s : K → ℝ) :
    let z (t : ℝ) := B.score (a.site (t • v)) f (fun k => t * s k)
    M.Compatible R z z :=
  ⟨M.dil_score .., M.dil_score .., fun E γ hE _ h => by
    have ne : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hE).ne'
    exact M.compare_score_avg E a _ _ f _ _
      (by rw [← Finset.sum_smul, h, smul_smul, mul_div_cancel₀ R ne])
      (fun k => by rw [← Finset.sum_mul, h, ← mul_assoc, mul_div_cancel₀ R ne])⟩

variable {M} {E : Finset Nat.Primes}

namespace Dil
variable {x : ℝ → B.Pack L}

theorem homogeneous (h : M.Dil x) {t : ℝ} (ht : 0 < t) :
    B.price (x t) = (t : EReal) * B.price (x 1) := by
  simpa using h.price ht zero_le_one

end Dil

namespace Compare
variable {x x' : ℝ → B.Pack L} {y y' : B.Pack L} {c : ℝ}

theorem regular_zero (h : M.Compare E x y c) (he : E.Nonempty) :
    M.Regular (x 0) :=
  (h.regular he).self_of_nhdsWithin (by simp)

theorem vert (h : M.Compare E x y c) (b : ℝ) :
    M.Compare E (fun δ => B.vert b (x δ)) (B.vert b y) c :=
  h.vertAvg b (fun _ => b) (by simp)

theorem congr (h : M.Compare E x y c) (hx : x =ᶠ[𝓝[≥] (0 : ℝ)] x')
    (hy : ∀ p ∈ E, y p = y' p) :
    M.Compare E x' y' c :=
  h.mono hx (fun p hp => (hy p hp).le) le_rfl

theorem cost (h : M.Compare E x y c) {c' : ℝ} (hc : c ≤ c') : M.Compare E x y c' :=
  h.mono (EventuallyEq.refl ..) (fun _ _ => le_rfl) hc

end Compare

namespace Compatible

variable {R : ℝ} {x y x' y' : ℝ → B.Pack L}

theorem pull (h : M.Compatible R x y) (f : K → L) :
    M.Compatible R (fun t => B.pull f (x t)) (fun t => B.pull f (y t)) :=
  ⟨h.left.pull f, h.right.pull f, fun _ _ a b c => (h.compare _ _ a b c).pull f⟩

theorem push (h : M.Compatible R x y) (f : L → K) :
    M.Compatible R (fun t => B.push f (x t)) (fun t => B.push f (y t)) :=
  ⟨h.left.push f, h.right.push f, fun _ _ a b c => (h.compare _ _ a b c).push f⟩

theorem mul (h : M.Compatible R x y) (k : M.Compatible R x' y') :
    M.Compatible R (fun t => x t * x' t) (fun t => y t * y' t) :=
  ⟨h.left.mul k.left, h.right.mul k.right, fun _ _ a b c =>
    ((h.compare _ _ a b c).mul (k.compare _ _ a b c)).cost (by simp)⟩

omit [VerticalSystem] [Nontrivial N] in
private theorem vert_mix (y : Nat.Primes → B.Pack L) (w : Nat.Primes → ℝ) :
    (B.mix fun p => B.vert (w p) (B.mix y)) =
    (B.mix fun p => B.vert (w p) (y p)) := calc
  _ = (fun p i => (B.loc p i).D.vert (w p) (y p p i)) := rfl
  _ = _ := rfl

theorem vert (h : M.Compatible R x y) (v : ℝ) :
    M.Compatible R (fun t => B.vert (t*v) (x t)) (fun t => B.vert (t*v) (y t)) :=
  ⟨h.left.vert v, h.right.vert v, fun E γ a b c => by
    rw [← vert_mix (fun p => y (γ p)) (fun p => γ p * v)]
    exact (h.compare E γ a b c).vertAvg _ (fun p => γ p * v) (by
      have ne : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr a).ne'
      rw [← Finset.sum_mul, c, ← mul_assoc, mul_div_cancel₀ R ne])⟩

end Compatible

variable {ι : Type*}

theorem Regular.prod (s : Finset ι) {x : ι → B.Pack L} (h : ∀ i ∈ s, M.Regular (x i)) :
    M.Regular (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.regular_one (L := L)
  | insert _ _ hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simpa [hi] using h.1.mul (ih h.2)

theorem Dil.prod (s : Finset ι) {x : ι → ℝ → B.Pack L} (h : ∀ i ∈ s, M.Dil (x i)) :
    M.Dil (fun t => ∏ i ∈ s, x i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.dil_one (L := L)
  | insert _ _ hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simpa [hi] using h.1.mul (ih h.2)

theorem Compare.prod (s : Finset ι) {x : ι → ℝ → B.Pack L} {y : ι → B.Pack L} {c : ι → ℝ}
    (h : ∀ i ∈ s, M.Compare E (x i) (y i) (c i)) :
    M.Compare E (fun δ => ∏ i ∈ s, x i δ) (∏ i ∈ s, y i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.compare_one E (L := L)
  | insert _ _ hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simpa [hi] using h.1.mul (ih h.2)

theorem Compatible.prod (s : Finset ι) {x y : ι → ℝ → B.Pack L} {R}
    (h : ∀ i ∈ s, M.Compatible R (x i) (y i)) :
    M.Compatible R (fun t => ∏ i ∈ s, x i t) (fun t => ∏ i ∈ s, y i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.compatible_one R (L := L)
  | insert _ _ hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h
    simpa [hi] using h.1.mul (ih h.2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market
