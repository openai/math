import OAI.CategoryTheory.BigradedDG.Cochain

/-!
An exhaustive increasing filtration with acyclic layers gives an acyclic total complex. The proof
eliminates the leading component of a cycle.
-/

/-! ## Exhaustion by acyclic layers, even without a convergence bound -/

namespace OAI.CategoryTheory.BigradedDG

open OAI.Algebra.BigradedComplex
noncomputable section

structure LayerFiltration (A : ℕ → Cochain) (X : Cochain) where
  put : ∀ n, A n →ₗ[ℂ] X
  out : ∀ n, X →ₗ[ℂ] A n
  take : ∀ n x, out n (put n x) = x
  drop : ∀ n m, n < m → ∀ x, out m (put n x) = 0
  base : ∀ x, X.d (put 0 x) = put 0 ((A 0).d x)
  succ : ∀ n x, ∃ y, X.d (put (n+1) x) =
    put n y + put (n+1) ((-1 : ℂ)^(n+1) • (A (n+1)).d x)

variable {A : ℕ → Cochain} {X : Cochain}
namespace LayerFiltration
variable (P : LayerFiltration A X)

def Below : ℕ → X → Prop
  | 0 => fun x => x = 0
  | n+1 => fun x => ∃ y z, x = y + P.put n z ∧ Below n y

lemma zero_below (n) : P.Below n 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ⟨0,0,by simp,ih⟩

lemma extend {n m} (w : n ≤ m) {x} (h : P.Below n x) : P.Below m x := by
  induction m, w using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ⟨x,0,by simp,ih⟩

lemma add {n x y} : P.Below n x → P.Below n y → P.Below n (x+y) := by
  induction n generalizing x y with
  | zero => unfold Below; simp +contextual
  | succ _ ih =>
    rintro ⟨x, a, rfl, h⟩ ⟨y, b, rfl, j⟩
    exact ⟨x+y, a+b, by rw [map_add, add_add_add_comm], ih h j⟩

lemma sub {n x y} : P.Below n x → P.Below n y → P.Below n (x-y) := by
  induction n generalizing x y with
  | zero => unfold Below; simp +contextual
  | succ _ ih =>
    rintro ⟨x, a, rfl, h⟩ ⟨y, b, rfl, j⟩
    exact ⟨x-y, a-b, by rw [map_sub]; abel, ih h j⟩

lemma put_below (n x) : P.Below (n+1) (P.put n x) := ⟨0, x, (zero_add _).symm, P.zero_below n⟩

lemma high {n m} (w : n ≤ m) {x} (h : P.Below n x) : P.out m x = 0 := by
  induction n generalizing x with
  | zero => change x = 0 at h; rw [h,map_zero]
  | succ _ ih =>
    obtain ⟨x, _, rfl, hx⟩ := h
    rw [map_add, ih (Nat.le_of_lt w) hx, P.drop _ _ w, add_zero]

lemma delta (n x) :
    ∃ y, P.Below n y ∧ X.d (P.put n x) = y + P.put n ((-1 : ℂ)^n • (A n).d x) := by
  cases n with
  | zero => exact ⟨0,P.zero_below _,by simp [P.base]⟩
  | succ n =>
    obtain ⟨y, e⟩ := P.succ n x
    exact ⟨_, P.put_below n y, e⟩

lemma d_below {n x} (h : P.Below n x) : P.Below n (X.d x) := by
  induction n generalizing x with
  | zero => unfold Below at *; rw [h,map_zero]
  | succ n ih =>
    obtain ⟨x, z, rfl, hx⟩ := h
    rw [map_add]
    obtain ⟨y, hy, e⟩ := P.delta n z
    rw [e, ← add_assoc]
    exact ⟨_, _, rfl, P.add (ih hx) hy⟩

lemma top_closed (n a b) (ha : P.Below n a) (hz : X.d (a + P.put n b) = 0) : (A n).d b = 0 := by
  obtain ⟨y, hy, e⟩ := P.delta n b
  have h := congrArg (P.out n) hz
  rw [map_zero, map_add X.d, e, map_add, map_add, P.take,
    P.high le_rfl (P.d_below ha), P.high le_rfl hy, zero_add, zero_add, smul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero n (by simp))

lemma below_acyc (acyc : ∀ i, (A i).cx.Acyclic) (n)
    (x) (h : P.Below n x) (d : X.d x = 0) : x ∈ LinearMap.range X.d := by
  induction n generalizing x with
  | zero => unfold Below at h; rw [h]; exact Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨a, b, e, ha⟩ := h
    have dz := P.top_closed n a b ha (e ▸ d)
    obtain ⟨z, hz⟩ := (A n).ungraded.mp (acyc n)
      (show (-1 : ℂ)^n • b ∈ (A n).cycles by rw [LinearMap.mem_ker, map_smul, dz, smul_zero])
    obtain ⟨y, hy, ey⟩ := P.delta n z
    have rest : P.Below n (x - X.d (P.put n z)) := by
      rw [e, ey, hz, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul,
          add_sub_add_right_eq_sub]
      exact P.sub ha hy
    rw [← sub_add_cancel x (X.d (P.put n z))]
    exact Submodule.add_mem _ (ih _ rest (by rw [map_sub, d, X.dd, sub_zero])) ⟨_, rfl⟩

theorem acyclic (t : ∀ x, ∃ n, P.Below n x) (acyc : ∀ n, (A n).cx.Acyclic) :
    X.cx.Acyclic := by
  rw [X.ungraded]; intro x h
  obtain ⟨n, w⟩ := t x; exact P.below_acyc acyc n x w h

def Finite (x) := ∃ n, P.Below n x

lemma Finite.add {x y} (h : P.Finite x) (k : P.Finite y) : P.Finite (x+y) := by
  obtain ⟨n, hx⟩ := h
  obtain ⟨m, hy⟩ := k
  exact ⟨max n m, P.add (P.extend (le_max_left ..) hx) (P.extend (le_max_right ..) hy)⟩

end LayerFiltration

end

end OAI.CategoryTheory.BigradedDG
