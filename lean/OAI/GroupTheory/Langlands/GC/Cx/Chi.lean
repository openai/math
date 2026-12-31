module

public import OAI.GroupTheory.Langlands.GC.Len
public import OAI.GroupTheory.Langlands.GC.Perfect
public import OAI.GroupTheory.Langlands.GC.Cx.Exact

/-!
# Truncated Euler characteristic
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Cx

variable (A : Cx) (p : ℕ)

def chi : ℕ → ℤ
  | 0 => len p (A.H 0)
  | i+1 => len p (A.H (i+1)) - chi i

variable {A} {B C : Cx} {f : Hom A B} {g : Hom B C}

theorem FiniteLow.finite (h : A.FiniteLow) (i) (hi : i ≤ 2) : Finite (A.H i) := by
  match i with
  | 0 => exact h.zero
  | 1 => exact h.one
  | 2 => exact h.two
  | _+3 => omega

theorem finiteLow_of (h : ∀ i ≤ 2, Finite (A.H i)) : A.FiniteLow :=
  ⟨h 0 (by decide), h 1 (by decide), h 2 le_rfl⟩

theorem FiniteLow.inj (h : B.FiniteLow) (inj : ∀ i, Function.Injective (f.h i)) :
    A.FiniteLow :=
  finiteLow_of fun i hi ↦
    letI := h.finite i hi
    Finite.of_injective _ (inj i)

theorem Exact.finiteLow (e : Exact f g) (ha : A.FiniteLow) (hc : C.FiniteLow) :
    B.FiniteLow :=
  finiteLow_of fun i hi ↦
    letI := ha.finite i hi
    letI := hc.finite i hi
    finite_exact (e.exact_mid i)

theorem Exact.chi_add (e : Exact f g) (ha : A.FiniteLow) (hc : C.FiniteLow)
    (i) (hi : i ≤ 2) :
    B.chi p i + len p (e.δ i).range = A.chi p i + C.chi p i := by
  induction i with
  | zero =>
    have := (e.finiteLow ha hc).zero
    have := hc.zero
    rw [chi,chi,chi,len_exact p (e.exact_mid 0),len_exact p (e.exact_right 0),
      len_eq p (card_range_inj e.inj_zero)]
    omega
  | succ i ih =>
    have := ha.finite _ hi
    have := hc.finite _ hi
    have := (e.finiteLow ha hc).finite _ hi
    rw [chi,chi,chi,len_exact p (e.exact_mid _),len_exact p (e.exact_right _),
      len_exact p (e.exact_left i)]
    omega

theorem chi_eq (h : ∀ i, Nat.card (A.H i) = Nat.card (B.H i)) (i) :
    A.chi p i = B.chi p i := by
  induction i with
  | zero => rw [chi,chi,len_eq p (h 0)]
  | succ i ih => rw [chi,chi,len_eq p (h _),ih]

theorem chi_zero (h : ∀ i, Subsingleton (A.H i)) (i) : A.chi p i = 0 := by
  induction i with
  | zero => rw [chi,len_unique,Int.natCast_zero]
  | succ i ih => rw [chi,len_unique,ih,Int.natCast_zero,sub_zero]

end OAI.GroupTheory.Langlands.GC.Cx
