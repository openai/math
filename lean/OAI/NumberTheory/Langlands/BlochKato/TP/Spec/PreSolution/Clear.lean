module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Gap
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-!
# Clearing a pre-solution

Use the subring of the localization that can be represented by terms.
We interface through representative sequences in the original ring with
denominator a power d^(2^n). Clearances are cofinal and suited to multiplication.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution

open Filter

variable {R C T σ : Type} [CommRing R] (s : PreSolution R C T σ)

private def frac (n : ℕ) (x : R) : Localization.Away s.d :=
  algebraMap _ _ x * IsLocalization.Away.invSelf s.d ^ n

private theorem frac_increase (x : R) (k n : ℕ) :
    s.frac (k+n) (s.d^k * x) = s.frac n x := by
  unfold frac
  rw [map_mul, map_pow, pow_add, mul_mul_mul_comm, ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, one_mul]

private theorem frac_add (x y : R) (m n : ℕ) :
    s.frac (m+n) (s.d^n * x + s.d^m * y) = s.frac m x + s.frac n y := by
  have : ∀ a b, s.frac (m+n) (a+b) = s.frac (m+n) a + s.frac (m+n) b := by
    simp [frac, add_mul]
  rw [this, frac_increase, Nat.add_comm, frac_increase]

private theorem frac_mul (x y : R) (m n : ℕ) :
    s.frac (m+n) (x*y) = s.frac m x * s.frac n y := by
  simp [frac,pow_add]; ring

private theorem frac_int (z : ℤ) : s.frac 1 (s.d * z) = z := by
  simpa [frac] using s.frac_increase z 1 0

private theorem clear_eq_frac {m n : ℕ} {x y : R} (h : s.frac m x = s.frac n y) :
    ∀ᶠ i : ℕ in atTop, s.d ^ (2^i - m) * x = s.d ^ (2^i - n) * y := by
  rw [← s.frac_increase x n, ← s.frac_increase y m, Nat.add_comm] at h
  have aux (a : R) : s.frac (m+n) a * algebraMap _ _ s.d ^ (m+n) =
      algebraMap _ _ a := by
    unfold frac
    rw [mul_assoc, mul_comm (_ ^ _), ← mul_pow, IsLocalization.Away.mul_invSelf,
      one_pow, mul_one]
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq s.d
    ((aux _).symm.trans ((congrArg (· * _) h).trans (aux _)))
  filter_upwards [eventually_ge_atTop (m+n+k)] with i hi
  obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le (hi.trans Nat.lt_two_pow_self.le)
  rw [show 2^i - m = l + (k+n) by omega, show 2^i - n = l + (k+m) by omega]
  simp only [pow_add,mul_assoc,hk]

private def term (t : Term T σ) : Localization.Away s.d :=
  s.frac t.weight (s.numer t)

private theorem term_int (z : ℤ) : s.term (.int z) = z := s.frac_int z

private theorem term_add (t u) : s.term (.add t u) = s.term t + s.term u :=
  s.frac_add _ _ t.weight u.weight

private theorem term_mul (t u) : s.term (.mul t u) = s.term t * s.term u :=
  s.frac_mul _ _ t.weight u.weight

private def part : Subring (Localization.Away s.d) where
  carrier := Set.range s.term
  add_mem' := by rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩; exact ⟨_,s.term_add t u⟩
  mul_mem' := by rintro _ _ ⟨t,rfl⟩ ⟨u,rfl⟩; exact ⟨_,s.term_mul t u⟩
  zero_mem' := ⟨.int 0, by simp [term_int]⟩
  one_mem' := ⟨.int 1, by simp [term_int]⟩
  neg_mem' := by
    rintro _ ⟨t,rfl⟩
    exact ⟨.mul (.int (-1)) t, by simp [term_mul,term_int]⟩

/-- The localized pre-solution, restricted to terms. -/
def Loc := ↥s.part

@[no_expose] instance : CommRing s.Loc := inferInstanceAs (CommRing s.part)

def ofTerm (t : Term T σ) : s.Loc := ⟨s.term t,t,rfl⟩

theorem ofTerm_add (t u) : s.ofTerm (.add t u) = s.ofTerm t + s.ofTerm u :=
  Subtype.ext (s.term_add t u)

theorem ofTerm_mul (t u) : s.ofTerm (.mul t u) = s.ofTerm t * s.ofTerm u :=
  Subtype.ext (s.term_mul t u)

theorem ofTerm_int (z : ℤ) : s.ofTerm (.int z) = z :=
  Subtype.ext (s.term_int z)

theorem surj : Function.Surjective s.ofTerm := by
  rintro ⟨_,t,rfl⟩; exact ⟨t,rfl⟩

private def expr (x : s.Loc) := (s.surj x).choose

private theorem of_expr (x : s.Loc) : s.ofTerm (s.expr x) = x := (s.surj x).choose_spec

def rep (x : s.Loc) (n : ℕ) : R :=
  s.d ^ (2^n - (s.expr x).weight) * s.numer (s.expr x)

private theorem rep_of (x : s.Loc) (m : ℕ) (a : R) (h : s.frac m a = x.val) :
    ∀ᶠ n in atTop, s.rep x n = s.d ^ (2^n - m) * a :=
  s.clear_eq_frac ((congrArg Subtype.val (s.of_expr x)).trans h.symm)

theorem rep_term (t : Term T σ) :
    ∀ᶠ n in atTop, s.rep (s.ofTerm t) n = s.d ^ (2^n - t.weight) * s.numer t :=
  s.rep_of _ _ _ rfl

theorem large (m : ℕ) : ∀ᶠ n : ℕ in atTop, m ≤ 2^n := by
  filter_upwards [eventually_ge_atTop m] with n hn
  exact hn.trans Nat.lt_two_pow_self.le

private theorem repr (x : s.Loc) :
    ∀ᶠ n in atTop, s.frac (2^n) (s.rep x n) = x.val := by
  obtain ⟨t,rfl⟩ := s.surj x
  filter_upwards [s.rep_term t, large t.weight] with n h g
  rw [h]
  have h' := s.frac_increase (s.numer t) (2^n - t.weight) t.weight
  rw [Nat.sub_add_cancel g] at h'
  exact h'

theorem ext {x y : s.Loc} (h : ∀ᶠ n in atTop, s.rep x n = s.rep y n) : x = y := by
  obtain ⟨n,e,g,v⟩ := (h.and ((s.repr x).and (s.repr y))).exists
  exact Subtype.ext (by rw [← g, ← v, e])

theorem rep_zero : ∀ᶠ n in atTop, s.rep 0 n = 0 := by
  simpa using s.rep_of 0 0 0 (by simp [frac]; rfl)

theorem rep_add (x y : s.Loc) :
    ∀ᶠ n in atTop, s.rep (x+y) n = s.rep x n + s.rep y n := by
  obtain ⟨k,h,g⟩ := ((s.repr x).and (s.repr y)).exists
  have f : s.frac (2^k) (s.rep x k + s.rep y k) = (x+y).val := by
    change _ = x.val + y.val
    rw [← h,← g]
    simp [frac, add_mul]
  filter_upwards [s.rep_of _ _ _ f, s.rep_of _ _ _ h, s.rep_of _ _ _ g]
    with n h1 h2 h3
  rw [h1,mul_add,h2,h3]

theorem rep_sub (x y : s.Loc) :
    ∀ᶠ n in atTop, s.rep (x-y) n = s.rep x n - s.rep y n := by
  filter_upwards [s.rep_add (x-y) y] with n e
  simpa using (eq_sub_iff_add_eq.mpr e.symm)

theorem succ_iff (p : ℕ → Prop) :
    (∀ᶠ n in atTop, p (n+1)) ↔ ∀ᶠ n in atTop, p n := by
  refine ⟨fun h => ?_, fun h => (tendsto_add_atTop_nat 1).eventually h⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨m+1, by
    rintro (_|n) hn
    · omega
    · exact hm n (by omega)⟩

theorem rep_mul (x y : s.Loc) :
    ∀ᶠ n in atTop, s.rep (x*y) (n+1) = s.rep x n * s.rep y n := by
  obtain ⟨k,h,g⟩ := ((s.repr x).and (s.repr y)).exists
  have f : s.frac (2^k + 2^k) (s.rep x k * s.rep y k) = (x*y).val := by
    rw [frac_mul,h,g]; rfl
  filter_upwards [(succ_iff _).mpr (s.rep_of _ _ _ f),
    s.rep_of _ _ _ h, s.rep_of _ _ _ g] with n h1 h2 h3
  rw [h1,h2,h3,pow_succ, show 2^n*2 - (2^k + 2^k) = (2^n - 2^k) + (2^n - 2^k) by omega,
    pow_add, mul_mul_mul_comm]

theorem rep_one : ∀ᶠ n in atTop, s.rep 1 n = s.d ^ (2^n) := by
  simpa using s.rep_of 1 0 1 (by simp [frac]; rfl)

theorem rep_next (x : s.Loc) :
    ∀ᶠ n in atTop, s.rep x (n+1) = s.d ^ (2^n) * s.rep x n := by
  filter_upwards [s.rep_mul 1 x, s.rep_one] with n h g
  rwa [g, one_mul] at h

@[expose] def locAtom (a : T) : s.Loc := s.ofTerm (.atom a)

theorem equation_loc {w : Word T} (h : Word.numer s.d s.atom w = 0) :
    w.eval s.locAtom = 0 := by
  have e : (w.eval s.locAtom).val = s.frac w.weight (Word.numer s.d s.atom w) := by
    clear h
    induction w with
    | atom => rfl
    | int z => exact (s.frac_int z).symm
    | add _ _ ih jh =>
      rw [Word.eval, Word.weight, Word.numer, frac_add, ← ih, ← jh]; rfl
    | mul _ _ ih jh =>
      rw [Word.eval, Word.weight, Word.numer, frac_mul, ← ih, ← jh]; rfl
  rw [h, frac, map_zero, zero_mul] at e
  exact Subtype.ext e


end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.PreSolution
