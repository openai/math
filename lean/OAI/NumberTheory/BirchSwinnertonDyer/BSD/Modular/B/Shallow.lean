module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Short vectors (augmentation-adic depth)

Defined for any family of endomorphisms. For a group action these are the
vectors killed by powers of the augmentation maximal ideal at p.

This invariant, rather than invariance under a specific p-adic open subgroup,
is the quantitative link between patching, propagation, and the final
quasimodular argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

variable {I J V V' : Type*} [AddCommGroup V] [AddCommGroup V']
  {p : Primes} {a : I → AddMonoid.End V} {b : J → AddMonoid.End V'}
  {x y : V} {n m : ℕ}

/-- generators of the augmentation maximal ideal -/
def diff (p : Primes) (a : I → AddMonoid.End V) : Option I → AddMonoid.End V
  | none => (p : ℕ) • (AddMonoidHom.id V)
  | some i => a i - 1

def depth (p : Primes) (a : I → AddMonoid.End V) : ℕ → AddSubgroup V
  | 0 => ⊥
  | n+1 => ⨅ i, (depth p a n).comap (diff p a i)

/-- Depth at most n. -/
def Shallow (p : Primes) (a : I → AddMonoid.End V) (n : ℕ) (x : V) : Prop :=
  x ∈ depth p a n

lemma shallow_iff : Shallow p a n x ↔ x ∈ depth p a n := Iff.rfl

@[simp] lemma shallow_zero : Shallow p a 0 x ↔ x = 0 := by simp [Shallow,depth]

lemma shallow_succ_diff : Shallow p a (n+1) x ↔ ∀ i, Shallow p a n (diff p a i x) := by
  simp [Shallow,depth,AddSubgroup.mem_iInf]

lemma shallow_succ : Shallow p a (n+1) x ↔ Shallow p a n ((p : ℕ) • x) ∧
    ∀ i, Shallow p a n (a i x - x) := by
  rw [shallow_succ_diff, Option.forall]
  rfl

lemma shallow_one : Shallow p a 1 x ↔ (p : ℕ) • x = 0 ∧ ∀ i, a i x = x := by
  simp [shallow_succ,sub_eq_zero]

lemma depth_mono : Monotone (depth p a) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => simp [depth]
  | succ i ih =>
    rw [depth,depth]
    exact iInf_mono fun _ => AddSubgroup.comap_mono ih

namespace Shallow

lemma mono (h : Shallow p a n x) (e : n ≤ m) : Shallow p a m x := depth_mono e h

@[simp] lemma zero : Shallow p a n 0 := (depth p a n).zero_mem

lemma add (h : Shallow p a n x) (h' : Shallow p a n y) : Shallow p a n (x+y) :=
  (depth p a n).add_mem h h'

lemma sub (h : Shallow p a n x) (h' : Shallow p a n y) : Shallow p a n (x-y) :=
  (depth p a n).sub_mem h h'

lemma nsmul (h : Shallow p a n x) (k : ℕ) : Shallow p a n (k • x) :=
  (depth p a n).nsmul_mem h k

lemma delta (h : Shallow p a (n+1) x) (i : I) : Shallow p a n (a i x - x) :=
  (shallow_succ.mp h).2 i

lemma times (h : Shallow p a (n+1) x) : Shallow p a n ((p : ℕ) • x) :=
  (shallow_succ.mp h).1

lemma act (h : Shallow p a n x) (i : I) : Shallow p a n (a i x) := by
  rw [← sub_add_cancel (a i x) x]
  exact ((h.mono (Nat.le_succ n)).delta i).add h

lemma killed (h : Shallow p a n x) : (p : ℕ)^n • x = 0 := by
  induction n generalizing x with
  | zero => simp [shallow_zero.mp h]
  | succ n ih => rw [pow_succ,mul_nsmul']; exact ih h.times

/-- Functoriality, on an invariant subobject. -/
lemma map_on (h : Shallow p a n x)
    (S : AddSubgroup V) (hx : x ∈ S) (hS : ∀ i, ∀ y ∈ S, a i y ∈ S)
    (f : V →+ V') (hf : ∀ j, ∀ y ∈ S, ∃ i, b j (f y) = f (a i y)) :
    Shallow p b n (f x) := by
  induction n generalizing x with
  | zero => simp [shallow_zero.mp h]
  | succ n ih =>
    refine shallow_succ.mpr ⟨?_, fun j => ?_⟩
    · rw [← map_nsmul]; exact ih h.times (S.nsmul_mem hx _)
    · obtain ⟨i,e⟩ := hf j x hx
      rw [e,← map_sub]
      exact ih (h.delta i) (S.sub_mem (hS i _ hx) hx)

lemma map (h : Shallow p a n x) (f : V →+ V')
    (hf : ∀ j y, ∃ i, b j (f y) = f (a i y)) : Shallow p b n (f x) :=
  h.map_on ⊤ trivial (by simp) f fun j y _ => hf j y

lemma restrict (h : Shallow p a n x) {b : J → AddMonoid.End V}
    (hb : ∀ j y, ∃ i, b j y = a i y) : Shallow p b n x :=
  h.map (.id _) hb

lemma of_map (f : V →+ V') (hf : Function.Injective f)
    (h : Shallow p b n (f x))
    (e : ∀ i y, ∃ j, f (a i y) = b j (f y)) :
    Shallow p a n x := by
  induction n generalizing x with
  | zero => exact shallow_zero.mpr (hf ((shallow_zero.mp h).trans f.map_zero.symm))
  | succ n ih =>
    refine shallow_succ.mpr ⟨ih (by rw [map_nsmul]; exact h.times), fun i => ih ?_⟩
    obtain ⟨j,w⟩ := e i x
    rw [map_sub,w]
    exact h.delta j

end Shallow

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
