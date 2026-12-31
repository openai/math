module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Expansion of multisets by taking all roots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {k : Type*} [CommRing k] [IsDomain k] (s t : Multiset k) (x : k) (d : ℕ)

/-- Take all `d`th roots with multiplicity. Empty if `d = 0`. -/
def expandRoots : Multiset k :=
  s.bind (Polynomial.nthRoots d)

@[simp]
theorem zero_expandRoots : (0 : Multiset k).expandRoots d = 0 :=
  zero_bind _

@[simp]
theorem add_expandRoots : (s + t).expandRoots d = s.expandRoots d + t.expandRoots d :=
  add_bind ..

@[simp]
theorem cons_expandRoots :
    (x ::ₘ s).expandRoots d = Polynomial.nthRoots d x + s.expandRoots d :=
  cons_bind ..

@[simp]
theorem singleton_expandRoots : ({x} : Multiset k).expandRoots d = Polynomial.nthRoots d x := by
  simp [expandRoots]

@[simp]
theorem expandRoots_zero : s.expandRoots 0 = 0 := by
  induction s using Multiset.induction_on <;> simp [*, Polynomial.nthRoots_zero]

@[simp]
theorem expandRoots_one : s.expandRoots 1 = s := by
  induction s using Multiset.induction_on <;> simp [*, Polynomial.nthRoots]

variable {s x d}

@[simp]
theorem mem_expandRoots (hd : 0 < d) : x ∈ s.expandRoots d ↔ x ^ d ∈ s := by
  simp [expandRoots, Polynomial.mem_nthRoots hd]

end OAI.NumberTheory.Langlands.Extensions.Multiset
