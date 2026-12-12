module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.TraceBounds
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import OAI.NumberTheory.ABC.Curve.Hurwitz.FiberDimension
import OAI.NumberTheory.ABC.Curve.Hurwitz.FiniteCokernel

/-!
# Eigenspaces on the cokernel of the trace pairing

Fix `p = X - a`. For an element `x` of the affine algebra vanishing on
the fiber, its image in the dual module is divisible by `p`.
The quotient defines a class in the `a`-eigenspace for the action of
`X` on the trace cokernel. Every class in that eigenspace arises
this way, with `x` uniquely determined modulo `p`. Thus the eigenspace
dimension is exactly the fiber deficit.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz.Local

open Polynomial Module

section Snake

variable {k A D V C : Type*} [Field k]
  [AddCommGroup A] [Module k A] [AddCommGroup D] [Module k D]
  [AddCommGroup V] [Module k V] [AddCommGroup C] [Module k C]

/-- Dimension count via a linear relation. Map `x:A` to `V` and
`y:D` to `C`, as `(x, y)` runs over the graph `f x = p y`. -/
lemma finrank_eq_of_relation
    (f : A →ₗ[k] D) (p : D →ₗ[k] D) (r : A →ₗ[k] V) (q : D →ₗ[k] C)
    (W : Submodule k V) (E : Submodule k C)
    (rs : Function.Surjective r) (qs : Function.Surjective q)
    (hW : ∀ x, r x ∈ W ↔ ∃ y, f x = p y)
    (hE : ∀ y, q y ∈ E ↔ ∃ x, f x = p y)
    (hker : ∀ x y, f x = p y → (r x = 0 ↔ q y = 0)) :
    finrank k W = finrank k E := by
  let G := LinearMap.eqLocus (f ∘ₗ LinearMap.fst k A D) (p ∘ₗ LinearMap.snd k A D)
  let l := r ∘ₗ LinearMap.fst k A D ∘ₗ G.subtype
  let u := q ∘ₗ LinearMap.snd k A D ∘ₗ G.subtype
  have hr : W = l.range := by
    ext v
    constructor
    · obtain ⟨x, rfl⟩ := rs v
      intro hx
      obtain ⟨y, hy⟩ := (hW x).mp hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
    · rintro ⟨⟨⟨x, y⟩, e⟩, rfl⟩
      exact (hW x).mpr ⟨y, e⟩
  have hq : E = u.range := by
    ext c
    constructor
    · obtain ⟨y, rfl⟩ := qs c
      intro hy
      obtain ⟨x, hx⟩ := (hE y).mp hy
      exact ⟨⟨(x, y), hx⟩, rfl⟩
    · rintro ⟨⟨⟨x, y⟩, e⟩, rfl⟩
      exact (hE y).mpr ⟨x, e⟩
  have hk : l.ker = u.ker := Submodule.ext fun z => hker z.val.1 z.val.2 z.property
  rw [hr, hq, ← l.quotKerEquivRange.finrank_eq, ← u.quotKerEquivRange.finrank_eq, hk]

end Snake

variable {k A : Type*} [Field k] [CommRing A] [Algebra k[X] A]

/-- `X` acting on trace cokernel. -/
public noncomputable def T (k A : Type*) [Field k] [CommRing A] [Algebra k[X] A] :
    End k (Coker k A) :=
  X (R := k) • LinearMap.id

/-- `T - a` acts by `X-a`. -/
public lemma T_sub_smul_one (a : k) (c : Coker k A) :
    (T k A - a • 1) c = (X - C a) • c := by
  change (X : k[X]) • c - a • c = _
  rw [sub_smul, show C a = algebraMap k k[X] a from rfl, algebraMap_smul]

lemma mem_mode (a : k) (c : Coker k A) :
    c ∈ (T k A).eigenspace a ↔ (X - C a) • c = 0 := by
  rw [End.mem_eigenspace_iff, ← T_sub_smul_one]
  exact sub_eq_zero.symm

variable (A) [CharZero k] [IsAlgClosed k] [IsDomain A] [Algebra k A]
  [IsScalarTower k k[X] A] [Module.Free k[X] A] [Module.Finite k[X] A]

/-- The fiber deficit equals the dimension of the corresponding eigenspace. -/
public theorem single_mode (a : k) :
    (fiber A a).Finite ∧
      (fiber A a).ncard + finrank k ((T k A).eigenspace a) = finrank k[X] A := by
  classical
  let b := Module.Free.chooseBasis k[X] A
  obtain ⟨hfin, W, hrank, hW⟩ := fiber_dimension b a
  suffices hh : finrank k W = finrank k ((T k A).eigenspace a) from
    ⟨hfin, hh ▸ hrank⟩
  let f := Algebra.traceForm k[X] A
  let q : Dual k[X] A →ₗ[k[X]] Coker k A := f.range.mkQ
  have hq (l : Dual k[X] A) : q l = 0 ↔ ∃ x, f x = l := Submodule.Quotient.mk_eq_zero _
  refine finrank_eq_of_relation (f.restrictScalars k) ((X - C a) • LinearMap.id)
    (red b a) (q.restrictScalars k) _ _
    (red_surjective b a) (Submodule.mkQ_surjective f.range) ?_ ?_ ?_
  · intro x
    rw [hW]
    constructor
    · exact exists_smul_dual b (X - C a) (f x)
    · rintro ⟨l, hl⟩ y
      change f x = (X - C a) • l at hl
      rw [hl]
      exact dvd_mul_right _ _
  · intro l
    rw [mem_mode]
    change (X - C a) • q l = 0 ↔ _
    rw [← q.map_smul, hq]
    rfl
  · intro x l h
    change f x = (X - C a) • l at h
    change _ ↔ q l = 0
    rw [red_eq_zero, hq]
    constructor
    · rintro ⟨y, rfl⟩
      rw [f.map_smul] at h
      exact ⟨y, smul_right_injective _ (X_sub_C_ne_zero _) h⟩
    · rintro ⟨y, rfl⟩
      rw [← f.map_smul] at h
      exact ⟨y, injective_traceForm k A h⟩

end OAI.NumberTheory.ABC.Curve.Hurwitz.Local
