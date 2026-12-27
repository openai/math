module
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight.WeightExact

/-!
# Self-duality of the local determinant

For an isotropic half and its test on the complementary half,
construct a dual basis, verify valuation zero in concatenated basis
(by Gram and integral perfection modulo torsion), and give the
change-of-basis formula.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight
open Function Module
open scoped Matrix

variable {p : Nat.Primes} {ι T E : Type}
  [Fintype ι] [DecidableEq ι]
  [AddCommGroup T] [Module ℚ_[p] T]
  [AddCommGroup E] [Module ℚ_[p] E] [Module.Finite ℚ_[p] E]
  (u : T →ₗ[ℚ_[p]] E)
  (o : E →ₗ[ℚ_[p]] Dual ℚ_[p] T)

local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "toK" => algebraMap ℤ_[p] ℚ_[p]

/-- An abstract tangent/exponential and dual exponential. -/
structure Complement : Prop where
  inj : Function.Injective u
  surj : Surjective o
  ker : o.ker = u.range
  dim : finrank K E = 2 * finrank K T

private lemma dual_independent (b : Basis ι K T) (w : ι → Dual K T)
    (H : Matrix ι ι K) (h : ∀ i j, H i j = w j (b i)) (hne : H.det ≠ 0) :
    LinearIndependent K w := by
  apply LinearIndependent.of_comp (LinearMap.pi fun i => LinearMap.applyₗ (b i))
  convert! Matrix.linearIndependent_cols_of_det_ne_zero hne using 1
  exact funext fun j => funext fun i => (h i j).symm

variable {u o} {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M]
  {f : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] E}

/-- Perfection coming from an integral pairing. -/
structure Tuned (u : T →ₗ[K] E) (o : E →ₗ[K] Dual K T) (f : M →ₛₗ[toK] E) where
  inv : InvertsP f
  pair : M →ₗ[R] M →ₗ[R] R
  Q : E →ₗ[K] Dual K E
  compat (x y) : Q (f x) (f y) = toK (pair x y)
  surj : Surjective pair
  symm (x y) : Q x y = Q y x
  test (x t) : Q x (u t) = o x t
  kill (t) : o (u t) = 0
  inj : Function.Injective u
  dim : finrank K E = 2 * finrank K T

namespace Tuned

variable (t : Tuned u o f)
include t

lemma complement : Complement u o := by
  let b := finBasis K E
  have gram := (gram t.inv t.inv t.pair t.Q t.compat t.surj b b).1
  have h : LinearIndependent K (t.Q ∘ b) :=
    dual_independent b _ _ (fun i j =>
      (LinearMap.toMatrix₂_apply ..).trans (t.symm _ _)) gram
  have hi := LinearMap.injective_of_linearIndependent b.span_eq h
  have he : finrank K E = finrank K (Dual K E) := by rw [Subspace.dual_finrank_eq]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  have so : Surjective o := by
    have : u.dualMap.comp t.Q = o := LinearMap.ext fun x => LinearMap.ext (t.test x)
    rw [← this]
    exact (LinearMap.dualMap_surjective_of_injective t.inj).comp hs
  refine ⟨t.inj, so, ?_, t.dim⟩
  refine Eq.symm (Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨x,rfl⟩; exact t.kill _) ?_)
  rw [LinearMap.finrank_range_of_inj t.inj]
  have := LinearMap.finrank_range_add_finrank_ker o
  rw [LinearMap.range_eq_top.mpr so, finrank_top, Subspace.dual_finrank_eq, t.dim] at this
  omega

end Tuned

/-- Dual joint basis. -/
structure Notes (u : T →ₗ[K] E) (o : E →ₗ[K] Dual K T) (b : Basis ι K T) where
  c : Basis (ι ⊕ ι) K E
  low i : c (.inl i) = u (b i)
  high i : o (c (.inr i)) = b.dualBasis i

lemma Complement.notes (h : Complement u o) (b : Basis ι K T) :
    Nonempty (Notes u o b) := by
  choose w hw using fun i => h.surj (b.dualBasis i)
  have li : LinearIndependent K (Sum.elim (u ∘ b) w) := by
    refine independent_sum o (b.linearIndependent.map' u (LinearMap.ker_eq_bot.mpr h.inj)) ?_ ?_
    · intro i
      rw [← LinearMap.mem_ker, h.ker]
      exact ⟨_,rfl⟩
    · rw [show o ∘ w = b.dualBasis from funext hw]
      exact b.dualBasis.linearIndependent
  have card : Fintype.card (ι ⊕ ι) = finrank K E := by
    rw [h.dim, finrank_eq_card_basis b, Fintype.card_sum, two_mul]
  refine ⟨Basis.mk li (li.span_eq_top_of_card_eq_finrank' card).ge, ?_, ?_⟩
  · simp
  · simp [hw]

namespace Notes
variable {b : Basis ι ℚ_[p] T} (n : Notes u o b)
  (hk : ∀ x, o (u x) = 0)

include hk

omit [Module.Finite K E] in
lemma repr (x : E) (i : ι) :
    n.c.repr x (.inr i) = o x (b i) := by
  suffices h : n.c.coord (.inr i) = o.flip (b i) from LinearMap.congr_fun h x
  apply n.c.ext
  rintro (j|j) <;>
    rw [LinearMap.flip_apply, Basis.coord_apply, n.c.repr_self]
  · simp [n.low, hk]
  · simp [n.high, Finsupp.single_apply, eq_comm]

omit [Module.Finite K E] in
lemma chord (x : ι → E) (H : Matrix ι ι K)
    (hex : ∀ i j, H i j = o (x j) (b i)) :
    n.c.det (Sum.elim (u ∘ b) x) = H.det := by
  let A : Matrix ι ι K := Matrix.of fun i j => n.c.repr (x j) (.inl i)
  have : n.c.toMatrix (Sum.elim (u ∘ b) x) = Matrix.fromBlocks 1 A 0 H := by
    ext i j
    rw [Basis.toMatrix_apply]
    rcases j with j|j
    · rw [Sum.elim_inl, Function.comp_apply, ← n.low, n.c.repr_self]
      cases i <;> simp [Matrix.one_apply,Finsupp.single_apply,eq_comm]
    · rcases i with i|i
      · rfl
      · exact (n.repr hk (x j) i).trans (hex i j).symm
  rw [Basis.det_apply, this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

end Notes

namespace Tuned

variable (t : Tuned u o f)
include t

omit [Module.Finite K E] in
lemma unison {b : Basis ι K T} (n : Notes u o b) :
    weight p f n.c = tors p M := by
  suffices weight p f n.c = tors p M + (1 : Matrix ι ι K).det.valuation by simpa using this
  refine (gram_half t.inv t.pair t.Q t.compat t.surj t.symm n.c ?_ _ ?_).2
  · simp [n.low, t.test, t.kill]
  · simp [n.low, t.test, n.high, Matrix.one_apply, Finsupp.single_apply, eq_comm]

lemma tune (b : Basis ι K T) (x : ι → E) (H : Matrix ι ι K)
    (hex : ∀ i j, H i j = o (x j) (b i)) :
    (H.det ≠ 0 ↔ LinearIndependent K (Sum.elim (u ∘ b) x)) ∧
      (LinearIndependent K (Sum.elim (u ∘ b) x) →
        weight p f (Sum.elim (u ∘ b) x) = tors p M + H.det.valuation) := by
  have forward (hne : H.det ≠ 0) : LinearIndependent K (Sum.elim (u ∘ b) x) :=
    independent_sum o (b.linearIndependent.map' u (LinearMap.ker_eq_bot.mpr t.inj))
      (fun i => t.kill _) (dual_independent b (o ∘ x) H hex hne)
  by_cases h : LinearIndependent K (Sum.elim (u ∘ b) x)
  · obtain ⟨n⟩ := t.complement.notes b
    let c := Basis.mk h (h.span_eq_top_of_card_eq_finrank'
      (finrank_eq_card_basis n.c).symm).ge
    have e : (c : ι ⊕ ι → E) = Sum.elim (u ∘ b) x := by simp [c]
    constructor
    · refine ⟨forward, fun _ => ?_⟩
      rw [← n.chord t.kill x H hex, ← e]
      exact (n.c.isUnit_det c).ne_zero
    · intro _
      rw [← e, weight_change t.inv n.c c, t.unison, e, n.chord t.kill x H hex]
  · exact ⟨⟨forward, fun li => (h li).elim⟩, fun li => (h li).elim⟩

end Tuned
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ZWeight
