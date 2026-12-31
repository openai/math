module

public import OAI.ArithmeticGeometry.Langlands.UnramifiedConstants
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Root criterion for unramified lifts

For both unramified Witt fields and FF rings: if a ring embeds into a
field containing `QpBar`, and has sufficiently many roots of unity, the
embedding lifts on the unramified field.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.periodUnram

open NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {A : Type} [CommRing A] [Algebra ℚ_[p] A]

/-- Sufficiently many roots of unity, acted on by Frobenius as expected. -/
@[expose] def SupportsRoots (φ : A →ₐ[ℚ_[p]] A) : Prop :=
  ∀ n : ℕ, p.Coprime n → ∃ y : A, IsPrimitiveRoot y n ∧ φ y = y ^ p

variable {φ : A →ₐ[ℚ_[p]] A} (h : SupportsRoots φ)
variable {K : Type} [Field K] [Algebra ℚ_[p] K] [Algebra (QpBar p) K]
  [IsScalarTower ℚ_[p] (QpBar p) K]
variable (i : A →ₐ[ℚ_[p]] K) (hi : Function.Injective i)

theorem pos {n : ℕ} (hn : p.Coprime n) : 0 < n := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  exact (Fact.out (p := p.Prime)).ne_one (by simpa using hn)

include h hi

omit [IsScalarTower ℚ_[p] (QpBar p) K] in
private theorem root (x : periodUnram p) {n : ℕ} (hn : p.Coprime n) (hx : x ^ n = 1) :
    ∃ y, i y = algebraMap (QpBar p) K x ∧ φ y = y ^ p := by
  have : NeZero n := ⟨(pos hn).ne'⟩
  obtain ⟨z, hz, hz'⟩ := h n hn
  have hx' : (x : QpBar p) ^ n = 1 := congrArg Subtype.val hx
  have : algebraMap (QpBar p) K x ^ n = 1 := by rw [← map_pow, hx', map_one]
  obtain ⟨m, _, hm⟩ := (hz.map_of_injective hi).eq_pow_of_pow_eq_one this
  exact ⟨z ^ m, by rw [map_pow, hm], by rw [map_pow, hz', pow_right_comm]⟩

private theorem exists_lift :
    ∃ f : periodUnram p →ₐ[ℚ_[p]] A, ∀ x, i (f x) = algebraMap (QpBar p) K x := by
  let g : periodUnram p →ₐ[ℚ_[p]] K :=
    (IsScalarTower.toAlgHom _ _ _).comp (periodUnram p).val
  have hg (x) : g x ∈ i.range := by
    induction x using induction_on with
    | root x n hn hx =>
      obtain ⟨y, hy, -⟩ := root h i hi x hn hx
      exact ⟨y, hy⟩
    | scalar => rw [AlgHom.commutes]; exact i.range.algebraMap_mem _
    | add _ _ hx hy => rw [map_add]; exact i.range.add_mem hx hy
    | mul _ _ hx hy => rw [map_mul]; exact i.range.mul_mem hx hy
  let e := AlgEquiv.ofInjective i hi
  exact ⟨e.symm.toAlgHom.comp (g.codRestrict _ hg), fun x =>
    congrArg Subtype.val (e.apply_symm_apply (g.codRestrict _ hg x))⟩

/-- Lift to A. -/
def lift : periodUnram p →ₐ[ℚ_[p]] A := (exists_lift h i hi).choose

theorem map_lift (x) : i (lift h i hi x) = algebraMap (QpBar p) K x :=
  (exists_lift h i hi).choose_spec x

theorem lift_root (x) {n : ℕ} (hn : p.Coprime n) (hx : x ^ n = 1) :
    φ (lift h i hi x) = (lift h i hi x) ^ p := by
  obtain ⟨y, hy, ey⟩ := root h i hi x hn hx
  rw [hi ((map_lift h i hi x).trans hy.symm), ey]

theorem phi_lift {g : Gp p} (hg : IsFrob g) (x) :
    φ (lift h i hi x) = lift h i hi (restrict g x) := by
  have : φ.comp (lift h i hi) = (lift h i hi).comp (restrict g).toAlgHom := by
    apply hom_ext
    intro y n hn hy
    have : restrict g y = y ^ p := Subtype.ext ((coe_restrict _ _).trans
      (hg _ n hn (congrArg Subtype.val hy)))
    change φ (lift h i hi y) = lift h i hi (restrict g y)
    rw [lift_root _ _ _ y hn hy, this, map_pow]
  exact DFunLike.congr_fun this x

omit h hi

/-- A source of primitive roots (for lifting via Teichmüller). -/
theorem exists_primitive (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    {n : ℕ} (hn : p.Coprime n) : ∃ x : k, IsPrimitiveRoot x n := by
  have : NeZero (n : k) := ⟨by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact fun hd => (Fact.out (p := p.Prime)).ne_one (Nat.eq_one_of_dvd_coprimes hn dvd_rfl hd)⟩
  have : NeZero n := ⟨(pos hn).ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot k n

end OAI.ArithmeticGeometry.Langlands.periodUnram
