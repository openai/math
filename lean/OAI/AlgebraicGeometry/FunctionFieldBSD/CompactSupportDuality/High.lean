module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerComplexes.AGp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Rational

/-! # Compact rational cohomological dimension over the Laurent line -/

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence Cx Function TopologicalSpace

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Flat

open La Sel

variable (k : Type) [Field k]

public theorem laurent_pid : IsPrincipalIdealRing (LaurentPolynomial k) := by
  constructor
  intro I
  rw [← IsLocalization.map_under (Submonoid.powers (Polynomial.X (R := k))) _ I]
  infer_instance

public theorem laurent_dim : Order.krullDim (Sp (LaurentPolynomial k)) ≤ 1 := by
  have := laurent_pid k
  rw [Order.krullDim_eq_of_orderIso (specOrderIsoPrimeSpectrum _), Order.krullDim_orderDual]
  have : Ring.KrullDimLE 1 (LaurentPolynomial k) := inferInstance
  simpa using! (Ring.krullDimLE_iff.mp this)

universe u

public theorem laurent_torsion [RationalEt.{u}]
    (A : AbSh.{1,u} (EtSite (Sp (LaurentPolynomial k)))) {i : ℤ} (hi : 1 < i) :
    IsAddTorsion (A.H i) :=
  have := laurent_pid k
  RationalEt.above A (d := 1) (by simpa using! laurent_dim k) (by simpa using! hi)

private theorem exact_torsion {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    {f : X →+ Y} {g : Y →+ Z} (h : Exact f g)
    (a : IsAddTorsion X) (b : IsAddTorsion Z) :
    IsAddTorsion Y := by
  intro y
  obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (b (g y))
  obtain ⟨x,hx⟩ := (h (n • y)).mp ((map_nsmul g _ _).trans e)
  exact IsOfFinAddOrder.of_nsmul (hx ▸ f.isOfFinAddOrder (a x)) hn.ne'

public theorem compact_torsion [RationalEt.{u}] {p : ℕ} [Fact p.Prime]
    (A : Pocket.{1,u} (EtSite (Sp (G p))) (fun _ => EtSite (Sp (L p)))) {i : ℤ} (hi : 1 < i) :
    IsAddTorsion (A.C.H i) := by
  apply exact_torsion ((fiber.les A.bank.diff).left (sub_add_cancel i 1)) _
    (laurent_torsion _ A.U hi)
  intro x
  let e := pi.HEquiv A.bank.L (i-1)
  obtain ⟨x,rfl⟩ := e.symm.surjective x
  exact e.symm.toAddMonoidHom.isOfFinAddOrder (IsOfFinAddOrder.pi
    (fun v => RationalEt.field (A.L v) (by omega) (x v)))

public lemma vanish_torsion {X : Type*} [AddCommGroup X] (t : IsAddTorsion X)
    (h : ∀ p : ℕ, p.Prime → ∀ x : X, p • x = 0 → x = 0) :
    Subsingleton X := by
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨n,hn,hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (t x)
  induction n using Nat.recOnMul generalizing x with
  | zero => contradiction
  | one => simpa using hx
  | prime n hp => exact h n hp x hx
  | mul m n ih jh =>
    obtain ⟨hm,hn⟩ := CanonicallyOrderedAdd.mul_pos.mp hn
    rw [mul_smul] at hx
    exact jh _ hn (ih _ hm hx)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Flat
