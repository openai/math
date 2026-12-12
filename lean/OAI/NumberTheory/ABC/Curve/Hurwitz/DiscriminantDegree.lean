module

public import OAI.NumberTheory.ABC.Curve.Hurwitz.TraceBounds
import OAI.NumberTheory.ABC.Curve.Hurwitz.AdaptedBasis
import OAI.NumberTheory.ABC.Curve.Hurwitz.PowerSums

/-!
# Finish the global bound

Combine the coefficient test and trace detection to recognize the kernel
in a rank-nullity inequality.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

private lemma count {D T S : Type*}
    [AddCommGroup D] [Module k D] [AddCommGroup T] [Module k T] [AddCommGroup S] [Module k S]
    (F : Submodule k D) [Module.Finite k F] [Module.Finite k T] [Module.Finite k S]
    (p : D →ₗ[k] T) (i : S →ₗ[k] D) (h : ∀ f ∈ F, p f = 0 → f ∈ i.range) :
    finrank k F ≤ finrank k T + finrank k S := by
  let q := p.comp F.subtype
  have incl : q.ker.map F.subtype ≤ i.range := by
    rintro _ ⟨x, hx, rfl⟩
    exact h _ x.property hx
  rw [← q.finrank_range_add_finrank_ker, ← F.finrank_map_subtype_eq]
  exact Nat.add_le_add q.range.finrank_le
    ((Submodule.finrank_mono incl).trans i.finrank_range_le)

variable [IsScalarTower k k[X] A] [CharZero k] [Module.Finite k (Coker k A)]

private lemma DegreeFiltration.lower_bound (h : DegreeFiltration V N g) (hr : ReducedTop V N)
    {I : Type*} [Fintype I] (b : Basis I k[X] A) :
    2 * N + 2 * g - 2 ≤ finrank k (Coker k A) := by
  obtain ⟨d, hilb, detect, F, hF, dim, test⟩ :=
    (h.hilbert.and ((h.detect hr b (h.card_basis b)).and (h.exists_block b))).exists
  have := h.finite d
  let tr := Algebra.traceForm k[X] A
  let cl : Dual k[X] A →ₗ[k] Coker k A :=
    (LinearMap.range tr).mkQ.restrictScalars k
  let coef : Dual k[X] A →ₗ[k] Dual k (V d) :=
    (V d).subtype.lcomp k k ∘ₗ (lcoeff k (2 * d + 1)).compRight k ∘ₗ
      LinearMap.restrictScalarsₗ k k[X] A k[X] k
  let i := (LinearMap.restrictScalars k tr).comp (V d).subtype
  have incl : ∀ f ∈ F, (cl.prod coef) f = 0 → f ∈ i.range := by
    intro f hf hz
    have hz₁ : f ∈ LinearMap.range tr :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hz)
    obtain ⟨x, rfl⟩ := hz₁
    have hz₂ : coef (tr x) = 0 := congrArg Prod.snd hz
    have hx : x ∈ V d :=
      detect _ (test _ hf fun y hy ↦ LinearMap.congr_fun hz₂ ⟨y, hy⟩)
    exact ⟨⟨x, hx⟩, rfl⟩
  have H := count F (cl.prod coef) i incl
  rw [finrank_prod, Subspace.dual_finrank_eq, dim, Nat.mul_add, Nat.mul_left_comm N 2] at H
  omega

public theorem hurwitz_of_fiberDefects : HurwitzFromFiberDefects := by
  intro local_result k A _ _ _ _ _ _ _ _ V N g slim h
  have := h.moduleFinite
  have := h.moduleFree
  let b := Module.finBasis k[X] A
  have rk : finrank k[X] A = N := (finrank_eq_card_basis b).trans (h.card_basis b)
  obtain ⟨sizes, fin, s, hs⟩ := local_result slim rk
  exact ⟨sizes, fun hr ↦ ⟨s, (h.lower_bound hr b).trans hs⟩⟩

end OAI.NumberTheory.ABC.Curve.Hurwitz
