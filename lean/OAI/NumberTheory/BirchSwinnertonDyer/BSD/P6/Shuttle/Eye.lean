module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Lattice
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Eigenbasis for the lattice

The complex eigencharacters: one per tame factor and per primitive wild root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open Module Matrix

variable {R A I K : Type} [CommRing R] [CommRing A] [Algebra R A]
  [Fintype I] [DecidableEq I]
  [Field K] [Algebra R K]

private lemma eigen (b : Basis I R A) (h : Mirror R A)
    (φ : I → A →ₐ[R] K) (hi : Function.Injective φ) :
    ∃ v : Basis I K (I → K), ∀ i a,
      (Algebra.leftMulMatrix b a).map (algebraMap R K) *ᵥ v i = φ i a • v i := by
  obtain ⟨c,hc⟩ := h.transpose b
  let u i j := φ i (c j)
  have li : LinearIndependent K u :=
    ((linearIndependent_algHom_toLinearMap R A K).comp φ hi).map'
      (c.constr K).symm.toLinearMap (by simp)
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨Pi.basisFun K I, isEmptyElim⟩
  | inr _ =>
    refine ⟨Basis.mk li (li.span_eq_top_of_card_eq_finrank (by simp)).ge, fun i a => ?_⟩
    rw [Basis.mk_apply, show Algebra.leftMulMatrix b a = (Algebra.leftMulMatrix c a)ᵀ by rw [hc,transpose_transpose]]
    ext j
    change _ = φ i a * φ i (c j)
    rw [← map_mul, ← c.sum_repr (a * c j), map_sum,mulVec,dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_apply,transpose_apply, Algebra.leftMulMatrix_eq_repr_mul,map_smul,Algebra.smul_def]

variable {p : Nat.Primes} {j : ℕ} {O : Type} [CommRing O] [Algebra ℤ_[p] O] [IsDomain O]
  {ζ : O} {T : Type} [Fintype T]
local notation "Z" => ℤ_[p]
local notation "J" => (primitiveRoots (p.val ^ j) ℂ)

/-- Eigenbasis for a list of tame factors over a common wild ring. -/
theorem Halo.eye (h : Halo p j ζ)
    (b : Basis I Z (T → O)) (f : Z →+* ℂ) :
    ∃ (v : Basis I ℂ (I → ℂ)) (e : I ≃ (T × J)) (φ : J → O →+* ℂ),
      (∀ z, φ z ζ = z) ∧ (∀ z x, φ z (algebraMap Z O x) = f x) ∧
      ∀ i a, (Algebra.leftMulMatrix b a).map f *ᵥ v i =
        φ (e i).2 (a (e i).1) • v i := by
  classical
  let := f.toAlgebra
  have pos := pow_pos p.prop.pos j
  choose g hg using fun z : J => h.lift z.val ((mem_primitiveRoots pos).mp z.property)
  obtain ⟨c,hc⟩ := h.basis
  let d := c.smulTower (Pi.basisFun O T)
  obtain ⟨e⟩ : Nonempty (I ≃ (T × J)) := ⟨Fintype.equivOfCardEq (by
    rw [Fintype.card_congr (b.indexEquiv d)]
    simp [Complex.card_primitiveRoots,mul_comm])⟩
  let ψ (w : T × J) := (g w.2).comp (Pi.evalAlgHom Z (fun _ => O) w.1)
  have inj : Function.Injective ψ := by
    rintro ⟨s,z⟩ ⟨t,w⟩ hw
    have Eqn (x : T → O) : g z (x s) = g w (x t) := DFunLike.congr_fun hw x
    congr 1
    · by_contra hn
      simpa [hn] using Eqn (Pi.single t 1)
    · exact Subtype.ext (by rw [← hg, ← hg]; exact Eqn (fun _ => ζ))
  have m := monogenic (Nat.totient_pos.mpr pos) _ c hc
  obtain ⟨v,hv⟩ := eigen b (m.pi T) _ (inj.comp e.injective)
  exact ⟨v,e,fun z => (g z).toRingHom,hg,(fun z => (g z).commutes),hv⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
