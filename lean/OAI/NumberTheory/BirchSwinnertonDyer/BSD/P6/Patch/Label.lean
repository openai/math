module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame

/-!
Using the local Euler polynomial criterion on modules.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Polynomial
open Nat (Primes)

variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ : RepMat Γ ι ℤ_[p]} {q : Primes} {P : Polynomial ℤ_[p]}
    {A : Type} [CommRing A] {k : Type} [Field k]

theorem extend_Qp (i : ℤ_[p] →+* A) (hp : IsUnit (p.val : A)) :
    ∃ f : ℚ_[p] →+* A, f.comp (algebraMap _ _) = i := by
  have h (x : nonZeroDivisors ℤ_[p]) : IsUnit (i x) := by
    rw [PadicInt.unitCoeff_spec (nonZeroDivisors.coe_ne_zero x),
      map_mul, map_pow, map_natCast]
    exact (Units.isUnit _ |>.map i).mul (hp.pow _)
  exact ⟨_,IsLocalization.lift_comp h⟩

private theorem project {M : Type} [AddCommGroup M] [Module k M]
    (τ : RepMat Γ ι k) (L : Matrix ι ι k)
    (h : ∀ v : ι → k, Held τ q v → act L v = v)
    {v : ι → M} (hv : Held τ q v) :
    act L v = v := by
  funext j
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  rw [map_sub, sub_eq_zero]
  change (f ∘ _) j = _
  rw [map_act, h]
  · rfl
  · intro g hg; rw [← map_act, hv g hg]

/-- A square test on inertia-fixed Frobenius eigenvectors after inverting p. -/
theorem Label.test (h : Label σ q P)
    (i : ℤ_[p] →+* A) (hp : IsUnit (p.val : A)) (x : A) :
    ∃ D : Matrix ι ι A, D.det = P.eval₂ i x ∧
      ∀ {M : Type} [AddCommGroup M] [Module A M] (v : ι → M),
      Held (pushM i σ) q v →
      act (x • pushM i σ ((ratPlace q).arithFrob⁻¹)) v = v →
      act D v = 0 := by
  obtain ⟨f,rfl⟩ := extend_Qp i hp
  obtain ⟨L,hL,-,e⟩ := h
  refine ⟨1 - x • ((pushM (algebraMap ℤ_[p] ℚ_[p]) σ ((ratPlace q).arithFrob⁻¹) * L).map f), ?_, ?_⟩
  · rw [← eval₂_map, e, eval₂_charpolyRev]
  intro M _ _ v hv vf
  have fixed : act (L.map f) v = v := by
    let := Module.compHom M f
    exact project _ L hL hv
  rw [Matrix.map_mul, ← smul_mul_assoc, sub_act, one_act, mul_act, fixed]
  exact sub_eq_zero.mpr vf.symm

theorem Bright.separate (h : Bright σ q P)
    (i : ℤ_[p] →+* k) (hp : (p.val : k) ≠ 0) (x y : k) (hx : x * y = 1) :
    P.eval₂ i x = 0 → P.eval₂ i y ≠ 0 := by
  obtain ⟨f,rfl⟩ := extend_Qp i (isUnit_iff_ne_zero.mpr hp)
  rw [← eval₂_map, ← eval₂_map]
  intro px py
  let : Invertible x := ⟨y,(mul_comm ..).trans hx,hx⟩
  have e := (eval₂_reverse_eq_zero_iff ..).mpr px
  have co := h.coprime.map (eval₂RingHom f y)
  simp only [coe_eval₂RingHom, py] at co
  rw [show ⅟x=y from rfl] at e
  simp [e] at co

theorem Label.zero (h : Label σ q P)
    (i : ℤ_[p] →+* k) (hp : (p.val : k) ≠ 0) (x : k)
    (hx : P.eval₂ i x ≠ 0) (v : ι → k) (hv : Held (pushM i σ) q v)
    (vf : act (x • pushM i σ ((ratPlace q).arithFrob⁻¹)) v = v) :
    v = 0 := by
  obtain ⟨D,e,test⟩ := h.test i (isUnit_iff_ne_zero.mpr hp) x
  exact (Matrix.eq_zero_of_mulVec_eq_zero (e ▸ hx) (test v hv vf))


end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
