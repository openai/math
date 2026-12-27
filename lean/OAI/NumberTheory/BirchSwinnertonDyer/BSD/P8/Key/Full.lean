module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Key.Frob
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ResidualImage.Transvection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ResidualImageAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Descent.Setup

/-!
# Residual image

* At five on F₁, via Frobenius at eleven.
* All primes on E, via Serre's test (proved here) for odd primes,
  and the irreducible cubic with nonsquare discriminant for two.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.P6.Three89 Function

namespace BSD.P8.Key

private lemma dim (A : EC ℚ) (p : Nat.Primes) :
    Module.finrank (ZMod p) (A.Short p) = 2 := by
  rw [A.finrank_short, A.dim_eq_one, mul_one]

private lemma det (A : EC ℚ) (p : Nat.Primes) (z) :
    ∃ g ∈ (A.ρₙ p).range, LinearEquiv.det g = z := by
  obtain ⟨σ, h⟩ := A.surjective_det_ρₙ A.dim_eq_one p p 1 (by simp) z
  exact ⟨_, ⟨σ, rfl⟩, h⟩

private lemma criterion (A : EC ℚ) (p q : Nat.Primes) (m : Multiplicative A q)
    (move : ∀ x : A.Short p, x ≠ 0 →
      (∀ σ ∈ (ratPlace q).inertia, A.ρₙ p σ x = (cycMod ℚ p σ).val • x) →
      ∃ τ, A.ρₙ p τ x ∉ Submodule.span (ZMod p) {x}) :
    Surjective (A.ρₙ p) := by
  obtain ⟨σ, hs, hc, hn⟩ := m.moves p
  obtain ⟨x, hx, fx⟩ := m.axis p
  have nz : x ≠ 0 := fun e => p.prop.not_dvd_one (hx 1 (by rw [e, one_smul]; rfl))
  obtain ⟨τ, hτ⟩ := move x nz fx
  apply MonoidHom.range_eq_top.mp
  refine ResidualImage.gl_of_transvection _ (dim A p) _ ⟨σ, rfl⟩ hn ?_
    x nz ?_ _ ⟨τ, rfl⟩ hτ (det A p)
  · rw [A.det_ρₙ A.dim_eq_one p p 1 (by simp), hc]
  · rw [fx σ hs, hc, Units.val_one, one_smul]

public theorem via_eleven : Surjective (F1.ρₙ 5) :=
  criterion F1 ⟨5, by decide⟩ badPrime multiplicative_F1 (fun x hx _ => displace x hx)

section Two

attribute [-instance] DivisionRing.toRatAlgebra

open Descent

local notation "Ω" => AlgebraicClosure ℚ

@[reducible] private noncomputable local instance : Algebra ℚ K := DivisionRing.toRatAlgebra

private lemma fixed (σ : GalAbs ℚ) (h : E.ρₙ 2 σ = 1) (i : K →ₐ[ℚ] Ω) :
    σ.toAlgHom.comp i = i := by
  let d := hub 1
  have n (x : E.Short 2) : (d.shift (σ.toAlgHom.comp i)).val x = (d.shift i).val x :=
    calc
      _ = (d.shift _).val (E.ρₙ 2 σ x) := by rw [h]; rfl
      _ = _ := d.natural σ.toAlgHom i x
  by_contra ne
  have inj : Injective ((d.shift i).val : E.Short 2 → ZMod 2) :=
    (injective_iff_map_eq_zero _).mpr fun t ht => d.apart _ _ ne t ((n t).trans ht) ht
  have c := Nat.card_le_card_of_injective _ inj
  change Nat.card (E.Short 2) ≤ _ at c
  rw [E.card_short, E.dim_eq_one, Nat.card_zmod] at c
  contradiction

private lemma even : 2 ∣ Nat.card (E.ρₙ 2).range := by
  by_contra h
  let e : Fin 3 ≃ (K →ₐ[ℚ] Ω) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, Descent.finrank])
  let M := Algebra.embeddingsMatrixReindex ℚ Ω Descent.basis e
  have sq : algebraMap ℚ Ω 1556 = M.det ^ 2 := by
    rw [← discr_basis]
    exact Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ Ω _ _
  have fix (σ : GalAbs ℚ) : σ M.det = M.det := by
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h)
    let τ := σ ^ (2 * k + 1)
    have ker : E.ρₙ 2 τ = 1 := by
      rw [map_pow, ← hk]
      exact congrArg Subtype.val (pow_card_eq_one'
        (x := (⟨_, σ, rfl⟩ : (E.ρₙ 2).range)))
    have fodd : τ M.det = M.det := by
      change τ.toRingHom _ = _
      rw [τ.toRingHom.map_det]
      congr 1
      ext i j
      exact DFunLike.congr_fun (fixed τ ker (e j)) (Descent.basis i)
    let u := σ ^ k
    have usq : (u M.det) ^ 2 = M.det ^ 2 := by rw [← map_pow, ← sq, AlgEquiv.commutes]
    have feven : u (u M.det) = M.det := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp usq with eq | eq <;> simp [eq]
    unfold τ at fodd
    rw [pow_succ', two_mul, pow_add] at fodd
    exact (congrArg σ feven.symm).trans fodd
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fix
  have no : ¬ IsSquare (1556 : ℚ) := by
    rw [Rat.isSquare_ofNat_iff]
    rintro ⟨n, e⟩
    rcases le_or_gt n 39 with h | h
    · exact (by decide : 39*39 < 1556).not_ge (e.trans_le (Nat.mul_le_mul h h))
    · exact (by decide : 1556 < 40*40).not_ge ((Nat.mul_le_mul h h).trans_eq e.symm)
  exact no ⟨x, (algebraMap ℚ Ω).injective (by rw [sq, map_mul, hx, pow_two])⟩

end Two

public theorem untwisted (p : Nat.Primes) : Surjective (E.ρₙ p) := by
  rcases eq_or_ne p.val 2 with h | h
  · have : p = ⟨2, by decide⟩ := Subtype.ext h
    subst p
    apply MonoidHom.range_eq_top.mp
    refine ResidualImage.gl_of_prime _ (dim E _) (fun x hx => ?_) even (det E _)
    obtain ⟨σ, hσ⟩ := displace_two x hx
    exact ⟨_, ⟨σ, rfl⟩, hσ⟩
  · exact criterion E p badPrime multiplicative_E (displace_odd p h badPrime rfl)

end BSD.P8.Key

end OAI.NumberTheory.BirchSwinnertonDyer
