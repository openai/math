module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Weil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HasLead

import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Factor
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EulerOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrobOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.Common
open scoped RepNotation

variable {K : Type} [Field K] [NumberField K] [Places K]


open Polynomial

section
variable (E : Euler (FPlace K))

def ofCovariant : EulerProduct K := fun v =>
  (E (FPlace.equivPrime.symm v)).reverse.comp (C (q v : ℂ) * X)

theorem ofCovariant_apply (v : FPlace K) :
    ofCovariant E v.toPrime = (E v).reverse.comp (C (v.q : ℂ) * X) := by
  rw [ofCovariant, Prolong.q_eq, FPlace.toPrime, Equiv.symm_apply_apply]

theorem factor_ofCovariant (v : FPlace K) (s : ℂ) :
    (ofCovariant E).factor v.toPrime s = (E.D v (s-1))⁻¹ := by
  rw [EulerProduct.factor, ofCovariant_apply, Prolong.q_eq, eval_comp, eval_mul,
      eval_C, eval_X, Euler.D, Euler.q_fPlace, neg_sub, sub_eq_add_neg,
      Complex.cpow_add _ _ (by exact_mod_cast v.q_pos.ne'), Complex.cpow_one]

theorem L_ofCovariant (s : ℂ) : (ofCovariant E).L s = E.L (s-1) := by
  rw [EulerProduct.L, ← FPlace.equivPrime.tprod_eq]
  exact tprod_congr fun v => factor_ofCovariant E v s

theorem converges_ofCovariant (h : E.Good (-1/2)) : (ofCovariant E).Converges := by
  intro s hs
  have h' : -1/2 + 1 < (s-1).re := by simp; linarith
  rw [L_ofCovariant, ← FPlace.equivPrime.hasProd_iff, ← FPlace.equivPrime.summable_iff,
    Function.Surjective.forall FPlace.equivPrime.surjective]
  simp_rw [Function.comp_def, show ∀ (v : FPlace K), FPlace.equivPrime v = v.toPrime from fun _ => rfl,
    factor_ofCovariant]
  exact ⟨fun _ => inv_ne_zero (h.D_ne_zero (by linarith) _),
    h.summable_norm_sub h', h.hasProd_L h'⟩

theorem hasLeading_ofCovariant {r : ℕ} {c : ℂ} (h : HasLead E.L r c) :
    (ofCovariant E).HasLeading r c := by
  simpa only [EulerProduct.HasLeading, L_ofCovariant] using h.unshift

end

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

lemma reverse_charpoly_smul (f : Module.End ℂ V) (a : ℂ) :
    (a • f).charpoly.reverse = f.charpoly.reverse.comp (C a * X) := by
  let b := Module.finBasis ℂ V
  rw [← LinearMap.charpoly_toMatrix (a • f) b, ← LinearMap.charpoly_toMatrix f b,
    Matrix.reverse_charpoly, Matrix.reverse_charpoly, Matrix.charpolyRev, Matrix.charpolyRev,
    map_smul]
  change _ = compRingHom _ _
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases h : i = j <;> simp [h] <;> ring

section
variable (v : FPlace K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (ρ : Representation ℂ (GalAbs K) V)

lemma twistPoly (h : ℓ ≠ v.p) :
    (frobPoly true (ρ.twist (invCyc K ℓ)) v).reverse =
      (frobPoly true ρ v).reverse.comp (C (v.q : ℂ) * X) := by
  let ρ' := ρ.twist (invCyc K ℓ)
  have hsp : inertiaSpace ρ v.inertia = inertiaSpace ρ' v.inertia := by
    ext x
    rw [mem_inertiaSpace, mem_inertiaSpace]
    refine forall₂_congr fun i hi => ?_
    simp [ρ', invCyc, cyc_inertia v h.symm hi]
  let e := LinearEquiv.ofEq _ _ hsp
  have hop : frobOp true ρ' v = e.conj ((v.q : ℂ) • frobOp true ρ v) := by
    ext x
    change ρ' (v.arithFrob⁻¹) (x : V) = (v.q : ℂ) • ρ (v.arithFrob⁻¹) (x : V)
    have hc : invCyc K ℓ (v.arithFrob⁻¹) = v.q := by
      change algebraMap _ ℂ (algebraMap _ _ (cyc K ℓ ((v.arithFrob⁻¹)⁻¹)).val) = _
      rw [inv_inv, cyc_arithFrob v h.symm, map_natCast, map_natCast]
    unfold ρ'
    rw [Representation.twist_apply, LinearMap.smul_apply, hc]
  rw [frobPoly_eq, frobPoly_eq, ← reverse_charpoly_smul, hop, LinearEquiv.charpoly_conj]

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- To transport (also twisted) Euler results. -/
lemma isFactor_iff_ofCovariant (h : ℓ ≠ v.p)
    (E : Euler (FPlace K)) (hE : E v = frobPoly true ρ v)
    {ρ' : Representation ℂ (GalAbs K) W}
    (e : ρ' ≃ᵣ ρ.twist (invCyc K ℓ)) (D : Polynomial ℂ) :
    IsFactor v.toPrime ρ' D ↔ D = ofCovariant E v.toPrime := by
  rw [isFactor_iff, frobPoly_equiv true e, twistPoly _ _ _ h, ofCovariant_apply, hE]

lemma isFactor_iff_h1 (A : AV K) (h : ℓ ≠ v.p) (H : H1 A.spec ℓ) (D : Polynomial ℂ) :
    IsFactor v.toPrime H.ρ D ↔ D = ofCovariant A.euler v.toPrime := by
  obtain ⟨e, -⟩ := H.exists_iso A ℓ
  apply isFactor_iff_ofCovariant v ℓ (A.dual.ρVC ℓ) h _ _ e
  rw [A.isogenous_dual.euler_eq, A.dual.eulerCompatible.eq_frobPoly v ℓ h]

omit [Algebra ℚ_[ℓ] ℂ] in
lemma dvd_q_iff : ℓ.val ∣ q v.toPrime ↔ ℓ = v.p :=
  Prolong.dvd_q_iff v ℓ

end

theorem isEuler_iff (A : AV K) (D : EulerProduct K) :
    IsEuler A.spec D ↔ D = ofCovariant A.euler := by
  constructor
  · intro h
    funext v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
    let := padicComplex ℓ
    obtain ⟨H⟩ := H1.nonempty A ℓ
    exact (isFactor_iff_h1 v ℓ A hℓ H _).mp (h _ _ (mt (dvd_q_iff v ℓ).mp hℓ) H)
  · rintro rfl v
    obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    intro ℓ _ hℓ H
    exact (isFactor_iff_h1 v ℓ A (mt (dvd_q_iff v ℓ).mpr hℓ) H _).mpr rfl

theorem IsEuler.L_eq (A : AV K) {D : EulerProduct K} (h : IsEuler A.spec D) (s : ℂ) :
    D.L s = A.L s := by
  rw [(isEuler_iff _ _).mp h]
  exact L_ofCovariant _ _

omit [Places K] in
theorem Points.IsAV.eulerOk {X : Points K} (h : X.IsAV) : EulerOk X := by
  let := Places.canonical K
  let A := h.av
  change EulerOk A.spec
  constructor
  · intro v; obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    exact ⟨Prolong.canon v⟩
  · intro v; obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    exact Prolong.exists_arithmetic v
  · intro v; obtain ⟨v,rfl⟩ := FPlace.equivPrime.surjective v
    obtain ⟨ℓ,hℓ⟩ := exists_ne v.p
    exact ⟨ℓ, mt (dvd_q_iff v ℓ).mp hℓ⟩
  · exact fun ℓ => ⟨padicComplex ℓ⟩
  · exact H1.nonempty A
  · simp_rw [isEuler_iff]
    exact existsUnique_eq
  · intro D hD
    rw [(isEuler_iff _ _).mp hD]
    exact converges_ofCovariant _ A.eulerCompatible.good

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
