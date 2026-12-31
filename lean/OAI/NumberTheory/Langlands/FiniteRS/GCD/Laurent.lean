module
public import OAI.NumberTheory.Langlands.FiniteRS.Rational
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The Laurent polynomial ring in Mer

For the GCD assertion: normalized zeta integrals generating the unit
ideal. By Nullstellensatz this follows from no common zero; algebra maps
from our Laurent ring to ℂ are exactly evaluations at complex numbers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS.GCD

def Laurent (q : ℕ) : Subalgebra ℂ Mer :=
  Algebra.adjoin ℂ {Q q,(Q q)⁻¹}

structure Generate (q : ℕ) (F : Set Mer) : Prop where
  mem : ∀ f ∈ F, f ∈ Laurent q
  nonvanishing : ∀ s : ℂ, ∃ f ∈ F, f s ≠ 0
  gcd : Ideal.span {f : Laurent q | f.val ∈ F} = ⊤

lemma const_Laurent (q : ℕ) (c : ℂ) : Mer.const c ∈ Laurent q :=
  (Laurent q).algebraMap_mem c

lemma Q_Laurent (q : ℕ) : Q q ∈ Laurent q :=
  Algebra.subset_adjoin (by simp)

lemma Q_inv_Laurent (q : ℕ) : (Q q)⁻¹ ∈ Laurent q :=
  Algebra.subset_adjoin (by simp)


lemma Q_zpow_Laurent (q : ℕ) (i : ℤ) : Q q ^ i ∈ Laurent q := by
  cases i
  · exact pow_mem (Q_Laurent q) _
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem (Q_inv_Laurent q) _

lemma Laurent_reg (q : ℕ) (s : ℂ) : Laurent q ≤ Mer.Reg s := by
  apply Algebra.adjoin_le
  rintro _ (rfl|hx)
  · exact Q_mem_Reg q s
  rcases Set.mem_singleton_iff.mp hx with rfl
  apply Mer.mem_Reg_of_ne_zero
  rw [Mer.inv_apply]
  exact inv_ne_zero (Q_ne_zero q s)

private lemma hom_eval {q : ℕ} (hq : 1 < q) (φ : Laurent q →ₐ[ℂ] ℂ) :
    ∃ s, φ = (Mer.eval s).comp (Subalgebra.inclusion (Laurent_reg q s)) := by
  let x : Laurent q := ⟨_, Q_Laurent q⟩
  let y : Laurent q := ⟨_, Q_inv_Laurent q⟩
  have he : φ x * φ y = 1 := by
    rw [← map_mul,show x*y=1 from Subtype.ext (mul_inv_cancel₀ (Units.ne_zero _)), map_one]
  obtain ⟨s,hs⟩ := Q_surj hq (φ x) (left_ne_zero_of_mul_eq_one he)
  refine ⟨s,AlgHom.ext_of_eq_adjoin (show Laurent q = _ from rfl) ?_⟩
  rintro _ (rfl|hx)
  · exact hs.symm
  rcases Set.mem_singleton_iff.mp hx with rfl
  change φ y = (Q q)⁻¹ s
  rw [Mer.inv_apply, hs]
  exact (inv_eq_of_mul_eq_one_right he).symm


private lemma proper {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (I : Ideal R) (h : I ≠ ⊤) : ∃ φ : R →ₐ[ℂ] ℂ, ∀ x ∈ I, φ x = 0 := by
  obtain ⟨J,m,le⟩ := Ideal.exists_le_maximal I h
  let := Ideal.Quotient.field J
  have := finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ J)
  let χ : (R ⧸ J) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨χ.comp (Ideal.Quotient.mkₐ ℂ J), fun x hx => ?_⟩
  change χ (Ideal.Quotient.mk J x) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le hx),map_zero]

lemma Generate.of_nonvanishing {q : ℕ} (hq : 1 < q) {F : Set Mer}
    (hf : ∀ f ∈ F, f ∈ Laurent q) (hn : ∀ s : ℂ, ∃ f ∈ F, f s ≠ 0) :
    Generate q F := by
  refine ⟨hf,hn,?_⟩
  have : Algebra.FiniteType ℂ (Laurent q) := by
    classical
    exact (Subalgebra.fg_iff_finiteType _).mp
      ⟨{Q q,(Q q)⁻¹},by simp [Laurent]⟩
  by_contra h
  obtain ⟨φ,hφ⟩ := proper _ h
  obtain ⟨s,rfl⟩ := hom_eval hq φ
  obtain ⟨f,hF,ne⟩ := hn s
  exact ne (hφ ⟨f,hf f hF⟩ (Ideal.subset_span hF))

end OAI.NumberTheory.Langlands.FiniteRS.GCD
