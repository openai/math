module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass.Tables
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.All
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Res
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
import Mathlib.RingTheory.Nakayama

/-!
# Scalar centralizer

For a finite Galois extension of number fields, suppose we have the matrix spanning
property (via a Table) on 2-torsion over that extension. Then the
Tate representation over it has scalar centralizer.

Indeed, endomorphisms over the extension, modulo 2, act faithfully
there; so even the endomorphism *rank* is at most one there. Apply
Faltings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common CategoryTheory
open scoped TensorProduct RepNotation

section Algebra

variable {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]

open scoped Pointwise in
lemma cyclic (x : M) (h : ∀ y, ∃ a : ℤ, ∃ z : M, (2:ℕ) • z = y - a • x) :
    ∃ r : ℤ, r ≠ 0 ∧ ∀ y, ∃ a : ℤ, a • x = r • y := by
  have hm : (⊤ : Submodule ℤ M) ≤ Submodule.span ℤ {x} ⊔
      Ideal.span {(2:ℤ)} • (⊤ : Submodule ℤ M) := by
    intro y _
    obtain ⟨a,z,e⟩ := h y
    refine Submodule.mem_sup.mpr
      ⟨_, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩, (2:ℤ) • z, ?_, ?_⟩
    · exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial
    · simpa [two_smul] using eq_sub_iff_add_eq'.mp e
  obtain ⟨r,e,hr⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl hm
  rw [Ideal.mem_span_singleton] at e
  exact ⟨r, by omega, fun y => Submodule.mem_span_singleton.mp (hr ⟨y, trivial,rfl⟩)⟩

lemma cyclic_complex (x : M) (h : ∀ y, ∃ a : ℤ, ∃ z : M, (2:ℕ) • z = y - a • x)
    (w : ℂ ⊗[ℤ] M) : ∃ c : ℂ, w = c • (1 ⊗ₜ x) := by
  obtain ⟨r,ne,hr⟩ := cyclic x h
  induction w using _root_.TensorProduct.inductionOn with
  | add _ _ h₁ h₂ =>
    obtain ⟨a,rfl⟩ := h₁
    obtain ⟨b,rfl⟩ := h₂
    exact ⟨a+b, (add_smul ..).symm⟩
  | tmul c y =>
    obtain ⟨a,e⟩ := hr y
    refine ⟨(a:ℂ) * (c/r), ?_⟩
    have he : (r:ℂ) ≠ 0 := by exact_mod_cast ne
    calc
      _ = (r • (c / r)) ⊗ₜ y := by rw [zsmul_eq_mul, mul_div_cancel₀ c he]
      _ = _ := by
        rw [TensorProduct.smul_tmul, ← e, ← TensorProduct.smul_tmul, zsmul_eq_mul,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Algebra

variable {K L G : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [CommGroup G]
    {E : AV K} {π : GalAbs K →* G} (t : Table E π 2)
    (j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
    (hπ : π.ker = (GalAbs.restrict j).range)

local notation "U" => E.toGS.bc (algebraMap K L)
include t hπ

lemma end_scalar (f : U ⟶ U) :
    ∃ a : ℤ, ∃ g : U ⟶ U, (2:ℕ) • g = f - a • 𝟙 U := by
  let e : E.Short 2 ≃+ (U).Short 2 :=
    AddEquiv.ofBijective (ntors.map 2 (E.mapPts j)) (E.bijective_ntors_map _ _ 2)
  have he (σ : GalAbs L) (x) :
      e (E.ρₙ 2 (GalAbs.restrict j σ) x) = (U).ρₙ 2 σ (e x) :=
    Subtype.ext (E.mapPts_galRestrict j σ x.val)
  let v := e.symm.toAddMonoidHom.comp
    ((f.short 2).toAddMonoidHom.comp e.toAddMonoidHom)
  obtain ⟨a,ha⟩ := t.scalar v (by
    intro σ h
    rw [hπ] at h
    obtain ⟨σ,rfl⟩ := h
    intro x
    apply e.injective
    simp [v, he, GS.short_ρₙ])
  refine ⟨a, (GS.exists_divisor_ac (by norm_num) _ (algebraMap L (AlgebraicClosure L))).mpr ?_⟩
  intro x hx
  suffices ∀ y, (f - a • 𝟙 U).short 2 y = 0 from
    congrArg Subtype.val (this ⟨x,hx⟩)
  intro y
  obtain ⟨z,rfl⟩ := e.surjective y
  have h := congrArg e (ha z)
  simp [v] at h
  simp [h]

lemma scalar (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (f : Module.End ℂ (E.VpC ℓ))
    (hf : ∀ σ ∈ π.ker, Commute f (E.ρVC ℓ σ)) :
    ∃ c : ℂ, f = c • 1 := by
  let ρ := (E.ρVC ℓ).pull (GalAbs.restrict j).toMonoidHom
  let e : ρ ≃ᵣ (U).ρVC ℓ := E.resVpC ℓ j
  let g : ρ →ᵣ ρ := ⟨f, fun σ => hf _ (by rw [hπ]; exact ⟨σ,rfl⟩)⟩
  obtain ⟨v,hv⟩ := ((U).vpcHom_bijective U ℓ).2
    (e.toIntertwiningMap.comp (g.comp e.symm.toIntertwiningMap))
  obtain ⟨c,rfl⟩ := cyclic_complex (𝟙 U) (end_scalar t j hπ) v
  rw [map_smul, GS.vpcHom_id] at hv
  refine ⟨c, LinearMap.ext fun x => e.injective ?_⟩
  change e (g x) = e (c • x)
  rw [map_smul]
  have h : e (g (e.symm (e x))) = c • e x := DFunLike.congr_fun hv.symm (e x)
  simpa using h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.OneClass
