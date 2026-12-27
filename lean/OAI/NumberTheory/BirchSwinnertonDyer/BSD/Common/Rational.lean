module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerLoc

/-!
# Rational coboundaries and Kummer classes

A cocycle splits rationally precisely if its cohomology class is torsion.
Also the identification of rational torsion with Galois invariants.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open scoped TensorProduct

namespace CRep

variable {p : Nat.Primes} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (M : CRep ℤ_[p] Γ)

/-- Map to rational coefficients. -/
abbrev intoQp : M →ₗ[ℤ_[p]] ℚ_[p] ⊗[ℤ_[p]] M :=
  TensorProduct.mk ℤ_[p] ℚ_[p] M 1

lemma intoQp_injective [Module.IsTorsionFree ℤ_[p] M] :
    Function.Injective M.intoQp := by
  intro x y h
  obtain ⟨a, ha⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ_[p]) h
  exact smul_right_injective M (nonZeroDivisors.ne_zero a.prop) ha

lemma intoQp_surj (x : ℚ_[p] ⊗[ℤ_[p]] M) :
    ∃ (n : ℕ) (y : M), M.intoQp y = p.val ^ n • x := by
  obtain ⟨⟨y, a⟩, h⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[p]) M.intoQp x
  change a.val • x = M.intoQp y at h
  rw [PadicInt.unitCoeff_spec (nonZeroDivisors.ne_zero a.prop),
    mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h
  exact ⟨_, ((↑(PadicInt.unitCoeff (nonZeroDivisors.ne_zero a.prop))⁻¹ : ℤ_[p])) • y, by
    rw [map_smul, ← h, ← mul_smul, Units.inv_mul, one_smul]⟩

lemma intoQp_ρ (σ : Γ) (x : M) :
    M.intoQp (M.ρ σ x) = M.ρ.baseChange ℚ_[p] σ (M.intoQp x) := rfl

lemma fixedQp_eq_zero [Module.IsTorsionFree ℤ_[p] M] [Subsingleton M.invariants]
    (x : ℚ_[p] ⊗[ℤ_[p]] M) (hx : ∀ σ, M.ρ.baseChange ℚ_[p] σ x = x) :
    x = 0 := by
  obtain ⟨n, y, hy⟩ := M.intoQp_surj x
  have hy0 : y = 0 := by
    have ha : y ∈ M.invariants := by
      intro σ
      apply M.intoQp_injective
      rw [intoQp_ρ, hy, map_nsmul, hx]
    exact congrArg Subtype.val (Subsingleton.elim (⟨y, ha⟩ : M.invariants) 0)
  rw [hy0, map_zero, ← Nat.cast_smul_eq_nsmul ℚ_[p]] at hy
  exact (smul_eq_zero.mp hy.symm).resolve_left (by exact_mod_cast pow_ne_zero n p.prop.ne_zero)

lemma rational_coboundary_iff [Module.IsTorsionFree ℤ_[p] M] (z : M.Z1) :
    (∃ t, ∀ σ, M.intoQp (z σ) = M.ρ.baseChange ℚ_[p] σ t - t) ↔
      ∃ n : ℕ, p.val ^ n • H1.mk z = 0 := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, y, hy⟩ := M.intoQp_surj t
    refine ⟨n, ?_⟩
    rw [← map_nsmul, H1.mk_eq_zero_iff]
    refine ⟨y, Z1.ext fun σ => M.intoQp_injective ?_⟩
    rw [coboundary_apply, Z1.nsmul_apply, map_sub, intoQp_ρ, hy,
      map_nsmul, map_nsmul, ht, smul_sub]
  · rintro ⟨n, h⟩
    rw [← map_nsmul, H1.mk_eq_zero_iff] at h
    obtain ⟨y, hy⟩ := h
    have hp : (↑(p.val ^ n) : ℚ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero n p.prop.ne_zero
    refine ⟨(↑(p.val ^ n) : ℚ_[p])⁻¹ • M.intoQp y, fun σ => ?_⟩
    rw [map_smul, ← intoQp_ρ, ← smul_sub, ← map_sub, ← coboundary_apply, hy,
      Z1.nsmul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ hp]

end CRep

namespace GS

variable {K L : Type} [Field K] [CharZero K] {p : Nat.Primes}
    {G : GS K} [G.FiniteType] [G.IsSmooth] [G.GeomConnected]

lemma IsKummer.coboundary_iff {x : G.pts K} {z : GalAbs K → G.Tp p} (h : G.IsKummer p x z) :
    (∃ t : G.Tp p, ∀ σ, z σ = G.ρT p σ t - t) ↔ G.kummer p x = 0 := by
  obtain ⟨c, hc, hx⟩ := (G.isKummer_iff ..).mp h
  rw [hx, CRep.H1.mk_eq_zero_iff]
  refine exists_congr fun t => ?_
  exact ⟨fun h => CRep.Z1.ext (fun σ => ((hc σ).trans (h σ)).symm),
    fun h σ => (hc σ).symm.trans (DFunLike.congr_fun h.symm σ)⟩

lemma IsKummer.rational_coboundary_iff {x : G.pts K} {z : GalAbs K → G.Tp p}
    (h : G.IsKummer p x z) :
    (∃ t : G.Vp p, ∀ σ, (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z σ = G.ρV p σ t - t) ↔
      ∃ n : ℕ, p.val ^ n • G.kummer p x = 0 := by
  obtain ⟨c, hc, hx⟩ := (G.isKummer_iff ..).mp h
  rw [hx, ← funext hc]
  exact (G.TpRep p).rational_coboundary_iff c

variable [Field L] [CharZero L] [Algebra K L]
    {i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L}
    {x : G.pts L} {z : GalAbs L → G.Tp p}

lemma IsKummerLoc.coboundary_iff (h : G.IsKummerLoc p i x z) :
    (∃ t : G.Tp p, ∀ σ, z σ = G.ρT p (GalAbs.restrict i σ) t - t) ↔
      G.kummerLoc p i x = 0 := by
  obtain ⟨c, hc, hx⟩ := (G.isKummerLoc_iff_cocycle ..).mp h
  rw [hx, CRep.H1.mk_eq_zero_iff]
  refine exists_congr fun t => ?_
  exact ⟨fun h => CRep.Z1.ext (fun σ => ((hc σ).trans (h σ)).symm),
    fun h σ => (hc σ).symm.trans (DFunLike.congr_fun h.symm σ)⟩

lemma IsKummerLoc.rational_coboundary_iff (h : G.IsKummerLoc p i x z) :
    (∃ t : G.Vp p, ∀ σ,
      (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] z σ = G.ρV p (GalAbs.restrict i σ) t - t) ↔
      ∃ n : ℕ, p.val ^ n • G.kummerLoc p i x = 0 := by
  obtain ⟨c, hc, hx⟩ := (G.isKummerLoc_iff_cocycle ..).mp h
  rw [hx, ← funext hc]
  exact CRep.rational_coboundary_iff _ c

end GS

/-! ## Torsion and Tate invariants -/

namespace GS
open CRep

variable {K : Type} [Field K] [CharZero K] (G : GS K) (p : Nat.Primes)

section
variable [G.LocallyFiniteType]

/-- Rational torsion is Galois invariants. -/
def torsGalInvEquiv (n : ℕ) :
    ntors (G.pts K) n ≃+ (G.torsGal n).invariants := by
  let f : ntors (G.pts K) n →+ G.torsGal n := ntors.map n G.galPoint
  refine AddEquiv.ofBijective (f.codRestrict (G.torsGal n).invariants
    (fun x σ => Subtype.ext (G.ρ_galPoint σ x))) ?_
  constructor
  · intro x y h
    exact Subtype.ext (G.galPoint_injective (congrArg (fun t => t.val.val) h))
  · intro y
    obtain ⟨x, hx⟩ := G.galPoint_surj y.val.val (fun σ => congrArg Subtype.val (y.2 σ))
    refine ⟨⟨x, ntors.mem_iff.mpr (G.galPoint_injective ?_)⟩, Subtype.ext (Subtype.ext hx)⟩
    rw [map_nsmul, map_zero, hx]
    exact ntors.mem_iff.mp y.val.property

lemma torsGalInvEquiv_val (n : ℕ) (x : ntors (G.pts K) n) :
    (G.torsGalInvEquiv n x).val.val = G.galPoint x := rfl

/-- Rational p-power torsion is Galois invariants. -/
def torsGalPInvEquiv (n : ℕ) :
    ntors (G.pts K) (p.val ^ n) ≃+ (G.torsGalP p n).invariants :=
  G.torsGalInvEquiv (p.val ^ n)

lemma torsGalPInvEquiv_val (n : ℕ) (x : ntors (G.pts K) (p.val ^ n)) :
    (G.torsGalPInvEquiv p n x).val.val = G.galPoint x := rfl

/-- Tate module of rational points as Galois invariants. -/
def tpInvEquiv :
    Tate p (G.pts K) ≃ₗ[ℤ_[p]] (G.TpRep p).invariants := by
  let f : Tate p (G.pts K) →ₗ[ℤ_[p]] G.TpRep p := Tate.map G.galPoint
  refine LinearEquiv.ofBijective (f.codRestrict (G.TpRep p).invariants
    (fun x σ => Tate.ext (fun n => G.ρ_galPoint σ (x n)))) ?_
  constructor
  · intro x y h
    exact Tate.map_injective _ G.galPoint_injective (congrArg Subtype.val h)
  · intro t
    choose x hx using fun n => G.galPoint_surj (t.val n)
      (fun σ => congrArg (fun y : G.Tp p => y n) (t.2 σ))
    refine ⟨Tate.mk x (G.galPoint_injective ?_) (fun n => G.galPoint_injective ?_),
      Subtype.ext (Tate.ext hx)⟩
    · rw [hx, map_zero G.galPoint]
      exact t.val.zero'
    · rw [map_nsmul, hx, hx]
      exact t.val.step' n

lemma tpInvEquiv_val (x : Tate p (G.pts K)) (n : ℕ) :
    (G.tpInvEquiv p x).val n = G.extend K (AlgebraicClosure K) (x n) := rfl

end

variable {L : Type} [Field L] [CharZero L] [Algebra K L]
    [G.FiniteType] [G.IsSmooth] (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Base-changed rational p-power torsion. -/
def locTorsInvEquiv (n : ℕ) :
    ntors (G.pts L) (p.val ^ n) ≃+
      ((G.torsGalP p n).res (GalAbs.restrict i)).invariants :=
  ((G.bc (algebraMap K L)).torsGalPInvEquiv p n).trans
    (invCongr (G.resCtorsP p n i)).symm.toAddEquiv

/-- Base-changed Tate module of rational points. -/
def locTpInvEquiv :
    Tate p (G.pts L) ≃ₗ[ℤ_[p]]
      ((G.TpRep p).res (GalAbs.restrict i)).invariants :=
  ((G.bc (algebraMap K L)).tpInvEquiv p).trans
    (invCongr (G.resTpRep p i)).symm

end GS

namespace Tate
variable {A : Type*} [AddCommGroup A] {p : Nat.Primes}

lemma eq_zero_of_mem_finite (x : Tate p A) (U : AddSubgroup A) [Finite U]
    (h : ∀ n, x n ∈ U) : x = 0 := by
  have hx : Nat.card U • x = 0 := Tate.ext fun n => by
    rw [nsmul_apply]
    let := Fintype.ofFinite U
    rw [Nat.card_eq_fintype_card]
    exact congrArg Subtype.val (card_nsmul_eq_zero (x := (⟨x n, h n⟩ : U)))
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at hx
  exact (smul_eq_zero.mp hx).resolve_left (by exact_mod_cast Nat.card_pos.ne')

lemma subsingleton_of_torsion_finite [Finite (AddCommGroup.torsion A)] :
    Subsingleton (Tate p A) := by
  refine ⟨fun x y => sub_eq_zero.mp
    (eq_zero_of_mem_finite _ (AddCommGroup.torsion A) fun n => ?_)⟩
  exact (AddCommGroup.mem_torsion _).mpr
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_, pow_pos p.prop.pos n, (x-y).pow_smul n⟩)

end Tate
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
