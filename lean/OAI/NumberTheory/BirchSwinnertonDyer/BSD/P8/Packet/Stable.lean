module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GalDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HeightAPI
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Regulator under rank-stable base change
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet

open Common Module CategoryTheory

-- Quotients by torsion as in `MWBasis`.
attribute [local instance high] Submodule.Quotient.module Submodule.Quotient.instSMul

section Module

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
open Submodule

lemma isMWBasis_map (f : M →ₗ[ℤ] N)
    (hin : Function.Injective f)
    (hs : ∀ y, ∃ x, f x - y ∈ torsion ℤ N)
    {ι : Type} {P : ι → M} (hP : IsMWBasis P) : IsMWBasis (f ∘ P) := by
  have h (x) : x ∈ torsion ℤ M ↔ f x ∈ torsion ℤ N := by
    simp only [mem_torsion_iff, Submonoid.smul_def, ← map_smul,
      map_eq_zero_iff f hin]
  let u := (torsion ℤ M).mapQ (torsion ℤ N) f (fun x => (h x).mp)
  have hu : Function.Bijective u := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      rintro q
      obtain ⟨x,rfl⟩ := (torsion ℤ M).mkQ_surjective q
      simpa only [u, mkQ_apply, mapQ_apply, Submodule.Quotient.mk_eq_zero] using (h x).mpr
    · intro q
      obtain ⟨y,rfl⟩ := (torsion ℤ N).mkQ_surjective q
      obtain ⟨x,hx⟩ := hs y
      refine ⟨(torsion ℤ M).mkQ x, sub_eq_zero.mp ?_⟩
      change (torsion ℤ N).mkQ (f x) - _ = _
      rwa [← map_sub, mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨hP.basis.map (LinearEquiv.ofBijective u hu), fun i => ?_⟩
  rw [Basis.map_apply,hP.basis_apply]
  rfl

variable (G : Type) [Group G] [Fintype G] [DistribMulAction G N]

/-- Modulo torsion every point comes from below: the whole quotient lattice
is invariant and H¹ of the torsion is zero. Direct averaging proof,
using coprimality of the torsion count and the extension degree. -/
lemma points_mod_torsion [Module.Finite ℤ N]
    (f : M →ₗ[ℤ] N) (hin : Function.Injective f)
    (hr : finrank ℤ N = finrank ℤ M)
    (hfix : ∀ x (g : G), g • f x = f x)
    (hd : ∀ x, (∀ g : G, g • x = x) → ∃ y, f y = x)
    (hcop : (Fintype.card G).Coprime (Nat.card (torsion ℤ N)))
    (y : N) :
    ∃ x, f x - y ∈ torsion ℤ N := by
  have ht : IsTorsion ℤ (N ⧸ LinearMap.range f) := by
    apply Module.finrank_eq_zero_iff_isTorsion.mp
    have h := (LinearMap.range f).finrank_quotient_add_finrank
    rw [hr, ← (LinearEquiv.ofInjective f hin).finrank_eq] at h
    omega
  obtain ⟨k,hk⟩ := @ht ((LinearMap.range f).mkQ y)
  rw [Submonoid.smul_def, ← map_smul, mkQ_apply, Submodule.Quotient.mk_eq_zero] at hk
  obtain ⟨x',hx'⟩ := hk
  have hdiff (g : G) : g • y - y ∈ torsion ℤ N := by
    refine (mem_torsion_iff _).mpr ⟨k, ?_⟩
    rw [smul_sub, Submonoid.smul_def, smul_comm _ g, Submonoid.smul_def, ← hx', hfix, sub_self]
  let t := Nat.card (torsion ℤ N)
  obtain ⟨a,b,e⟩ := hcop.isCoprime
  let z := a • (∑ g : G, g • y) + b • t • y
  have hz (g : G) : g • z = z := by
    dsimp only [z]
    have h : t • (g • y - y) = 0 :=
      congrArg Subtype.val
        (card_nsmul_eq_zero' (x := (⟨_,hdiff g⟩ : torsion ℤ N)))
    rw [smul_sub, sub_eq_zero] at h
    rw [smul_add, smul_comm g a, smul_comm g b, smul_comm g t, h, Finset.smul_sum]
    simp_rw [← mul_smul]
    congr 2
    exact Equiv.sum_comp (Equiv.mulLeft g) (· • y)
  obtain ⟨x,hx⟩ := hd z hz
  refine ⟨x, ?_⟩
  have eq : a • Fintype.card G • y + b • t • y = y := by
    simpa only [add_smul, mul_smul, natCast_zsmul, one_smul] using congrArg (· • y) e
  rw [hx, ← eq]
  dsimp only [z]
  rw [add_sub_add_right_eq_sub, ← smul_sub, ← Finset.card_univ,
      ← Finset.sum_const, ← Finset.sum_sub_distrib]
  exact smul_mem _ _ (Submodule.sum_mem _ (fun g _ => hdiff g))

end Module

variable {K : Type} [Field K] (A : AV K)
    (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]

theorem stable_basis [NumberField K]
    (hr : (A.bc (algebraMap K L)).rank = A.rank)
    (hc : (finrank K L).Coprime (A.bc (algebraMap K L)).torsCount) :
    IsMWBasis (A.extend K L ∘ A.mwP) := by
  have : Module.Finite ℤ (A.pts L) := A.fg _
  apply isMWBasis_map (A.extend K L).toIntLinearMap (A.extend_injective K L) _
    A.isMWBasis_mwP
  exact points_mod_torsion Gal(L/K) _ (A.extend_injective K L) hr
    (fun x g => A.smul_extend g x) A.toGS.gal_descend
    (by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]; exact hc)

/-- When rank is unchanged and torsion upstairs has order prime to
the extension degree, the regulator grows just as would be predicted
from base change of Mordell-Weil bases. Stated for self-dual A. -/
theorem regulator_bc [NumberField K] [Places K] [Places L]
    (e : A.toGS ≅ A.dual.toGS)
    (hr : (A.bc (algebraMap K L)).rank = A.rank)
    (hc : (finrank K L).Coprime (A.bc (algebraMap K L)).torsCount) :
    (A.bc (algebraMap K L)).regulator =
      (finrank K L : ℝ)^A.rank * A.regulator := by
  let B := A.bc (algebraMap K L)
  let Q := GS.isoPt e (algebraMap K K) ∘ A.mwP
  let P' : Fin A.rank → B.pts L := A.extend K L ∘ A.mwP
  let Q₀ := GS.isoPt e (algebraMap K L) ∘ P'
  have hQ₀ : Q₀ = A.dual.extend K L ∘ Q := by
    ext i
    exact e.hom.naturality (g := algebraMap K L) (algebraMap K L) rfl (A.mwP i)
  let Q' := GS.isoPt (A.dualBC (algebraMap K L)) (algebraMap L L) ∘ Q₀
  have hmat : (Matrix.of fun i j => B.height (algebraMap L L) (P' i) (Q' j)) =
      (finrank K L : ℝ) • Matrix.of fun i j => A.height (algebraMap K K) (A.mwP i) (Q j) := by
    ext i j
    change B.height _ _ _ = (_ : ℝ) * _
    refine (A.height_bc _ _ (P' i) (Q₀ j)).trans ?_
    rw [hQ₀]
    exact (A.height_extend (M := L) (A.mwP i) (Q j)).trans (nsmul_eq_mul ..)
  have hQ : IsMWBasis Q := A.isMWBasis_mwP.map _
  have hP : IsMWBasis P' := stable_basis A L hr hc
  have hQ' : IsMWBasis Q' := (hP.map _).map _
  rw [A.regulator_eq A.isMWBasis_mwP hQ, B.regulator_eq hP hQ',
    hmat, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Packet
