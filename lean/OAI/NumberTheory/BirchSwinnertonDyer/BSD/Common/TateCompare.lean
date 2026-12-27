module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.IsIsogeny.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DegreeCompare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EndAlgebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFinite
public import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# Tate lattice bound and comparison of degrees

For an endomorphism isogeny, the index on the Tate lattice divides the
geometric kernel cardinality. Thus so does the determinant, p-adically.
Given a rational degree law for an AV, this proves agreement of
its characteristic polynomials with the Tate realization, using degree
comparison. Similarly with other realizations satisfying a norm bound.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common

section PadicIndex
/- As in the ℤ argument in Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient:
use Smith bases, here over ℤp. -/
open Submodule

variable {p : Nat.Primes}

lemma associated_card_padic {x : ℤ_[p]} (hx : x ≠ 0) :
    Associated x (Nat.card (ℤ_[p] ⧸ Ideal.span {x})) := by
  have h : Associated x ((↑p.val : ℤ_[p]) ^ x.valuation) :=
    Associated.symm ⟨PadicInt.unitCoeff hx, by rw [mul_comm, ← PadicInt.unitCoeff_spec hx]⟩
  rw [Ideal.span_singleton_eq_span_singleton.mpr h, ← PadicInt.ker_toZModPow,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv,
    Nat.card_zmod, Nat.cast_pow]
  exact h

lemma associated_det_card_padic {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Finite ℤ_[p] M] [Module.Free ℤ_[p] M]
    (f : Module.End ℤ_[p] M) (hf : Injective f) :
    Associated (LinearMap.det f) (Nat.card (M ⧸ LinearMap.range f)) := by
  let N := LinearMap.range f
  let e : M ≃ₗ[ℤ_[p]] N := .ofInjective f hf
  have h := e.finrank_eq.symm
  let b := Module.finBasis ℤ_[p] M
  let t := smithNormalFormTopBasis b h
  let s := smithNormalFormBotBasis b h
  have hs : N.subtype ∘ s = fun i => smithNormalFormCoeffs b h i • t i :=
    funext (smithNormalFormBotBasis_def b h)
  refine (LinearMap.associated_det_comp_equiv N.subtype e (t.equiv s (.refl _))).trans ?_
  rw [← Module.Basis.det_comp_basis, hs, AlternatingMap.map_smul_univ, t.det_self, smul_eq_mul,
    mul_one, Nat.card_congr (N.quotientEquivPiSpan b h).toEquiv, Nat.card_pi, Nat.cast_prod]
  exact Associated.prod _ _ _ fun _ _ => associated_card_padic (smithNormalFormCoeffs_ne_zero b h _)

end PadicIndex

namespace Tate

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p : Nat.Primes}

lemma card_quotient_dvd_card_ker
    (f : A →+ B) (hf : Injective (map (p := p) f))
    (g : Tate p B →ₗ[ℤ_[p]] Tate p A) {r : ℤ_[p]} (hr : r ≠ 0)
    (h : map f ∘ₗ g = r • LinearMap.id) :
    Nat.card (Tate p B ⧸ LinearMap.range (map f)) ∣ Nat.card f.ker := by
  let m := r.valuation
  let q : ℕ := p.val ^ m
  let u := PadicInt.unitCoeff hr
  let j : Tate p B →ₗ[ℤ_[p]] Tate p A := (↑(u⁻¹) : ℤ_[p]) • g
  have fj (x) : map f (j x) = q • x := by
    change map f ((↑(u⁻¹) : ℤ_[p]) • g x) = _
    rw [map_smul, ← LinearMap.comp_apply, h, LinearMap.smul_apply, LinearMap.id_apply,
      ← mul_smul, show (↑(u⁻¹) : ℤ_[p]) * r = q by
        rw [Units.inv_mul_eq_iff_eq_mul]; simp only [q,Nat.cast_pow]
        exact PadicInt.unitCoeff_spec hr, Nat.cast_smul_eq_nsmul]
  have jf (y) : j (map f y) = q • y := hf (by rw [fj,map_nsmul])
  let k : Tate p B →+ f.ker := {
    toFun x := ⟨j x m, by
      rw [AddMonoidHom.mem_ker, ← map_apply, fj, nsmul_apply]
      exact x.pow_smul m⟩
    map_zero' := by ext; simp
    map_add' _ _ := by ext; simp
  }

  have ji : Injective j := by
    have nq : (↑q : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ p.prop.ne_zero)
    intro x y e
    refine smul_right_injective _ nq ?_
    dsimp only
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← fj, e, fj]
  have hk : (LinearMap.range (map (p := p) f)).toAddSubgroup = k.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change (∃ y, map f y = x) ↔ j x m = 0
    rw [apply_eq_zero_iff]
    exact exists_congr fun y => by rw [← jf, ji.eq_iff]
  change Nat.card (Tate p B ⧸ (LinearMap.range (map f)).toAddSubgroup) ∣ _
  rw [hk, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange k).toEquiv]
  exact k.range.card_addSubgroup_dvd_card

end Tate

namespace GS.NatHom.IsIsogeny

variable {K : Type} [Field K] {G H : GS K} (p : Nat.Primes)

lemma card_quotient_dvd {f : G ⟶ H} (hf : f.IsIsogeny) :
    Nat.card (H.Tp p ⧸ LinearMap.range (f.onTp p)) ∣
      Nat.card (f.app (algebraMap K (AlgebraicClosure K))).ker := by
  have hi := hf.injective_onTp p
  obtain ⟨n,hn,g,-,e⟩ := hf
  refine Tate.card_quotient_dvd_card_ker _ hi (g.onTp p)
    (Nat.cast_ne_zero.mpr hn.ne') ?_
  change f.onTp p ∘ₗ _ = _
  rw [← onTp_comp, e, onTp_nsmul, onTp_id, Nat.cast_smul_eq_nsmul]

lemma norm_det_ge [G.IsSmooth] [G.FiniteType] [NeZero (p.val : K)]
    {f : G ⟶ G} (hf : f.IsIsogeny)
    {d : ℕ} (hd : Nat.card (f.app (algebraMap K (AlgebraicClosure K))).ker ∣ d) :
    ‖(d : ℚ_[p])‖ ≤ ‖LinearMap.det (f.onVp p)‖ := by
  obtain ⟨c,hc⟩ := (associated_det_card_padic _ (hf.injective_onTp p)).dvd.trans
    (Nat.cast_dvd_cast ((hf.card_quotient_dvd p).trans hd))
  rw [onVp, LinearMap.det_baseChange, ← map_natCast (algebraMap ℤ_[p] ℚ_[p]), hc,
    map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) c.norm_le_one

end GS.NatHom.IsIsogeny

namespace GS

open Polynomial Filter

variable {K : Type} [Field K] {A : GS K}

lemma isIsogeny_of_int {x y : End A} {m : ℤ} (hm : m ≠ 0)
    (h : x * y = m) (g : y * x = m) : x.IsIsogeny := by
  -- positive integer m²
  lift m*m to ℕ using mul_self_nonneg _ with n hn
  have e : (m : End A) * m = n := by rw [← Int.cast_mul, ← hn, Int.cast_natCast]
  refine ⟨n, by exact_mod_cast ((mul_self_pos.mpr hm).trans_eq hn.symm),
    y * (m : End A), ?_, ?_⟩
  · change y * m * x = n • (1 : End A)
    rw [mul_assoc, Int.cast_commute, ← mul_assoc, g, e, nsmul_one]
  · change x * (y * m) = n • (1 : End A)
    rw [← mul_assoc,h,e,nsmul_one]


lemma isIsogeny_sub_of_annihilator {x : End A} {P : ℤ[X]} (hx : aeval x P = 0)
    (m : ℤ) (hm : P.eval m ≠ 0) : ((m : End A) - x).IsIsogeny := by
  obtain ⟨Q,e⟩ : X - C m ∣ P - C (P.eval m) := dvd_iff_isRoot.mpr (by simp)
  have eq : (C m - X) * Q = C (P.eval m) - P := by rw [← neg_sub X, neg_mul, ← e]; ring
  have h := congrArg (aeval x) eq
  rw [mul_comm] at eq
  have g := congrArg (aeval x) eq
  simp only [map_mul,map_sub,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom,
    hx,sub_zero] at h g
  exact isIsogeny_of_int hm h g

lemma eventually_isIsogeny [A.IsAV] (x : End A) :
    ∀ᶠ m : ℤ in cofinite, ((m : End A) - x).IsIsogeny := by
  have : Module.Finite ℤ (End A) := A.hom_finite A
  obtain ⟨P,hP,h⟩ : IsIntegral ℤ x := .of_finite _ _
  have : ∀ᶠ m : ℤ in cofinite, m ∉ P.roots :=
    P.roots.finite_toSet.eventually_cofinite_notMem
  filter_upwards [this] with m hm
  exact isIsogeny_sub_of_annihilator h _ (mt (mem_roots hP.ne_zero).mpr hm)

/-- A rational degree law computing isogeny degrees. -/
structure AVDegree (A : GS K) extends DegreeLaw (End A) ℚ (2*A.dim) where
  deg_isogeny (x : End A) : x.IsIsogeny → deg x = Module.finrank K (ker x).Func
  dvd_isogeny (x : End A) : x.IsIsogeny →
    Nat.card (x.app (algebraMap K (AlgebraicClosure K))).ker ∣ Module.finrank K (ker x).Func

/-- A realization of End A satisfying a norm bound on isogenies. -/
structure IsRealization {p : Nat.Primes} {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (ρ : End A →+* Module.End ℚ_[p] V) : Prop where
  finrank : Module.finrank ℚ_[p] V = 2*A.dim
  norm_le (x : End A) : x.IsIsogeny →
    ‖(Module.finrank K (ker x).Func : ℚ_[p])‖ ≤ ‖LinearMap.det (ρ x)‖

variable [A.IsAV]

lemma AVDegree.isRealization_Vp (d : AVDegree A) (p : Nat.Primes) [NeZero (p.val : K)] :
    IsRealization (A := A) (onVpEnd p) :=
  ⟨finrank_Vp A p, fun x h => h.norm_det_ge p (d.dvd_isogeny x h)⟩


namespace IsRealization

variable (d : AVDegree A) {p : Nat.Primes} {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V] [Module.Finite ℚ_[p] V] {ρ : End A →+* Module.End ℚ_[p] V}
  (h : IsRealization ρ)

include h

private lemma bound (x : End A) :
    ∀ᶠ m : ℤ in cofinite,
      ‖(d.map (algebraMap ℚ ℚ_[p])).deg (m - x)‖ ≤
      ‖(DegreeLaw.det ρ h.finrank).deg (m - x)‖ := by
  filter_upwards [eventually_isIsogeny x] with m hm
  change ‖algebraMap ℚ ℚ_[p] (d.deg (m-x))‖ ≤ _
  rw [d.deg_isogeny _ hm, map_natCast]
  exact h.norm_le _ hm

lemma charpoly (x : End A) : (ρ x).charpoly = (d.poly x).map (algebraMap ℚ ℚ_[p]) :=
  (DegreeLaw.poly_eq _ _ (bound d h) x).symm

lemma det (x : End A) : LinearMap.det (ρ x) = algebraMap ℚ ℚ_[p] (d.deg x) :=
  (DegreeLaw.deg_eq _ _ (bound d h) x).symm

end IsRealization

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
