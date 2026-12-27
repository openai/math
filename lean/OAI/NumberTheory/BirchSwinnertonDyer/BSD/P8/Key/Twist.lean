module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Characters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import Mathlib.FieldTheory.Galois.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadGeom

/-!
# Twisting preserves full residual image

Commute a pair in GL₂ to produce minus one; at two also produce
a three-cycle. Commutators don't see twists or abelian extensions.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common BSD.P6.Three89 Function

namespace BSD.P8.Key

open scoped commutatorElement

section Elementary

variable {K : Type} [Field K] [CharZero K] (A : EC K) (p : Nat.Primes)

/-- Realize any pair of matrices; then realize their commutator by a commutator. -/
private lemma realize (surj : Surjective (A.ρₙ p))
    (f g : (ZMod p × ZMod p) ≃ₗ[ZMod p] (ZMod p × ZMod p)) :
    ∃ (σ τ : GalAbs K) (e : A.Short p ≃ₗ[ZMod p] (ZMod p × ZMod p)),
      ∀ x, e (A.ρₙ p ⁅σ, τ⁆ x) = ⁅f, g⁆ (e x) := by
  let e : A.Short p ≃ₗ[ZMod p] (ZMod p × ZMod p) :=
    .ofFinrankEq _ _ (by rw [A.finrank_short, A.dim_eq_one]; simp)
  obtain ⟨σ, hσ⟩ := surj (e.trans (f.trans e.symm))
  obtain ⟨τ, hτ⟩ := surj (e.trans (g.trans e.symm))
  refine ⟨σ, τ, e, fun x => ?_⟩
  rw [map_commutatorElement, hσ, hτ]
  simp [commutatorElement_def, LinearEquiv.mul_apply]

private lemma minus (surj : Surjective (A.ρₙ p)) :
    ∃ σ τ : GalAbs K, ∀ x, A.ρₙ p ⁅σ, τ⁆ x = -x := by
  obtain ⟨σ, τ, e, h⟩ := realize A p surj (.prodCongr (.neg _) (.refl _ _)) (.prodComm ..)
  refine ⟨σ, τ, fun x => e.injective ?_⟩
  rw [h, map_neg]
  rfl

private lemma fixedpointFree (surj : Surjective (A.ρₙ p)) :
    ∃ σ τ : GalAbs K, ∀ x, A.ρₙ p ⁅σ, τ⁆ x = x → x = 0 := by
  by_cases hp : p.val ≠ 2
  · obtain ⟨σ, τ, h⟩ := minus A p surj
    refine ⟨σ, τ, fun x hx => ?_⟩
    have ne : (2 : ZMod p) ≠ 0 := by simpa using ZMod.prime_ne_zero _ _ hp
    rw [h, neg_eq_iff_add_eq_zero] at hx
    exact (smul_eq_zero.mp ((two_smul (ZMod p) x).trans hx)).resolve_left ne
  · obtain ⟨σ, τ, e, h⟩ := realize A p surj
      (.prodComm ..) (.skewProd (.refl _ _) (.refl _ _) .id)
    refine ⟨σ, τ, fun x hx => e.injective ?_⟩
    have hy := h x
    rw [hx] at hy
    rw [map_zero]
    generalize e x = y at hy ⊢
    obtain ⟨a, b⟩ := y
    change (a, b) = (a + (b - a), b - a) at hy
    obtain ⟨ha, hb⟩ := Prod.mk.inj hy
    have hz : a = 0 := by simpa using hb.symm
    subst a
    have hz : b = 0 := by simpa using ha.symm
    rw [hz]; rfl

theorem eligible (surj : Surjective (A.ρₙ p)) (m : ℕ) [NeZero m] :
    ∃ σ, cycMod K m σ = 1 ∧ ∀ x, A.ρₙ p σ x = x → x = 0 := by
  obtain ⟨σ, τ, h⟩ := fixedpointFree A p surj
  refine ⟨_, ?_, h⟩
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (.all ..)

end Elementary

section Twist

variable {A T : EC ℚ} {d : ℕ} [NeZero d] {χ : DirichletCharacter ℤ d}

/-- Full residual image is invariant under twisting: the only sign ambiguity
already lies in the image via the commutator. -/
theorem surjective_twist (h : A.GeometricTwist T χ)
    (p : Nat.Primes) (surj : Surjective (A.ρₙ p)) : Surjective (T.ρₙ p) := by
  obtain ⟨j, h⟩ := h
  let i := EC.twistPoints j
  let e : A.Short p ≃ₗ[ZMod p] T.Short p :=
    .ofLinearMap ((ntors.map p i.toAddMonoidHom).toZModLinearMap _)
      ((ntors.map p i.symm.toAddMonoidHom).toZModLinearMap _)
      (LinearMap.ext fun _ => Subtype.ext (i.apply_symm_apply _))
      (LinearMap.ext fun _ => Subtype.ext (i.symm_apply_apply _))
  have he (σ) (x) : T.ρₙ p σ (e x) = χ.geo σ • e (A.ρₙ p σ x) :=
    Subtype.ext (h σ x.val)
  intro g
  obtain ⟨σ, hσ⟩ := surj (e.trans (g.trans e.symm))
  rcases EC.char_sign χ σ with plus | neg
  · refine ⟨σ, LinearEquiv.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    simp [he, plus, hσ]
  obtain ⟨s, t, hs⟩ := minus A p surj
  have ch : χ.geo ⁅s, t⁆ = 1 := by
    change (χ.geo.toHomUnits ⁅s, t⁆).val = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr (.all ..)]
    rfl
  refine ⟨⁅s, t⁆ * σ, LinearEquiv.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [he, map_mul, map_mul, LinearEquiv.mul_apply, ch, neg, hs, hσ]
  simp

theorem surjective_F1 (p : Nat.Primes) (surj : Surjective (E.ρₙ p)) :
    Surjective (F1.ρₙ p) := surjective_twist geometricTwist₁ p surj

end Twist

theorem torsionFree {K : Type} [Field K] [CharZero K]
    (A : EC K) (surj : ∀ p : Nat.Primes, Surjective (A.ρₙ p))
    (L : Type) [Field L] [Algebra K L] [IsAbelianGalois K L] :
    IsAddTorsionFree (A.pts L) := by
  let : Algebra L (AlgebraicClosure K) := (IsAlgClosed.lift (R := K)).toAlgebra
  let i := IsScalarTower.toAlgHom K L (AlgebraicClosure K)
  have h (p : Nat.Primes) (x : A.pts L) (hx : p.val • x = 0) : x = 0 := by
    let y : A.Short p := ⟨A.mapPts i x,
      show p.val • A.mapPts i x = 0 by rw [← map_nsmul, hx, map_zero]⟩
    obtain ⟨σ, τ, h⟩ := fixedpointFree A p (surj p)
    have res : ⁅σ, τ⁆.restrictNormal L = 1 := by
      change AlgEquiv.restrictNormalHom L ⁅σ, τ⁆ = _
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr (IsMulCommutative.is_comm.comm ..)
    have fix : ⁅σ, τ⁆.toAlgHom.comp i = i := AlgHom.ext fun z => by
      change ⁅σ, τ⁆ (algebraMap _ _ z) = _
      rw [← AlgEquiv.restrictNormal_commutes, res]
      rfl
    apply A.mapPts_injective i
    rw [map_zero]
    refine congrArg Subtype.val (h y (Subtype.ext ?_))
    rw [A.val_ρₙ, A.smul_pts]
    change A.mapPts _ (A.mapPts i x) = A.mapPts i x
    rw [A.mapPts_mapPts, fix]
  constructor
  intro n
  induction n using Nat.recOnMul with
  | zero => simp
  | one => intro _ x y; simp
  | prime p hp =>
    intro _ x y hx
    exact sub_eq_zero.mp (h ⟨p, hp⟩ _ (smul_sub _ _ _ |>.trans (sub_eq_zero.mpr hx)))
  | mul a b ha hb =>
    simp only [mul_ne_zero_iff, mul_smul]
    exact fun ne => (ha ne.1).comp (hb ne.2)

end BSD.P8.Key

end OAI.NumberTheory.BirchSwinnertonDyer
