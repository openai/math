module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Root
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FaltingsShort
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualWeil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualDual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MorphismWeil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.WeilPerfect

/-!
# The Weil pairing in additive coordinates
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace Biext

variable {K : Type} [Field K] [CharZero K]
variable {A B C D : GS K}
variable (P : Biext A B) (n : ℕ) [NeZero n]

private theorem exists_eP :
    ∃ e : A.Short n →ₗ[ZMod n] B.Short n →ₗ[ZMod n] ZMod n, ∀ x y,
      micro K (e x y) = P.weil (algebraMap K (AlgebraicClosure K)) n x y := by
  choose f hf using fun (x : A.Short n) (y : B.Short n) =>
    exists_micro (P.weil_pow (ntors.smul_val x) (ntors.smul_val y))
  let g (x : A.Short n) : B.Short n →ₗ[ZMod n] ZMod n :=
    (AddMonoidHom.mk' (f x) fun y z => by
      apply micro_injective K
      rw [micro_add, hf, hf, hf]
      exact P.weil_add_right (ntors.smul_val x) (ntors.smul_val y) (ntors.smul_val z)
    ).toZModLinearMap n
  have hg (x z : A.Short n) : g (x + z) = g x + g z := LinearMap.ext fun y => by
    apply micro_injective K
    change micro K (f _ _) = micro K (f x y + f z y)
    rw [micro_add, hf, hf, hf]
    exact P.weil_add_left (ntors.smul_val x) (ntors.smul_val z) (ntors.smul_val y)
  exact ⟨(AddMonoidHom.mk' g hg).toZModLinearMap n, hf⟩

/-- Weil pairing, after identifying roots of unity via `micro`. -/
def eP : A.Short n →ₗ[ZMod n] B.Short n →ₗ[ZMod n] ZMod n :=
  (P.exists_eP n).choose

theorem micro_eP (x : A.Short n) (y : B.Short n) :
    micro K (P.eP n x y) = P.weil (algebraMap K (AlgebraicClosure K)) n x y :=
  (P.exists_eP n).choose_spec x y

theorem eP_galois (σ : GalAbs K) (x : A.Short n) (y : B.Short n) :
    P.eP n (A.ρₙ n σ x) (B.ρₙ n σ y) = (cycMod K n σ).val * P.eP n x y := by
  apply micro_injective K
  apply Units.ext
  rw [← galois_micro, micro_eP, micro_eP]
  exact congrArg Units.val (P.weil_map σ.toAlgHom.toRingHom σ.toAlgHom.comp_algebraMap
    (ntors.smul_val x) (ntors.smul_val y))

variable {P} in
theorem IsAdjoint.eP {Q : Biext C D} {f : A ⟶ C} {g : D ⟶ B}
    (h : P.IsAdjoint Q f g) (x : A.Short n) (y : D.Short n) :
    Q.eP n (f.short n x) y = P.eP n x (g.short n y) := by
  apply micro_injective K
  rw [micro_eP, micro_eP]
  exact h.weil (ntors.smul_val x) (ntors.smul_val y)

private theorem poincare_nondeg (A : AV K) :
    LinearMap.Nondegenerate (A.poincare.eP n) := by
  have hn : (n : AlgebraicClosure K) ≠ 0 := NeZero.ne _
  have he (x : A.Short n) (y : A.dual.Short n) (h : A.poincare.eP n x y = 0) :
      A.weil (algebraMap K (AlgebraicClosure K)) n x y = 1 :=
    (A.poincare.micro_eP ..).symm.trans (by rw [h, micro_zero])
  constructor
  · exact fun x hx => Subtype.ext (A.weil_nondeg_left hn (ntors.smul_val x)
      (fun y hy => he x ⟨y, hy⟩ (hx _)))
  · exact fun y hy => Subtype.ext (A.weil_nondeg_right hn (ntors.smul_val y)
      (fun x hx => he ⟨x, hx⟩ y (hy _)))

theorem Universal.eP_nondegenerate {A B : AV K} {P : Biext A.toGS B.toGS}
    (h : P.Universal) : LinearMap.Nondegenerate (P.eP n) := by
  let u : A.poincare.Universal := A.poincare_isDuality.1
  let F := GS.shortEquiv n (h.compare u)
  have e (x : A.Short n) (y : B.Short n) :
      P.eP n x y = A.poincare.eP n x (F y) := (h.compare_hom u).eP n x y
  constructor
  · intro x hx
    apply (poincare_nondeg n A).1 x
    intro y
    obtain ⟨y, rfl⟩ := F.surjective y
    rw [← e, hx]
  · intro y hy
    apply F.injective
    rw [map_zero]
    apply (poincare_nondeg n A).2
    intro x
    rw [← e, hy]

/-- Symmetric bundle gives alternating Weil pairing (even n included). -/
theorem eP_isAlt [A.IsAV] (P : Biext A A) (h : P.IsAdjoint P.flip (𝟙 A) (𝟙 A)) :
    LinearMap.IsAlt (P.eP n) := by
  intro x
  apply micro_injective K
  rw [micro_eP, micro_zero]
  exact P.weil_self h (ntors.smul_val x)

end Biext

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
