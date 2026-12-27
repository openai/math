module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Ambient.Tune
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Coda
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Edge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS

open _root_.CategoryTheory CategoryTheory

namespace Ambient
open P4 Pool Log Module AV P5.Lie.Grade Playback
open scoped _root_.Matrix

variable {K : Type} [Field K] [NumberField K]
  {C : Context} (P : Pool C) (j : K →ₐ[ℚ] AlgebraicClosure ℚ)

section
variable (Y : GS ℚ) [Y.IsSplitSemiAV]

/-- Betti coordinates wrt chosen coefficient basis. -/
abbrev beatVec : betti.space (Y.bc (algebraMap ℚ ℂ)) ≃ₗ[ℂ] (Y.cof.ι → ℂ) :=
  (beat Y).equivFun

lemma beat_period (x) :
    Y.per (beatVec Y x) = betti.period _ x := by
  have h := congrArg (betti.period _) ((beat Y).sum_repr x)
  rw [← h]
  simp only [map_sum, map_smul, period_beat]
  exact Y.emptyMotive.per_apply _

lemma beat_onto : Function.Surjective (betti.period (Y.bc (algebraMap ℚ ℂ))) := by
  intro v
  obtain ⟨x, hx⟩ := Y.per_surjective v
  obtain ⟨y, rfl⟩ := (beatVec Y).surjective x
  exact ⟨y, (beat_period Y y).symm.trans hx⟩

lemma beam_test (σ : K →ₐ[ℚ] ℂ) (x) (l : Dual ℂ (Y.cof.ι → ℂ)) :
    (beam P j Y σ).col x ≫ P.cRow Y.primary (fun i => l (Pi.single i 1)) =
      (prism P j σ).scalar (l (beatVec Y x)) := by
  refine Inlet.from_basis (F := (beam P j Y σ).comp _)
    (G := Inlet.covector _ (l.comp (beatVec Y).toLinearMap)) (beat Y) ?_ x
  intro i
  change (beam P j Y σ).col _ ≫ P.cRow _ _ =
    (prism P j σ).scalar (l ((beat Y).equivFun _))
  have h : (beat Y).equivFun (beat Y i) = Pi.single i 1 := by
    ext n; simp [Pi.single_apply, eq_comm]
  rw [beam_beat, Category.assoc, psiInv_cRow, h]
  exact (prism_theta P j σ 1 _ (l (Pi.single i 1)) (fun _ _ => rfl)).trans (by rw [one_mul])
end

open scoped TensorProduct

/-- Chern pairing with Tate value via dlog. Orient the product of loops
with the dual loop first, then the loop on the original abelian variety,
and take exp(2πit) to have positive winding. -/
def chernPair (A : AV ℂ) :
    (ℂ ⊗[ℤ] A.dual.toGS.betti) →ₗ[ℂ] (ℂ ⊗[ℤ] A.toGS.betti) →ₗ[ℂ] ℂ :=
  (2 * Real.pi * Complex.I) •
    LinearMap.liftBaseChange ℂ
      ((((LinearMap.liftBaseChangeEquiv ℂ).toLinearMap.restrictScalars ℤ).comp
        ((Algebra.linearMap ℤ ℂ).compRight ℤ)).comp A.poincare.betti.flip)

lemma chern_tmul (A : AV ℂ) (r s y x) :
    chernPair A (r ⊗ₜ[ℤ] y) (s ⊗ₜ[ℤ] x) =
      2 * Real.pi * Complex.I * (r * (s * A.poincare.betti x y)) := rfl

lemma chern_adj {A B : AV ℂ} (f : A.Hom B) (y x) :
    chernPair B y (f.onBetti.baseChange ℂ x) =
      chernPair A ((dualHom f).onBetti.baseChange ℂ y) x := by
  induction y with
  | add y z hy hz =>
    rw [map_add, LinearMap.add_apply, hy, hz, map_add, map_add, LinearMap.add_apply]
  | tmul =>
    induction x with
    | add x z hx hz => rw [map_add, map_add, hx, hz, map_add]
    | tmul => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, chern_tmul, chern_tmul, betti_dual]

def roofBetti : Roof betti where
  pair := chernPair
  adj := chern_adj

private lemma roof_single (A : AV ℚ) (y : A.dual.betti) (x : A.betti) :
    roofBetti.over A (algebraMap ℚ ℂ) ((1 : ℂ) ⊗ₜ[ℤ] y) (1 ⊗ₜ[ℤ] x) =
      2 * Real.pi * Complex.I *
        (A.bc (algebraMap ℚ ℂ)).poincare.betti x ((A.dualBC _).hom.onBetti y) :=
  (chern_tmul (A.bc (algebraMap ℚ ℂ)) 1 1 ((A.dualBC _).hom.onBetti y) x).trans (by simp)

private lemma chime_single (A : AV ℚ) (i j) :
    chime A (Pi.single i 1) (Pi.single j 1) =
      2 * Real.pi * Complex.I * (cord A).matrix () (i, j) := by
  have h : (fun k : A.dual.cof.ι × A.cof.ι =>
      (Pi.single i 1 : _ → ℂ) k.1 * (Pi.single j 1 : _ → ℂ) k.2) = Pi.single (i, j) 1 := by
    funext ⟨u, v⟩
    by_cases u = i <;> simp [*, Pi.single_apply]
  erw [chime_eq, h, Matrix.mulVec_single_one]; rfl

private lemma beat_basis (A : AV ℚ) (i) :
    beatVec A.toGS (beat A.toGS i) = Pi.single i 1 := by
  ext n
  erw [beatVec, Module.Basis.equivFun_self]
  simp [Pi.single_apply, eq_comm]

private lemma beat_atom (A : AV ℚ) (i) :
    beat A.toGS i = (1 : ℂ) ⊗ₜ[ℤ] A.toBetti (Pi.single i 1) := by
  rw [toBetti_single, one_smul]
  exact Algebra.TensorProduct.basis_apply ..

lemma roof_chime (A : AV ℚ) :
    roofBetti.over A (algebraMap ℚ ℂ) =
      (chime A).compl₁₂ (beatVec _).toLinearMap (beatVec _).toLinearMap := by
  refine (beat _).ext fun i => (beat _).ext fun j => ?_
  rw [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    beat_basis, beat_basis, chime_single, beat_atom, beat_atom, roof_single, cord_bc]

lemma tune_betti (A : AV ℚ) : (complex P j).Tune A roofBetti where
  onto := beat_onto _
  basic σ v y hy X := by
    rw [roof_chime]
    change _ ≫ ((P.treble A).row _).toReal = _
    rw [(P.reading_treble A).betti v _ ((beat_period _ y).trans hy), ← Category.assoc]
    erw [X.inc]
    exact beam_test ..

end Ambient
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS
