module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RationalLie
public import OAI.NumberTheory.Transcendence.Exponential.Flow.GradeComplex
public import Mathlib.Analysis.SpecialFunctions.Exponential
import OAI.Analysis.AnalyticFiber
import OAI.Analysis.Nash.DifferentialRank

/-!
# Exponential chart

Uses the OAI.NumberTheory.Transcendence.Exponential.Flow chart theorem; inverse adapts
OAI.NumberTheory.Transcendence.IteratedPeriods.Implicit.GroupChart inv_id/log_exists.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set Filter Topology NormedSpace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped Matrix.Norms.Operator

namespace QGrp

variable (G : QGrp)

lemma embedding_mat : IsEmbedding G.mat :=
  Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal

lemma continuous_mat : Continuous G.mat := G.embedding_mat.continuous

lemma inj_mat : Function.Injective G.mat := G.embedding_mat.injective

def ex (X : G.lie) : G := ⟨cexp X.val, cexp_mem G.closed X.property⟩

lemma mat_ex (X) : G.mat (G.ex X) = exp X.val := rfl

@[simp] lemma ex_zero : G.ex 0 = 1 := G.inj_mat exp_zero

lemma ex_add (X Y : G.lie) (h : Commute X.val Y.val) :
    G.ex (X+Y) = G.ex X * G.ex Y :=
  G.inj_mat (Matrix.exp_add_of_commute _ _ h)

lemma ex_neg (X) : G.ex (-X) = (G.ex X)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ex_add, neg_add_cancel, ex_zero]
  exact (Commute.refl _).neg_left

lemma ex_add_scalar (X) (s t : ℂ) :
    G.ex ((s + t) • X) = G.ex (s • X) * G.ex (t • X) := by
  rw [add_smul, ex_add]
  exact ((Commute.refl X.val).smul_left s).smul_right t

lemma ex_nsmul (X) (n : ℕ) : G.ex (n • X) = G.ex X ^ n :=
  G.inj_mat (Matrix.exp_nsmul _ _)

lemma ex_ad (g : G) (X) : G.ex (G.ad g X) = g * G.ex X * g⁻¹ := by
  apply G.inj_mat
  rw [mat_ex, ad, adjointRep_apply, coe_lieConj]
  exact Matrix.exp_units_conj g.val X.val

lemma cc_ex (X) : G.gal cc (G.ex X) = G.ex (G.lieCc X) :=
  G.inj_mat (NormedSpace.map_exp (Complex.conjAe.toAlgHom.mapMatrix)
    (LinearMap.continuous_of_finiteDimensional (Complex.conjAe.toAlgHom.mapMatrix).toLinearMap)
    X.val)

abbrev incL : G.lie →L[ℂ] G.Mat := G.lie.toSubmodule.subtypeL

lemma analytic_ex (X) : AnalyticAt ℂ (G.mat ∘ G.ex) X :=
  (exp_analytic _).comp (G.incL.analyticAt X)

lemma continuous_ex : Continuous G.ex :=
  G.embedding_mat.isInducing.continuous_iff.mpr
    (continuous_iff_continuousAt.mpr (fun X => (G.analytic_ex X).continuousAt))

lemma tendsto_ex : Tendsto G.ex (𝓝 0) (𝓝 1) := G.ex_zero ▸ G.continuous_ex.tendsto 0

lemma deriv_ex : HasFDerivAt (G.mat ∘ G.ex) G.incL 0 := by
  have h : HasFDerivAt exp (ContinuousLinearMap.id ℂ _) (G.incL 0) :=
    hasStrictFDerivAt_exp_zero.hasFDerivAt
  exact h.comp _ G.incL.hasFDerivAt

private theorem exists_log :
    ∃ L : G.Mat → G.lie, AnalyticAt ℂ L 1 ∧
      (∀ᶠ X in 𝓝 0, L (G.mat (G.ex X)) = X) ∧
      ∀ᶠ g in 𝓝 1, G.ex (L (G.mat g)) = g := by
  obtain ⟨L, a, l, r⟩ := OAI.Analysis.exists_analytic_localInverse
    (exp_analytic (0 : G.Mat)) (by
      rw [hasStrictFDerivAt_exp_zero.hasFDerivAt.fderiv]
      exact Function.bijective_id)
  have e := l.self_of_nhds
  rw [exp_zero] at a r e
  obtain ⟨P,hP⟩ := LinearMap.exists_extend
    (LinearMap.id : G.lie.toSubmodule →ₗ[ℂ] G.lie)
  have hp (X : G.lie) : P X.val = X := DFunLike.congr_fun hP X
  refine ⟨P ∘ L, (P.toContinuousLinearMap.analyticAt _).comp a, ?_, ?_⟩
  · have t : Tendsto (fun X : G.lie => X.val) (𝓝 0) (𝓝 0) :=
      continuous_subtype_val.tendsto _
    filter_upwards [t.eventually l] with X h
    exact (congrArg P h).trans (hp X)
  have tl : Tendsto L (𝓝 1) (𝓝 0) := e ▸ a.continuousAt.tendsto
  have t : Tendsto G.mat (𝓝 1) (𝓝 1) := G.continuous_mat.tendsto _
  filter_upwards [t.eventually r, t.eventually (tl.eventually (cexp_local G.closed))] with g h h'
  have he : cexp (L (G.mat g)) = g.val := Units.ext h
  let X : G.lie := ⟨_,h' (he.symm ▸ g.property)⟩
  change G.ex (P X.val) = _
  rw [hp]
  exact G.inj_mat h

@[no_expose] def lnM : G.Mat → G.lie := G.exists_log.choose
def ln (g : G) := G.lnM (G.mat g)

lemma analytic_lnM : AnalyticAt ℂ G.lnM 1 := G.exists_log.choose_spec.1

lemma ln_ex : ∀ᶠ X in 𝓝 0, G.ln (G.ex X) = X := G.exists_log.choose_spec.2.1

lemma ex_ln : ∀ᶠ g in 𝓝 1, G.ex (G.ln g) = g := G.exists_log.choose_spec.2.2

@[simp] lemma ln_one : G.ln 1 = 0 := by simpa using G.ln_ex.self_of_nhds

lemma tendsto_ln : Tendsto G.ln (𝓝 1) (𝓝 0) := by
  rw [← G.ln_one]
  exact G.analytic_lnM.continuousAt.tendsto.comp (G.continuous_mat.tendsto _)

lemma nhds_one : 𝓝 (1 : G) = (𝓝 0).map G.ex :=
  le_antisymm (fun s h => by
    filter_upwards [G.ex_ln, G.tendsto_ln.eventually (show ∀ᶠ X in 𝓝 0, G.ex X ∈ s from h)]
    exact fun g e hg => e ▸ hg) G.tendsto_ex

lemma eventually_one (p : G → Prop) :
    (∀ᶠ g in 𝓝 1, p g) ↔ ∀ᶠ X in 𝓝 0, p (G.ex X) := by
  rw [nhds_one, eventually_map]
