module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BasisChange
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian
import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodMapLimits

/-!
# Coefficient horizontality and quasi-unipotence
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.Coeff
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.Spec.Pairing Filter
open scoped Matrix.Norms.Operator

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {V : Coeff H n}

theorem Sound.isom (h : V.Sound) (s t : H.Mark) (e : H.loc s = H.loc t) :
    V.B.Isom ((V.shift s t e).val.map (algebraMap ℚ ℂ)) := by
  unfold Isom
  have st : H.eval s = H.eval t := congrArg Sol.toRingHom e
  rw [show ((V.shift s t e).val.map (algebraMap ℚ ℂ))ᴴ =
    ((V.shift s t e).val.map (algebraMap ℚ ℂ))ᵀ from Matrix.ext fun i j => by simp]
  apply (isUnit_transpose _ |>.mpr (V.P s).isUnit).mul_right_inj.mp
  apply (V.P s).mul_left_inj.mp
  rw [h.pol, st, ← h.pol t, h.P_eq s t e, Units.val_mul, transpose_mul]
  simp only [mul_assoc]
  rfl

theorem Good.horizontal (h : V.Good)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : E → H.Mark} {x : E} (hg : Glass g x) :
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (V.flag ∘ g) x := by
  constructor
  · intro p
    apply Eventually.of_forall
    intro z
    exact ((finrank_push (V.P (g z)).isUnit _ _).trans (finrank_push (V.P (g x)).isUnit _ _).symm).le
  · rintro p _ ⟨v,hv,rfl⟩
    let P (y) := (V.P (g y)).val
    have an : AnalyticAt ℂ P x := h.aux_fits.analyticAt hg
    refine ⟨mvEval v ∘ P, ⟨((mvEval v).analyticAt _).comp an, Eventually.of_forall
      (fun _ ↦ ⟨v,hv,rfl⟩)⟩,rfl,fun a => ?_⟩
    have e : fderiv ℂ P x a = P x * V.omega.map (hg.tangentAt rfl a) :=
      h.aux_fits.fderiv hg a
    erw [((mvEval v).hasFDerivAt.comp x an.differentiableAt.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply]
    erw [e]
    refine ⟨V.omega.map (hg.tangentAt rfl a) *ᵥ v, ?_, mulVec_mulVec ..⟩
    intro i hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    by_cases k : V.grade j < p
    · rw [hv j k,mul_zero]
    · dsimp only
      erw [map_apply,h.griff i j (by omega),map_zero,zero_mul]

variable {a : ℂ → H.Mark} {M : GL n ℂ}

lemma Good.vertical (h : V.Good) (m : Meridian V.toArithmeticSystem a M)
    (glass : ∀ᶠ z in high, Glass a z) :
    ∃ r, OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.IsPolarizedPeriodDisk V.B V.w M.val r (V.flag ∘ a) := by
  obtain ⟨r,-,hr⟩ := high_basis.eventually_iff.mp (m.period.and glass)
  refine ⟨r, ?_, ?_, fun _ _ ↦ h.anti _, ?_, fun _ hz ↦ h.horizontal (hr hz).2⟩
  · obtain ⟨_,e,eq⟩ := m.period.exists
    obtain ⟨Z,he⟩ := h.bettiIntegral _ _ e
    refine ⟨Z.val, ?_⟩
    rw [← eq, ← he]
    exact Matrix.ext fun _ _ => (IsScalarTower.algebraMap_apply ℤ ℚ ℂ _)
  · obtain ⟨_,e,eq⟩ := m.period.exists
    rw [← eq]
    exact h.sound.isom _ _ e
  · intro z hz
    obtain ⟨e,eq⟩ := (hr hz).1
    simp only [Function.comp_apply,flag]
    rw [h.P_eq _ _ e, eq, Units.val_mul, push_mul]

theorem Good.quasi (h : V.Good) (m : Meridian V.toArithmeticSystem a M)
    (glass : ∀ᶠ z in high, Glass a z) :
    OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.IsQuasiUnipotent M.val := by
  obtain ⟨_,v⟩ := h.vertical m glass
  exact v.quasiUnipotent
