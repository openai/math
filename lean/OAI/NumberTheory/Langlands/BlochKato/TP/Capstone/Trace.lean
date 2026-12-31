module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Setup
public import OAI.NumberTheory.Langlands.BlochKato.CentralRecord
import OAI.NumberTheory.Langlands.Newton
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.UOpsMatrix
import OAI.NumberTheory.Langlands.FRep.Unitary

/-!
# Sign check for Setup

In weight −1 the compact action in Setup has dual the calibrated
stationary parameter. In particular the choice of sign in the arithmetic
trace formula for a compact action is important. Recall Setup uses
*arithmetic* Frobenius; calibration uses *geometric* Frobenius. Take power
sums at the positive-time Frobenius slice and cancel real factors before
invoking the uniqueness in calibration.

This check applies assuming CentralRecord (to use in the valid canonical
setting). It does not need any saturation or analytic order conclusion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone

open Extensions

open TimeGroup _root_.Filter FRep GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {D : Type} [Fintype D] [DecidableEq D] {U : K → Matrix D D ℂ}

/-- Compact action read on the rational motion group. -/
def positiveMotion (lit : Lit U) : ZF K (.id ℚ) →* Matrix D D ℂ where
  toFun z := U z.2.1
  map_one' := lit.one
  map_mul' _ _ := lit.mul _ _

private lemma unitary (lit : Lit U) :
    (ofMatrix (positiveMotion lit)).UNITARY := by
  refine unitary_of_matrix (ofMatrixBasis _) ?_ ?_
  · rw [isContinuous_iff_matrix (ofMatrixBasis _)]
    change Continuous ((ofMatrix _).toMatrix (ofMatrixBasis _))
    rw [toMatrix_ofMatrixBasis]
    exact lit.continuous.comp (continuous_subtype_val.comp continuous_snd)
  · intro g
    change (ofMatrix _).toMatrix (ofMatrixBasis _) g⁻¹ =
      Matrix.conjTranspose ((ofMatrix _).toMatrix (ofMatrixBasis _) g)
    rw [toMatrix_ofMatrixBasis]
    exact lit.inv _

private lemma power_scale (v : FinPlace ℚ) (z : ZF K (.id ℚ)) (ht : z.1.toAdd = Real.log v.q)
    (j : ℕ) : scale (ZF.subtype K (.id ℚ) (z ^ j)) = (v.q : ℝ) ^ j := by
  change Real.exp (j • z.1.toAdd) = _
  rw [nsmul_eq_mul, Real.exp_nat_mul, ht, Real.exp_log]
  exact_mod_cast v.q_pos

variable [Stabilizers K]
    {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ} {V : FRep (QpBar p) (AbsGal ℚ)}
    {J : Type} [Fintype J] [DecidableEq J]
    {Y : K → Matrix (D × Fin 2) (D × Fin 2) ℝ}
    {PX : K → Matrix (D × J) (D × J) ℝ}
    {P : AbsGal ℚ → Matrix (D × J) (D × J) ℤ_[p]}
    {n : ℕ}
    {ins : Fin n → Matrix (D × J) (D × Fin 2) ℝ}
    {test : Fin n → Matrix (D × Fin 2) (D × J) ℝ}

private lemma sqrt_power {a : ℝ} (h : 0 ≤ a) (j : ℕ) :
    Real.sqrt (a ^ j) = Real.sqrt a ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg h _), ih, pow_succ]

private lemma roots (h : Setup ι V U Y PX P ins test) :
    ∀ᶠ v : FinPlace ℚ in cofinite, ∀ z ∈ frobs K (.id ℚ) v,
      ((ofMatrix (positiveMotion h.lit)).roots z).map ((Real.sqrt v.q : ℂ) * ·) =
        (V.roots v.aFrob).map ι := by
  filter_upwards [FinPlace.ratEquiv.injective.tendsto_cofinite.eventually h.trace] with v hv
  dsimp only at hv
  rw [FinPlace.ratEquiv.symm_apply_apply, FinPlace.ratEquiv_apply, ← v.q_rat] at hv
  rintro z ⟨ht, y, hy, hz⟩
  apply Multiset.eq_of_all_powerSum_eq
  intro j
  rw [Multiset.powerSum_map_mul, powerSum_roots, char_ofMatrix,
    Multiset.powerSum_map, powerSum_roots]
  have hm := hv y hy _ ((y.mem_DF _ _).mp (pow_mem hz j)) j (power_scale _ _ ht _)
  rw [power_scale _ _ ht, sqrt_power (by positivity), Complex.ofReal_pow] at hm
  exact hm

variable [PeriodRings] [HasLoc K]

/-- Dual orientation at the stationary parameter. -/
theorem Setup.sign (h : Setup ι V U Y PX P ins test) (cal : CentralRecord K)
    (g : V.Geometric) (wt : V.HasWeight ι (-1)) :
    (ofMatrix (positiveMotion h.lit)).dual.Iso (centralParam K (.id ℚ) ι V).rep := by
  apply ((cal _ ι V g wt).2.2 _).mpr
  refine ⟨(unitary _).dual, ?_⟩
  filter_upwards [roots h] with v hv
  intro z hz
  rw [roots_dual, v.gFrob_eq, roots_inv]
  let s : ℂ := Real.sqrt v.q
  have : s ≠ 0 := by
    have hv' : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hv').ne'
  have he := congrArg (Multiset.map (fun x => s * x⁻¹)) (hv z hz)
  change _ = Multiset.map (fun a => s * ι a) _
  change Multiset.map _ (Multiset.map (fun x => s * x) _) = _ at he
  simpa only [Multiset.map_map, Function.comp_def, map_inv₀,
    mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul] using he

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone
