module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Tongs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth.Fibre
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.IntegralBox
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Positivity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.PerIntegration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.SmoothTrace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Cut

/-!
## Test for calibrating grouped vertical axes against the positive orientation

Pick on the vertical torus a top-degree closed smooth form
with positive integral and everywhere nonnegative on positive frames.
The standard cube integral has the same weak sign after correction
by the triangular sign: the interleaved positive basis uses
$b_1,a_1,b_2,a_2,\ldots$ where the cube uses grouped $a$ then grouped $b$.
This suffices for sign calibration by smooth period and PD.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth

open BSD.Plate

open Esis Edge
open scoped ComplexOrder

private lemma ping {n : ℕ} {X : Type} [TopologicalSpace X]
    {M : Stage X} (o : M.Orientation) (x : X) (hd : ∀ y, M.dim y = n) :
    ∃ a, M.Test a ∧ M.Deg n a ∧ M.d a = 0 ∧ 0 < (o.integral a).re ∧
      ∀ y, o.Nonneg y (a y) := by
  obtain ⟨a, ha, hp⟩ := o.calibrate x
  obtain ⟨u, _, _, hu, hn, hb, hi⟩ :=
    o.exists_integral_weight ha hp.self_of_nhds.warm (U := {y | o.Pos y (a y)}) hp
  let b := u • a
  have hdeg : M.Deg n (M.topPart b) := by
    rw [M.deg_iff_forall]
    intro y
    rw [M.topPart_apply, hd]
    exact Blade.deg_part ..
  refine ⟨_, hb.topPart, hdeg, ?_, by rwa [o.integral_topPart], fun y => ?_⟩
  · exact (M.deg_iff.mp hdeg.d).symm.trans (M.part_eq_zero_of_lt (by simp [hd]) _)
  · have h : o.Nonneg y (b y) := by
      unfold b
      rw [Stage.weight_apply]
      by_cases e : u y = 0
      · rw [e, zero_smul]
        exact Axis.nonneg_zero _
      · have : o.Pos y (a y) := hu (subset_closure e)
        exact this.nonneg.real_smul (hn y).1
    refine h.congr ?_
    exact (congrFun (M.topPart_idem b) y).symm

variable {t : ℕ}

private def pipe (t : ℕ) : (Fin (t+t) → ℝ) →ₗ[ℝ] Flat t where
  toFun x i := coord Complex.I (fun k => x (slots t (k,i)))
  map_add' x y := funext fun i => map_add (coord Complex.I) (fun k => x (slots t (k,i))) (fun k => y (slots t (k,i)))
  map_smul' c x := funext fun i => map_smul (coord Complex.I) c (fun k => x (slots t (k,i)))

/-- Smooth extension of the cube. -/
noncomputable def whistle (t : ℕ) : (Fin (t+t) → ℝ) → Jar t :=
  bottle ∘ pipe t

lemma whistle_jar (z : Fin (t+t) → unitInterval) :
    whistle t (fun i => z i) = jarBox t z := by
  let r (i : Fin t) : Row ℝ := fun k => z (slots t (k,i))
  have e : pipe t (fun i => z i) = flatten (mkF r) := by
    funext i
    change coord Complex.I (r i) = coord Complex.I (row (mkF r) i)
    rw [row_mkF]
  change positions (flatten.symm (pipe t _)) = _
  rw [e, LinearEquiv.symm_apply_apply]
  funext i
  rw [positions_apply, row_mkF]
  rfl

private lemma smooth_bottle (t : ℕ) :
    (Room (Flat t)).Smooth (cellar t).toStage bottle :=
  fun x => (local_bottle x).choose_spec.smooth

lemma smooth_whistle (t : ℕ) :
    (Room _).Smooth (cellar t).toStage (whistle t) :=
  (Stage.smooth_linear (pipe t)).trans (smooth_bottle t)

/-- The cube frame maps to imaginary then real directions. -/
private lemma pipe_basis (t : ℕ) :
    (List.ofFn (Pi.basisFun ℝ (Fin (t+t)))).map (pipe t) =
    (List.ofFn (Pi.basisFun ℂ (Fin t))).map (Turn.std (Flat t)).i ++
      (List.ofFn (Pi.basisFun ℂ (Fin t))) := by
  rw [List.map_ofFn, List.ofFn_add, List.map_ofFn]
  refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_))
    (congrArg List.ofFn (funext fun i => ?_))
  · funext j
    change coord Complex.I (fun k => Pi.basisFun ℝ (Fin (t+t)) (Fin.castAdd t i)
      (slots t (k,j))) = Complex.I * Pi.basisFun ℂ (Fin t) i j
    simp [coord_apply, ← slots_zero, Pi.single_apply]
    split <;> simp
  · funext j
    change coord Complex.I (fun k => Pi.basisFun ℝ (Fin (t+t)) (Fin.natAdd t i)
      (slots t (k,j))) = Pi.basisFun ℂ (Fin t) i j
    rw [← slots_one]
    simp [coord_apply, Pi.single_apply]
    split <;> simp

/-- The triangular sign interlaces imaginary-real into positive order. -/
private lemma pipe_eval (t : ℕ) (a : Blade (Flat t)) :
    (-1:ℂ)^(t*(t+1)/2) *
      Blade.eval ((List.ofFn (Pi.basisFun ℝ (Fin (t+t)))).map (pipe t)) a =
    Blade.eval ((Turn.std (Flat t)).pairs (List.ofFn (Pi.basisFun ℂ (Fin t)))) a := by
  rw [pipe_basis]
  rw [Leaves.shuffle]
  simp [Complex.real_smul]

lemma whistle_test (t : ℕ) :
    ∃ a,
      (cellar t).Test a ∧
      (cellar t).Deg ((t+t:ℕ):ℤ) a ∧
      (cellar t).d a = 0 ∧
      0 < ((cellar t).integral a).re ∧
      0 ≤ ((-1:ℂ)^(t*(t+1)/2) *
        boxIntegral ((Room _).pull (cellar t).toStage (whistle t) a)).re := by
  obtain ⟨a, ha, hd, dc, hi, hn⟩ := ping (cellar t).orientation 0 cellar_dim
  refine ⟨a,ha,hd,dc,hi,?_⟩
  refine (Complex.nonneg_iff.mp ?_).1
  rw [whistle, Function.comp_def, ← (Stage.smooth_linear (pipe t)).pull_pull (smooth_bottle t),
    ← smul_eq_mul, ← boxIntegral_smul]
  unfold boxIntegral
  refine MeasureTheory.integral_nonneg (fun x => ?_)
  dsimp only
  rw [Pi.smul_apply, map_smul, smul_eq_mul, Stage.pull_apply,
    Stage.D_linear]
  erw [Blade.eval_pull, pipe_eval]
  refine ((Turn.pairs_frame_basis (Pi.basisFun ℂ (Fin t))).nonneg_iff _).mp ?_
  exact ((local_bottle (pipe t x)).choose_spec.preservesAt.nonneg_iff a).mp (hn _)

open Sing

/-- A sign witness for the integral orientation. -/
lemma whistle_witness (t : ℕ) :
    ∃ x : Betti (Jar t) ℂ, (Betti (Jar t) ℂ).Deg ((t+t:ℕ):ℤ) x ∧
      0 < ((cellar t).orientation.classic ℂ x).re ∧
      0 ≤ ((-1:ℂ)^(t*(t+1)/2) * bEval _ _ x (tock t)).re := by
  let M := (cellar t).toStage
  have ef : forgetCh M (sCube (smooth_whistle t)) = cube continuous_jarBox :=
    (forgetCh_sCube _).trans (cube_congr _ _ (fun z => whistle_jar z))
  have cycle : (SmCh M).Cycle (sCube (smooth_whistle t)) := by
    apply forgetCh_injective M
    rw [← DG.Hom.d_apply₀, map_zero, ef]
    exact jarRolled.cycle continuous_jarBox
  have et : tock t = (Ch _).cl _ ((forgetCh M).cycle cycle) := DG.cl_congr ef.symm
  obtain ⟨a, ha, hd, hc, hp, hn⟩ := whistle_test t
  have h : M.Holds a := ⟨ha.good, hc⟩
  refine ⟨_, M.period_deg h hd, ?_, ?_⟩
  · rw [(cellar t).orientation.classic_period cellar_dim h]
    exact hp
  · rw [et, M.period_cl h, M.bEval_per _ h.cycle _ cycle, integrateRaw_sCube]
    exact hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth
