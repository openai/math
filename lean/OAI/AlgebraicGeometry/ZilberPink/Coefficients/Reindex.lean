module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CleanSystem
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Constant
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames
import OAI.Analysis.GradedUnitaryMatrices

/-!
# Reindexing a weight-zero coefficient system
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace Coeff

open Groups FlagGeneration.CurveDetection

variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {H : Hall} (V : Coeff H m) (e : m ≃ n)

def reindexZero : Coeff H n where
  tr s t r := glReindex e (V.tr s t r)
  shift s t d := glReindex e (V.shift s t d)
  continuous_tr s t := (continuous_glReindex _).comp (V.continuous_tr s t)
  tr_trans s t u r w := by rw [V.tr_trans s t u, map_mul]
  tr_sail s t q := by rw [V.tr_sail, map_one]
  tr_dock s t d := by rw [V.tr_dock]; rfl
  w := 0
  grade _ := 0
  P s := glReindex e (V.P s)
  B := (plain H n).B
  c := V.c
  J := glReindex e V.J
  omega := reindex e e V.omega

private lemma zero_flag (U : Coeff H n) (h : U.grade = 0) (s : H.Mark) :
    U.flag s = OAI.NumberTheory.Transcendence.IteratedPeriods.standardFiltration 0 := by
  rw [flag, h]
  refine OAI.NumberTheory.Transcendence.IteratedPeriods.push_standardFiltration_of_shiftGE (U.P s).isUnit ?_
  intro i j
  simp

lemma reindexZero_good (h : V.Good) (q : V.B.Q = 1) : (V.reindexZero e).Good where
  P_eq s t d := by
    change glReindex e (V.P t) = _
    rw [h.P_eq s t d, map_mul]
    rfl
  anti s := by
    rw [zero_flag _ rfl, ← zero_flag (plain H n) rfl s]
    exact (plain_good H n).anti s
  sign := (plain_good H n).sign
  pol s := by
    change _ * (plain H n).B.Q * _ = _
    rw [plain_Q, mul_one]
    have p := h.pol s
    rw [q, mul_one] at p
    exact (map_mul (reindexAlgEquiv ℂ ℂ e) _ _).symm.trans (congrArg _ p)
  integral s t r := by
    obtain ⟨a,b⟩ := h.integral s t r
    exact ⟨glReindex e a, congrArg (glReindex e) b⟩
  bettiIntegral s t d := by
    obtain ⟨a,b⟩ := h.bettiIntegral s t d
    exact ⟨glReindex e a, congrArg (glReindex e) b⟩
  fits g i j := by
    change HasDerivAt _ ((reindexAlgEquiv ℂ ℂ e (V.P _).val *
      reindexAlgEquiv ℂ ℂ e (V.omega.map g.hit)) i j) _
    rw [← map_mul]
    exact h.fits g (e.symm i) (e.symm j)
  griff i j := by change (0:ℤ) < 0 - 1 → _; simp
  moderate := by
    intro X _ _ _ x c b g u
    obtain ⟨y,z⟩ := h.moderate x c b g u
    exact ⟨fun i j => y _ _, fun i j => z _ _⟩

lemma reindexZero_rich (h : Rich V.toArithmeticSystem) : Rich (V.reindexZero e).toArithmeticSystem := by
  let f := (reindexLinearEquiv ℂ ℂ e e).toLinearMap
  unfold Rich at *
  have g := congrArg (Submodule.map f) h
  have top : Submodule.map f ⊤ = ⊤ := by
    refine top_unique fun x _ => ?_
    obtain ⟨y,yx⟩ := (reindexLinearEquiv ℂ ℂ e e).surjective x
    exact ⟨y,Submodule.mem_top,yx⟩
  rw [Submodule.map_span, top] at g
  refine top_unique (g.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨_,⟨s,t,d,rfl⟩,rfl⟩
  exact ⟨s,t,d,rfl⟩

lemma reindexZero_meridian {a M} (h : Meridian (V.reindexZero e).toArithmeticSystem a M) :
    ∃ N, Meridian V.toArithmeticSystem a N ∧ M.val = reindexAlgEquiv ℂ ℂ e N.val := by
  obtain ⟨N,rfl⟩ := (glReindex e).surjective M
  refine ⟨_,⟨h.cont, h.period.mono fun z p => ?_⟩,rfl⟩
  obtain ⟨d,u⟩ := p
  exact ⟨d,(glReindex e).injective u⟩

end Coeff
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
