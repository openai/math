module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.RootMonodromy
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LoopLifts
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.SignTwist
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TateTwist

/-!
# Monodromy of a sign twist
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Coefficients Sign Filter _root_.Topology

variable {T H : Hall} {n : Type} [DecidableEq n] [Fintype n]

lemma loopMatrix_plus (V : Coeff T n) (x p) :
    loopMatrix V.plus.toArithmeticSystem x p = loopMatrix V.toArithmeticSystem x p := rfl

def spin (a : T.Aˣ) (x : T.Mark) (p : Path (T.loc x) (T.loc x)) : ℂ :=
  eps a (climb x p 1) x (T.dock (liftLoop_end x p))

lemma loopMatrix_twist (V : Coeff T n) (a : T.Aˣ) (x p) :
    loopMatrix (V.twist a).toArithmeticSystem x p = spin a x p • loopMatrix V.toArithmeticSystem x p := by
  rw [liftLoop_loopMatrix,liftLoop_loopMatrix,Coeff.twist_shift]
  ext i j
  rw [Matrix.smul_apply,Matrix.map_apply,Matrix.map_apply,Matrix.smul_apply]
  simp [spin,zsmul_eq_mul]

lemma FullVerticalSpan.twist {g : Hom T H} {V : Coeff T n} (h : FullVerticalSpan g V.toArithmeticSystem) (a : T.Aˣ) :
    FullVerticalSpan g (V.twist a).toArithmeticSystem := by
  intro x
  refine top_unique ((h x).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨p,k,rfl⟩
  have ne : spin a x p ≠ 0 := by
    unfold spin
    rcases eps_cases a (climb x p 1) x (T.dock (liftLoop_end x p)) with e|e <;> simp [e]
  apply (Submodule.smul_mem_iff _ ne).mp
  rw [← loopMatrix_twist]
  exact Submodule.subset_span ⟨p,k,rfl⟩

lemma spin_coil (a : T.Aˣ) {c : ℂ} {f : ℂ → ℂ}
    (hf : ContinuousAt f c) (ne : f c ≠ 0) (k : ℕ) :
    ∀ᶠ y in 𝓝[≠] c, ∀ (x : T.Mark) (p : Path (T.loc x) (T.loc x)),
      (∀ i, p i a.val = (tateExpression c y i - c)^k * f (tateExpression c y i)) →
      spin a x p = (-1)^k := by
  filter_upwards [coil_root hf ne k] with y h x p e
  have r := h (root a ∘ climb x p)
    ((continuous_root a).comp (climb x p).continuous) (fun i => by
      rw [Function.comp_apply,root_sq]
      change T.loc _ _ = _
      rw [liftLoop_loc]
      exact e i)
  rw [Function.comp_apply,Function.comp_apply,liftLoop_zero] at r
  apply mul_right_cancel₀ (root_ne a (climb x p 1))
  rw [spin, ← root_dock,r,← mul_assoc,← mul_pow]
  simp

lemma pull_loopMatrix_null (f : Pass T H) (V : ArithmeticSystem 2 H n) (x)
    (p : Path (T.loc x) (T.loc x))
    (h : (p.map f.pt.continuous).Homotopic (.refl _)) :
    loopMatrix (V.pull f) x p = 1 := by
  unfold loopMatrix
  rw [V.pull_betti f x x _ (.refl _) ?_,V.betti_refl,Units.val_one]
  · exact congrArg Units.val (map_one (GeneralLinearGroup.map (algebraMap ℚ ℂ)))
  · rw [← Path.Homotopic.Quotient.mk_map,Path.Homotopic.Quotient.eq.mpr h]
    change Path.Homotopic.Quotient.refl _ ≍ _
    rw [f.loc_lift x]
