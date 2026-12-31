module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrating incoming radiation data

CLK §N/NP, preparation of characteristic data: transport the news and
curvature aspects from zero at the early end. The resulting formulas
differentiated any number of times satisfy the weights needed on both
compactification ends.

Here we give the interface. The outputs for estimates are the angular
connection shift and mixed curvature prescription. They are measured
in scaled units at a point of the cylinder with scale `d ≍ 1 / (1 + |u|)`.
Under the boost, the scaled round-cylinder generator is `d⁻¹` times the
unscaled one, the transverse null is `d` times, and angular slots are
unchanged. We ask for bounded jets of the scaled frame variables that
occur.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

public section
noncomputable section

open Set News Cartan Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

@[expose] def earlyIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V 4 → F) (p : V 4) : F :=
  -∫ t in Ioi (0 : ℝ), f (p + Pi.single 0 t)

def dataS (f : News) : News :=
  earlyIntegral (fun p => (-2 : ℝ)⁻¹ • f p)

def dataC (f : News) : V 4 → ℝ :=
  earlyIntegral (cDot (dataS f))

def dataB (f : News) : V 4 → V 3 :=
  earlyIntegral (bDot (dataS f) (dataC f))

lemma dataS_eq (f : News) :
    dataS f = earlyIntegral (fun p => (-2 : ℝ)⁻¹ • f p) := by rfl

lemma dataC_eq (f : News) : dataC f = earlyIntegral (cDot (dataS f)) := by rfl

lemma dataB_eq (f : News) : dataB f = earlyIntegral (bDot (dataS f) (dataC f)) := by rfl

@[expose] def HasDecay (f : News) : Prop :=
  Smooth f ∧ ∀ k, ∃ c, Control k 3.9 f c

lemma HasDecay.of_four {f : News} (hf : Smooth f) (h : ∀ k, ∃ c, Control k 4 f c) :
    HasDecay f := by
  refine ⟨hf, fun k => ?_⟩
  obtain ⟨c, hc⟩ := h k
  refine ⟨c, fun l hl p hp => le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    (hc l hl p hp)⟩
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _))
    (add_le_add_left (by norm_num) _)

lemma HasDecay.of_schwartz {f : News} (h : Schwartz f) : HasDecay f :=
  ⟨h.toSmooth, fun k => h.rapid k _⟩

structure RoundSample (T : SkyFrame) (d : Hy ℝ) (p : Hy (V 4 → V 4)) (x : Hy (V 4)) : Prop where
  pos : Ev (0 < d)
  mem : Ev (p x ∈ cyl)
  size : d * (1 + |p x 0|) ≐ 1
  time : AllJetAt .base 1 (fun y => d * p y 0) x
  ang : AllJetAt .base 1 (fun y => sp (p y)) x
  ξ : AllJetAt .base 1 (fun y => boost d *ᵥ T.ξ (p y)) x
  L : AllJetAt .base 1 (fun y => boostI d (T.L (p y))) x
  E : ∀ i, AllJetAt .base 1 (fun y => boost d *ᵥ T.E i (p y)) x

structure InputEst (T : SkyFrame) (f : News) (d : Hy ℝ)
    (p : Hy (V 4 → V 4)) (x : Hy (V 4)) (s : Hy ℝ) : Prop where
  shift_est : ∀ i, AllJetAt .base s (fun y => boostAdj d (shift T (dataS f) (p y) i)) x
  lv : AllJetAt .base s (fun y => boostAdj d (goalLV T (dataS f) (dataC f) (p y))) x
  va : ∀ i, AllJetAt .base s (fun y =>
    d • boostAdj d (goalVA T (dataS f) (dataC f) (dataB f) (p y) i)) x

structure InputDiff (T : SkyFrame) (g : Hy News) (f : News) (d : Hy ℝ)
    (p : Hy (V 4 → V 4)) (x : Hy (V 4)) (s : Hy ℝ) : Prop where
  shift_est : ∀ i, AllJetAt .base s (fun y =>
    boostAdj d (shift T (dataS g) (p y) i) -
    boostAdj d (shift T (dataS f) (p y) i)) x
  lv : AllJetAt .base s (fun y =>
    boostAdj d (goalLV T (dataS g) (dataC g) (p y)) -
    boostAdj d (goalLV T (dataS f) (dataC f) (p y))) x
  va : ∀ i, AllJetAt .base s (fun y =>
    d • boostAdj d (goalVA T (dataS g) (dataC g) (dataB g) (p y) i) -
    d • boostAdj d (goalVA T (dataS f) (dataC f) (dataB f) (p y) i)) x

class IntegralAPI : Prop where
  integrate {f : News} (hf : HasDecay f) :
    Angular (dataS f) ∧ Primitive (dataS f) f ∧
    (∀ p ∈ cyl, AspectsAt (dataS f) (dataC f) (dataB f) p) ∧
    CoeffDecay (dataS f) (dataC f) (dataB f)

  cd_shift {T : SkyFrame} {σ : News} {p : V 4}
      (ht : SmoothAt T p) (hs : AngularAt σ p) :
    ContDiffAt ℝ ∞ (shift T σ) p

  cd_goal {T : SkyFrame} {σ : News} {c : V 4 → ℝ} {b : V 4 → V 3} {p : V 4}
      (ht : SmoothAt T p) (hs : AngularAt σ p) (ha : AspectsAt σ c b p) :
    ContDiffAt ℝ ∞ (goalLV T σ c) p ∧ ContDiffAt ℝ ∞ (goalVA T σ c b) p

  estimates {T : SkyFrame} {f : News} {d : Hy ℝ} {p : Hy (V 4 → V 4)} {x : Hy (V 4)} {r : ℝ}
      (hf : HasDecay f) (hs : RoundSample T d p x)
      (hr : d ≐ 1 ∨ r ≤ 1 ∨ (r ≤ 3.9 ∧ Ev (0 ≤ p x 0))) :
    InputEst T f d p x (d ^ r)

  rapid {T : SkyFrame} {f : News} {d : Hy ℝ} {p : Hy (V 4 → V 4)} {x : Hy (V 4)}
      (hf : Schwartz f) (hs : RoundSample T d p x)
      (ht : Ev (0 ≤ p x 0)) (r : ℝ) :
    InputEst T f d p x (d ^ r)

  difference {T : SkyFrame} {g : Hy News} {f : News} {ε d : Hy ℝ}
      {p : Hy (V 4 → V 4)} {x : Hy (V 4)} {r : ℝ}
      (hf : HasDecay f) (hg : Ev (Schwartz g))
      (hε : Ev (0 < ε)) (he : ε ≲ 1) (hclose : ∀ k : ℕ, Ev (Control k 3.9 (g - f) ε))
      (hs : RoundSample T d p x)
      (hr : d ≐ 1 ∨ r ≤ 1 ∨ (r ≤ 3.9 ∧ Ev (0 ≤ p x 0))) :
    InputDiff T g f d p x (ε * d ^ r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G
