module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.MetricData
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Estimates

/-!
# HodgeEstimate arcs and samples
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker
open Transport HodgeMetric FlagGeneration.GrowthBounds
open PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

variable [Tangent.Current]

namespace HodgeEstimate

variable {n : Type} [DecidableEq n] [Fintype n] (X : HodgeEstimate n)
variable (y : X.B.D.Mark) (a : X.ι → ℂ)

def walk (s : ℂ) := leg X.B y a s

def travel (s : ℂ) : GL n ℂ :=
  (X.c.P y)⁻¹ * X.c.P (X.walk y a s)

def note (p : EmbeddingReturn X.B.D) (a : X.ι → ℂ) (s τ : ℂ) (m : ℤ) : Smooth n :=
  let z := X.walk p.y a s
  ⟨X.V.F (X.b.seat z τ), X.V.vine.pair, (X.shot p).move m⟩

variable [Rules]

lemma walk_zero : X.walk y a 0 = y := leg_zero _ _ _
lemma travel_zero : X.travel y a 0 = 1 := by simp [travel,walk_zero]

open FlagInterpolation

structure ArcBounds (u : ℝ) (s : ℂ) : Prop where
  straight : center X.B (X.walk y a s) = center X.B y + s • a
  cont : ContinuousAt (X.walk y a) s
  cost : both (X.c.P (X.walk y a s)) ≤ Real.exp (X.K * u)
  deriv : HasDerivAt (fun z => (X.travel y a z).val)
    ((X.travel y a s).val * X.form (X.walk y a s) a) s
  analytic : AnalyticAt ℂ (fun z => (X.travel y a z).val) s
  eq : (X.c.fiber (X.walk y a s)).F =
    push (X.c.P y).val (push ((X.travel y a s).val * X.frame (X.walk y a s)) (std X.e))

variable {X y a} {d : ℕ} {u : ℝ}

open Filter _root_.Topology

lemma Good.dance (h : X.Good d) (r : X.Ready y u) (ha : ‖a‖ ≤ Real.exp u)
    {s : ℂ} (hs : ‖s‖ < Real.exp (-(X.K * u))) : X.ArcBounds y a u s := by
  have nb := h.neighborhood r ha
  have n {z} (hz : ‖z‖ < Real.exp (-(X.K * u))) :
      ∀ᶠ t in 𝓝 (z : ℂ), ‖t‖ < Real.exp (-(X.K * u)) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz

  have d {z : ℂ} (hz : ‖z‖ < Real.exp (-(X.K * u))) :
      HasDerivAt (fun w => (X.travel y a w).val)
        ((X.travel y a z).val * X.form (X.walk y a z) a) z := by
    simp only [travel, Units.val_mul, Matrix.mul_assoc]
    open scoped Matrix.Norms.Operator in
    apply HasDerivAt.const_mul
    exact (X.c.leg_diff y a z (nb _ hz).2.1
      ((n hz).mono (fun _ t => (nb _ t).1)))
  obtain ⟨st,c,-,unit,-,cost,-⟩ := nb _ hs
  refine ⟨st,c,cost,d hs,?_,?_⟩
  · exact DifferentiableOn.analyticAt
      (fun _ hz => (d hz).differentiableAt.differentiableWithinAt) (n hs)
  · rw [X.c.F, walk, h.adapts _ unit]
    simp [← push_mul, travel, ← Matrix.mul_assoc,walk, frame,faceVal]

omit [Rules] in
lemma Good.note (h : X.Good d) {p : EmbeddingReturn X.B.D} (r : X.Ready p.y u) (ha : ‖a‖ ≤ Real.exp u)
    {s : ℂ} (hs : ‖s‖ < Real.exp (-(X.K * u)))
    {t τ} (ht : X.K * u ≤ t) (hq : ‖Puiseux.q τ‖ = Real.exp (-t)) (hz : |τ.re| ≤ 1) (m : ℤ) :
    let N := X.note p a s τ m
    (∀ a₀, p.φ ∘ a₀ = a → X.V.vine.Hit (X.b.arc p.x a₀) p.φ s (τ + m) N) ∧
    (∀ e (S : GL n ℂ), OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame N.B N.F e S.val →
      both ((GeneralLinearGroup.map (algebraMap ℝ ℂ) (gauge X.b X.V p.y t))⁻¹ * S) ≤ X.K) ∧
    ∃ g : GL n ℂ, ‖g.val - 1‖ ≤ Real.exp (-t/2) ∧
      N.F = push g.val (push ((X.shot p).spin τ).val (X.c.fiber (X.walk p.y a s)).F) := by
  obtain ⟨launch,⟨g,c,e⟩,cost⟩ := (h.neighborhood r ha _ hs).2.2.2.2.2.2 t τ ht hq hz
  refine ⟨?_,cost,g,c,?_⟩
  · intro a₀ e
    dsimp only [HodgeEstimate.note]
    rw [(X.shot p).move_turn _ X.c.exp]
    exact launch _ _ _ p.via e m
  · rw [← push_mul,(X.shot p).spin_exp]; exact e

end HodgeEstimate
end OAI.AlgebraicGeometry.ZilberPink.Availability
