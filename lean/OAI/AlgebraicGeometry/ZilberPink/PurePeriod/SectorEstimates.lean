module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.SectorMonodromy
public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.Slit

/-!
# Sector lifts, depth and radius
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate Analytic
open Matrix Set Filter Topology
open scoped Matrix.Norms.Operator

open Spec AG
namespace SNCModel
variable {s : PureDomain} {V : PeriodQuotient s} {C : SNCModel V} {I : Type} [Fintype I]
    {z : C.T → I → ℂ} {b : Finset I} {x : C.T}
variable [DecidableEq I]

namespace SectorMonodromy

def signs (b : Finset I) (σ : I → Bool) : Option I → Bool
  | some i => if i ∈ b then σ i else false
  | none => false

omit [Fintype I] in
lemma signs_extra (σ : I → Bool) {j} (hj : j ∉ some '' (b : Set I)) :
    signs b σ j = false := by cases j <;> simp_all [signs]

variable (g : C.SectorMonodromy z b x)

def log (σ : I → Bool) (y : C.T) (j : Option I) :=
  slitLog (signs b σ j) (g.q y j)

lemma exp_log : ∀ᶠ d in C.above x, ∀ σ, qexp (g.log σ (C.p d)) = g.q (C.p d) :=
  g.ne.mono fun _ h _ => funext fun j => exp_slitLog _ (h j)

lemma narrow_log (σ) (y) : narrow (g.log σ y) := fun _ => re_slitLog ..

lemma hol_log : ∀ᶠ y in 𝓝 x, ∀ σ, z y ∈ slitSector b σ → HolAt (g.log σ) y := by
  filter_upwards [g.slit,g.hol.eventually] with y h hol σ hy
  apply RegAt.pi
  intro j
  refine (holAt_of_analyticAt (analytic_slitLog _ ?_)).comp (hol.apply j)
  by_cases hj : j ∈ some '' (b : Set I)
  · obtain ⟨i,hi,rfl⟩ := hj
    rw [g.scale _ i hi, signs, ite_eq_left (show i ∈ b from hi), ← mul_div_assoc]
    exact slit_div g.pos (hy i hi)
  · have hs := signs_extra σ hj
    rw [hs,phase,one_mul]
    exact h _ hj

private lemma im_log : ∀ᶠ d in C.above x, ∀ σ, ∀ i ∈ b,
    -(2 * Real.pi * (g.log σ (C.p d) (some i)).im) =
      Real.log ‖z (C.p d) i‖ - Real.log ‖(g.r : ℂ)‖ := by
  filter_upwards [g.exp_log,g.sncChart.away_above] with d hd ha σ i hi
  rw [← log_qexp, hd, g.scale _ i hi, norm_div, Real.log_div
    (norm_ne_zero_iff.mpr (ha i hi)) (norm_ne_zero_iff.mpr g.r_ne)]

lemma soft_log (σ) :
    Soft (C.above x) (fun d => depth b (z (C.p d))) (fun d => g.log σ (C.p d)) := by
  apply Soft.pi
  intro j
  by_cases hj : j ∈ some '' (b : Set I)
  · obtain ⟨i,hi,rfl⟩ := hj
    have him : Soft (C.above x) (fun d => depth b (z (C.p d)))
        (fun d => (g.log σ (C.p d) (some i)).im) := by
      refine ((Soft.const (2 * Real.pi)⁻¹).mul
        (((soft_depth.mp Soft.self) i hi).sub (.const (Real.log ‖(g.r : ℂ)‖))).neg).congr
        (g.im_log.mono fun d hd => ?_)
      dsimp only
      rw [← hd σ i hi, neg_neg, inv_mul_cancel_left₀ (by positivity : 2 * Real.pi ≠ 0)]
    exact ((Soft.const 1).add him.norm).of_le (.of_forall fun d =>
      (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (g.narrow_log σ _ _) le_rfl))
  · have hs := signs_extra σ hj
    exact Soft.of_tendsto <| (analytic_slitLog (signs b σ j)
      (by rw [hs,phase,one_mul]; exact g.extra j hj)).continuousAt.tendsto.comp
      ((g.hol.apply j).continuousAt.tendsto.comp (C.tendsto_above _))

lemma lift : ∀ᶠ d in C.above x, ∀ σ,
    let w := g.log σ (C.p d)
    High 0 w ∧ C.p (g.t.f w) = C.p d ∧
      s.F (g.t.f w) = push (shift g.t.N w * g.u (C.p d)) (s.F s.o) := by
  filter_upwards [g.exp_log,(C.tendsto_above x).eventually g.valid] with d hd hv σ
  exact hv _ (hd σ)

lemma lift_radius (σ) :
    Soft (C.above x) (fun d => depth b (z (C.p d)))
      (fun d => s.radius (g.t.f (g.log σ (C.p d)))) := by
  obtain ⟨A,k,h⟩ := g.upper
  refine ((Soft.const A).mul (((Soft.const 2).add (g.soft_log σ).norm).pow k)).of_le ?_
  filter_upwards [g.exp_log,(C.tendsto_above x).eventually h] with d hd he
  rw [Real.norm_of_nonneg (s.radius_nonneg _)]
  exact he _ (hd σ) (g.narrow_log σ _)

include g in
lemma depth_radius :
    Soft (C.above x) s.radius (fun d => depth b (z (C.p d))) := by
  obtain ⟨D,h⟩ := g.lower
  apply soft_depth.mpr
  intro i hi
  let σ : I → Bool := fun _ => false
  have him : Soft (C.above x) s.radius (fun d => (g.log σ (C.p d) (some i)).im) := by
    refine ((Soft.const D).mul (Soft.self.pow 2)).of_le ?_
    filter_upwards [g.exp_log,g.lift,(C.tendsto_above x).eventually h] with d hd he hv
    obtain ⟨high,eq,-⟩ := he σ
    obtain ⟨a,ha,e⟩ := (C.fiber _ _).mp eq
    specialize hv _ (hd σ) i hi a ha
    rw [e] at hv
    rwa [Real.norm_of_nonneg (high (some i)).le]
  exact (((Soft.const (2 * Real.pi)).mul him).neg.add
    (.const (Real.log ‖(g.r : ℂ)‖))).congr
      (g.im_log.mono fun d hd => by dsimp only; rw [hd σ i hi, sub_add_cancel])

end SectorMonodromy
end SNCModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
