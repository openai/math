module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System

/-!
# Tests on a realized metric

The strategy for producing a long path of periodic vacua (cf. PRS Part I)
will be to follow macroscopic gas data, allowing arbitrary subdivision into
small steps and adjusting auxiliary parameters as often as needed.

Here we specify the goal at one station of this construction. There is
a *fixed* (high) regularity requirement; in particular we speak of “raw”
solutions, deferring any upgrades of differentiability along the path.
There is also an *adjustable* accuracy requirement, formulated using the
same family of local metric tests as in statistical realization. We ask
as well for a linearized solvability property at the station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Render Geometry
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

structure BaseRaw (k p : ℕ) (h : Tensor) : Prop where
  good : Cyl.Good h
  vac : Vac 2 h
  echo : Echo p h
  mem : (cdGauge k).mem h
  intrinsic : ∀ q, 0 < q → p ∣ q → Intrinsic 2 q h

def Audition (m : ℕ) (M : ℝ) (g h : Tensor) : Prop :=
  ∃ s : Kernel.Scale, s.Good m ∧ M < s.K ∧ s.reach < 1/(100*M) ∧
    ∀ r : ℝ, 0 < r → ∀ z, rad z ∈ Set.Icc M⁻¹ M →
      Kernel.Test s (met g ∘ (r • ·)) (met h ∘ (r • ·)) z

structure Goal (k m p : ℕ) (M : ℝ) (g h : Tensor) : Prop where
  base : BaseRaw k p h
  audition : Audition m M g h

variable {k m k' m' p p' : ℕ} {g h : Tensor} {M M' : ℝ}

theorem BaseRaw.cd (H : BaseRaw k p h) : IsCd k h :=
  let ⟨_, hr⟩ := H.mem
  hr.isCd

theorem BaseRaw.of_le (H : BaseRaw k p h) (hk : k' ≤ k) : BaseRaw k' p h :=
  { H with mem := (cdGauge_drop hk).mem H.mem }

theorem BaseRaw.of_dvd (H : BaseRaw k p h) (hp : p ∣ p') : BaseRaw k p' h :=
  { H with
    echo := H.echo.of_dvd hp
    intrinsic := fun q hq hdiv => H.intrinsic q hq (hp.trans hdiv) }

theorem Audition.of_le (H : Audition m M g h) (hm : m' ≤ m) : Audition m' M g h :=
  let ⟨s, hs, rest⟩ := H
  ⟨s, hs.mono hm, rest⟩

theorem Audition.mono (H : Audition m M g h) (hM : 0 < M') (hle : M' ≤ M) :
    Audition m M' g h := by
  obtain ⟨s, gs, hs, hr, ht⟩ := H
  refine ⟨s, gs, hle.trans_lt hs, hr.trans_le ?_, fun r hr z hz =>
    ht r hr z ⟨(inv_anti₀ hM hle).trans hz.1, hz.2.trans hle⟩⟩
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hle (by norm_num))

theorem Goal.of_le (H : Goal k m p M g h) (hk : k' ≤ k) (hm : m' ≤ m) :
    Goal k' m' p M g h :=
  ⟨H.base.of_le hk, H.audition.of_le hm⟩

theorem Goal.of_dvd (H : Goal k m p M g h) (hp : p ∣ p') : Goal k m p' M g h :=
  ⟨H.base.of_dvd hp, H.audition⟩

theorem Goal.mono (H : Goal k m p M g h) (hM : 0 < M') (hle : M' ≤ M) :
    Goal k m p M' g h :=
  ⟨H.base, H.audition.mono hM hle⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
