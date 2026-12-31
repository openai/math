module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.See
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.EyeLaws.EyeOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail

/-!
# Certifying asymptotic vision

It suffices to eventually minorize accurate ranks:
the capacity bound gives an asymptotically sharp majorant.
-/


public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ}
variable {X Y : R.C} {S S' : Sb X} {U U' : ∀ w : ℝ, Sb ((k.T w).obj ⊗ₒ X)}

theorem SeesVia.ambient (h : k.SeesVia F S U) : NeutralObj X :=
  h.eventually.exists.choose_spec.ambient

theorem SeesVia.congr (h : k.SeesVia F S U) (hh : ∀ᶠ w in atTop, U w = U' w) :
    k.SeesVia F S U' where
  eventually := by filter_upwards [h.eventually, hh] with w hw he; rwa [← he]
  tendsto := h.tendsto.congr' (by filter_upwards [hh] with w hw; rw [hw])

theorem Sees.eye (h : k.Sees F S) (l : k.Vision F) :
    k.SeesVia F S (fun w => k.eye F w S) :=
  ⟨(eventually_gt_atTop (0 : ℝ)).mono (fun _ hw ↦ (l.law hw).obs h.ambient S), h.tendsto⟩

theorem Vision.mult_pos (l : k.Vision F) : 0 < k.mult :=
  (l.law zero_lt_one).mult_pos

theorem EyeLaws.bound_obs (l : k.EyeLaws F w) {U : Sb ((k.T w).obj ⊗ₒ X)}
    (h : k.Obs F w S U) : R.rk U.obj ≤ k.mult * R.capacity w S.obj :=
  (R.rk_mono (l.le_eye h)).trans (l.bound h.ambient S)

variable [R.Coherent]

omit [BorelSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G] in
theorem tendsto_bound (k : KernelSource R G) (X : R.C) :
    Tendsto (fun w ↦ k.mult * R.capacity w X - k.mult * R.chi w X) atTop (𝓝 0) := by
  simpa [mul_sub] using (R.tendsto_capacity_sub_chi X).const_mul k.mult

theorem Vision.via (l : k.Vision F)
    (hv : ∀ᶠ w in atTop, k.Obs F w S (U w))
    {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ w in atTop, b w ≤ R.rk (U w).obj - k.mult * R.chi w S.obj) :
    k.SeesVia F S U where
  eventually := hv
  tendsto := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb (k.tendsto_bound S.obj) h
    filter_upwards [hv, eventually_gt_atTop 0] with w hv hw
    exact sub_le_sub_right ((l.law hw).bound_obs hv) _

theorem SeesVia.sees (h : k.SeesVia F S U) (l : k.Vision F) : k.Sees F S := by
  have hv : ∀ᶠ w in atTop, k.Obs F w S (k.eye F w S) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hw ↦ (l.law hw).obs h.ambient S
  refine ⟨h.ambient, (l.via hv h.tendsto ?_).tendsto⟩
  filter_upwards [h.eventually, eventually_gt_atTop 0] with w ho hw
  exact sub_le_sub_right (R.rk_mono ((l.law hw).le_eye ho)) _

theorem Sees.of_perfect (hx : NeutralObj X) (h : ∀ᶠ w in atTop, k.Perfect F w S) :
    k.Sees F S :=
  ⟨hx, (k.tendsto_bound S.obj).congr' (by filter_upwards [h] with w hw; rw [hw])⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
