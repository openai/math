module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SeeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.AFExact

/-!
# Closure of visibility under lattice operations

The key is modularity (of both rank and χ) plus the asymptotic upper bound.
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

namespace Vision

theorem via_neutral [R.NeutralTensor] (l : k.Vision F)
    (hx : NeutralObj X) (hs : NeutralObj S.obj) :
    k.SeesVia F S (fun w ↦ (tLeft (k.T w).obj).sub S) where
  eventually := (eventually_gt_atTop (0 : ℝ)).mono fun _ hw ↦
    Obs.cylinder (l.law hw).tape hx hs
  tendsto := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have e : R.rk ((tLeft (k.T w).obj).sub S).obj = R.rk ((k.T w).obj ⊗ₒ S.obj) :=
      R.rk_range_of_monic ((R.exact_left _).map_monic S.incl_monic)
    rw [e, hs.chi, R.rk_tensor, l.rank hw, mul_assoc, sub_self]

variable [R.Coherent]

private theorem pair (l : k.Vision F)
    (h : ∀ᶠ w in atTop, k.Obs F w S (U w) ∧ k.Obs F w S' (U' w))
    (hs : Tendsto (fun w ↦ R.rk (U w).obj - k.mult * R.chi w S.obj +
      (R.rk (U' w).obj - k.mult * R.chi w S'.obj)) atTop (𝓝 0)) :
    k.SeesVia F S U ∧ k.SeesVia F S' U' := by
  have hu : k.SeesVia F S U := by
    have ht := hs.sub (k.tendsto_bound S'.obj)
    rw [sub_self] at ht
    apply l.via (h.mono fun _ h ↦ h.1) ht
    filter_upwards [h, eventually_gt_atTop 0] with w ho hw
    rw [add_sub_assoc, add_le_iff_nonpos_right, sub_nonpos, sub_le_sub_iff_right]
    exact (l.law hw).bound_obs ho.2
  refine ⟨hu, h.mono (fun _ h ↦ h.2), ?_⟩
  simpa only [add_sub_cancel_left, sub_self] using hs.sub hu.tendsto

end Vision

variable [R.Coherent] [R.NeutralTensor]

theorem Vision.sees_neutral (l : k.Vision F) (hx : NeutralObj X) (hs : NeutralObj S.obj) :
    k.Sees F S :=
  (l.via_neutral hx hs).sees l

namespace SeesVia
variable (h : k.SeesVia F S U) (h' : k.SeesVia F S' U') (l : k.Vision F)
include h h' l

theorem lattice :
    k.SeesVia F (S ⊔ S') (fun w ↦ U w ⊔ U' w) ∧ k.SeesVia F (S ⊓ S') (fun w ↦ U w ⊓ U' w) := by
  apply l.pair
  · filter_upwards [h.eventually, h'.eventually] with w h h'
    exact ⟨h.sup h', h.inf h'⟩
  have ht := h.tendsto.add h'.tendsto
  rw [add_zero] at ht
  refine ht.congr fun w ↦ ?_
  rw [sub_add_sub_comm, ← mul_add, ← R.rk_sup_add_rk_inf, ← R.chi_sup_add_chi_inf, mul_add,
    sub_add_sub_comm]

theorem sup : k.SeesVia F (S ⊔ S') (fun w ↦ U w ⊔ U' w) := (h.lattice h' l).1

theorem inf : k.SeesVia F (S ⊓ S') (fun w ↦ U w ⊓ U' w) := (h.lattice h' l).2

end SeesVia

theorem Sees.sup (h : k.Sees F S) (h' : k.Sees F S') (l : k.Vision F) :
    k.Sees F (S ⊔ S') :=
  ((h.eye l).sup (h'.eye l) l).sees l

theorem Sees.inf (h : k.Sees F S) (h' : k.Sees F S') (l : k.Vision F) :
    k.Sees F (S ⊓ S') :=
  ((h.eye l).inf (h'.eye l) l).sees l

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
