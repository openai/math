module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SeeLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs.ObsBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Visibility along arrows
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

variable [R.NeutralTensor]

theorem Vision.via_ker (l : k.Vision F)
    (hx : NeutralObj X) (hy : NeutralObj Y) (f : Mor X Y) :
    k.SeesVia F f.ker (fun w ↦ ((k.T w).obj ◁ₐ f).ker) :=
  (l.via_neutral hx (hx.ker hy f)).congr (.of_forall fun w ↦
    (R.exact_left (k.T w).obj).sub_ker f)

theorem Vision.via_range (l : k.Vision F)
    (hx : NeutralObj X) (hy : NeutralObj Y) (f : Mor X Y) :
    k.SeesVia F f.range (fun w ↦ ((k.T w).obj ◁ₐ f).range) :=
  (l.via_neutral hy (hx.range hy f)).congr (.of_forall fun w ↦
    (R.exact_left (k.T w).obj).sub_range f)

variable [R.Coherent]

theorem SeesVia.push (h : k.SeesVia F S U) (l : k.Vision F)
    (hy : NeutralObj Y) (f : Mor X Y) :
    k.SeesVia F (f.push S) (fun w ↦ ((k.T w).obj ◁ₐ f).push (U w)) where
  eventually := h.eventually.mono fun _ h ↦ h.push hy f
  tendsto := by
    have ht := h.tendsto.sub (h.inf (l.via_ker h.ambient hy f) l).tendsto
    rw [sub_self] at ht
    refine ht.congr fun w ↦ ?_
    rw [R.rk_push, R.chi_push, mul_sub, sub_sub_sub_comm]

theorem SeesVia.pull (h : k.SeesVia F S U) (l : k.Vision F)
    (hy : NeutralObj Y) (f : Mor Y X) :
    k.SeesVia F (f.pull S) (fun w ↦ ((k.T w).obj ◁ₐ f).pull (U w)) where
  eventually := h.eventually.mono fun _ h ↦ h.pull hy f
  tendsto := by
    have ht := (l.via_ker hy h.ambient f).tendsto.add
      (h.inf (l.via_range hy h.ambient f) l).tendsto
    rw [add_zero] at ht
    refine ht.congr fun w ↦ ?_
    rw [R.rk_pull, R.chi_pull, mul_add, sub_add_sub_comm]

theorem Sees.push (h : k.Sees F S) (l : k.Vision F)
    (hy : NeutralObj Y) (f : Mor X Y) : k.Sees F (f.push S) :=
  ((h.eye l).push l hy f).sees l

theorem Sees.pull (h : k.Sees F S) (l : k.Vision F)
    (hy : NeutralObj Y) (f : Mor Y X) : k.Sees F (f.pull S) :=
  ((h.eye l).pull l hy f).sees l

omit [R.Coherent] in
protected theorem SeesVia.tRight (h : k.SeesVia F S U) (hy : NeutralObj Y) :
    k.SeesVia F ((tRight Y).sub S)
      (fun w ↦ (tAssoc _ _ _).hom.push ((tRight Y).sub (U w))) where
  eventually := h.eventually.mono fun _ h ↦ h.tRight hy
  tendsto := by
    have ht := h.tendsto.mul_const (R.rk Y)
    rw [zero_mul] at ht
    refine ht.congr fun w ↦ ?_
    have := hy.isBundle
    have hc : R.chi w ((tRight Y).sub S).obj = R.chi w (S.obj ⊗ₒ Y) :=
      R.chi_range_of_monic w ((R.exact_right Y).map_monic S.incl_monic)
    rw [R.rk_push_of_monic (tAssoc ..).hom_monic, hc, hy.chi_tensor_left,
      sub_mul, mul_assoc, ← R.rk_tensor]
    congr 1
    exact (R.rk_range_of_monic ((R.exact_right Y).map_monic (U w).incl_monic)).symm

protected theorem Sees.tRight (h : k.Sees F S) (l : k.Vision F) (hy : NeutralObj Y) :
    k.Sees F ((tRight Y).sub S) :=
  ((h.eye l).tRight hy).sees l

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
