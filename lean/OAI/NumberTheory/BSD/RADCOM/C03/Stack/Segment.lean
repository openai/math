module
public import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Echelon
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment

/-!
# Intervals with split endpoints on a stable stack

* `H_box`: interval optimum is additive, by the pinching
  principle applied to competitors in that interval.
* `opt_box`: optimizers assemble.
* `seg_box`: interval slope adds.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Stable
open Sheet

variable {W : Coh} {ι : Type*} [Fintype ι]
variable {s : W.G.Stack ι} {a : ι → W.C.Ob} {A : W.C.Ob} (h : W.Stable s a A)
variable {x y z : ι → W.G.Cut}

include h

theorem parts_le (hx : ∀ i, W.Reg (a i) (x i)) (i) :
    x i ≤ (s.part i).full :=
  (h.part i).eta ▸ (hx i).le

theorem score_box (hx : ∀ i, W.Reg (a i) (x i)) (t) :
    (W.D A).score t (s.box x) = ∑ i, (W.D (a i)).score t (x i) := by
  simp only [Deg.score, D_deg]
  rw [h.deg_box hx, s.len_box (h.parts_le hx), Finset.mul_sum, Finset.sum_sub_distrib]

theorem onSeg_reg_box (hz : ∀ i, ((W.D (a i)).onSeg (x i) (y i)).Reg (z i)) :
    ((W.D A).onSeg (s.box x) (s.box y)).Reg (s.box z) :=
  ⟨h.reg_box (fun i => (hz i).1), s.box_mono fun i => (hz i).2.1,
    s.box_mono fun i => (hz i).2.2⟩

theorem onSeg_score_box (hz : ∀ i, ((W.D (a i)).onSeg (x i) (y i)).Reg (z i)) (t) :
    ((W.D A).onSeg (s.box x) (s.box y)).score t (s.box z) =
      ∑ i, ((W.D (a i)).onSeg (x i) (y i)).score t (z i) :=
  h.score_box (fun i => (hz i).1) t

variable [W.Metric] (hs : ∀ i, (W.D (a i)).Segment (x i) (y i))
include hs

theorem segment_box : (W.D A).Segment (s.box x) (s.box y) :=
  (h.reg_box fun i => (hs i).left).segment (h.reg_box fun i => (hs i).right)
    (s.box_mono fun i => (hs i).le)

theorem H_box (t) :
    ((W.D A).onSeg (s.box x) (s.box y)).H t =
      ∑ i, ((W.D (a i)).onSeg (x i) (y i)).H t := by
  apply le_antisymm
  · rw [(h.segment_box hs).H_le_iff]
    rintro u ⟨hu,l,r⟩
    change W.Reg A u at hu
    have le := h.eta ▸ hu.le
    obtain ⟨hv,deg⟩ := h.echelon hu
    let z i := (s.pr i).map (s.echelon u)
    have hz : ∀ i, W.Reg (a i) (z i) := h.reg_pr hv
    have e : s.box z = s.echelon u := s.split_echelon le
    have l' := s.echelon_mono l
    have r' := s.echelon_mono r
    rw [(s.split_box _).echelon_eq, ← e,
      s.box_le_box_iff (h.parts_le fun i => (hs i).left)] at l'
    rw [(s.split_box _).echelon_eq, ← e, s.box_le_box_iff (h.parts_le hz)] at r'
    calc (W.D A).score t u
      _ ≤ (W.D A).score t (s.echelon u) := by
        rw [Deg.score, Deg.score, s.len_echelon le]
        exact sub_le_sub deg le_rfl
      _ ≤ _ := by
        rw [← e, h.score_box hz]
        exact Finset.sum_le_sum fun i _ => (hs i).score_le ⟨hz i, l' i, r' i⟩ _
  · have ho := fun i => (hs i).closedLaw.lo_opt t
    have hz := fun i => (ho i).1
    exact le_trans (by
      rw [h.onSeg_score_box hz]
      exact Finset.sum_le_sum fun i _ => (ho i).2.ge)
      ((h.segment_box hs).feasible.score_le_H _ (h.onSeg_reg_box hz))

theorem opt_box {t} (hz : ∀ i, ((W.D (a i)).onSeg (x i) (y i)).Opt t (z i)) :
    ((W.D A).onSeg (s.box x) (s.box y)).Opt t (s.box z) := by
  refine ⟨h.onSeg_reg_box (fun i => (hz i).1), ?_⟩
  rw [h.onSeg_score_box (fun i => (hz i).1), h.H_box hs]
  exact Finset.sum_congr rfl fun i _ => (hz i).2

theorem seg_box : (W.D A).seg (s.box x) (s.box y) =
    ∑ i, (W.D (a i)).seg (x i) (y i) := by
  refine SLaw.call_ext fun t => ?_
  rw [SLaw.call_sum, (h.segment_box hs).call, h.H_box hs,
    h.score_box (fun i => (hs i).left), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => ((hs i).call t).symm

end OAI.NumberTheory.BSD.RADCOM.Coh.Stable
