module

import Mathlib.Analysis.InnerProductSpace.Convex
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionLoopGeneration
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# Splitting around an antipodal slit
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Path.Homotopic.Quotient
open Set Filter _root_.Topology
open scoped unitInterval

open Metric

structure Fork {s : Set ℂ} (x : s) (c t : ℂ) : Prop where
  center : c ∉ s
  other : t ∉ s
  antipode : t-c = -((x:ℂ)-c)
  disk (y : ℂ) : y ≠ c → ‖y-c‖ < ‖(x:ℂ)-c‖ → y ∈ s

variable {s : Set ℂ} {x : s} {c t : ℂ}
local notation "R" => ‖(x:ℂ)-c‖
private def ok (x : s) (c y : ℂ) : Prop :=
  (y-c)/((x:ℂ)-c) ∈ Complex.slitPlane

namespace Fork
variable (f : Fork x c t)
include f

lemma ne (y : s) : (y:ℂ)-c ≠ 0 := sub_ne_zero.mpr fun e => f.center (e ▸ y.property)

lemma pos : 0 < R := norm_pos_iff.mpr (f.ne x)

private lemma initial : ok x c x := by
  rw [ok,div_self (f.ne x)]; exact Complex.one_mem_slitPlane

private lemma avoid {y} (hy : ok x c y ∨ R < ‖y-c‖) :
    y ∉ segment ℝ c t := by
  rw [segment_eq_image']
  rintro ⟨r,⟨hr,h1⟩,rfl⟩
  rcases hy with h|h
  · rw [ok,add_sub_cancel_left,f.antipode,Complex.real_smul,mul_neg,
      neg_div,mul_div_cancel_right₀ _ (f.ne x), ← Complex.ofReal_neg,
      Complex.ofReal_mem_slitPlane] at h
    linarith
  · rw [add_sub_cancel_left,f.antipode,norm_smul,norm_neg,Real.norm_of_nonneg hr] at h
    nlinarith [f.pos]

lemma outside : x.val ∉ segment ℝ c t := f.avoid (.inl f.initial)

private lemma rim (y : s) (h : ‖(y:ℂ)-c‖ = R) : ok x c y := by
  rw [ok, ← singleton_subset_iff,Complex.subset_slitPlane_iff_of_subset_sphere (r := 1)]
  · rw [mem_singleton_iff,Complex.ofReal_one,eq_div_iff (f.ne x),neg_one_mul,
      ← f.antipode,sub_left_inj]
    exact fun e => f.other (e.symm ▸ y.property)
  rw [singleton_subset_iff,mem_sphere,dist_zero_right,norm_div,h,div_self f.pos.ne']

private lemma join (y : s) (hy : ok x c y) (h : ‖(y:ℂ)-c‖ ≤ R)
    (z : ℂ) (hz : z ∈ segment ℝ (x:ℂ) (y:ℂ)) :
    z ∈ s ∧ ok x c z ∧ ‖z-c‖ ≤ R := by
  by_cases e : x = y
  · subst y; rw [segment_same,mem_singleton_iff] at hz; rw [hz]
    exact ⟨x.property,hy,h⟩
  have ho : ok x c z := by
    rw [segment_eq_image'] at hz
    obtain ⟨a,ha,rfl⟩ := hz
    rw [ok,show ((x:ℂ) + a • ((y:ℂ)-(x:ℂ)) - c)/((x:ℂ)-c) =
      1 + a • (((y:ℂ)-c)/((x:ℂ)-c)-1) by
        simp only [Complex.real_smul]; field_simp [f.ne x]; ring]
    exact Complex.starConvex_one_slitPlane.add_smul_mem (by rw [add_sub_cancel]; exact hy) ha.1 ha.2
  rw [← insert_endpoints_openSegment] at hz
  rcases hz with rfl|rfl|k
  · exact ⟨x.property,ho,le_rfl⟩
  · exact ⟨y.property,ho,h⟩
  have hz : ‖z-c‖ < R := by
    rw [← dist_eq_norm z, ← mem_ball]
    refine openSegment_subset_ball_of_ne ?_ ?_ (e ∘ Subtype.ext) k
    · rw [mem_closedBall,dist_eq_norm]
    · rwa [mem_closedBall,dist_eq_norm]
  have zn : z ≠ c := fun eq =>
    f.avoid (.inl ho) (eq ▸ left_mem_segment ..)
  exact ⟨f.disk z zn hz,ho,hz.le⟩

lemma split (H : Subgroup (FundamentalGroup s x))
    (outer : ∀ p : Path x x, (∀ i, (p i : ℂ) ∉ segment ℝ c t) → loop p ∈ H)
    (inner : ∀ p : Path x x, (∀ i, ‖(p i : ℂ)-c‖ ≤ R) → loop p ∈ H)
    (g : FundamentalGroup s x) : g ∈ H := by
  let u := {y : s | ok x c y ∨ R < ‖(y:ℂ)-c‖}
  let v := {y : s | ‖(y:ℂ)-c‖ ≤ R}
  refine two (u := u) (v := v) ?_ ⟨.inl f.initial,le_refl R⟩ ?_ H
    (fun p hp => outer p fun i => f.avoid (hp ⟨i,rfl⟩))
    (fun p hp => inner p fun i => hp ⟨i,rfl⟩) g
  · have cont : Continuous (fun y : s => (y : ℂ) - c) :=
      continuous_subtype_val.sub continuous_const
    have o : IsOpen u :=
      (Complex.isOpen_slitPlane.preimage (cont.div_const _)).union
        (isOpen_lt continuous_const cont.norm)
    intro y
    rcases lt_trichotomy ‖(y:ℂ)-c‖ R with k|k|k
    · right; exact (cont.norm.tendsto y) (ge_mem_nhds k)
    · left; exact o.mem_nhds (.inl (f.rim y k))
    · left; exact o.mem_nhds (.inr k)
  · rintro y ⟨hy,h⟩
    let p := Path.segment (x:ℂ) (y:ℂ)
    have j i := f.join y (Or.resolve_right hy (not_lt_of_ge h)) h
      (p i) (by rw [← Path.range_segment]; exact ⟨_,rfl⟩)
    exact ⟨⟨⟨fun i => ⟨p i,(j i).1⟩,p.continuous.subtype_mk _⟩,
      Subtype.ext p.source,Subtype.ext p.target⟩,
      by rintro _ ⟨i,rfl⟩; exact ⟨.inl (j i).2.1,(j i).2.2⟩⟩
