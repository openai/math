module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Tuning.EdgeTuning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Tempo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Steer.Base

/-!
# The path in parameter space

The tuning schedule and the tempo schedule combine without any
further detuning. The primary setting depends on phase and ramps up
between -2 and -1. Outside the path we clamp the parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false
@[expose] public section
noncomputable section

open Geometry Set Matrix

def knobs (d e : ℝ) (p : ℝ × ℝ) : V 4 := ![d, e, p.2, p.1]

lemma continuous_knobs (d e : ℝ) : Continuous (knobs d e) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_snd
  · exact continuous_fst

lemma knobs_mem {d e : ℝ} (hd : |d| < 0.1) (he : |e| < 0.1) {p : ℝ × ℝ} (hp : p ∈ Tuning.box) :
    knobs d e p ∈ Steer.box :=
  ⟨hd.le.trans (by norm_num), he.le.trans (by norm_num),
    (abs_le.mpr hp.2).trans (by norm_num), hp.1⟩

namespace Tempo.Schedule

def cap (r : ℝ) := min 1 (max (-4) r)

lemma cap_mem (r : ℝ) : cap r ∈ Tuning.path :=
  ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

lemma cap_eq {r : ℝ} (h : r ∈ Tuning.path) : cap r = r := by
  rw [cap, max_eq_right h.1, min_eq_right h.2]

variable (t : Schedule) (f : ℝ × ℝ → ℝ × ℝ)

/-- Inputs for the two-parameter family at each primary setting. -/
def setting (b : ℝ) (p : ℝ × ℝ) : Steer.Par :=
  (b, knobs t.d t.e p, t.l b)

def anchor := t.setting 0 (0,0)

def primary (r u : ℝ) : ℝ :=
  min 1 (max 0 (r + 2)) * t.loop u

/-- Input swept out by both schedules. -/
def input (r u : ℝ) : Steer.Par :=
  t.setting (t.primary (cap r) u) (f (t.primary (cap r) u, cap r))

lemma input_of_mem {r : ℝ} (hr : r ∈ Tuning.path) (u : ℝ) :
    t.input f r u = t.setting (t.primary r u) (f (t.primary r u, r)) := by
  rw [input, cap_eq hr]

lemma input_anchor (hf : f (0,-4) = (0,0)) (u : ℝ) : t.input f (-4) u = t.anchor := by
  rw [t.input_of_mem f ⟨le_rfl, by norm_num⟩]
  have e : t.primary (-4) u = 0 := by norm_num [primary]
  rw [e, hf]; rfl

lemma input_cross {r : ℝ} (hr : r ∈ Icc (-1) 1) (u : ℝ) :
    t.input f r u = t.setting (t.loop u) (f (t.loop u, r)) := by
  have he : 1 ≤ r + 2 := by linarith only [hr.1]
  rw [t.input_of_mem f ⟨le_trans (by norm_num) hr.1, hr.2⟩, primary,
    min_eq_left (he.trans (le_max_right ..)), one_mul]

namespace Meets

variable {t} {κ0 cost maxAmp : ℝ → ℝ} {a S : ℕ} (h : t.Meets κ0 cost maxAmp a S)
include h

lemma continuous_setting : Continuous (Function.uncurry t.setting) :=
  continuous_fst.prodMk (((continuous_knobs t.d t.e).comp continuous_snd).prodMk
    (h.l_continuous.comp continuous_fst))

lemma input_even (r u : ℝ) : t.input f r (-u) = t.input f r u := by
  simp only [input, primary, h.loop_even]

lemma input_periodic (r : ℝ) : Function.Periodic (t.input f r) 1 :=
  fun u => by simp only [input, primary, h.loop_periodic u]

variable {f}

lemma input_continuous (hf : Continuous f) : Continuous (Function.uncurry (t.input f)) := by
  have c : Continuous (fun z : ℝ × ℝ => cap z.1) :=
    continuous_const.min (continuous_const.max continuous_fst)
  have p : Continuous (fun z : ℝ × ℝ => t.primary (cap z.1) z.2) :=
    (continuous_const.min (continuous_const.max (c.add continuous_const))).mul
      (h.loop_continuous.comp continuous_snd)
  exact h.continuous_setting.comp (p.prodMk (hf.comp (p.prodMk c)))

lemma input_compact (hf : Continuous f) : IsCompact (range (Function.uncurry (t.input f))) := by
  let F := Function.uncurry (t.input f)
  suffices e : range F = F '' (Tuning.path ×ˢ Icc 0 1) from
    e.symm ▸ (isCompact_Icc.prod isCompact_Icc).image (h.input_continuous hf)
  refine Subset.antisymm ?_ (image_subset_range ..)
  rintro _ ⟨⟨r,u⟩, rfl⟩
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico zero_lt_one u 0
  rw [zero_add] at hk

  refine ⟨(cap r, u + k • (1 : ℝ)), ⟨cap_mem r, Ico_subset_Icc_self hk.1⟩, ?_⟩
  exact ((h.input_periodic f _).zsmul k u).trans (t.input_of_mem f (cap_mem r) u)

end Meets
end Tempo.Schedule

/-! ## Setting-dependent widths -/

open Filter Metric
open scoped Topology

/-- A positive continuous width within a primary-dependent allowance.
Used to set the amplitude limit and (similarly) tolerance functions. -/
theorem small_width {X : Type*} [PseudoMetricSpace X] {P : X → ℝ → Prop}
    (h : ∀ x, ∀ᶠ p in 𝓝 x ×ˢ 𝓝[>] 0, P p.1 p.2) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧ ∀ x, ∀ y ∈ Ioc 0 (f x), P x y := by
  let s := {p : X × ℝ | 0 < p.2 ∧ ¬P p.1 p.2}
  by_cases hs : s.Nonempty
  · have hp (x : X) : 0 < infDist (x,0) s := by
      rw [← infDist_pos_iff_notMem_closure hs, ← mem_compl_iff, ← interior_compl,
        mem_interior_iff_mem_nhds]
      specialize h x
      rw [← nhdsWithin_univ x, ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at h
      exact h.mono fun _ h hp => hp.2 (h ⟨trivial, hp.1⟩)
    refine ⟨fun x => infDist (x,0) s / 2,
      ((continuous_infDist_pt s).comp (continuous_id.prodMk continuous_const)).div_const 2,
      fun x => half_pos (hp x), fun x y hy => ?_⟩
    by_contra h
    have hi := infDist_le_dist_of_mem (x := (x,(0 : ℝ))) (show (x,y) ∈ s from ⟨hy.1,h⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, zero_sub,
      abs_neg, abs_of_pos hy.1] at hi
    exact not_lt_of_ge hi (hy.2.trans_lt (half_lt_self (hp x)))
  · refine ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun x y hy => ?_⟩
    by_contra h
    exact hs ⟨(x,y), hy.1, h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
