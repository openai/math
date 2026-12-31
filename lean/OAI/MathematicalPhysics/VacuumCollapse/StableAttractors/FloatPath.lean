module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

-- internal

/-!
# Compactness of paths on moving intervals

`Floats J y f ε` is a weak form of saying "y has approximate derivative f"
(in terms of mean-value estimates on subintervals). It suffices for the
path compactness arguments here. In particular, if `f` stays bounded, `y`
starts controlled and the tolerance vanishes, we get a shadow path and an
equation when `f` has a limit. We allow time translations and moving
interval endpoints throughout. In the nonstandard statements:

* `s₁`, `s₂`: endpoints, in either order;
* `o`: time offset;
* `u₁`, `u₂`: limits of recentered endpoints.

Used both with a vanishing tolerance (stick averaging in First.Sail.Compare)
and with exact derivatives (strip limits in Geo.Ray.Cv).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FloatPath

set_option autoImplicit false

open Filter Set Topology

/-- Approximate solution in a mean-value sense. -/
def Floats {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Set ℝ) (y f : ℝ → E) (ε : ℝ) :=
  ∀ a ∈ J, ∀ b ∈ J, ∀ v : E, ∃ r ∈ uIcc a b,
    ‖y b - y a - (b - a) • v‖ ≤ |b - a| * ‖f r - v‖ + ε

theorem Floats.of_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y f : ℝ → E} {s t : ℝ}
    (h : ∀ r ∈ uIcc s t, HasDerivWithinAt y (f r) (uIcc s t) r) :
    Floats (uIcc s t) y f 0 := /-impl-/ by
  intro a ha b hb v
  have sub := uIcc_subset_uIcc ha hb
  rw [← segment_eq_uIcc] at sub ⊢
  obtain ⟨r, hr, le⟩ := mvt_segment_offset ((b - a) • v)
    (fun r hr => ((h r (sub hr)).mono sub).hasFDerivWithinAt)
  refine ⟨r, hr, ?_⟩
  rw [add_zero, ← Real.norm_eq_abs, ← norm_smul, smul_sub]
  exact le

/-- Interval comparison setup. -/
structure Window (s₁ s₂ o : ℋ ℝ) (u₁ u₂ : ℝ) : Prop where
  a : Cv (s₁ - o) u₁
  b : Cv (s₂ - o) u₂

variable {s₁ s₂ o : ℋ ℝ} {u₁ u₂ : ℝ}

namespace Window

lemma noOffset (h₁ : Cv s₁ u₁) (h₂ : Cv s₂ u₂) : Window s₁ s₂ 0 u₁ u₂ := /-impl-/
  ⟨by simpa, by simpa⟩

lemma sub_cv {r s : ℋ ℝ} {x y : ℝ} (hr : Cv (r - o) x) (hs : Cv (s - o) y) :
    Cv (r - s) (x - y) := /-impl-/ by
  simpa using hr.sub hs

lemma pull (h : Window s₁ s₂ o u₁ u₂) {x : ℝ} (hx : x ∈ uIcc u₁ u₂) :
    ∃ r : ℋ ℝ, Ev (r ∈ uIcc s₁ s₂) ∧ Cv (r - o) x := /-impl-/ by
  refine ⟨max (min s₁ s₂) (min (max s₁ s₂) (x + o)), ?_, ?_⟩
  · evt []
    exact ⟨le_max_left .., max_le (min_le_max) (min_le_left ..)⟩
  · have := (h.a.min h.b).max ((h.a.max h.b).min (cv_const (a := x)))
    rw [min_eq_right hx.2, max_eq_right hx.1] at this
    refine this.congr' ?_
    evt []
    simp only [← max_sub_sub_right, ← min_sub_sub_right, add_sub_cancel_right]

lemma extract (h : Window s₁ s₂ o u₁ u₂) {r : ℋ ℝ} (hr : Ev (r ∈ uIcc s₁ s₂)) :
    ∃ x ∈ uIcc u₁ u₂, Cv (r - o) x := /-impl-/
  exists_cv_uIcc h.a h.b (by simpa [mem_uIcc] using hr)

end Window

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convergence of paths on shifted intervals. -/
def FollowsHere (s₁ s₂ o : ℋ ℝ) (u₁ u₂ : ℝ)
    (y : ℋ (ℝ → E)) (Y : ℝ → E) :=
  ∀ ⦃r : ℋ ℝ⦄, Ev (r ∈ uIcc s₁ s₂) → ∀ {x}, x ∈ uIcc u₁ u₂ → Cv (r - o) x → Cv (y r) (Y x)

variable {y f : ℋ (ℝ → E)} {ε : ℋ ℝ} {Y : ℝ → E}

lemma Window.compact [ProperSpace E] (h : Window s₁ s₂ o u₁ u₂) (he : Cv ε 0)
    (hf : Ev (Floats (uIcc s₁ s₂) y f ε))
    (hf' : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s₁ s₂) → ∃ v, Cv (f r) v)
    (ha : ∃ v, Cv (y s₁) v) :
    ∃ Y, FollowsHere s₁ s₂ o u₁ u₂ y Y := /-impl-/ by
  -- First extract a limit for each difference.
  have diff {r s : ℋ ℝ} (hr : Ev (r ∈ uIcc s₁ s₂)) (hs : Ev (s ∈ uIcc s₁ s₂))
      {a b} (ca : Cv (r - o) a) (cb : Cv (s - o) b) :
      ∃ v, Cv (y s - y r) v ∧ (a = b → v = 0) := by
    have : Ev (∃ t ∈ uIcc s₁ s₂, ‖y s - y r‖ ≤ |s - r| * ‖f t‖ + ε) := by
      evt [hr, hs, hf]
      obtain ⟨t, ht, ht'⟩ := hf r hr s hs 0
      exact ⟨t, uIcc_subset_uIcc hr hs ht, by simpa using ht'⟩
    obtain ⟨t, ht⟩ := Ev.exists_iff.mp this
    obtain ⟨ht, ht'⟩ := Ev.and_iff.mp ht
    obtain ⟨w, hw⟩ := hf' t ht
    have lim := ((Window.sub_cv cb ca).abs.mul hw.norm).add he
    have dom : ordinary.Dom (y s - y r) 1 :=
      (Cv.dom lim).mono_left (ht'.mono fun h => h.trans (le_abs_self _))
    obtain ⟨v, hv⟩ := dom.exists_cv
    refine ⟨v, hv, ?_⟩
    rintro rfl
    simpa using le_of_tendsto_of_tendsto hv.norm lim ht'
  have one (x : ℝ) (hx : x ∈ uIcc u₁ u₂) :
      ∃ v, ∀ r : ℋ ℝ, Ev (r ∈ uIcc s₁ s₂) → Cv (r - o) x → Cv (y r) v := by
    obtain ⟨s, hs, cs⟩ := h.pull hx
    obtain ⟨v, hv, -⟩ := diff (.all left_mem_uIcc) hs h.a cs
    obtain ⟨w, hw⟩ := ha
    refine ⟨v + w, fun r hr cr => ?_⟩
    obtain ⟨u, hu, hu'⟩ := diff hs hr cs cr
    simpa only [hu' rfl, zero_add, sub_add_cancel] using hu.add (hv.add hw)
  choose! Y hY using one
  exact ⟨Y, fun _ hr _ hx cx => hY _ hx _ hr cx⟩

lemma Window.deriv (h : Window s₁ s₂ o u₁ u₂) (he : Cv ε 0)
    (hf : Ev (Floats (uIcc s₁ s₂) y f ε)) (hy : FollowsHere s₁ s₂ o u₁ u₂ y Y)
    {x} (hx : x ∈ uIcc u₁ u₂) {v : E}
    (hv : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s₁ s₂) → Cv (r - o) x → Cv (f r) v) :
    HasDerivWithinAt Y v (uIcc u₁ u₂) x := /-impl-/ by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨a, ha, ca⟩ := h.pull hx
  -- Within a small fixed interval, f stays within c of v.
  obtain ⟨S, hS, hs⟩ := Spillover.uniform (l := 𝓝 x)
    (fun t => t + o ∈ uIcc s₁ s₂ → ‖f (t + o) - v‖ ≤ c) (by
      intro t ht
      rw [Ev.imp_iff]
      intro he
      have hdist := (hv (t + o) he (by simpa using ht)).ev (Metric.closedBall_mem_nhds _ hc)
      simpa only [dist_eq_norm] using hdist)
  obtain ⟨lo, hi, hx', sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hS
  filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx')] with z hz hz'
  obtain ⟨b, hb, cb⟩ := h.pull hz
  rw [Real.norm_eq_abs, mul_comm, ← add_zero (_ * _)]
  have d := Window.sub_cv cb ca
  refine le_of_tendsto_of_tendsto
    (((hy hb hz cb).sub (hy ha hx ca)).sub (d.smul tendsto_const_nhds)).norm
    ((d.abs.mul tendsto_const_nhds).add he) ?_
  evt [ha, hb, hs, hf, ca.ev (isOpen_Ioo.mem_nhds hx'), cb.ev (isOpen_Ioo.mem_nhds hz')]
    with ha hb hs hf ma mb
  obtain ⟨r, hr, hle⟩ := hf a ha b hb v
  refine hle.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) _)
  have hr' : r - o ∈ uIcc (a - o) (b - o) := by simpa [mem_uIcc] using hr
  have := hs (r - o) (sub (ordConnected_Ioo.uIcc_subset ma mb hr'))
  rw [sub_add_cancel] at this
  exact this (uIcc_subset_uIcc ha hb hr)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FloatPath
