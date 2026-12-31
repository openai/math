module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoleLines
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthDecay -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- internal

/-!
# Rate estimates for rays and horizons (V B2–3)

Throughout, **uniform** exponential estimates on **all** surviving segments
strictly within a rate window stand in for trapped invariant measures.
The mechanism:

* Express a rate test as decay of a submultiplicative cost.
* Looking out from the middle of any arbitrarily long segment we approach
  a complete trajectory. Ask only that on it, some finite step costs < 1.
* Then we get uniform exponential decay by `test_decay` (see `Decay`).
  No quantitative estimates on convergence of trajectories to poles
  are needed.
* Allow locally chosen limits, e.g. for slowly varying systems
  with a varying rate bound: we take costs relative to an associated
  drifting potential.

Here are the tools in order of application:

* `ray_decay`: this argument in detail on ray segments.
  `HorCycle.decay`, `HorGain.segments`: periodic applications.
* `NorthSouth.good_step`: for generators in a north-south system,
  the good steps need only be checked at the poles.
* `freq_estimate`: frequency rate test on ray segments. Consequences:
  `Freq.of_generators`, `NorthSouth.freq`; transfer `Freq.uniform`,
  `Freq.persist`, `Freq.vary`.
* `growth_from_steps`: tangent growth rate test on generators.
  `NorthSouth.growth`; transfer `HorGrowth.persist`, `HorGrowth.vary`,
  `PoleGrowth.vary`.
* Finally: application to stations (`StationOpt.freq`, etc.)
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray Set Real Filter Topology

section Cycles

variable {s : Side} {g : GField} {D : Set (X 4)} {h : Horizon} {L lo hi μ : ℝ}

/-! ## Ray estimates -/

public theorem Freq.mono (f : Freq g D lo hi) {l u : ℝ}
    (hl : l ≤ lo) (hu : hi ≤ u) : Freq g D l u := /-impl-/ by
  obtain ⟨l', hl', u', hu', H⟩ := f
  exact ⟨l', hl.trans_lt hl', u', hu'.trans_le hu, H⟩

public theorem Freq.subset (f : Freq g D lo hi) {E : Set (X 4)}
    (h : E ⊆ D) : Freq g E lo hi := /-impl-/ by
  obtain ⟨l, hl, u, hu, B, H⟩ := f
  exact ⟨l, hl, u, hu, B, fun _ _ _ hab seg => H _ _ _ hab (seg.subset h)⟩

public theorem Freq.bound (f : Freq g D lo hi) :
    ∃ B : ℝ, ∀ a b z, a ≤ b → Segment g a b z D →
      lo * (b-a) - B ≤ Real.log (factor g a b z) ∧
      Real.log (factor g a b z) ≤ hi * (b-a) + B := /-impl-/ by
  obtain ⟨l, hl, u, hu, B, H⟩ := f
  refine ⟨B, fun a b z hab seg => ?_⟩
  obtain ⟨h₁, h₂⟩ := H _ _ _ hab seg
  have h := sub_nonneg.mpr hab
  exact ⟨le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hl.le h) _) h₁,
    h₂.trans (add_le_add_left (mul_le_mul_of_nonneg_right hu.le h) _)⟩

public theorem Freq.gain (f : Freq g (tube 1) lo hi)
    (good : GoodSide 10 s g) (hor : IsHorizon 10 s g Set.univ h) :
    HorGain s g h (match s with | .inner => -hi | .outer => lo) := /-impl-/ by
  obtain ⟨l, hl, u, hu, C, H⟩ := f
  have less : (2 : ℕ∞) ≤ 10 := by decide
  have seg {θ} := (hor.of_le less).segment_lift (good.of_le less) (θ := θ)
  cases s with
  | outer =>
    refine ⟨l, hl, C, fun a b hab θ hθ => ?_⟩
    rw [Side.sign, one_mul] at hab
    rw [abs_of_nonneg hab]
    exact (H _ _ _ (sub_nonneg.mp hab) (seg a b (ne_zero_of_mem_shell hθ))).1
  | inner =>
    refine ⟨-u, neg_lt_neg hu, C, fun a b hab θ hθ => ?_⟩
    rw [Side.sign, neg_mul, one_mul, neg_sub] at hab
    rw [abs_sub_comm, abs_of_nonneg hab]
    have h := seg a b (ne_zero_of_mem_shell hθ)
    have h' := (H _ _ _ (sub_nonneg.mp hab) h.dsymm).2
    rw [h.flows.factor_symm, Real.log_inv] at h'
    rw [neg_mul, ← neg_add']
    exact neg_le.mp h'

-- begin internal

/-! ### Ray trajectories -/

theorem HorCycle.g2 (cy : HorCycle s g L h) : GoodSide 2 s g :=
  cy.good.of_le (by decide)

theorem HorCycle.h2 (cy : HorCycle s g L h) : IsHorizon 2 s g univ h :=
  cy.horizon.of_le (by decide)

theorem Periodic.ray (per : Periodic g L) (hg : GoodSide 2 s g) (k : ℋ ℤ) :
    RayCmp g (k*L) g := by
  have h0 : MetCmp 1 g 0 g := by
    intro t t₀ x x₀ ht hx hb
    simp only [sub_zero] at ht
    have hm := (tube_mem_cons (t := t₀)).mpr (hx.mem_closed (ball_compact 1).isClosed hb)
    exact CvJet.fixed ((hg.of_le (by decide)).good _ hm).smooth
      ((X.continuous_cons.tendsto _).comp (ht.prodMk_nhds hx))
  refine MetCmp.ray (h0.shift ?_) (.all hg) hg
  simp only [sub_zero]
  exact .all (per.int_mul k)

def Seg (g : GField) (a b : ℝ) (z : Phase 3) :=
  freq z = 1 ∧ Segment g a b z (tube 1)

theorem seg_dir {a b : ℝ} {z : Phase 3} (seg : Segment g a b z (tube 1)) :
    Seg g a b (dir z) :=
  ⟨freq_dir (len_pos.mp seg.flows.freq_start), seg.to_dir⟩

def Trapped (g : GField) (a : ℝ) (z : Phase 3) :=
  freq z = 1 ∧ ∀ b, Segment g a b z (tube 1)

theorem Trapped.lift {a : ℝ} {z : Phase 3} (t : Trapped g a z)
    (cy : HorCycle s g L h) (attract : Attracts s g h) :
    ∃ θ ∈ shell 3, z = horLift s h a θ := by
  have m := attract.mem_of_trapped cy.h2 (fun b _ => t.2 b)
  rw [dir_of_freq t.1] at m
  exact m

theorem seg_cv {g : ℋ GField} {t u : ℋ ℝ} {z : ℋ (Phase 3)}
    (seg : Ev (Seg g t u z)) : ∃ z₀, freq z₀ = 1 ∧ Cv z z₀ := by
  obtain ⟨z₀, hz, c⟩ := exists_cv_mem ((ball_compact 1).prod (isCompact_shell 3))
    (seg.mono fun h => ⟨tube_mem_cons.mp h.2.start, h.1⟩)
  exact ⟨z₀, hz.2, c⟩

theorem cv_from {t c : ℋ ℝ} {a : ℝ} (ht : Cv (t-c) a) (b : ℝ) :
    Cv ((t+(b-a))-c) b := by
  simp only [add_sub_right_comm _ (b-a)]
  simpa only [add_sub_cancel] using ht.add_const (b-a)

section
variable {g : ℋ GField} {g₀ : GField} {c t u : ℋ ℝ} {z : ℋ (Phase 3)}
    {a b : ℝ} {z₀ : Phase 3}

theorem RayCmp.limit (cmp : RayCmp g c g₀)
    (ht : Cv (t-c) a) (hu : Cv (u-c) b) (hz : Cv z z₀) (seg : Ev (Seg g t u z)) :
    Segment g₀ a b z₀ (tube 1) ∧
    Cv (dflow g t u z) (dflow g₀ a b z₀) ∧ Cv (factor g t u z) (factor g₀ a b z₀) :=
  cmp.ray ht hu hz (seg.mono fun h => h.1) (seg.mono fun h => h.2)

theorem RayCmp.trapped (cmp : RayCmp g c g₀)
    (ht : Cv (t-c) a) (trap : ∀ x : ℝ, Ev (Seg g t (t+x) z)) :
    ∃ z₀, Trapped g₀ a z₀ ∧ Cv z z₀ := by
  obtain ⟨z₀, hz₀, hz⟩ := seg_cv (trap 0)
  exact ⟨z₀, ⟨hz₀, fun b => (cmp.limit ht (cv_from ht b) hz (trap _)).1⟩, hz⟩

end

/-- Optional phase-space restriction on the test segments. -/
abbrev Region := ℝ → Phase 3 → Prop

def StaysIn (p : Region) (g : GField) (a b : ℝ) (z : Phase 3) :=
  ∀ u ∈ uIcc a b, p u (dflow g a u z)

def OuterLimit (p : ℋ Region) (c : ℋ ℝ) (p₀ : Region) :=
  ∀ {u : ℋ ℝ} {b} {z : ℋ (Phase 3)} {z₀}, Cv (u-c) b → Cv z z₀ → Ev (p u z) → p₀ b z₀

def whole : Region := fun _ _ => True

theorem whole_outer {p : ℋ Region} {c : ℋ ℝ} : OuterLimit p c whole :=
  fun _ _ _ => trivial

def Allowed (g : GField) (p : Region) (a b : ℝ) (z : Phase 3) :=
  Seg g a b z ∧ StaysIn p g a b z

theorem seg_subtests {p : Region} {σ : ℝ} {q : ℝ → ℝ → Phase 3 → ℝ}
    (nonneg : ∀ a b z, 0 ≤ σ*(b-a) → freq z = 1 → Segment g a b z (tube 1) →
      0 ≤ q a b z)
    (sub : ∀ a b c z, 0 ≤ σ*(b-a) → 0 ≤ σ*(c-b) → freq z = 1 →
      Segment g a c z (tube 1) →
      q a c z ≤ q a b z * q b c (dflow g a b z)) :
    Subtests σ (Allowed g p) (dflow g) q := by
  refine ⟨fun h => dflow_self.trans (dir_of_freq h.1.1), ?_,
    fun _ _ _ ab h => nonneg _ _ _ ab h.1.1 h.1.2,
    fun _ _ _ _ ab bc h => sub _ _ _ _ ab bc h.1.1 h.1.2⟩
  rintro a b z t u ⟨⟨_, seg⟩, stay⟩ ht hu
  have st := seg.mono ht
  have su := seg.mono hu
  refine ⟨⟨⟨st.flows.freq_dflow, st.dchange su⟩, ?_⟩, st.flows.dflow_change su.flows⟩
  intro v hv
  have hv' := uIcc_subset_uIcc ht hu hv
  rw [st.flows.dflow_change (seg.mono hv').flows]
  exact stay _ hv'

/-- Ray form of `test_decay`. Submultiplicative costs between times t, u.
Around t, freeze: limiting cost w from initial time a, assuming convergence
on limiting segments; and *some* contracting step along each trapped limiting
trajectory. This yields uniform exponential decay. To estimate only segments
staying in a given phase-space region, one need only test trapped trajectories
in an outer limit of that region. -/
theorem ray_decay (d : Side) (g : ℋ GField) (q : ℋ (ℝ → ℝ → Phase 3 → ℝ))
    (p : ℋ Region) (sub : Ev (Subtests d.sign (Allowed g p) (dflow g) q))
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, ∃ a, Cv (t-c) a ∧
      ∃ g₀ p₀, ∃ (w : ℝ → Phase 3 → ℝ), RayCmp g c g₀ ∧ OuterLimit p c p₀ ∧
        (∀ {u : ℋ ℝ} {b} {z : ℋ (Phase 3)} {z₀},
          Cv (u-c) b → Cv z z₀ → Ev (Seg g t u z) →
          0 ≤ d.sign*(b-a) → Seg g₀ a b z₀ →
          Cv (q t u z) (w b z₀)) ∧
        (∀ z, Trapped g₀ a z → (∀ b, p₀ b (dflow g₀ a b z)) →
          ∃ b, 0 < d.sign*(b-a) ∧ w b z < 1)) :
    ∃ δ > 0, ∃ B > 0, Ev (∀ a b z, 0 ≤ d.sign*(b-a) → Allowed g p a b z →
      q a b z ≤ B * exp (-δ * |b-a|)) := by
  apply test_decay d _ _ _ sub
  · intro t u z tu valid x hx
    have seg := (Ev.and_iff.mp valid).1
    obtain ⟨c, a, ht, g₀, p₀, w, cmp, _, cv, _⟩ := freeze t
    obtain ⟨z₀, hz₀, hz⟩ := seg_cv seg
    have hu := cv_slide ht hx
    refine ⟨_, cv hu hz seg ?_ ⟨hz₀, (cmp.limit ht hu hz seg).1⟩⟩
    rw [add_sub_cancel_left]
    exact ge_of_tendsto (tendsto_const_nhds.mul hx) tu
  · intro t z trap
    have seg x := (Ev.and_iff.mp (trap x)).1
    obtain ⟨c, a, ht, g₀, p₀, w, cmp, outer, cv, step⟩ := freeze t
    obtain ⟨z₀, tr, hz⟩ := cmp.trapped ht seg
    obtain ⟨b, hb, lt⟩ := step z₀ tr (by
      intro b
      have hu := cv_from ht b
      exact outer hu (cmp.limit ht hu hz (seg _)).2.1
        ((trap _).mono fun h => h.2 _ right_mem_uIcc))
    exact ⟨_, hb, _, lt, cv (cv_from ht b) hz (seg _) hb.le ⟨tr.1, tr.2 b⟩⟩

theorem periodic_cost_cv {A : Type} [TopologicalSpace A] (q : ℝ → ℝ → A → ℝ)
    (per : ∀ a b x, q (a+L) (b+L) x = q a b x)
    {t u : ℋ ℝ} {z : ℋ A} {a b : ℝ} {x : A} {k : ℋ ℤ}
    (ht : Cv (t-k*L) a) (hu : Cv (u-k*L) b) (hz : Cv z x)
    (cont : ContinuousAt (fun p : ℝ × ℝ × A => q p.1 p.2.1 p.2.2) (a, b, x)) :
    Cv (q t u z) (q a b x) := by
  have c : Cv (t-k*L, u-k*L, z) (a, b, x) := ht.prodMk_nhds (hu.prodMk_nhds hz)
  have h := c.post cont
  exact h.congr_ev (.all (congrFun (periodic_sub_z (fun a b => funext (per a b)) t u k) z))

-- end internal

/-- Exponential decay of periodic submultiplicative costs in an attracting
cycle. It suffices for each generator to exhibit a single cheap step.
Either direction (σ=±1) is allowed. -/
public theorem HorCycle.decay (cy : HorCycle s g L h) (attract : Attracts s g h)
    (σ : ℝ) (hs : |σ| = 1) (q : ℝ → ℝ → Phase 3 → ℝ)
    (per : ∀ a b z, q (a+L) (b+L) z = q a b z)
    (nonneg : ∀ a b z, 0 ≤ σ*(b-a) → freq z = 1 → Segment g a b z (tube 1) →
      0 ≤ q a b z)
    (cont : ∀ a b z, 0 ≤ σ*(b-a) → freq z = 1 → Segment g a b z (tube 1) →
      ContinuousAt (fun p : ℝ × ℝ × Phase 3 => q p.1 p.2.1 p.2.2) (a, b, z))
    (sub : ∀ a b c z, 0 ≤ σ*(b-a) → 0 ≤ σ*(c-b) → freq z = 1 →
      Segment g a c z (tube 1) →
      q a c z ≤ q a b z * q b c (dflow g a b z))
    (step : ∀ t, ∀ θ ∈ shell 3, ∃ u, 1 ≤ σ*(u-t) ∧ q t u (horLift s h t θ) < 0.5) :
    ∃ δ > 0, ∃ B > 0, ∀ a b z, 0 ≤ σ*(b-a) → freq z = 1 →
      Segment g a b z (tube 1) →
      q a b z ≤ B * Real.exp (-δ * |b-a|) := /-impl-/ by
  obtain ⟨d, rfl⟩ : ∃ d : Side, d.sign = σ := by
    rcases (abs_eq zero_le_one).mp hs with rfl|rfl
    · exact ⟨.outer, rfl⟩
    · exact ⟨.inner, rfl⟩
  obtain ⟨δ, hδ, B, hB, H⟩ := ray_decay d g q whole (.all (seg_subtests nonneg sub)) (by
    intro t
    obtain ⟨k, a, ht⟩ := exists_cv_mod t cy.pos
    refine ⟨_, a, ht, g, whole, q a, cy.periodic.ray cy.g2 k, whole_outer, ?_, ?_⟩
    · intro u b z z₀ hu hz _ hab seg
      exact periodic_cost_cv q per ht hu hz (cont a b z₀ hab seg.1 seg.2)
    · intro z tr _
      obtain ⟨θ, hθ, rfl⟩ := tr.lift cy attract
      obtain ⟨u, ge, lt⟩ := step a θ hθ
      exact ⟨u, zero_lt_one.trans_le ge, lt.trans (by norm_num)⟩)
  exact ⟨δ, hδ, B, hB, fun _ _ _ hab f seg =>
    Ev.const_iff.mp H _ _ _ hab ⟨⟨f, seg⟩, fun _ _ => trivial⟩⟩

-- begin internal

/-! ### One-sided frequency estimates -/

theorem log_split {a b c : ℝ} {z : Phase 3}
    (seg : Segment g a c z D) (hb : b ∈ uIcc a c) :
    Real.log (factor g a c z) =
      Real.log (factor g a b z) + Real.log (factor g b c (dflow g a b z)) := by
  have ab := (seg.mono hb).flows
  have bc := ab.dchange seg.flows
  rw [← Real.log_mul ab.factor_pos.ne' bc.factor_pos.ne', mul_comm, ab.factor_trans bc]

theorem over_atTop {l l' : ℝ} (h : l < l') (C : ℝ) :
    ∀ᶠ t in atTop, l*t + C < l'*t := by
  filter_upwards [(tendsto_id.const_mul_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop C)]
    with t ht
  rw [← lt_sub_iff_add_lt', ← sub_mul]
  exact ht

theorem tiny : exp (-1) < 0.5 := by
  rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
  exact lt_of_eq_of_lt (by norm_num) (Real.add_one_lt_exp (show (1:ℝ) ≠ 0 from one_ne_zero))

theorem of_exp_bound {x B y : ℝ} (pos : 0 < B) (h : exp x ≤ B * exp y) :
    x ≤ Real.log B + y :=
  exp_le_exp.mp (by rwa [exp_add, exp_log pos])

-- end internal

/-- Lift a one-sided generator frequency estimate to *all* segments. -/
public theorem HorGain.segments (gain : HorGain s g h μ)
    (cy : HorCycle s g L h) (attract : Attracts s g h) :
    ∃ u > μ, ∃ C : ℝ, ∀ a b z, 0 ≤ s.sign * (b-a) →
      Segment g a b z (tube 1) →
      u * |b-a| - C ≤ Real.log (factor g a b z) := /-impl-/ by
  obtain ⟨μ', lt, C, H⟩ := gain
  let q := fun a b z => exp (μ * (s.sign*(b-a)) - Real.log (factor g a b z))
  obtain ⟨δ, hδ, B, hB, h⟩ := cy.decay attract s.sign s.sign_abs q
    (fun a b z => by simp only [q, add_sub_add_right_eq_sub, cy.periodic.factor])
    (fun _ _ _ _ _ _ => (exp_pos _).le)
    (fun _ _ _ _ _ seg =>
      (ContinuousAt.sub
        (continuousAt_const.mul (continuousAt_const.mul
          (continuousAt_id.snd.fst.sub continuousAt_id.fst)))
        (seg.flows.factor_reg.continuousAt.log seg.flows.factor_pos.ne')).rexp)
    (by
      intro a b c z ab bc _ seg
      have ac : 0 ≤ s.sign*(c-a) := by
        simpa only [← mul_add, sub_add_sub_cancel] using add_nonneg bc ab
      unfold q
      rw [log_split seg ((Side.sign_uIcc ac).mpr ⟨ab, bc⟩), ← exp_add, ← add_sub_add_comm,
        ← mul_add, ← mul_add, sub_add_sub_cancel'])
    (by
      intro t θ hθ
      obtain ⟨x, hx, hx'⟩ := ((eventually_ge_atTop 1).and (over_atTop lt (1+C))).exists
      let b := t + s.sign*x
      have e : s.sign*(b-t) = x := by rw [add_sub_cancel_left, s.sign_cancel]
      have ab : 0 ≤ s.sign*(b-t) := e.ge.trans' (zero_le_one.trans hx)
      refine ⟨b, hx.trans e.ge, (exp_lt_exp.mpr ?_).trans tiny⟩
      have h := H t b ab θ hθ
      rw [← Side.sign_mul_of_nonneg ab, e] at h
      rw [e]
      linarith only [hx', h])
  refine ⟨μ+δ, lt_add_of_pos_right _ hδ, Real.log B, fun a b z hab seg => ?_⟩
  have h' := of_exp_bound hB (h _ _ _ hab (seg_dir seg).1 (seg_dir seg).2)
  rw [Side.sign_mul_of_nonneg hab, seg.flows.factor_dir] at h'
  linarith only [h']

/-! ## Auxiliary tools for two-sided costs -/

public theorem DriftMean.of_shift {F : ℝ → ℝ} (hf : Continuous F)
    {L μ : ℝ} (pos : 0 < L) (shift : ∀ t, F (t+L) - F t = μ*L) :
    DriftMean μ F := /-impl-/ by
  let q t := |F t - μ*t|
  have cont : Continuous q := (hf.sub (continuous_const.mul continuous_id)).abs
  have per : Function.Periodic q L := by
    intro t
    unfold q
    rw [sub_eq_iff_eq_add'.mp (shift t), mul_add, add_sub_add_right_eq_sub]
  obtain ⟨B, hB⟩ := (per.compact_of_continuous pos.ne' cont).bddAbove
  exact ⟨B, fun t => hB (mem_range_self t)⟩

variable {N S : Orbit}

-- begin internal

theorem drift_cv {F : ℋ (ℝ → ℝ)} {c t u : ℋ ℝ} {a b : ℝ}
    (h : DriftFreeze F c μ) (ht : Cv (t-c) a) (hu : Cv (u-c) b) :
    Cv (F u-F t) (μ*b - μ*a) := by
  simpa only [sub_sub_sub_cancel_right] using
    show Cv ((F u-F c)-(F t-F c)) _ from (h hu).sub (h ht)

theorem freeze_linear {c x : ℋ ℝ} (hx : Cv x μ) :
    DriftFreeze (fun t => x*t) c μ := by
  intro _ _ ht
  simp only [← mul_sub]
  exact hx.mul ht

theorem drift_bound {F : ℝ → ℝ} (h : DriftMean μ F) :
    ∃ B : ℝ, ∀ a b, |(F b-F a) - μ*(b-a)| ≤ B := by
  obtain ⟨K, h⟩ := h
  refine ⟨K+K, fun a b => ?_⟩
  rw [mul_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

theorem drift_linear (μ : ℝ) : DriftMean μ (fun t => μ*t) :=
  ⟨0, fun _ => by rw [sub_self, abs_zero]⟩

theorem NorthSouth.tile (ns : NorthSouth g L h N S) (n : ℕ) :
    NorthSouth g (n*L) h N S :=
  { ns with north := ns.north.tile n, south := ns.south.tile n }

/-- Good generator steps from pole steps. Off north, wait till integer-period
points are so close to the sink that each period costs < r, for some r < 1. -/
theorem NorthSouth.good_step (ns : NorthSouth g L h N S) (pos : 0 < L)
    (q : ℝ → ℝ → X 3 → ℝ)
    (nonneg : ∀ a b θ, 0 ≤ q a b θ)
    (sub : ∀ a b c, a ≤ b → b ≤ c → ∀ θ ∈ shell 3,
      q a c θ ≤ q a b θ * q b c (horFlow .inner g h a b θ))
    (per : Function.Periodic (fun b => q b (b+L)) L)
    (a : ℝ)
    (cont : ContinuousAt (q a (a+L)) (S.ang a))
    (north : q a (a+L) (N.ang a) < 1)
    (south : q a (a+L) (S.ang a) < 1)
    (θ) (mem : θ ∈ shell 3) :
    ∃ b > a, q a b θ < 1 := by
  by_cases he : θ = N.ang a
  · subst θ
    exact ⟨_, lt_add_of_pos_right _ pos, north⟩
  let t := fun k : ℕ => a+k*L
  obtain ⟨r, lt, hr⟩ := exists_between south
  have cheap : ∀ᶠ k in atTop, q a (a+L) (horFlow .inner g h a (t k) θ) < r :=
    (cont.tendsto.comp (ns.late pos mem he)).eventually (gt_mem_nhds lt)
  have sum : Summable (fun k => q a (t k) θ) := by
    apply summable_of_ratio_norm_eventually_le hr
    filter_upwards [cheap] with k hk
    have succ : t (k+1) = t k + L := by
      unfold t
      rw [Nat.cast_succ, add_mul, one_mul, add_assoc]
    have ge : a ≤ t k := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pos.le)
    have period : q (t k) (t k + L) = q a (a+L) := by
      simpa only [nsmul_eq_mul] using per.nsmul k a
    rw [Real.norm_of_nonneg (nonneg ..), Real.norm_of_nonneg (nonneg ..), succ, mul_comm r]
    apply (sub _ _ _ ge (le_add_of_nonneg_right pos.le) _ mem).trans
    rw [period]
    exact mul_le_mul_of_nonneg_left hk.le (nonneg ..)
  have late : Tendsto t atTop atTop := tendsto_atTop_add_const_left _ _ (tendsto_multiples pos)
  obtain ⟨k, hk, h⟩ := ((late.eventually (eventually_gt_atTop a)).and
    (sum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨_, hk, h⟩

/-! ## Two-sided frequency estimates -/

/-- Frequency cost for staying strictly within two moving log-rate bounds
with primitives F G: penalize whichever of the two tests does worse. -/
def freqCost (g : GField) (F G : ℝ → ℝ) (a b : ℝ) (z : Phase 3) :=
  exp (max (F b-F a - log (factor g a b z)) (log (factor g a b z) - (G b-G a)))

theorem freqCost_sub (F G : ℝ → ℝ) {a b c : ℝ} {z : Phase 3}
    (ab : a ≤ b) (bc : b ≤ c) (seg : Segment g a c z (tube 1)) :
    freqCost g F G a c z ≤ freqCost g F G a b z * freqCost g F G b c (dflow g a b z) := by
  unfold freqCost
  rw [log_split seg (mem_uIcc_of_le ab bc), ← exp_add, exp_le_exp]
  refine max_le ?_ ?_
  · rw [← sub_add_sub_cancel' (F b) (F a) (F c), add_sub_add_comm]
    exact add_le_add (le_max_left ..) (le_max_left ..)
  · rw [← sub_add_sub_cancel' (G b) (G a) (G c), add_sub_add_comm]
    exact add_le_add (le_max_right ..) (le_max_right ..)

theorem freqCost_lt {a b : ℝ} {z : Phase 3} :
    freqCost g (fun t => lo*t) (fun t => hi*t) a b z < 1 ↔
      log (factor g a b z) ∈ Ioo (lo*(b-a)) (hi*(b-a)) := by
  rw [freqCost, exp_lt_one_iff, max_lt_iff, sub_neg, sub_neg, mem_Ioo, mul_sub, mul_sub]

def FreqTest (g : GField) (lo hi a : ℝ) (z : Phase 3) :=
  ∃ b > a, log (factor g a b z) ∈ Ioo (lo*(b-a)) (hi*(b-a))

theorem Freq.test (f : Freq g (tube 1) lo hi)
    (a z) (tr : Trapped g a z) : FreqTest g lo hi a z := by
  obtain ⟨l, hl, u, hu, B, h⟩ := f
  obtain ⟨x, hx, xl, xu⟩ := ((eventually_gt_atTop 0).and
    ((over_atTop hl B).and (over_atTop hu B))).exists
  have ab : a < a+x := lt_add_of_pos_right _ hx
  obtain ⟨h₁, h₂⟩ := h _ _ _ ab.le (tr.2 _)
  refine ⟨a+x, ab, ?_⟩
  rw [add_sub_cancel_left] at h₁ h₂ ⊢
  exact ⟨(lt_sub_iff_add_lt.mpr xl).trans_le h₁, h₂.trans_lt xu⟩

/-- Frequency window criterion. Around any center, freeze: rays (including
frequencies) converge, F G have limiting slopes l u. Need a single forward
step on each trapped limiting trajectory with mean log frequency strictly between
l and u. Then throughout the system we get strict log-frequency bounds with
respect to F G. As for `ray_decay`, segments can be restricted to a region. -/
theorem freq_estimate {g : ℋ GField} (F G : ℋ (ℝ → ℝ)) (p : ℋ Region)
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, ∃ a, Cv (t-c) a ∧
      ∃ g₀ p₀ l u, RayCmp g c g₀ ∧ OuterLimit p c p₀ ∧
        DriftFreeze F c l ∧ DriftFreeze G c u ∧
        ∀ z, Trapped g₀ a z → (∀ b, p₀ b (dflow g₀ a b z)) → FreqTest g₀ l u a z) :
    ∃ δ > 0, ∃ C : ℝ, Ev (∀ a b z, a ≤ b → Segment g a b z (tube 1) → StaysIn p g a b z →
      F b-F a + δ*(b-a) - C ≤ Real.log (factor g a b z) ∧
      Real.log (factor g a b z) ≤ G b-G a - δ*(b-a) + C) := by
  have sub : Ev (Subtests Side.outer.sign (Allowed g p) (dflow g) (freqCost g F G)) := by
    refine .all (seg_subtests (fun _ _ _ _ _ _ => (exp_pos _).le) ?_)
    intro a b c z ab bc _ seg
    simp only [Side.sign, one_mul, sub_nonneg] at ab bc
    exact freqCost_sub _ _ ab bc seg
  obtain ⟨δ, hδ, B, hB, h⟩ := ray_decay .outer g _ p sub (by
    intro t
    obtain ⟨c, a, ht, g₀, p₀, l, r, cmp, outer, ff, gg, step⟩ := freeze t
    refine ⟨c, a, ht, g₀, p₀, freqCost g₀ (fun b => l*b) (fun b => r*b) a, cmp, outer, ?_, ?_⟩
    · intro u b z z₀ hu hz seg _ seg₀
      have lf := (cmp.limit ht hu hz seg).2.2.log seg₀.2.flows.factor_pos.ne'
      exact (((drift_cv ff ht hu).sub lf).max (lf.sub (drift_cv gg ht hu))).rexp
    · intro z tr stay
      obtain ⟨b, ab, test⟩ := step z tr stay
      exact ⟨b, mul_pos zero_lt_one (sub_pos.mpr ab), freqCost_lt.mpr test⟩)
  refine ⟨δ, hδ, Real.log B, ?_⟩
  evt [h]
  intro a b z ab seg stay
  have stay' : StaysIn p g a b (dir z) := by
    intro u hu
    rw [(seg.mono hu).flows.dflow_dir]
    exact stay _ hu
  have dur := mul_nonneg zero_le_one (sub_nonneg.mpr ab)
  have ip := of_exp_bound hB (h a b _ dur ⟨seg_dir seg, stay'⟩)
  rw [max_le_iff, seg.flows.factor_dir, abs_of_nonneg (sub_nonneg.mpr ab)] at ip
  constructor
  · linarith only [ip.1]
  · linarith only [ip.2]

theorem stays_whole (a b z) : StaysIn whole g a b z :=
  fun _ _ => trivial

theorem freq_uniform {g : ℋ GField}
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, ∃ a, Cv (t-c) a ∧
      ∃ g₀, RayCmp g c g₀ ∧ ∀ z, Trapped g₀ a z → FreqTest g₀ lo hi a z) :
    ∃ l > lo, ∃ u < hi, ∃ B : ℝ,
      Ev (∀ a b z, a ≤ b → Segment g a b z (tube 1) →
        l * (b-a) - B ≤ Real.log (factor g a b z) ∧
        Real.log (factor g a b z) ≤ u * (b-a) + B) := by
  obtain ⟨δ, hδ, C, h⟩ := freq_estimate (g := g) (fun t => lo*t) (fun t => hi*t) whole (by
    intro t
    obtain ⟨c, a, ht, g₀, cmp, test⟩ := freeze t
    exact ⟨c, a, ht, g₀, whole, lo, hi, cmp, whole_outer, freeze_linear cv_const,
      freeze_linear cv_const, fun z tr _ => test z tr⟩)
  refine ⟨lo+δ, lt_add_of_pos_right _ hδ, hi-δ, sub_lt_self _ hδ, C, ?_⟩
  simpa only [stays_whole, true_implies, ← mul_sub, ← add_mul, ← sub_mul] using h

theorem freq_of_trapped (pos : 0 < L) (per : Periodic g L) (good : GoodSide 2 s g)
    (test : ∀ a z, Trapped g a z → FreqTest g lo hi a z) :
    Freq g (tube 1) lo hi := by
  unfold Freq
  simpa only [Ev.const_iff] using freq_uniform (g := g) (lo := lo) (hi := hi) (by
    intro t
    obtain ⟨k, a, ht⟩ := exists_cv_mod t pos
    exact ⟨_, a, ht, g, per.ray good k, test a⟩)

theorem IsOrbit.log_period (o : IsOrbit g L N) (t : ℝ) :
    Real.log (factor g t (t+L) (dir (N.p t))) = -N.κ*L := by
  have f := o.flows t (t+L)
  have h := f.freq_flow
  rw [o.flow, o.shift, freq_dil (exp_pos _).le] at h
  rw [f.factor_dir, ← mul_right_cancel₀ (o.freq_pos t).ne' h, Real.log_exp]

theorem HorCycle.liftSeg (cy : HorCycle s g L h) (a b : ℝ) {θ : X 3} (hne : θ ≠ 0) :
    Seg g a b (horLift s h a θ) :=
  ⟨cy.h2.freq_lift (by decide) (mem_univ _) hne,
   cy.h2.segment_lift cy.g2 a b hne⟩

-- end internal

/-- `Freq` from strict frequency tests on generator segments. As with
`HorCycle.decay`, the particular cutoffs in this periodic API aren't essential. -/
public theorem Freq.of_generators (cy : HorCycle s g L h) (attract : Attracts s g h)
    (step : ∀ t, ∀ θ ∈ shell 3, ∃ u ≥ t+1,
      Real.log (factor g t u (horLift s h t θ)) ∈
        Set.Ioo (lo*(u-t)+1) (hi*(u-t)-1)) :
    Freq g (tube 1) lo hi := /-impl-/ by
  apply freq_of_trapped cy.pos cy.periodic cy.g2
  intro a z tr
  obtain ⟨θ, hθ, rfl⟩ := tr.lift cy attract
  obtain ⟨b, hb, hb'⟩ := step a θ hθ
  exact ⟨b, (lt_add_one a).trans_le hb,
    (lt_add_one _).trans hb'.1, hb'.2.trans (sub_one_lt _)⟩

/-- North-south: the two pole frequency rates suffice. -/
public theorem NorthSouth.freq (ns : NorthSouth g L h N S)
    (cy : HorCycle .inner g L h) (attract : Attracts .inner g h)
    (n : - N.κ ∈ Set.Ioo lo hi) (s : - S.κ ∈ Set.Ioo lo hi) :
    Freq g (tube 1) lo hi := /-impl-/ by
  apply freq_of_trapped cy.pos cy.periodic cy.g2
  intro a z tr
  obtain ⟨θ, m, rfl⟩ := tr.lift cy attract
  let q t u θ := freqCost g (fun t => lo*t) (fun t => hi*t) t u (horLift .inner h t θ)
  have pole {P} (o : IsOrbit g L P) (on : P.On .inner h) (k : -P.κ ∈ Ioo lo hi) :
      q a (a+L) (P.ang a) < 1 := by
    apply freqCost_lt.mpr
    rw [← (on a).2, o.log_period, add_sub_cancel_left]
    exact ⟨mul_lt_mul_of_pos_right k.1 cy.pos, mul_lt_mul_of_pos_right k.2 cy.pos⟩
  suffices ∃ b > a, q a b θ < 1 by
    obtain ⟨b, ab, lt⟩ := this
    exact ⟨b, ab, freqCost_lt.mp lt⟩
  refine ns.good_step cy.pos q (fun _ _ _ => (exp_pos _).le) ?_ ?_ a ?_
    (pole ns.north ns.liftN n) (pole ns.south ns.liftS s) θ m
  · intro a b c ab bc θ hθ
    have ne := ne_zero_of_mem_shell hθ
    unfold q
    rw [← cy.h2.dflow_lift cy.g2 _ _ ne]
    exact freqCost_sub _ _ ab bc (cy.liftSeg a c ne).2
  · intro t
    funext θ
    simp only [q, freqCost, cy.periodic.factor, cy.horPeriodic.lift, ← mul_sub, add_sub_cancel_left]
  · have ne := ne_zero_of_mem_shell (ns.liftS a).1
    have c : ContinuousAt (horLift .inner h a) (S.ang a) :=
      (cy.h2.reg_lift (j := 1) le_rfl (mem_univ a) ne).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    have f := (cy.liftSeg a (a+L) ne).2.flows
    have lf : ContinuousAt (fun θ => log (factor g a (a+L) (horLift .inner h a θ))) (S.ang a) :=
      (f.factor_reg.continuousAt.log f.factor_pos.ne').comp
        (f := fun η => (a, (a+L), horLift .inner h a η))
        (continuousAt_const.prodMk (continuousAt_const.prodMk c))
    exact ((continuousAt_const.sub lf).max (lf.sub continuousAt_const)).rexp

/-! ### Frequency transfer by freezing -/

/-- If in every frozen model we have `Freq`, we get `Freq` itself with
standard witnesses (no uniformity of the limiting estimates required!). -/
public theorem Freq.uniform {g : ℋ GField} {lo hi : ℝ}
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ a, Cv (t-c) a) ∧
      ∃ g₀, RayCmp g c g₀ ∧ Freq g₀ (tube 1) lo hi) :
    ∃ l > lo, ∃ u < hi, ∃ B : ℝ,
      Ev (∀ a b z, a ≤ b → Segment g a b z (tube 1) →
        l * (b-a) - B ≤ Real.log (factor g a b z) ∧
        Real.log (factor g a b z) ≤ u * (b-a) + B) := /-impl-/ by
  apply freq_uniform
  intro t
  obtain ⟨c, ⟨a, ht⟩, g₀, cmp, f⟩ := freeze t
  exact ⟨c, a, ht, g₀, cmp, f.test a⟩

public theorem Freq.persist {g : ℋ GField} {lo hi : ℝ} {l u : ℋ ℝ}
    (hl : Cv l lo) (hu : Cv u hi)
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ a, Cv (t-c) a) ∧
      ∃ g₀, RayCmp g c g₀ ∧ Freq g₀ (tube 1) lo hi) :
    Ev (Freq g (tube 1) l u) := /-impl-/ by
  obtain ⟨x, lx, y, ly, B, H⟩ := Freq.uniform freeze
  evt [H, cv_lt hl lx, cv_gt hu ly] with H h₁ h₂
  exact ⟨x, h₁, y, h₂, B, H⟩

/-- Variable-rate version using drifting primitives. No uniformity required
on their global discrepancy from linear functions. -/
public theorem Freq.vary {g : ℋ GField} {lo hi : ℋ ℝ}
    (F G : ℋ (ℝ → ℝ)) (loMean : Ev (DriftMean lo F)) (hiMean : Ev (DriftMean hi G))
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ a, Cv (t-c) a) ∧
      ∃ g₀ l u, RayCmp g c g₀ ∧ DriftFreeze F c l ∧ DriftFreeze G c u ∧
        Freq g₀ (tube 1) l u) :
    Ev (Freq g (tube 1) lo hi) := /-impl-/ by
  obtain ⟨δ, hδ, C, H⟩ := freq_estimate (g := g) F G whole (by
    intro t
    obtain ⟨c, ⟨a, ht⟩, g₀, l, u, cmp, ff, gg, h⟩ := freeze t
    exact ⟨c, a, ht, g₀, whole, l, u, cmp, whole_outer, ff, gg,
      fun z tr _ => h.test a z tr⟩)
  evt [loMean, hiMean, H]
  obtain ⟨K, hK⟩ := drift_bound loMean
  obtain ⟨J, hJ⟩ := drift_bound hiMean
  refine ⟨lo+δ, lt_add_of_pos_right _ hδ, hi-δ, sub_lt_self _ hδ, C + max K J,
    fun a b z ab seg => ?_⟩
  obtain ⟨l, u⟩ := H a b z ab seg (stays_whole _ _ _)
  constructor
  · linarith only [l, (abs_le.mp (hK a b)).1, le_max_left K J]
  · linarith only [u, (abs_le.mp (hJ a b)).2, le_max_right K J]

-- begin internal

/-! ## Tangent growth estimates -/

structure HorOK (s : Side) (g : GField) (h : Horizon) : Prop where
  good : GoodSide 2 s g
  hor : IsHorizon 2 s g univ h

theorem HorCycle.ok (cy : HorCycle s g L h) : HorOK s g h :=
  ⟨cy.g2, cy.h2⟩

namespace HorOK

variable (r : HorOK s g h) {θ : X 3}
include r

theorem mem (a b : ℝ) (m : θ ∈ shell 3) : horFlow s g h a b θ ∈ shell 3 :=
  r.hor.flow_mem r.good a b (ne_zero_of_mem_shell m)

theorem self (a : ℝ) (m : θ ∈ shell 3) : horFlow s g h a a θ = θ :=
  (r.hor.flow_self (mem_univ _) (ne_zero_of_mem_shell m)).trans (ang_of_mem m)

theorem trans (a b c : ℝ) (ne : θ ≠ 0) :
    horFlow s g h b c (horFlow s g h a b θ) = horFlow s g h a c θ :=
  r.hor.flow_trans r.good a b c ne

theorem symm (a b : ℝ) (m : θ ∈ shell 3) :
    horFlow s g h b a (horFlow s g h a b θ) = θ :=
  (r.trans a b a (ne_zero_of_mem_shell m)).trans (r.self a m)

theorem reg (a b : ℝ) (ne : θ ≠ 0) : CAt 1 (horFlow s g h a b) θ :=
  (r.hor.reg_flow r.good a b ne).comp θ (f := fun η => (a, b, η))
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))

theorem diff (a b : ℝ) (ne : θ ≠ 0) : DifferentiableAt ℝ (horFlow s g h a b) θ :=
  (r.reg a b ne).differentiableAt (by decide)

theorem diff_trans (a b c : ℝ) (ne : θ ≠ 0) :
    (fderiv ℝ (horFlow s g h b c) (horFlow s g h a b θ)).comp
      (fderiv ℝ (horFlow s g h a b) θ) = fderiv ℝ (horFlow s g h a c) θ := by
  have ne' := ne_zero_of_mem_shell (r.hor.flow_mem r.good a b ne)
  rw [← fderiv_comp _ (r.diff _ _ ne') (r.diff _ _ ne)]
  exact EventuallyEq.fderiv_eq ((eventually_ne_nhds ne).mono fun _ h => r.trans a b c h)

end HorOK

def tangentNorm (s : Side) (g : GField) (h : Horizon) (a b : ℝ) (θ : X 3) :=
  max ‖fderiv ℝ (horFlow s g h a b) θ‖
    ‖fderiv ℝ (horFlow s g h b a) (horFlow s g h a b θ)‖

def growthCost (s : Side) (g : GField) (h : Horizon) (F : ℝ → ℝ)
    (a b : ℝ) (θ : X 3) :=
  tangentNorm s g h a b θ * exp (F a-F b)

theorem HorOK.deriv_cont (r : HorOK s g h) (a b : ℝ) {θ : X 3} (ne : θ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × X 3 =>
      fderiv ℝ (horFlow s g h p.1 p.2.1) p.2.2) (a, b, θ) :=
  flow_jac_continuous _ (r.hor.reg_flow r.good a b ne)

theorem HorOK.tangent_cont (r : HorOK s g h) (a b : ℝ) {θ : X 3} (ne : θ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × X 3 =>
      tangentNorm s g h p.1 p.2.1 p.2.2) (a, b, θ) := by
  refine (r.deriv_cont a b ne).norm.max ?_
  have ne' := ne_zero_of_mem_shell (r.hor.flow_mem r.good a b ne)
  have c : ContinuousAt (fun p : ℝ × ℝ × X 3 =>
      (p.2.1, p.1, horFlow s g h p.1 p.2.1 p.2.2)) (a, b, θ) :=
    continuousAt_id.snd.fst.prodMk
      (continuousAt_id.fst.prodMk (r.hor.reg_flow r.good a b ne).continuousAt)
  exact ((r.deriv_cont b a ne').norm.comp_of_eq c rfl :)

theorem tangent_nonneg (a b θ) : 0 ≤ tangentNorm s g h a b θ :=
  (norm_nonneg _).trans (le_max_left ..)

theorem growth_nonneg (F a b θ) : 0 ≤ growthCost s g h F a b θ :=
  mul_nonneg (tangent_nonneg ..) (exp_pos _).le

theorem HorOK.cost_sub (r : HorOK s g h) (F) (a b c : ℝ) {θ : X 3}
    (m : θ ∈ shell 3) :
    growthCost s g h F a c θ ≤ growthCost s g h F a b θ *
      growthCost s g h F b c (horFlow s g h a b θ) := by
  unfold growthCost
  rw [mul_mul_mul_comm, ← exp_add, sub_add_sub_cancel]
  refine mul_le_mul_of_nonneg_right (max_le ?_ ?_) (exp_pos _).le
  · rw [← r.diff_trans a b c (ne_zero_of_mem_shell m), mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      (mul_le_mul (le_max_left ..) (le_max_left ..) (norm_nonneg _) (tangent_nonneg ..))
  · rw [← r.diff_trans c b a (ne_zero_of_mem_shell (r.mem _ _ m)),
      r.trans _ _ _ (ne_zero_of_mem_shell m)]
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    refine mul_le_mul (le_max_right ..) ?_ (norm_nonneg _) (tangent_nonneg ..)
    rw [← r.trans a b c (ne_zero_of_mem_shell m)]
    exact le_max_right ..

/-- One-dimensional step test from a fixed initial angle and time.
The cost stays bounded in finite time; some finite forward step costs < 1
(in the limit). -/
def StepLimit (q : ℋ (ℝ → ℝ)) (t : ℋ ℝ) :=
  (∀ (u : ℋ ℝ) (d), Cv (u-t) d → ∃ v, Cv (q u) v) ∧
    ∃ d > 0, ∃ y < 1, Cv (q (t+d)) y

theorem StepLimit.of_center {q : ℋ (ℝ → ℝ)} {t c : ℋ ℝ} {a : ℝ}
    (ht : Cv (t-c) a) (w : ℝ → ℝ)
    (cv : ∀ {u : ℋ ℝ} {b}, Cv (u-c) b → Cv (q u) (w b))
    (step : ∃ b > a, w b < 1) :
    StepLimit q t := by
  obtain ⟨b, hb, hq⟩ := step
  exact ⟨fun _ _ hx => ⟨_, cv (cv_slide ht hx)⟩, b-a, sub_pos.mpr hb, _, hq, cv (cv_from ht b)⟩

/-- Growth on an invariant set of generators (all, or a single one).
Use a two-direction cost: test only forward steps, but take both tangent
norms (forward and backward); ask that even their max is small compared
with the increment of a prescribed drift (exponentiated). -/
theorem growth_from_steps {g : ℋ GField} {h : ℋ Horizon} {μ : ℋ ℝ}
    (reg : Ev (HorOK s g h)) (F : ℋ (ℝ → ℝ)) (mean : Ev (DriftMean μ F))
    (A : ℋ (ℝ → X 3 → Prop))
    (mem : Ev (∀ t θ, A t θ → θ ∈ shell 3))
    (inv : Ev (∀ t u θ, A t θ → A u (horFlow s g h t u θ)))
    (local_step : ∀ t : ℋ ℝ, ∀ θ : ℋ (X 3), Ev (A t θ) →
      StepLimit (fun u => growthCost s g h F t u θ) t) :
    Ev (∃ ν < μ, ∃ C > 0, ∀ t u θ, A t θ →
      ‖fderiv ℝ (horFlow s g h t u) θ‖ ≤ C * exp (ν * |u-t|)) := by
  obtain ⟨δ, hδ, B, hB, bound⟩ := test_decay .outer (fun t _ => A t)
    (horFlow s g h) (growthCost s g h F)
    (by
      evt [reg, mem, inv]
      exact {
        start := fun m => reg.self _ (mem _ _ m)
        restrict := fun m _ _ => ⟨inv _ _ _ m,
          reg.trans _ _ _ (ne_zero_of_mem_shell (mem _ _ m))⟩
        nonneg := fun _ _ _ _ _ => growth_nonneg ..
        sub := fun _ _ _ _ _ _ m => reg.cost_sub _ _ _ _ (mem _ _ m)
      })
    (fun t u θ _ m => (local_step t θ m).1 u)
    (by
      intro t θ trap
      simpa only [Side.sign, one_mul] using (local_step t θ (trap 0)).2)
  evt [reg, mem, inv, bound, mean]
  obtain ⟨K, hK⟩ := drift_bound mean
  have forward (a b θ) (le : a ≤ b) (m : A a θ) :
      tangentNorm s g h a b θ ≤ B * exp K * exp ((μ-δ)*|b-a|) := by
    rw [← mul_le_mul_iff_left₀ (exp_pos (F a-F b))]
    apply (bound _ _ _ (by rwa [Side.sign, one_mul, sub_nonneg]) m).trans
    rw [mul_assoc B, mul_assoc B, ← exp_add, ← exp_add, abs_of_nonneg (sub_nonneg.mpr le)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB.le
    linarith only [(abs_le.mp (hK a b)).2]
  refine ⟨μ-δ, sub_lt_self _ hδ, B*exp K, mul_pos hB (exp_pos _), fun t u θ m => ?_⟩
  rcases le_total t u with le | le
  · exact (max_le_iff.mp (forward _ _ _ le m)).1
  have h := (max_le_iff.mp (forward _ _ _ le (inv _ _ _ m))).2
  rwa [reg.symm _ _ (mem _ _ m), abs_sub_comm] at h

theorem growth_all {g : ℋ GField} {h : ℋ Horizon} {μ : ℋ ℝ}
    (reg : Ev (HorOK s g h)) (F : ℋ (ℝ → ℝ)) (mean : Ev (DriftMean μ F))
    (local_step : ∀ t : ℋ ℝ, ∀ θ : ℋ (X 3), Ev (θ ∈ shell 3) →
      StepLimit (fun u => growthCost s g h F t u θ) t) :
    Ev (HorGrowth s g h μ) :=
  growth_from_steps reg F mean (fun _ θ => θ ∈ shell 3) (.all (fun _ _ => id))
    (reg.mono fun r t u _ => r.mem t u) local_step

def CheapTail (s : Side) (g : GField) (h : Horizon) (μ a : ℝ) (θ : X 3) :=
  ∀ᶠ d in atTop, growthCost s g h (fun t => μ*t) a (a+d) θ < 1

theorem cheap_tail {ν a : ℝ} {θ : X 3} (lt : ν < μ) (C : ℝ)
    (bound : ∀ b, tangentNorm s g h a b θ ≤ C * exp (ν * |b-a|)) :
    CheapTail s g h μ a θ := by
  filter_upwards [eventually_ge_atTop 0, eventually_small_exp (sub_neg.mpr lt) C zero_lt_one]
    with d hd hd'
  apply (mul_le_mul_of_nonneg_right (bound _) (exp_pos _).le).trans_lt
  dsimp only
  rw [mul_assoc, ← exp_add, add_sub_cancel_left, abs_of_nonneg hd, mul_add,
    ← sub_sub, sub_self, zero_sub, ← sub_eq_add_neg, ← sub_mul]
  exact hd'

theorem PoleGrowth.cheap (gr : PoleGrowth g h N μ)
    (a : ℝ) (flow : ∀ b, horFlow .inner g h a b (N.ang a) = N.ang b) :
    CheapTail .inner g h μ a (N.ang a) := by
  obtain ⟨ν, lt, C, H⟩ := gr
  refine cheap_tail lt C fun b => max_le (H a b) ?_
  rw [flow, abs_sub_comm]
  exact H b a

-- end internal

/-- Tangent growth too need only be tested on poles. -/
public theorem NorthSouth.growth (ns : NorthSouth g L h N S)
    (cy : HorCycle .inner g L h)
    (gn : PoleGrowth g h N μ) (gs : PoleGrowth g h S μ) :
    HorGrowth .inner g h μ := /-impl-/ by
  let q := growthCost .inner g h (fun t => μ*t)
  have per (a b) : q (a+L) (b+L) = q a b := by
    funext θ
    simp only [q, growthCost, tangentNorm, cy.horPeriodic.hor_flow cy.periodic,
      ← mul_sub, add_sub_add_right_eq_sub]
  have cont (a b) (θ) (m : θ ∈ shell 3) :
      ContinuousAt (fun p : ℝ × ℝ × X 3 => q p.1 p.2.1 p.2.2) (a, b, θ) :=
    (cy.ok.tangent_cont a b (ne_zero_of_mem_shell m)).mul
      (((continuousAt_const.mul continuousAt_id.fst).sub
        (continuousAt_const.mul continuousAt_id.snd.fst)).rexp)
  apply Ev.const_iff.mp
  refine growth_all (.all cy.ok) (fun t => μ*t) (.all (drift_linear μ)) ?_
  intro t θ m
  obtain ⟨k, a, ht⟩ := exists_cv_mod t cy.pos
  obtain ⟨θ₀, m₀, hθ⟩ := exists_cv_mem (isCompact_shell 3) m
  refine StepLimit.of_center ht (fun b => q a b θ₀) ?_ ?_
  · intro u b hu
    exact periodic_cost_cv q (fun a b x => congrFun (per a b) x) ht hu hθ (cont a b θ₀ m₀)
  · -- Choose a common good period at both poles
    obtain ⟨n, pos, cheapN, cheapS⟩ := ((tendsto_multiples cy.pos).eventually
      ((eventually_gt_atTop 0).and ((gn.cheap a (ns.north.hor ns.liftN a)).and
        (gs.cheap a (ns.south.hor ns.liftS a))))).exists
    refine (ns.tile n).good_step pos q (fun _ _ _ => growth_nonneg ..)
      (fun _ _ _ _ _ _ m => cy.ok.cost_sub _ _ _ _ m) ?_ a ?_ cheapN cheapS θ₀ m₀
    · have p : Function.Periodic (fun b => q b (b+n*L)) L := by
        intro b
        simpa only [add_right_comm b (n*L)] using per b (b+n*L)
      simpa only [nsmul_eq_mul] using p.nsmul n
    · exact (cont _ _ _ (ns.liftS a).1).comp (f := fun η => (a, a+n*L, η))
        (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id))

end Cycles

/-! ### Growth transfer by freezing -/

section Transfer

variable {g : ℋ GField} {s : Side} {h : ℋ Horizon} {L μ : ℋ ℝ} {μ₀ : ℝ}

-- begin internal

variable {c t : ℋ ℝ} {a : ℝ} {g₀ : GField} {L₀ : ℝ} {h₀ : Horizon} {F : ℋ (ℝ → ℝ)}
  {θ : ℋ (X 3)} {θ₀ : X 3}

theorem HorFreeze.step (cmp : HorFreeze s g h c g₀ L₀ h₀)
    (dr : DriftFreeze F c μ₀)
    (ht : Cv (t-c) a) (hθ : Cv θ θ₀) (m : θ₀ ∈ shell 3)
    (cheap : CheapTail s g₀ h₀ μ₀ a θ₀) :
    StepLimit (fun u => growthCost s g h F t u θ) t := by
  refine StepLimit.of_center ht (fun b => growthCost s g₀ h₀ (fun x => μ₀*x) a b θ₀) ?_ ?_
  · intro u b hu
    obtain ⟨_, tr⟩ := cmp.trace
    have ne := ne_zero_of_mem_shell m
    have ne' := ne_zero_of_mem_shell (cmp.cycle.ok.mem a b m)
    have cv := (tr.flow ht hu hθ ne).val
    have w := drift_cv dr hu ht
    exact ((tr.flow_diff ht hu hθ ne).norm.max
      (tr.flow_diff hu ht cv ne').norm).mul w.rexp
  · obtain ⟨d, pos, lt⟩ := ((eventually_gt_atTop 0).and cheap).exists
    exact ⟨a+d, lt_add_of_pos_right _ pos, lt⟩

theorem HorFreeze.step_of_growth (cmp : HorFreeze s g h c g₀ L₀ h₀)
    (dr : DriftFreeze F c μ₀) (gr : HorGrowth s g₀ h₀ μ₀)
    (ht : Cv (t-c) a) (m : Ev (θ ∈ shell 3)) :
    StepLimit (fun u => growthCost s g h F t u θ) t := by
  obtain ⟨θ₀, m₀, hθ⟩ := exists_cv_mem (isCompact_shell 3) m
  apply cmp.step dr ht hθ m₀
  obtain ⟨ν, lt, C, _, H⟩ := gr
  refine cheap_tail lt C fun b => max_le (H _ _ _ m₀) ?_
  rw [abs_sub_comm]
  exact H _ _ _ (cmp.cycle.ok.mem _ _ m₀)

-- end internal

/-- Like `Freq.persist`, but using a stronger freeze (trace ensures
convergence of tangent flows). No periodicity required in the perturbed system. -/
public theorem HorGrowth.persist (rate : Cv μ μ₀)
    (good : Ev (GoodSide 10 s g)) (hor : Ev (IsHorizon 10 s g Set.univ h))
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ a, Cv (t-c) a) ∧
      ∃ g₀ L₀ h₀, HorFreeze s g h c g₀ L₀ h₀ ∧ HorGrowth s g₀ h₀ μ₀) :
    Ev (HorGrowth s g h μ) := /-impl-/ by
  have reg : Ev (HorOK s g h) := by
    evt [good, hor]
    exact ⟨good.of_le (by decide), hor.of_le (by decide)⟩
  refine growth_all reg (fun t => μ*t) (.all (drift_linear _)) ?_
  intro t θ m
  obtain ⟨c, ⟨a, ht⟩, g₀, L₀, h₀, cmp, gr⟩ := freeze t
  exact cmp.step_of_growth (freeze_linear rate) gr ht m

/-- Varying-rate version, as for frequencies. -/
public theorem HorGrowth.vary (F : ℋ (ℝ → ℝ)) (mean : Ev (DriftMean μ F))
    (cy : Ev (HorCycle s g L h))
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ a, Cv (t-c) a) ∧
      ∃ g₀ L₀ h₀, HorFreeze s g h c g₀ L₀ h₀ ∧
        ∃ μ₀, DriftFreeze F c μ₀ ∧ HorGrowth s g₀ h₀ μ₀) :
    Ev (HorGrowth s g h μ) := /-impl-/ by
  apply growth_all (cy.mono fun h => h.ok) F mean
  intro t θ m
  obtain ⟨c, ⟨a, ht⟩, g₀, L₀, h₀, cmp, μ₀, dr, gr⟩ := freeze t
  exact cmp.step_of_growth dr gr ht m

/-- The same technique works for a single pole trajectory. -/
public theorem PoleGrowth.vary {N : ℋ Orbit} (F : ℋ (ℝ → ℝ)) (mean : Ev (DriftMean μ F))
    (cy : Ev (HorCycle .inner g L h))
    (north : Ev (IsOrbit g L N ∧ N.On .inner h))
    (freeze : ∀ t : ℋ ℝ, ∃ c : ℋ ℝ, (∃ a, Cv (t-c) a) ∧
      ∃ g₀ L₀ h₀, HorFreeze .inner g h c g₀ L₀ h₀ ∧
        ∃ μ₀, DriftFreeze F c μ₀ ∧
          ∃ N₀, RefPole N.ang c N₀ ∧ PoleGrowth g₀ h₀ N₀ μ₀) :
    Ev (PoleGrowth g h N μ) := /-impl-/ by
  have h := growth_from_steps (cy.mono fun h => h.ok) F mean (fun t θ => N.ang t = θ)
    (by
      evt [north]
      rintro t _ rfl; exact (north.2 t).1)
    (by
      evt [north]
      rintro t u _ rfl; exact (north.1.hor north.2 t u).symm)
    (by
      intro t θ e
      obtain ⟨c, ⟨a, ht⟩, g₀, L₀, h₀, cmp, μ₀, dr, N₀, refp, gr⟩ := freeze t
      have m := (refp ht).mem_closed (isCompact_shell 3).isClosed
        (north.mono fun h => (h.2 t).1)
      apply cmp.step dr ht ((refp ht).congr_ev e) m
      apply gr.cheap
      intro b
      have hu : Cv ((b+c)-c) b := by simp only [add_sub_cancel_right]; exact cv_const
      obtain ⟨_, tr⟩ := cmp.trace
      have flow := (tr.flow ht hu (refp ht) (ne_zero_of_mem_shell m)).val
      exact tendsto_nhds_unique (flow.congr_ev
        (north.mono fun h => h.1.hor h.2 t (b+c))) (refp hu))
  evt [h]
  obtain ⟨ν, lt, C, _, bound⟩ := h
  exact ⟨ν, lt, C, fun t u => bound t u _ rfl⟩

end Transfer

/-! ## Stations -/

section Station

variable {M : ℕ} {α L : ℝ} {g : Pair} {h : Side → Horizon} {m : Mark}

public theorem IsMark.tile {G : GField} (mark : IsMark G L m) (n : ℕ) :
    IsMark G (n*L) m := /-impl-/
  { mark with periodic := by rw [← nsmul_eq_mul]; exact mark.periodic.nsmul n }

public theorem StationOpt.tile (st : StationOpt M α L g h m) {n : ℕ} (hn : 0 < n) :
    StationOpt M α (n*L) g h m := /-impl-/ by
  refine { st with
    pos := mul_pos (Nat.cast_pos.mpr hn) st.pos
    periodic := fun s => (st.periodic s).nat_mul n
    horPeriodic := fun s => (st.horPeriodic s).nat_mul n
    mark := st.mark.tile n
    ns := ?_
    cert := ?_
  }
  · obtain ⟨S, ns, k⟩ := st.ns
    exact ⟨S, ns.tile n, k⟩
  · intro s
    obtain ⟨f, c, h, p⟩ := st.cert s
    exact ⟨f, c, h, p.nat_mul n⟩

public theorem StationGeo.tile (st : StationGeo M α L g h m) {n : ℕ} (hn : 0 < n) :
    StationGeo M α (n*L) g h m := /-impl-/
  { st with toStationOpt := st.toStationOpt.tile hn }

-- begin internal

theorem bunch_bound (hM : 100 ≤ M) {k : ℕ} (hk : k ≤ 200*M) :
    bunch k ≤ 1000*M := by
  unfold bunch
  exact_mod_cast (show 4*(k+25) ≤ 1000*M by omega)

theorem HorCycle.bunched {g : GField} {h : Horizon} (cy : HorCycle .outer g L h)
    (hM : 100 ≤ M) {k : ℕ} (hk : k ≤ 200*M) {κ hi : ℝ} (kp : 0 < κ)
    (f : Freq g (tube 1) (0.001*κ) hi)
    (gr : HorGrowth .outer g h (0.000001*κ / M)) :
    Bunched k .outer g h := by
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have gain : HorGain _ _ _ (0.001*κ) := f.gain cy.good cy.horizon
  refine ⟨_, by positivity, gr, gain.mono ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ mp, ← mul_assoc, mul_right_comm _ κ]
  exact mul_le_mul_of_nonneg_right (by linarith only [bunch_bound hM hk]) kp.le

-- end internal

variable (st : StationOpt M α L g h m) (hM : 100 ≤ M)
include st hM

public theorem StationOpt.cycle (s : Side) :
    HorCycle s (g s) L (h s) := /-impl-/ by
  have le : (10:ℕ∞) ≤ M := by exact_mod_cast (show 10 ≤ M by omega)
  have le' : (10:ℕ∞) ≤ 4*M := by exact_mod_cast (show 10 ≤ 4*M by omega)
  exact ⟨st.pos, (st.good.side s).of_le le', (st.horizon s).of_le le,
    st.periodic s, st.horPeriodic s⟩

public theorem StationOpt.freq {hi : ℝ} (hh : -m.v.κ < hi) :
    Freq (g .inner) (tube 1) (-m.v.κ - 0.02 * m.v.κ ^ 2) hi := /-impl-/ by
  obtain ⟨S, ns, k⟩ := st.ns
  have lt : m.v.κ < S.κ :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) k.1
  rw [← neg_add']
  have sn := neg_lt_neg lt
  have lo := neg_lt_neg k.2
  exact ns.freq (st.cycle hM .inner) (st.attracts .inner)
    ⟨lo.trans sn, hh⟩ ⟨lo, sn.trans hh⟩

public theorem StationOpt.gain :
    HorGain .inner (g .inner) (h .inner) (0.9 * m.v.κ) := /-impl-/ by
  have cy := st.cycle hM .inner
  have f := st.freq hM (hi := -(0.9*m.v.κ))
    (neg_lt_neg (mul_lt_of_lt_one_left st.rates.pos (by norm_num)))
  simpa only [neg_neg] using f.gain cy.good cy.horizon

public theorem StationOpt.attractor (pos : 0 < α) (small : α < 1 / (10^9 * M))
    (s : Side) {k : ℕ} (hk : k ≤ 200*M) :
    IsAttractor k s (g s) (h s) := /-impl-/ by
  have cy := st.cycle hM s
  refine ⟨cy.good, cy.horizon, ⟨L, cy.pos, cy.periodic, cy.horPeriodic⟩, st.attracts s, ?_⟩
  have kp := st.rates.pos
  cases s with
  | inner =>
    have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have b := bunch_bound hM hk
    refine ⟨_, by positivity, st.growth, (st.gain hM).mono ?_⟩
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ kp.le
    refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ 5*α)).trans ?_
    rw [lt_div_iff₀ (by positivity)] at small
    linarith only [small]
  | outer =>
    exact cy.bunched hM hk kp st.extFreq st.extGrowth

end Station

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
