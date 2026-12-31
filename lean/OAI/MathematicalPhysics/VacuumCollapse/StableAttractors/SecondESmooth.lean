module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMove
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc.GeoLocalSmoothFamily
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- end internal

/-!
# Periodic smoothing in cylinder coordinates

Smooth approximation while keeping the same period and, for exterior
prescribed stress, keeping clearance of the support to the horizon.
Use mollification (smooth_family); for general data on the tube, first
taper away from a slightly enlarged tube.

Shared with cap stabilization in Stow.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology Cyl ER

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ} {L : ℝ} {f : X 4 → E}

-- begin internal

lemma taper (hl : 0 < L) (hp : Periodic f L) (hr : COn k f (tube 1)) :
    ∃ u : X 4 → E, Periodic u L ∧ ContDiff ℝ k u ∧
      ∀ x ∈ tube 1, f =ᶠ[𝓝 x] u := by
  obtain ⟨r, hr, wide⟩ := hp.widen_tube hl (by simp) (by norm_num : (1 : ℝ) < 2) hr
  have inc : ball 1 ⊆ interior (ball r) := by
    rw [ball_interior]
    exact fun _ hx => lt_of_le_of_lt hx hr.1
  obtain ⟨χ, cd, sub, he, _⟩ := cutoff_closed (ball_compact 1).isClosed isOpen_interior inc
  have sm : ContDiff ℝ k (fun x : X 4 => χ x.tail) :=
    (cd.comp (X.tailL 3).contDiff).of_le (WithTop.coe_le_coe.mpr le_top)
  have c : Continuous (@X.tail 3) := (X.tailL 3).continuous
  refine ⟨fun x => χ x.tail • f x, ?_, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · intro x
    beta_reduce
    rw [hp]
    simp
  · by_cases hx : x.tail ∈ tsupport χ
    · exact sm.contDiffAt.smul (wide x (show x.tail ∈ ball r from interior_subset (sub hx)))
    refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [c.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
    rw [hy, Pi.zero_apply, zero_smul]
  · intro x hx
    filter_upwards [c.continuousAt.eventually (he _ hx)] with y hy
    rw [hy, one_smul]

-- end internal

variable [CompleteSpace E]
open scoped ContDiff

-- begin internal

lemma global_smooth (hp : Periodic f L) (hr : ContDiff ℝ k f) :
    ∃ ε : ℋ ℝ, Cv ε 0 ∧ ∃ u : ℋ (X 4 → E),
      TubeCv k u f ∧
      Ev (Periodic u L ∧ ContDiff ℝ ∞ u ∧
        ∀ x, u x ≠ 0 → ∃ y ∈ Metric.closedBall (0 : X 4) 2, f (x - ε • y) ≠ 0) := by
  obtain ⟨ε, he, pos⟩ := exists_pos_cv_zero
  obtain ⟨g, rg, eq0, sm, b, supp, eqn⟩ := Loc.smooth_family hr
  refine ⟨ε, he, g ε, ?_, ?_⟩
  · intro x y cv _
    rw [← eq0]
    exact ((CvJet.const he).prodMk (.id cv)).smooth rg.contDiffAt
  evt [pos]
  refine ⟨?_, sm _ pos.ne', ?_⟩
  · intro x
    rw [eqn, eqn]
    have hp' (z) : f (z + X.cons L 0) = f z := hp z
    simp_rw [add_sub_right_comm x (X.cons L 0), hp']
  intro x hx
  by_contra! h
  have hzero (y) : b y • f (x - ε • y) = 0 := by
    by_cases hy : b y = 0
    · rw [hy, zero_smul]
    rw [h y (supp ▸ subset_tsupport _ hy), smul_zero]
  exact hx (by rw [eqn]; simp [hzero])

-- end internal

/-- Periodic smooth approximation on the tube, at full (finite) regularity. -/
public theorem Cyl.periodic_smooth (hl : 0 < L) (hp : Periodic f L)
    (hr : COn k f (tube 1)) :
    ∃ u : ℋ (X 4 → E), TubeCv k u f ∧ Ev (Periodic u L ∧ ContDiff ℝ ∞ u) := /-impl-/ by
  obtain ⟨v, hp', hr', eqn⟩ := taper hl hp hr
  obtain ⟨_, _, u, cv, h⟩ := global_smooth hp' hr'
  exact ⟨u, fun x y hc hx => (cv x y hc hx).congr (Ev.all .rfl)
    (eqn y ((tube_closed _).mem_of_tendsto hc hx)),
    h.mono fun h => ⟨h.1, h.2.1⟩⟩

namespace ER.Settings

/-- For prescribed stress with support strictly inside the horizon:
approximation with uniform margin. -/
public theorem Cap.f_smooth {p : Settings} {a : ℝ} {h : Horizon} (cp : p.Cap a L h)
    {j : ℕ∞} {s : Side} {g : GField} (hh : IsHorizon j s g univ h)
    (hl : 0 < L) (hp : Cyl.Periodic h L) (hr : COn k p.f (tube 1)) :
    ∃ v : ℋ TenF, TubeCv k v p.f ∧
      ∃ δ > 0, Ev (Cyl.Periodic v L ∧ ContDiff ℝ ∞ v ∧
        ∀ x ∈ tsupport v, gap h x ≤ -δ) := /-impl-/ by
  have cd : ContDiff ℝ k p.f := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport p.f
    · exact hr x (hh.tube_of_gap (cp.supported hx).le)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)
  obtain ⟨ε, he, v, cv, hv⟩ := global_smooth (L := L) (congrFun cp.periodic.f) cd
  obtain ⟨d, hd, hm⟩ := cp.margin hh hl hp
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hd (by norm_num : (0 : ℝ) < 0.1))
  let G x := max (-0.1) (gap h x)

  -- Period compactness: clearance persists under the small translations.
  have shift : Ev (∀ z ∈ tsupport p.f, ∀ y ∈ Metric.closedBall (0 : X 4) 2,
      G (z + ε • y) ≤ -δ) := by
    refine (cp.patch_f hh hl).ev_all (Ev.all fun z => ?_) ?_
    · beta_reduce
      simp_rw [G, add_right_comm z (X.cons L 0), gap_periodic hp _]
    intro z _ x hx cv
    have hg : G x < -δ :=
      max_lt (neg_lt_neg (lt_min_iff.mp hδ').2)
        ((hm x hx).trans_lt (neg_lt_neg (lt_min_iff.mp hδ').1))
    refine Ev.forall_imp.mpr fun y hy => ?_
    obtain ⟨y₀, _, cy⟩ := exists_cv_mem (isCompact_closedBall ..) hy
    have hc := cv.add (he.smul cy)
    rw [zero_smul, add_zero] at hc
    exact (Cv.post hc hh.continuous_guard.continuousAt).eventually (ge_mem_nhds hg)

  refine ⟨v, cv, δ, hδ, ?_⟩
  evt [hv, shift]
  have sub : tsupport v ⊆ {x | G x ≤ -δ} := by
    refine closure_minimal ?_ (isClosed_le hh.continuous_guard continuous_const)
    intro x hx
    obtain ⟨y, hy, hn⟩ := hv.2.2 x hx
    simpa only [sub_add_cancel, mem_ofPred_eq] using shift _ (subset_tsupport _ hn) y hy
  exact ⟨hv.1, hv.2.1, fun _ hx => (le_max_right ..).trans (sub hx)⟩

end ER.Settings

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
