module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Stock.Bend

-- internal

/-!
# Soft comparisons and ray stability

The integrated Hessian criterion below handles the soft topology:
`Cyl.weak_of_hessian` gives projective flow derivative comparison,
`Cyl.flow_of_hessian` even full derivative comparison.
We also give basic API like the triangle rule `soft.trans`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
public section

open Cyl

section

variable (s : Side) (g : ℋ GField) (g₀ : GField)
    (L : ℝ) (hp : Periodic g₀ L)
    (h₀ : GoodSide 3 s g₀)
    (h : Ev (GoodSide 3 s g))
    (hl : 0 < L)
    (hc : ∀ ε > (0 : ℝ), Ev (
      (∀ x ∈ tube 1, dist (tape 1 g x) (tape 1 g₀ x) ≤ ε) ∧
      ∃ w : ℝ → ℝ, Continuous w ∧ (∀ t, 0 ≤ w t) ∧
        (∀ t, (∫ u in t..t+1, w u) ≤ ε) ∧
        ∀ x ∈ tube 1, dist (tape 2 g x) (tape 2 g₀ x) ≤ w (x 0)))
    (n : ℋ ℤ)
include hp h₀ h hc

-- begin internal

open Stock.Bend in
private theorem quiet : Quiet s g (n * L) g₀ := by
  have hg : Ev (GoodSide 2 s g) := h.mono fun hh => hh.of_le (by decide)
  have hg₀ : GoodSide 2 s g₀ := h₀.of_le (by decide)
  have hper : Ev (Periodic g₀ (n * L)) := Ev.all (hp.int_mul _)
  exact ⟨hg, hg₀, hper, met_of_tape hper hg₀ hg (fun ε he => (Ev.and_iff.mp (hc ε he)).1),
    fun ε he => (Ev.and_iff.mp (hc ε he)).2⟩

-- end internal

include hl

-- Positivity of the period isn't needed, but kept for API compatibility.

set_option linter.unusedSectionVars false

/-- L¹ criterion for uncorrected comparison to periodic data. -/
theorem Cyl.weak_of_hessian :
    WeakCmp g Corr.id (n * L) g₀ Set.univ := /-impl-/
  (quiet s g g₀ L hp h₀ h hc n).transfer.1

/-- First-order metric comparison. -/
theorem Cyl.metric_of_hessian :
    MetCmp 1 g (n * L) g₀ := /-impl-/
  (quiet s g g₀ L hp h₀ h hc n).met

open Ray

/-- Also comparison for full-phase derivatives. -/
theorem Cyl.flow_of_hessian
    {t u : ℋ ℝ} {t₀ u₀ : ℝ} {z : ℋ (Phase 3)} {z₀ : Phase 3}
    (ht : Cv (t - n*L) t₀) (hu : Cv (u - n*L) u₀) (hz : Cv z z₀) (hn : z₀.2 ≠ 0)
    (hs : Ev (Segment g t u z (tube 1))) :
    CvJet 1 (fun q => flow g 0 q.1 q.2.1 q.2.2) (t, u, z)
      (fun q => flow g₀ 0 q.1 q.2.1 q.2.2) (t₀, u₀, z₀) := /-impl-/ by
  obtain ⟨weak, _, hw, hr⟩ := (quiet s g g₀ L hp h₀ h hc n).transfer
  exact weak.cvJet_flow ht hu hz hn hs (fun _ _ => Set.mem_univ _) hw (fun p _ => hr p)

end

namespace Station
variable {c : Source.Config} {S T U : Station c} {ε ε' : ℝ}

theorem soft.refl (S : Station c) : soft 0 S S := /-impl-/ by
  refine ⟨le_rfl, rfl, fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, fun _ => ?_,
    fun _ => ?_, (fun _ => 0), continuous_const, fun _ => le_rfl,
    fun _ => intervalIntegral.integral_zero.le,
    fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;> simp only [dist_self, zero_mul, le_refl]

theorem soft.symm (h : soft ε S T) : soft ε T S := /-impl-/ by
  obtain ⟨w, hw, hn, hi, he⟩ := h.hess
  refine ⟨h.nonneg, h.v.symm, ?_, ?_, ?_, ?_, ?_, w, hw, hn, hi, ?_, ?_⟩
  · intro t; rw [dist_comm]; exact h.frame _
  · intro s x hx; rw [dist_comm]; exact h.metric _ _ hx
  · intro s x hx; rw [dist_comm]; exact h.horizon _ _ hx
  · intro t; rw [dist_comm]; exact h.jet _
  · intro t; rw [dist_comm]; exact h.ray _
  · intro s x hx; rw [dist_comm]; exact he.hess _ _ hx
  · intro t x hx; rw [dist_comm]; exact he.rem _ _ hx

theorem soft.trans (h : soft ε S T) (h' : soft ε' T U) :
    soft (ε+ε') S U := /-impl-/ by
  have tri {E : Type} [PseudoMetricSpace E] {x y z : E} {a b : ℝ}
      (h : dist x y ≤ a) (h' : dist y z ≤ b) : dist x z ≤ a + b :=
    (dist_triangle ..).trans (add_le_add h h')
  obtain ⟨w, hw, hn, hi, he⟩ := h.hess
  obtain ⟨w', hw', hn', hi', he'⟩ := h'.hess
  refine ⟨add_nonneg h.nonneg h'.nonneg, h.v.trans h'.v, ?_, ?_, ?_, ?_, ?_,
    (fun t => w t + w' t), hw.add hw', fun t => add_nonneg (hn t) (hn' t), ?_, ?_, ?_⟩
  · exact fun t => tri (h.frame t) (h'.frame t)
  · exact fun s x hx => tri (h.metric s x hx) (h'.metric s x hx)
  · exact fun s x hx => tri (h.horizon s x hx) (h'.horizon s x hx)
  · exact fun t => tri (h.jet t) (h'.jet t)
  · exact fun t => tri (h.ray t) (h'.ray t)
  · intro t
    rw [intervalIntegral.integral_add (hw.intervalIntegrable ..) (hw'.intervalIntegrable ..)]
    exact add_le_add (hi t) (hi' t)
  · exact fun s x hx => tri (he.hess s x hx) (he'.hess s x hx)
  · intro t x hx
    rw [add_mul]
    exact tri (he.rem t x hx) (he'.rem t x hx)

theorem soft.mono (h : soft ε S T) (le : ε ≤ ε') : soft ε' S T := /-impl-/ by
  obtain ⟨w, hw, hn, hi, he⟩ := h.hess
  exact ⟨h.nonneg.trans le, h.v, fun t => (h.frame t).trans le,
    fun s x hx => (h.metric s x hx).trans le, fun s x hx => (h.horizon s x hx).trans le,
    fun t => (h.jet t).trans le, fun t => (h.ray t).trans le,
    w, hw, hn, fun t => (hi t).trans le, he⟩

theorem soft_tile (S : Station c) (n : ℕ) : soft 0 S (S.tile n) := /-impl-/ by
  have h := soft.refl S
  obtain ⟨w, hw, hn, hi, he⟩ := h.hess
  exact ⟨le_rfl, rfl, h.frame, h.metric, h.horizon, h.jet, h.ray,
    w, hw, hn, hi, he.hess, he.rem⟩

end Station

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
