module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.Budget
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Caps

/-!
# Passing to a jet system

A local real system on representatives need hold only where x and
those variables involved in the coefficients are sufficiently small.
In a bootstrap we infer `Follows` from this and low-order smallness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Filter
open scoped Topology

variable {d : Drum} {P W A : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

def Physical (s : Law P W A) (w : Wave d P W A) : Prop :=
  ∃ δ > (0 : ℝ), ∀ [UIdx] (z : d.zone.Loc),
    x z < δ → ‖w.p z‖ < δ → ‖s.basic w z‖ < δ →
      ∃ u a, Zone.Represents w.u.run u ∧ Zone.Represents w.a.run a ∧
        s.EqAt z (w.p z) (w.q z) u a

variable {s : Law P W A} {w w' : Wave d P W A}
  {N : ℕ} {ε : Hy ℝ} {θ : Bool} {t : d.Time}

private lemma small {f : Hy ℝ} (hf : f ≺₀ 1) {δ : ℝ} (hδ : 0 < δ) : Ev (f < δ) := by
  refine (hf (half_pos hδ)).mono fun h => ?_
  rw [abs_one, mul_one] at h
  exact ((le_abs_self _).trans h).trans_lt (half_lt_self hδ)

private lemma cg [UIdx] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Jet d.zone E) : Continuous f.run :=
  f.continuousOn.domRestrict.congr (fun y => f.out_val y)

lemma Physical.follow (h : s.Physical w)
    (smallness : ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ≤ t.val) → Ev (x z ≤ 1/8) →
      ‖w.p z‖ ≺₀ 1 ∧ ‖s.basic w z‖ ≺₀ 1) :
    s.Follows w t := by
  intro z ht hx
  obtain ⟨hp,hb⟩ := smallness z ht ((small hx.little (by norm_num)).mono (fun h => h.le))
  obtain ⟨δ,hδ,h⟩ := h
  rw [Jet.Around, Jet.Around, ← ev_and]
  filter_upwards [small hx.little hδ, small hp hδ, small hb hδ] with i hx hp hb
  rw [← eventually_and]
  filter_upwards [(cg d.jx).continuousAt.eventually (gt_mem_nhds hx),
    (cg w.p).norm.continuousAt.eventually (gt_mem_nhds hp),
    (cg (s.basic w)).norm.continuousAt.eventually (gt_mem_nhds hb)]
    with y hx hp hb
  obtain ⟨u,a,hu,ha,e⟩ := h y hx hp hb
  dsimp only [EqAt] at e
  rw [ha.eq, hu.eq] at e
  rw [Shape.run_Lj _ _ _ hu, ha.eq_D]
  exact e

private lemma small_add {E : Type} [NormedAddCommGroup E] {f g : Hy E}
    (he : ε ≺₀ 1) (h : ‖f - g‖ ≲ ε) (hg : ‖g‖ ≺₀ 1) :
    ‖f‖ ≺₀ 1 := by
  simpa only [sub_add_cancel] using! Rel.norm_add (b := true) (h.trans_little he) hg

/-- Pair constructor from physical hypotheses. -/
theorem pair
    (large : 1200 ≤ N)
    (pos : ∀ [UIdx], 0 < ε)
    (tiny : ε ≺₀ 1)
    (wall : d.tube.b d.top ≺₀ 1)
    (good : s.Good)
    (ph : s.Physical w)
    (ph' : s.Physical w')
    (costs : s.Costs (w - w') N ε θ t)
    (costs' : s.Costs w' N 1 true t)
    (peak : s.Peak (w - w') N ε θ t)
    (peak' : s.Peak w' N 1 true t)
    (param : (w - w').Param ε θ t)
    (param' : w'.Param 1 true t) :
    s.Pair w w' N ε θ t := by
  refine ⟨large, pos, tiny, wall, good, ?_, ?_, costs, costs',
    fun z ht hx => (peak z ht hx).bound, peak', param, param'⟩
  · refine ph.follow fun z ht hx => ?_
    have hp := (param.p 0 z ht).val.bound
    simp only [Wave.sub_p, Jet.run_sub] at hp
    have hb := (peak z ht hx).val.bound
    simp only [basic_sub, Jet.run_sub] at hb
    exact ⟨small_add tiny hp (param'.p 0 z ht).val, small_add tiny hb (peak' z ht hx).val⟩
  · exact ph'.follow fun z ht hx => ⟨(param'.p 0 z ht).val, (peak' z ht hx).val⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law
