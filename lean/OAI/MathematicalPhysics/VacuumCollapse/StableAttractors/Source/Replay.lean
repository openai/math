module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Sut -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FJ

-- internal

/-!
# Local integration of linearized velocities

Gives a variation through exact trajectories of slot velocities,
for use with cancellation identities for example.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open scoped EO Est

open ER Cyl Filter Topology

variable {c : Config}

/-- Slot flow with parameters. -/
def replay (f : Frozen) (g : TenF) (v : Rates) (t : ℝ) (x : Slots c)
    (u : ℝ) : Slots c := /-impl-/
  Ode.flow (velocity f g v) t u x

/-- A germ of slots and their linearization can be realized, via the slot flow
with affine initial data, by jointly regular exact trajectories through usable points. -/
theorem replay_local {k : ℕ∞} (hk : 2 ≤ k)
    {f : ℝ → Frozen} {g : ℝ → TenF} {v : ℝ → Rates} {t : ℝ}
    {s ds : ℝ → Slots c}
    (hu : Usable c.arity (f 0) (g 0) (v 0) t (s t))
    (hf : CAt (k+c.arity) (fun q => (f q.1).data q.2) (0, (s t).pose.event t))
    (hg : CAt (k+c.arity) (Function.uncurry g) (0, (s t).pose.event t))
    (hv : CAt k v 0)
    (hs : ∀ᶠ u in 𝓝 t,
      HasDerivAt s (velocity (f 0) (g 0) (v 0) u (s u)) u)
    (hd : ∀ᶠ u in 𝓝 t,
      HasDerivAt ds (deriv (fun a => velocity (f a) (g a) (v a) u (s u + a • ds u)) 0) u) :
    let S a u := replay (f a) (g a) (v a) t (s t + a • ds t) u
    CAt k (Function.uncurry S) (0, t) ∧
    (∀ᶠ q in 𝓝 (0, t),
      Usable (c.arity+1) (f q.1) (g q.1) (v q.1) q.2 (S q.1 q.2) ∧
      HasDerivAt (S q.1) (velocity (f q.1) (g q.1) (v q.1) q.2 (S q.1 q.2)) q.2) ∧
    (∀ᶠ u in 𝓝 t, S 0 u = s u ∧ HasDerivAt (fun a => S a u) (ds u) 0) := /-impl-/ by
  intro S
  have hu' : Usable (k+c.arity) (f 0) (g 0) (v 0) t (s t) :=
    ⟨hu.good, hu.valid, hu.temporal, hg.right, hf.right⟩
  let V (p : ℝ × ℝ × Slots c) := velocity (f p.1) (g p.1) (v p.1) p.2.1 p.2.2
  have hV : CAt k V (0, t, s t) :=
    (show CAt k (fun p => (p.1, v p.1, p.2)) (0, t, s t) by est).thenPost
      (velocity_family_reg hu' hf hg)
  obtain ⟨hr, ho, he⟩ := Sut.integrate hV hk hs hd
  change CAt k (Function.uncurry S) _ at hr
  refine ⟨hr, ?_, he⟩
  have hc : Tendsto (fun q => (q.1, v q.1, q.2, S q.1 q.2)) (𝓝 (0, t))
      (𝓝 (0, v 0, t, s t)) := by
    rw [← show S 0 t = s t from he.self_of_nhds.1]
    have hc' : Tendsto Prod.fst (𝓝 ((0 : ℝ), t)) (𝓝 0) := continuousAt_fst
    exact hc'.prodMk_nhds ((hv.continuousAt.tendsto.comp hc').prodMk_nhds
      (continuousAt_snd.prodMk_nhds hr.continuousAt))
  have hk' : c.arity+1 ≤ k+c.arity := by enat_omega
  exact (hc.eventually (usable_family_ev (hu'.of_le hk') (by simp)
    (hf.lower hk') (hg.lower hk'))).and ho

/-- Unit amplitude when the scale near the source has gradient −dt. -/
theorem Conductor.plays_unit {f : Frozen} {g : TenF} {v : Rates} {t : ℝ}
    {s : ℝ → Slots c}
    (hu : Usable (c.arity+1) f g v t (s t))
    (hs : HasDerivAt s (velocity f g v t (s t)) t)
    (hz : Raw.z (f.a ((s t).pose.event t)) = -dtCov) :
    Plays ⟨f, g, v, s, fun _ => 1⟩ t := /-impl-/ by
  let r : Conductor c := ⟨f, g, v, s, fun _ => 1⟩
  have h : CAt 1 (fun p => p.pose.center) (s t) :=
    FJ.center (show CAt 1 (fun p => p.1.1) (s t) by est) hu.valid
  have hr := (Run.here (hasDerivAt_id' t)).cons ((Run.here hs).map h.diff1)
  change Run t r.event _ _ at hr
  have he : deriv r.event t 0 = 1 := by rw [hr.der.deriv]; simp
  change Raw.z (r.f.a (r.event t)) = _ at hz
  change r.Plays t
  refine ⟨hu, hs, ?_⟩
  rw [Conductor.mu, hz, dtCov, neg_dotProduct, single_dotProduct, he, one_mul, sub_self, zero_mul]
  exact hasDerivAt_const ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
