module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCmp
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPersist -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthRate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare

-- internal

/-!
# Exterior geometry through Stow

`LocalGeo.perturb`: trust the interior metric on the working domain,
perturb the exterior; preserve outer geometry (as for station transfer,
`Persist`), the interior marker itself, signals, etc.
Used in upgrading the pre-Stow model, including smoothing the cap.
Also check high bunching (`LocalGeo.attractor`).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Set Filter Topology Real Ray

-- begin internal

section Germ
variable {g g' : GField}

theorem repels_germ {L c : ℝ} {p : Orbit} (r : Repels g L c p)
    (e : ∀ t, g =ᶠ[𝓝 (p.x t)] g') : Repels g' L c p := by
  have o := r.toIsOrbit
  have f (t : ℝ) : Flows g' 0 0 t (p.p 0) ∧ flow g' 0 0 t (p.p 0) = p.p t := by
    have h := ((o.flows 0 t).eventually_congr (G' := g') (μ' := 0)
      (fun u _ => by rw [o.flow 0 u]; exact ⟨e u, .rfl⟩)).self_of_nhds
    exact ⟨h.1, h.2.1.symm.trans (o.flow 0 t)⟩
  have sol := (sol_flow.mono (fun {t} (_ : t ∈ univ) => (f t).1)).congr (fun t _ => (f t).2)
  have jac (a b : ℝ) : fderiv ℝ (dflow g a b) (dir (p.p a)) =
      fderiv ℝ (dflow g' a b) (dir (p.p a)) := by
    have q (u : ℝ) : event u (flow g 0 a u (dir (p.p a))) = p.x u := by
      change event u (dflow g a u _) = _
      rw [o.dflow]; rfl
    have h := (o.flows a b).to_dir.eventually_congr (G' := g') (μ' := 0)
      (fun u _ => by rw [q]; exact ⟨e u, .rfl⟩)
    apply EventuallyEq.fderiv_eq
    have cont : Continuous (fun z : Phase 3 => (a, b, z)) :=
      continuous_const.prodMk (continuous_const.prodMk continuous_id)
    filter_upwards [(cont.tendsto _).eventually h] with z hz
    exact congrArg dir hz.2.1
  refine ⟨⟨sol, o.shift⟩, r.clearance, ?_, ?_⟩
  · simpa only [jac] using r.backward
  · simpa only [jac] using r.forward

theorem witness_germ {x : X 4} (e : g =ᶠ[𝓝 x] g') : HasWitness g x → HasWitness g' x := by
  have it (n : ℕ) :
      (box g)^[n] (kretsch g) =ᶠ[𝓝 x] (box g')^[n] (kretsch g') := by
    induction n with
    | zero => exact e.eventuallyEq_nhds.mono fun _ h => kretsch_congr h
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      filter_upwards [e.eventuallyEq_nhds, ih.eventuallyEq_nhds] with y h a using box_congr h a
  have s : witScalars true g =ᶠ[𝓝 x] witScalars true g' := by
    have a : ∀ᶠ y in 𝓝 x, ∀ i, witScalars true g y i = witScalars true g' y i :=
      eventually_all.mpr fun i => it i.val
    exact a.mono fun _ h => funext h
  unfold HasWitness witMat witWeight witJac jac
  rw [s.fderiv_eq, s.eq_of_nhds, kretsch_congr e]
  exact id

theorem Freq.agree {l u : ℝ} (f : Freq g (tube 1) l u)
    (good : ∀ x ∈ tube 1, GoodAt 2 g x) (e : EqOn g' g (tube 1)) :
    Freq g' (tube 1) l u := by
  obtain ⟨a, ha, b, hb, c, h⟩ := f
  refine ⟨a, ha, b, hb, c, ?_⟩
  intro t v z tv seg
  obtain ⟨old, q, _⟩ := seg.congr (tube_uniqueDiffOn zero_lt_one) good e
  unfold factor
  rw [q]
  exact h _ _ _ tv old

theorem Ch.agree {x y : X 4} (h : Ch g x y) (e : EqOn g' g (tube 1)) : Ch g' x y := by
  refine Relation.TransGen.mono ?_ _ _ h
  intro x y s
  refine ⟨s.start, s.stop, fun t ht => ?_⟩
  rw [e ((tube_convex 1).add_smul_sub_mem s.start s.stop ht)]
  exact s.time t ht

theorem eq_inside (e : EqOn g g' (tube 1)) {x : X 4} (h : rad x < 1) :
    g =ᶠ[𝓝 x] g' :=
  ((continuous_rad.tendsto x).eventually (gt_mem_nhds h)).mono fun _ r => e r.le

end Germ

-- end internal

variable {M : ℕ} {κ δ : ℝ} {m : Model} {p : Orbit}
  (geo : LocalGeo m p M κ δ)
  (big : 1000 ≤ M) (pos : 0 < κ)
  (good : Good (4*M) m.g)
  (long : 0 < m.L)
  (period : ∀ s, Periodic (m.g s) m.L)
  (horizon : Periodic m.H m.L)

include geo big pos good long period horizon

-- begin internal

omit pos in
theorem cap_basin : Basin M .outer (m.g .outer) m.L m.H :=
  ⟨⟨long, (good.side _).of_le (by norm_cast; omega),
    geo.null.of_le (by norm_cast; omega), period _, horizon⟩,
    geo.attracts, geo.null, geo.radial⟩

-- end internal

/-- Exterior attraction, including bunching for high regularity. -/
public theorem LocalGeo.attractor {k : ℕ} (hk : k ≤ 200*M) :
    IsAttractor k .outer (m.g .outer) m.H := /-impl-/ by
  have cy := (cap_basin geo big good long period horizon).cy
  have clock : 0 < m.c := (by norm_num : (0 : ℝ) < 0.99).trans geo.clock.1
  have f := geo.outer
  have gr := geo.growth
  rw [mul_assoc] at f gr
  exact ⟨cy.good, cy.horizon, ⟨_, long, period _, horizon⟩, geo.attracts,
    cy.bunched (by omega) hk (mul_pos pos clock) f gr⟩

/-- Perturb with the interior metric unchanged on the tube
(possibly changed off it). On the exterior we ask two-jet comparisons
on finite windows, at fixed period; recover the full local geometry
and horizon comparisons. -/
public theorem LocalGeo.perturb {g : ℋ Pair}
    (good' : Ev (Good (4 * M) g)) (period' : Ev (∀ s, Periodic (g s) m.L))
    (agree : Ev (EqOn (g .inner) (m.g .inner) (tube 1)))
    (cmp : MetCmp 2 (g .outer) 0 (m.g .outer)) :
    ∃ h : ℋ Horizon,
      Ev (LocalGeo { m with g := g, H := h } p M κ δ ∧ Periodic h m.L) ∧
      HorCmp 1 h 0 m.H := /-impl-/ by
  have le : (2:ℕ∞) ≤ 4*M := by norm_cast; omega
  have outer := good'.mono fun h => h.side .outer
  have per := period'.mono fun h => h .outer
  have e := echoes big (geo.attractor big pos good long period horizon (by omega))
    (cap_basin geo big good long period horizon) (.all (tiled m.L)) outer per
    (.all ⟨Corr.regular_id _, Corr.periodic_id _⟩) (fun k =>
      (MetCmp.weak (MetCmp.tile cmp per k) (outer.mono fun h => h.of_le le)
        ((good.side _).of_le le)).mono (subset_univ _))
  refine ⟨_, ?_, e.zero.hor⟩
  -- Timelike signals: follow along the exterior horizon.
  have inside (t : ℝ) := (geo.marked.clearance t).2.trans (by norm_num : (0.3 : ℝ) < 1)
  have cmpInner (k : ℋ ℤ) : Values (g .inner) (k*m.L) (m.g .inner) := by
    intro x x₀ l mem
    have m₀ := l.rad'.mem_closed isClosed_Iic mem
    have cv := (looks.mp l).post (good.good .inner x₀ m₀).smooth.continuousAt
    refine cv.congr_ev ?_
    evt [agree, mem]
    exact (((period .inner).int_mul k).sub_eq x).trans (agree mem).symm
  obtain ⟨cut, one⟩ := e.path (x := p.x) cmpInner geo.tests.cut geo.tests.some inside
    (fun ht => looks_cons ht (geo.marked.toIsOrbit.space_cv ht))

  evt [e.basin, e.growth cv_const geo.growth, e.freq cv_const cv_const geo.outer, agree,
      cut, one] with b gr f agree cut one
  -- The remaining interior tests are entirely unchanged.
  have along t := eq_inside agree.symm (inside t)
  refine ⟨⟨geo.clock, repels_germ geo.marked along,
    geo.rate, geo.inner.agree ((good.of_le le).good _) agree, f, b.hor, gr, b.attracts, b.cert, ?_⟩,
    b.cy.horPeriodic⟩
  have phys_eq {x} (r : rad x < 1) :
      m.phys .inner =ᶠ[𝓝 x] phys m.scl g .inner :=
    (eq_inside agree.symm r).mono fun y hy => congrArg (exp (2*m.scl .inner y) • ·) hy
  have k (t : ℝ) := kretsch_congr (phys_eq (inside t))
  obtain ⟨⟨t, ht⟩, ⟨u, hu⟩, ⟨v, hv⟩⟩ := geo.tests.toSigns
  obtain ⟨x, a, n, r, s⟩ := geo.tests.slice
  rw [k] at ht hu
  rw [kretsch_congr (phys_eq r)] at n
  exact ⟨⟨⟨_, ht⟩, ⟨_, hu⟩, v, witness_germ (phys_eq (inside _)) hv⟩, cut, one,
    x, a, n, r, fun y m t => (s y m t).agree agree⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
