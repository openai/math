module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Grazing
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Beam meetings modulo echoes

Two points on sights, meeting after echo shift. In the limit problem (near
beams), if one is at infinite past time so is the other: such points are
characterized on these rays by proximity to the red ray. Then the meeting
induces a linkage between angles near the two labels, hence a limiting
graze. Otherwise the points are in a compact situation and we get a
limiting meeting. In **both** cases the echo index stays bounded.

This gives the port limit; for its use on clearances see `Cal.Site.Gallery`.
-/

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar Set Filter SmoothBranching.Ultra Smoke
open scoped Topology

variable [SiteCore] {φ : Farm} {r : ℝ}
variable {s : Hy Shell} {c ci : Hy Corr} {s₀ : Shell}
    {z₀ w₀ : V 4} {p₀ q₀ : V 3} {z w : Hy (V 4)} {p q : Hy (V 3)} {k : Hy ℤ}
    {x y : Hy (V 4)}

variable [HeaderFace] [BeamAPI] [Sector.API]

namespace Flight

variable (f : Flight φ r s c ci s₀ z p z₀ p₀)
    (g : Flight φ r s c ci s₀ w q w₀ q₀)
include f

lemma exterior (hx : Ev (ReachX r s z p x))
    (hr : Ev (¬ rad (sp (toI x)) ≤ Sector.R)) :
    ∃ u, ReachX r s₀ z₀ p₀ u ∧ Near (𝓝 u) x := by
  have hv := (f.header.and f.visible).mono fun h => h.1.beams.visionX h.2
  have ht : Ev (ofI z 0 ≤ x 0) :=
    ((hv.and hx).and hr).mono fun ⟨⟨v, hx⟩, hr⟩ =>
      le_of_not_ge fun he => hr (v.past_chamber hx he).mem.2
  obtain ⟨u, hu, hn⟩ := f.physical_future f.base.allowed f.vertex f.momentum
    ((hv.and hx).mono fun h => h.1.fake.mp h.2) ht
  exact ⟨_, (f.seed.beams.visionX f.base).fake.mpr hu, hn⟩

variable [ChangeAPI] [BasinAPI]

lemma limit_point (hy : Ev (ReachI s z p y)) (hn : ¬ Near atBot (y 0)) :
    ∃ y₀, ReachI s₀ z₀ p₀ y₀ ∧ Near (𝓝 y₀) y := by
  obtain ⟨y₀, hy, hn⟩ := f.finite (f.fake hy) hn
  exact ⟨_, (f.seed.beams.visionI f.base).fake.mpr hy, hn⟩

variable [PortTailAPI]

lemma deep_iff (hy : Ev (ReachI s z p y)) :
    Near atBot (y 0) ↔ Near (𝓝 0) (sp y - (s.red (y 0)).1) := by
  refine ⟨fun ht => (f.beam_tail f.shining f.vertex f.momentum f.visible hy ht).1, fun hr => ?_⟩
  by_contra hn
  obtain ⟨y₀, hy, hn⟩ := f.limit_point hy hn
  exact (f.seed.beams.visionI f.base).misses hy f.shining.outgoing (sub_eq_zero.mp
    (tendsto_nhds_unique ((space hn).tendsto.sub (f.fly_red (time hn)).tendsto) hr.tendsto))

include g

variable [GentleTransferAPI] [RayAPI] [LabelAPI] [HeaderPast]

lemma meeting_i (hm : Ev (y ∈ jointI s (z, p) (w, q) k)) :
    ∃ m : ℤ, Ev (k = m) ∧
      (Grazes s₀ (z₀, p₀) (w₀, q₀) m ∨
        ∃ y₀ ∈ jointI s₀ (z₀, p₀) (w₀, q₀) m, Near (𝓝 y₀) y) := by
  let y' : Hy (V 4) := y + tx (k * s.P) 0
  have hy : Ev (ReachI s z p y) := hm.mono (·.1)
  have hy' : Ev (ReachI s w q y') := hm.mono (·.2)
  have deep : Near atBot (y 0) ↔ Near atBot (y' 0) := by
    rw [f.deep_iff hy, g.deep_iff hy', Near, Near]
    exact tendsto_congr' (f.header.mono fun m => by simp [y', sp_add, m.echo_red])
  by_cases ht : Near atBot (y 0)
  · obtain ⟨m, hk, hg⟩ := f.linked g (f.shadow (f.fake hy) ht)
      (g.shadow (g.fake hy') (deep.mp ht))
      (.of_forall (fun [_] => rad_angle _)) (k := k)
      (f.header.mono fun h => by simp [h.turn_comp, y', sp_add, h.turn_shift])
    exact ⟨m, hk, .inl hg⟩
  obtain ⟨y₀, hy, hn⟩ := f.limit_point hy ht
  obtain ⟨u, hu, hn'⟩ := g.limit_point hy' (mt deep.mpr ht)
  obtain ⟨m, hk⟩ := f.stationary (time hn) (u₀ := u 0) (k := k) (by simpa [y'] using time hn')
  have he : u = y₀ + tx (m * s₀.P) 0 := tendsto_nhds_unique_of_eventuallyEq hn'.tendsto
    (hn.tendsto.add tendsto_const_nhds) ((f.echo_const hk).mono fun e => by simp [y', e])
  exact ⟨m, hk, .inr ⟨_, ⟨hy, he ▸ hu⟩, hn⟩⟩

lemma meeting_x (hm : Ev (x ∈ jointX r s (z, p) (w, q) k)) :
    ∃ m : ℤ, Ev (k = m) ∧
      (Grazes s₀ (z₀, p₀) (w₀, q₀) m ∨
        ∃ x₀ ∈ jointX r s₀ (z₀, p₀) (w₀, q₀) m, Near (𝓝 x₀) x) := by
  let x' : Hy (V 4) := Real.exp (-(k * s.P)) • x
  have hx : Ev (ReachX r s z p x) := hm.mono (·.1)
  have hx' : Ev (ReachX r s w q x') := hm.mono (·.2)
  have hi := (f.header.and hx).mono fun h => h.1.porch_domI h.2.mem
  have he : Ev (toI x' = toI x + tx (k * s.P) 0) := hi.mono fun h => Header.coord_scale h _
  by_cases hr : Ev (rad (sp (toI x)) ≤ Sector.R)
  · have hj : Ev (toI x ∈ jointI s (z, p) (w, q) k) := by
      filter_upwards [he, hx, hx', hr, f.header, f.tube, g.tube] with i he hx hx' hr h hp hq
      refine ⟨(h.actual hp).chamber hx hr, ?_⟩
      rw [← he]
      exact (h.actual hq).chamber hx' (by simpa [he, sp_add])
    obtain ⟨m, hk, hg | ⟨y₀, ⟨hy, hy'⟩, hn⟩⟩ := f.meeting_i g hj
    · exact ⟨m, hk, .inl hg⟩
    refine ⟨m, hk, .inr ⟨_, ⟨(f.seed.actual f.base.tube).physical hy, ?_⟩,
      (hn.map (contDiff_ofI.continuous.tendsto _)).tendsto.congr' (hi.mono (ofI_toI ·))⟩⟩
    have eq : ofI (y₀ + tx (m * s₀.P) 0) = Real.exp (-(m * s₀.P)) • ofI y₀ := by
      simpa using place_shift .i y₀ (m * s₀.P)
    rw [← eq]
    exact (g.seed.actual g.base.tube).physical hy'
  have hr := ev_not.mpr hr
  obtain ⟨u, hu, hn⟩ := f.exterior hx hr
  obtain ⟨u', hu', hn'⟩ := g.exterior hx'
    ((he.and hr).mono fun h => by simpa [h.1, sp_add] using h.2)
  have ht := time (hn.map (contDiffAt_toI (f.seed.porch_domI hu.mem)).continuousAt)
  have ht' := time (hn'.map (contDiffAt_toI (g.seed.porch_domI hu'.mem)).continuousAt)
  obtain ⟨m, hk⟩ := f.stationary ht (k := k) (ht'.tendsto.congr' (he.mono fun h => by simp [h]))
  have eq : u' = Real.exp (-(m * s₀.P)) • u :=
    tendsto_nhds_unique_of_eventuallyEq hn'.tendsto (tendsto_const_nhds.smul hn.tendsto)
      ((f.echo_const hk).mono fun e => by simp [x', e])
  exact ⟨m, hk, .inr ⟨_, ⟨hu, eq ▸ hu'⟩, hn⟩⟩

end Flight

public theorem HeaderLimit.port_stability [ChangeAPI] [BasinAPI] [PortTailAPI]
    [GentleTransferAPI] [RayAPI] [LabelAPI] [HeaderPast] [HeaderWeak]
    (h : HeaderLimit φ r s c ci s₀) : PortLimit φ r s s₀ where
  sight hp hr hz hq ht := (Drift.mk h hp hz hq ht).sight hr
  beam hb hs hz hp := (h.flight hb hz hp hs).beam hb hs
  grazing := h.seed.star_field
  joints h₁ h₂ ha hb hp hq :=
    let f := h.flight h₁ ha.tendsto.fst_nhds ha.tendsto.snd_nhds hp
    let g := h.flight h₂ hb.tendsto.fst_nhds hb.tendsto.snd_nhds hq
    ⟨f.grazes g, f.meeting_i g, f.meeting_x g⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
