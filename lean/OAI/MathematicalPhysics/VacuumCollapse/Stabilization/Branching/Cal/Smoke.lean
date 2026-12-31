module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Light
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# Compactness for sights

On a sight through a limiting vertex, we can control all the candidate
nearby fake rays: their futures by stability of transverse exit,
their infinite pasts by the gentle tail geometry (away from dirt).
Thus the sight persists if limiting dirt is excluded just on its ink.
Polarity avoidance persists as well.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar Set Filter SmoothBranching.Ultra
open scoped Topology

variable [SiteCore] {φ : Farm} {r : ℝ} {s : Hy Shell} {c ci : Hy Corr} {s₀ : Shell}
    {z₀ : V 4} {p₀ : V 3} {z x y : Hy (V 4)} {p : Hy (V 3)}

namespace Smoke

omit [SiteCore]

lemma space (h : Near (𝓝 z₀) z) : Near (𝓝 (sp z₀)) (sp z) :=
  h.map ((spCLM 3).continuous.tendsto _)

lemma radius (h : Near (𝓝 z₀) z) : Near (𝓝 (rad (sp z₀))) (rad (sp z)) :=
  (space h).map (continuous_rad.tendsto _)

lemma time (h : Near (𝓝 z₀) z) : Near (𝓝 (z₀ 0)) (z 0) :=
  h.map ((continuous_apply _).tendsto _)

lemma point {t₀ : ℝ} {t : Hy ℝ} (h : Near (𝓝 t₀) t) (hp : Near (𝓝 p₀) p) :
    Near (𝓝 (tx t₀ p₀)) (tx t p) :=
  ((txCLE 3).continuous.tendsto _).comp (h.tendsto.prodMk_nhds hp.tendsto)

end Smoke
open Smoke

namespace HeaderLimit

variable [HeaderFace] [Sector.API]

/-- Forward rays have compact limits, even for a seed direction on the
closed edge of the allowed sector. -/
lemma physical_future (h : HeaderLimit φ r s c ci s₀)
    (ha : Sector.Allowed φ.rho φ.ok (ofI z₀ 0) (sp (ofI z₀), p₀))
    (hz : Near (𝓝 z₀) z) (hp : Near (𝓝 p₀) p)
    (hx : Ev (FakeX r s z p x)) (ht : Ev (ofI z 0 ≤ x 0)) :
    ∃ x₀, FakeX r s₀ z₀ p₀ x₀ ∧ Near (𝓝 x₀) x := by
  have hu : Sector.stage r ⊆ Cyl.X := fun _ hz => hz.1
  have hq := hz.map (contDiff_ofI.continuous.tendsto _)
  obtain ⟨t₀, -, hy, ht, hr⟩ :=
    (Sector.transfer_exit (h.header.mono (·.porch_gate_f)) h.seed.porch_gate_f hu h.weak_f.toLite
      (time hq) ((space hq).tendsto.prodMk_nhds hp.tendsto)
      (h.seed.cone.exit ha)).2.2 _ (ht.and (hx.mono (·.through)))
  exact ⟨_, .of_through hy, (point ht hr.tendsto.fst_nhds).tendsto.congr'
    (hx.mono fun h => by rw [h.pos, tx_sp])⟩

end HeaderLimit

/-- Candidate for sight transfer; no condition on limiting dirt yet. -/
structure Drift (φ : Farm) (r : ℝ) (s : Hy Shell) (c ci : Hy Corr) (s₀ : Shell)
    (z : Hy (V 4)) (p : Hy (V 3)) (z₀ : V 4) (p₀ : V 3) : Prop
    extends HeaderLimit φ r s c ci s₀ where
  base : Sight φ s₀ z₀ p₀
  vertex : Near (𝓝 z₀) z
  momentum : Near (𝓝 p₀) p
  tube : Ev (rad (sp z) ≤ φ.rho)

namespace Drift

variable (h : Drift φ r s c ci s₀ z p z₀ p₀)
include h

section finite
open SmoothBranching.Ultra.Extensions
variable [HeaderFace]

omit [HeaderFace] in
lemma fakeChamber : Ev (Chamber s.f r z) :=
  (h.header.and h.tube).mono fun m => m.1.fake m.2

lemma future [Sector.API] [ChangeAPI]
    (hy : Ev (FakeI s z p y)) (ht : Ev (z 0 ≤ y 0)) :
    ∃ y₀, FakeI s₀ z₀ p₀ y₀ ∧ Near (𝓝 y₀) y := by
  have hw := h.fakeChamber.and hy
  obtain ⟨x₀, hx, hn⟩ := h.physical_future h.base.allowed h.vertex h.momentum
    (x := ofI y) (hw.mono fun m => m.1.physical m.2)
    ((hw.and ht).mono fun ⟨⟨hg, hy⟩, ht⟩ => (hg.time hy.start hy).mpr ht)
  have hi := (contDiffAt_toI (h.seed.porch_domI hx.mem)).continuousAt
  have ht : Near (𝓝 (toI x₀)) y := by simpa using hn.map hi
  exact ⟨_, (h.seed.fake h.base.tube).chamber hx (le_of_tendsto (radius ht).tendsto
    (hy.mono fun h => h.mem.2)), ht⟩

lemma past [BasinAPI] (hy : Ev (FakeI s z p y))
    (hle : Ev (y 0 ≤ z 0)) (hn : ¬ Near atBot (y 0)) :
    ∃ y₀, FakeI s₀ z₀ p₀ y₀ ∧ Near (𝓝 y₀) y := by
  obtain ⟨t₀, ht⟩ : ∃ t₀, Near (𝓝 t₀) (y 0) := by
    obtain ⟨a, ha⟩ : ∃ a, Ev (a ≤ y 0) := by
      by_contra! hh
      exact hn (tendsto_atBot.mpr fun b => (ev_not.mpr (hh b)).mono (le_of_not_ge ·))
    obtain ⟨b, hb⟩ := exists_gt (z₀ 0)
    have hu := (time h.vertex).ev (ge_mem_nhds hb)
    obtain ⟨t, -, ht⟩ := IsCompact.exists_near (x := y 0) isCompact_Icc
      (ha.and ((hle.and hu).mono fun h => h.1.trans h.2))
    exact ⟨_, ht⟩
  have hw := h.seed.fake_past_i h.base.tube h.base.ne
    (le_of_tendsto_of_tendsto ht.tendsto (time h.vertex).tendsto hle)
  have hr := (h.weak_fi.flow (_, _, _) (hw.mono fun x hx =>
    lt_of_le_of_lt hx.2 (by norm_num [Sector.R]))).tendsto.comp
    (tendsto_id.prodMk ((time h.vertex).tendsto.prodMk_nhds
      (((space h.vertex).tendsto.prodMk_nhds h.momentum.tendsto).prodMk_nhds ht.tendsto)))
  exact ⟨_, .of_through hw, (point ht hr.fst_nhds).tendsto.congr'
    (hy.mono fun h => (congrArg (tx _) h.pos).trans (tx_sp _))⟩

lemma finite [Sector.API] [ChangeAPI] [BasinAPI] (hy : Ev (FakeI s z p y))
    (hn : ¬ Near atBot (y 0)) :
    ∃ y₀, FakeI s₀ z₀ p₀ y₀ ∧ Near (𝓝 y₀) y := by
  by_cases hf : Ev (z 0 ≤ y 0)
  · exact h.future hy hf
  exact h.past hy ((ev_not.mpr hf).mono (le_of_not_ge ·)) hn

end finite

/-! ## Tail geometry -/

lemma ne : Ev (p ≠ 0) := h.momentum.tendsto.eventually_ne h.base.ne

lemma direction : Near (𝓝 (dir p₀)) (dir p) :=
  h.momentum.map (contDiffAt_dir (k := 0) h.base.ne).continuousAt

lemma tail [GentleTransferAPI] :
    Tail Sector.R s.sheet s.fi ci 0 s₀.sheet s₀.fi
      (z 0) (sp z, dir p) (z₀ 0) (sp z₀, dir p₀) :=
  GentleTransferAPI.tail h.tracking.rolls h.tracking.zero.toArenaWindow
    (by simpa using time h.vertex)
    ((space h.vertex).tendsto.prodMk_nhds h.direction.tendsto)
    (h.tube.mono fun hx => hx.trans h.seed.small) (dir_eq_zero.not.mpr h.base.ne)

lemma gap [GentleTransferAPI] (hy : Ev (FakeI s z p y)) (ht : Near atBot (y 0)) :
    Near (𝓝 0) (s.sheet.gap y) := by
  refine (h.tail.defect (y 0) (by simpa)).tendsto.fst_nhds.congr' (hy.mono fun m => ?_)
  let f := fun x => rad x - s.sheet.r (y 0) (angle x)
  exact congrArg f (RayOn.dir_iff.mpr m).pos

end Drift

namespace HeaderLimit

variable (h : HeaderLimit φ r s c ci s₀) {t₀ : ℝ} {t : Hy ℝ}
include h

lemma smoke_src (ht : Near (𝓝 t₀) t) : Near (𝓝 (s₀.src t₀)) (s.src t) := by
  simpa using h.tracking.zero.src _ _ ht

lemma smoke_sink (ht : Near (𝓝 t₀) t) : Near (𝓝 (s₀.sink t₀)) (s.sink t) := by
  simpa using h.tracking.zero.sink _ _ ht

lemma smoke_off (hx : Near (𝓝 p₀) p) (ht : Near (𝓝 t₀) t)
    (hn : p₀ ≠ s₀.src t₀ ∧ p₀ ≠ s₀.sink t₀) :
    Ev (p ≠ s.src t ∧ p ≠ s.sink t) := by
  have aux {q₀} {q : Hy (V 3)} (hq : Near (𝓝 q₀) q) (hne : p₀ ≠ q₀) : Ev (p ≠ q) :=
    (hx.tendsto.prodMk_nhds hq.tendsto).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem hne)
  exact (aux (h.smoke_src ht) hn.1).and (aux (h.smoke_sink ht) hn.2)

lemma smoke_r (ht : Near (𝓝 t₀) t) (hx : Near (𝓝 p₀) p) (hr : rad p₀ = 1) :
    Near (𝓝 (s₀.sheet.r t₀ p₀)) (s.sheet.r t p) := by
  have hn := (h.tracking.zero.ordinary (t₀, p₀) hr).tendsto.comp
    (tendsto_id.prodMk (ht.tendsto.prodMk_nhds hx.tendsto))
  exact hn.fst_nhds.congr' (Ev.of_forall (by simp [Sheet.shift, Sheet.r]))

variable [HeaderFace]

lemma smoke_lower (hg : Near (𝓝 0) (s.sheet.gap y)) : Ev (0.09 ≤ rad (sp y)) := by
  have hl : Ev (-0.001 ≤ rad (sp y) - s.sheet.r (y 0) (angle (sp y))) :=
    hg.ev (le_mem_nhds (by norm_num))
  exact (h.header.and hl).mono fun ⟨m, hl⟩ => by
    linarith only [hl, (m.front.band (y 0) (angle (sp y))).1]

lemma smoke_gap (hz : Near (𝓝 z₀) z) (hg : Near (𝓝 0) (s.sheet.gap z)) :
    Near (𝓝 (angle (sp z₀))) (angle (sp z)) ∧ s₀.sheet.gap z₀ = 0 := by
  have hr := ge_of_tendsto (radius hz).tendsto (h.smoke_lower hg)
  have hn := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hr)
  have ha := (space hz).map (contDiffAt_angle (k := 0) hn).continuousAt
  have he := h.smoke_r (time hz) ha (rad_angle _)
  exact ⟨ha, tendsto_nhds_unique ((radius hz).tendsto.sub he.tendsto) hg.tendsto⟩

end HeaderLimit

namespace Drift

variable (h : Drift φ r s c ci s₀ z p z₀ p₀)
    [HeaderFace] [Sector.API] [ChangeAPI]
include h

lemma outgoing (hb : Outgoing s₀ z₀ p₀) : Ev (Outgoing s z p) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hi => ev_imp.mpr fun hg => ?_
  have hy : Ev (FakeI s z p y) := hi.mono fun m => RayOn.dir_iff.mp (.of_incidence m)
  have ht : Ev (z 0 ≤ y 0) := hi.mono fun m => by simpa using m.sign
  obtain ⟨y₀, hy, hn⟩ := h.future hy ht
  obtain ⟨ha, hg⟩ := h.smoke_gap hn (tendsto_const_nhds.congr' (hg.mono Eq.symm))
  have ht := le_of_tendsto_of_tendsto (time h.vertex).tendsto (time hn).tendsto ht
  exact h.smoke_off ha (time hn) (hb (hy.incidence_dir (by simpa)) hg)

variable [GentleTransferAPI]

lemma beam (hb : Beam φ s₀ z₀ p₀) (hs : Ev (Sight φ s z p)) : Ev (Beam φ s z p) :=
  let hi := h.smoke_off h.tail.label (time h.vertex) hb.incoming
  (hs.and (hi.and (h.outgoing hb.outgoing))).mono fun m => ⟨m.1, m.2.1, m.2.2⟩

variable [BasinAPI]

lemma traces (hy : Ev (FakeI s z p y)) (hr : Ev (rad (sp y) ≤ φ.rho)) :
    ∃ y₀ ∈ ink φ s₀ z₀ p₀, Near (𝓝 y₀) y := by
  have hn : ¬ Near atBot (y 0) := fun hh =>
    (h.seed.farm.rho_lt.trans (by norm_num : (0.001:ℝ) < 0.09)).not_ge
      (ev_const.mp (((h.smoke_lower (h.gap hy hh)).and hr).mono fun m => m.1.trans m.2))
  obtain ⟨y₀, hy, hn⟩ := h.finite hy hn
  exact ⟨_, ⟨(h.seed.sight_fake_i h.base).mpr hy, le_of_tendsto (radius hn).tendsto hr⟩, hn⟩

lemma sight (hr : Reserves s (ink φ s₀ z₀ p₀)) : Ev (Sight φ s z p) := by
  have score : Ev (0 < φ.ok (sp z) (-dir p)) :=
    ((h.seed.farm.sector.cont.tendsto _).comp
      ((space h.vertex).tendsto.prodMk_nhds h.direction.tendsto.neg)).eventually
        (lt_mem_nhds h.base.score)
  have hc : Ev (∀ y, FakeI s z p y → y ∉ s.dirty) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_not.mpr fun hd => ?_
    obtain ⟨y₀, hm, hn⟩ := h.traces hy ((h.header.and hd).mono
      fun m => le_of_lt (m.1.clean m.2))
    exact ev_not.mp (hr _ hm _ hn) hd
  exact ((h.tube.and h.ne).and (score.and hc)).mono fun ⟨⟨a, b⟩, c, d⟩ =>
    ⟨a, b, c, fun _ _ _ hi => d _ (RayOn.dir_iff.mp (.of_incidence hi))⟩

end Drift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
