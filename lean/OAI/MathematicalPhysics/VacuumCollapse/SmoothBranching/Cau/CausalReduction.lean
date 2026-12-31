module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalConclusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalMaximalAPI

/-!
# Assembly of the causal reduction

Theorem A (closed case) and C (creased case) share the maximality, domain
and horizon identification, reception, sky first arrivals and smaller
extension through smooth panels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau

set_option autoImplicit false
public section

open Lor Set Filter
open scoped ContDiff Topology

variable {N : Mfd 4} {g h : Lor N} {M P H Hstar B D : Set N} {σ : V 3 → N}
  {k : ℕ∞ω}

lemma Physical.pastDev (p : Physical k g M σ P H Hstar) :
    g.PastDev P M (range σ) :=
  ⟨p.vacuum.toGoodOn, p.vacuum.isOpen, p.dev.isOpen, p.subset, p.past, p.dev.cauchy⟩

lemma Physical.ctx (p : Physical k g M σ P H Hstar) (r : g.Regular 2 P) :
    g.ObserverCtx P M σ :=
  ⟨p.dev.initialSlice, r, p.dev.isOpen, p.dev.cauchy.subset, p.subset⟩

/-- For smooth passage retain all panels. -/
lemma Physical.all_panels (p : Physical ∞ g M σ P H Hstar) :
    ∃ T, Physical ∞ g M σ P H T ∧ ∀ U ⊆ H, g.Panels M U → U ⊆ T := by
  let T := {x | ∃ U ⊆ H, g.Panels M U ∧ x ∈ U}
  have incl : ∀ U ⊆ H, g.Panels M U → U ⊆ T :=
    fun _ s h _ hx => ⟨_, s, h, hx⟩
  have star : T ⊆ H := by rintro _ ⟨_, s, _, hx⟩; exact s hx
  have fr := star.trans p.frontier_eq.symm.subset
  have ae : N.Null 3 (H \ T) := by
    have small : H \ T ⊆ H \ Hstar := sdiff_subset_sdiff_right (incl _ p.star p.panels)
    exact fun x => MeasureTheory.measure_mono_null
      (image_mono (inter_subset_inter_left _ small)) (p.almost x)
  refine ⟨T, { p with
    star
    panels := ?_
    smooth := fun _ hx => ⟨_, (fr hx).1, p.vacuum.toRegular⟩
    almost := ae }, incl⟩
  rintro x ⟨U, sub, pan, hx⟩
  obtain ⟨f, V, op, xv, cd, spec⟩ := pan x hx
  obtain ⟨W, near, ow, xw⟩ := mem_nhds_iff.mp (pan.eventually p.dev.isOpen hx)
  refine ⟨f, V ∩ W, op.inter ow, ⟨xv, xw⟩, cd.mono inter_subset_left, fun y hy => ?_⟩
  obtain ⟨pre, e, normal⟩ := spec y hy.1
  exact ⟨pre, Iff.trans ⟨fun h => near hy.2 (fr h).2, fun h => incl U sub pan h⟩ e, normal⟩

variable [PathTheory] [LimitAPI] [NormalAPI] [GeoCore] [ObserverAPI] [MaximalAPI]

/-- The signal/observer argument for maximality. -/
theorem Physical.mg (p : Physical k g M σ P H Hstar) (r : g.Regular 2 P)
    {a : ℝ} {γ : ℝ → Tangent N} {w b : Bool}
    (e : g.IsEmitter M w b a γ) (s : g.Signal M σ P H B a γ) :
    g.MG M σ := by
  apply p.dev.mg p.pastMax
  apply p.observers.typical.dense.mono
  rintro l ⟨T, cross⟩ L
  obtain ⟨lives, recep⟩ := s.receives p.pastDev e.neg (p.ctx r) cross
  obtain ⟨t, hk, ⟨_, ha, hc⟩, u, hu, first, -⟩ := ((e.k L).and_eventually
    (s.late.and (recep 0 ⟨le_rfl, cross.pos⟩))).exists
  exact ⟨u, hu.le, lives u first.1.1, _, ⟨_, ha, hc.causal p.dev.toGoodOn⟩, first.1.2, hk⟩

variable [Sky.API] [Sky.IntrinsicAPI]

theorem Physical.facts (p : Physical k g M σ P H Hstar)
    {a : Bool → ℝ} {γ : Bool → ℝ → Tangent N} {w : Bool} {F : Sky N}
    (e : ∀ b, g.IsEmitter M w b (a b) (γ b))
    (s : ∀ b, g.Signal M σ P H B (a b) (γ b))
    (sky : F.Paint g h M B P D)
    (gh : h.GH B) (exh : g.Exhausts M P D) :
    g.MG M σ ∧ ∃ S, CausalFacts k w g M σ P H S Hstar h B D F a γ := by
  have r := sky.reg
  have mg := p.mg r (e true) (s true)
  have dep := (s true).depend_eq p.pastDev p.frontier_eq (e true).neg
  have f := passage_of_depend p.vacuum p.strong p.dev.isOpen p.subset p.past p.frontier_eq
    p.observers p.pastDev.acausal dep
  obtain ⟨S, sub, fs, ret⟩ := f.smooth p.dev.toVacuum p.dev.cauchy (p.ctx r)
    p.star p.panels p.smooth p.almost
  refine ⟨mg, S, {
    nonflat := ?_
    full := f
    smooth := fs
    smaller := sub
    retained := ret
    panels := p.panels
    cross := fun _ _ hc => hc.mono fs.vacuum.isOpen r sub p.star
    sky := sky.end_spec gh
    exhausts := exh
    emitters := e
    signals := s
    arrivals := fun b => sky.arrivals gh (e b).neg (e b).geo (e b).mem (e b).causal (e b).ne
      (fun _ ht _ hx => (s b).reach _ ht _ (p.frontier_eq.subset hx)) (s b).escape
    receives := fun _ _ hc b => (s b).receives p.pastDev (e b).neg (p.ctx r) hc
    intrinsic := sky.intrinsic gh exh }⟩
  obtain ⟨_, hk, ⟨_, _, hc⟩⟩ := (((e true).k 0).and_eventually (s true).late).exists
  exact ⟨_, hc.right_mem, abs_pos.mp hk⟩

theorem reductionAPI [Crease.BlackAPI] : ReductionAPI where
  closed _ p e s sky gh exh cyl ending full star := by
    have visible := fun x hx => (p.observers.access (p.ctx sky.reg) p.dev.cauchy (x := x) hx).elim
      (fun _ hy => sky.visible (p.frontier_eq.symm.subset hy.1) hy.2)
    obtain ⟨mg, _, cf⟩ := p.facts e s sky.paint gh exh
    rw [← full, ← star] at cf
    refine ⟨mg, _, cf, cyl, ?_, visible, sky.noWeakTrap gh p.dev.toVacuum visible⟩
    rw [sky.cut_zero]
    exact ending
  creased p e s sky gh exh crease visible := by
    obtain ⟨_, p, all⟩ := p.all_panels
    obtain ⟨mg, _, cf⟩ := p.facts e s sky gh exh
    refine ⟨mg, _, _, cf, crease, visible, ?_, p.almost, all⟩
    rw [← cf.sky.frame.same.causal_rel]
    obtain ⟨_, hx⟩ := crease
    exact Crease.BlackAPI.exists_black sky.reg p.dev.isOpen p.past
      p.frontier_eq.symm.subset hx sky.eq.symm.subset

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cau.reductionAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau
