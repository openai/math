module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabWorkshopPlans
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Synchronized cubes of machines

These hypotheses, expressed on an arbitrary box, are useful e.g. for
parameter estimates for slab evolution, or for the drum response. They
should be combined with machine wellposedness and prices on each vertex.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra

open scoped Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-- Controlled cube of delay settings. -/
def Delay.Sync (b : Budget) (B : Hy Box) (d : HC (Delay I)) (r : ℝ)
    (T : Hy (Set ℝ)) : Prop :=
  ∃ n : Hy ℕ, ∃ p : Hy ℝ,
    Ev (B.At (d.count = n ∧ (n ≠ 0 → d.span = p))) ∧
    ↑n ≲[b] 1 ∧ |p| ≲[b] 1 ∧
    ∀ i : Hy ℕ, Ev (i < n) →
      d.sensor i ≲g[b, (WS 0 0 T).box B] 1 ∧ d.sender i ≲g[b, (WS r 0 T).box B] 1

namespace Machine

/-- Common cutoff and damping profile. The damping parameter may vary over
two values with box control on the reciprocals; or it may be constant. -/
structure InTune (b : Budget) (B : Hy Box) (l : HC (Machine I)) (c : Hy Shop) :
    Prop where
  st : ∃ s : Stencil 3, Ev (c.st = s)
  damp : ∃ d : He.Damp, Ev (B.At (l.damp = d))
  knobs : Ev (∃ k : ℝ, B.At (l.k = k)) ∨
    Ev (∃ j k : ℝ, B.At (l.k = j ∨ l.k = k)) ∧ l.k⁻¹ ≲g[b, Gauge.ofNorm.box B] 1

/-- Synchronized pure-para machines. -/
structure Sync (b : Budget) (B : Hy Box) (l : HC (Machine I)) (c : Hy Shop)
    (T : Hy (Set ℝ)) : Prop extends InTune b B l c where
  para : Ev (B.At l.Para)
  choice : ∃ w : Hy (WaveChoice 3), Ev (B.At (l.choice = w)) ∧ Soft b w
  lc : l.lc ≲g[b, (WS 20 0 T).box B] 1

/-- Synchronized actual machines. -/
structure SyncActual (b : Budget) (B : Hy Box) (l : HC (Machine I)) (c : Hy Shop)
    (r : ℝ) (T : Hy (Set ℝ)) : Prop extends InTune b B l c where
  actual : Ev (B.At (l.choice = .actual))
  lc : l.lc ≲g[b, (WS r 0 T).box B] 1
  delay : Delay.Sync b B l.delay r T

/-- Slab well-posedness on all vertices. -/
def Planned (b : Budget) (B : Hy Box) (l : HC (Machine I)) (c : Hy Shop)
    (r : ℝ) (a z : Hy ℝ) : Prop :=
  ∀ S : Hy (Finset ℕ), Ev (S ⊆ B.axes) → Plan b (vertex S l) c r a z

end Machine

/-! ## Rules -/

variable {b b' : Budget} {B B' : Hy Box} {r r' : ℝ} {T T' : Hy (Set ℝ)}
  {f : Hy Face}

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : HC (Ground E)} {j : ℕ}

private theorem wsV : EvValid (WS (E := E) r j T) := Ev.of_forall WS_valid

private theorem wsSmaller (hu : u ≲g[b, (WS r j T).box B] 1) (hr : r' ≤ r) (ht : Ev (T' ⊆ T)) :
    u ≲g[b, (WS r' j T').box B] 1 :=
  hu.map (by
    filter_upwards [ht] with _ ht _ hu g hg
    exact WS_of_le (WS_mono (hu g hg) ht) hr le_rfl)

private theorem pullAt {P : HC Prop} (hP : Ev (B.At P)) (hf : Ev (f.Fits B' B)) :
    Ev (B'.At (f.pull P)) := by
  filter_upwards [hf, hP] with _ hf hP _ _ using hf.pull hP

end

namespace Delay

variable {d : HC (Delay I)}

theorem Sync.mono (h : Sync b B d r T) (hb : b ≤ b') : Sync b' B d r T := by
  obtain ⟨n, p, he, hn, hp, h⟩ := h
  exact ⟨n, p, he, hn.mono hb, hp.mono hb, fun i hi => ⟨(h i hi).1.mono hb, (h i hi).2.mono hb⟩⟩

theorem Sync.weaken (h : Sync b B d r T) (hr : r' ≤ r) (ht : Ev (T' ⊆ T)) :
    Sync b B d r' T' := by
  obtain ⟨n, p, he, hn, hp, h⟩ := h
  exact ⟨n, p, he, hn, hp, fun i hi =>
    ⟨wsSmaller (h i hi).1 le_rfl ht, wsSmaller (h i hi).2 hr ht⟩⟩

theorem Sync.pull (h : Sync b B d r T) (hf : Ev (f.Fits B' B)) :
    Sync b B' (f.pull d) r T := by
  obtain ⟨n, p, he, hn, hp, h⟩ := h
  exact ⟨n, p, pullAt he hf, hn, hp, fun i hi =>
    ⟨(h i hi).1.box_pull wsV hf, (h i hi).2.box_pull wsV hf⟩⟩

theorem sync_empty (h : Ev (B.At (d.count = 0))) : Sync b B d r T := by
  refine ⟨0, 0, ?_, ?_, ?_, fun i hi => ?_⟩
  · filter_upwards [h] with _ h _ hv using ⟨h hv, (· rfl |>.elim)⟩
  · exact .const _
  · exact .const _
  · obtain ⟨_, hi⟩ := hi.exists
    exact (Nat.not_lt_zero _ hi).elim

end Delay

namespace Machine

variable {l : HC (Machine I)} {c : Hy Shop}

omit [Fintype I] in
theorem InTune.erase (h : InTune b B l c) : InTune b B l c.erase :=
  ⟨h.st, h.damp, h.knobs⟩

omit [Fintype I] in
theorem InTune.mono (h : InTune b B l c) (hb : b ≤ b') : InTune b' B l c :=
  ⟨h.st, h.damp, h.knobs.imp_right (fun k => ⟨k.1, k.2.mono hb⟩)⟩

omit [Fintype I] in
theorem InTune.pull (h : InTune b B l c) (hf : Ev (f.Fits B' B)) :
    InTune b B' (f.pull l) c := by
  obtain ⟨d, hd⟩ := h.damp
  refine ⟨h.st, ⟨d, pullAt hd hf⟩, h.knobs.imp (fun hk => ?_) (fun hk => ?_)⟩
  · filter_upwards [hk, hf] with _ hk hf
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, fun _ _ => hf.pull hk⟩
  · refine ⟨?_, hk.2.box_pull (Ev.of_forall Gauge.ofNorm_valid) hf⟩
    filter_upwards [hk.1, hf] with _ hk hf
    obtain ⟨j, k, he⟩ := hk
    exact ⟨j, k, fun _ _ => hf.pull he⟩

theorem Sync.erase (h : Sync b B l c T) : Sync b B l c.erase T :=
  ⟨h.toInTune.erase, h.para, h.choice, h.lc⟩

theorem Sync.mono (h : Sync b B l c T) (hb : b ≤ b') : Sync b' B l c T :=
  ⟨h.toInTune.mono hb, h.para, h.choice.imp (fun _ hw => ⟨hw.1, hw.2.mono hb⟩), h.lc.mono hb⟩

theorem Sync.restrict (h : Sync b B l c T) (ht : Ev (T' ⊆ T)) : Sync b B l c T' :=
  ⟨h.toInTune, h.para, h.choice, wsSmaller h.lc le_rfl ht⟩

theorem Sync.pull (h : Sync b B l c T) (hf : Ev (f.Fits B' B)) : Sync b B' (f.pull l) c T := by
  obtain ⟨w, hw, hs⟩ := h.choice
  exact ⟨h.toInTune.pull hf, pullAt h.para hf, ⟨w, pullAt hw hf, hs⟩, h.lc.box_pull wsV hf⟩

theorem SyncActual.erase (h : SyncActual b B l c r T) : SyncActual b B l c.erase r T :=
  ⟨h.toInTune.erase, h.actual, h.lc, h.delay⟩

theorem SyncActual.mono (h : SyncActual b B l c r T) (hb : b ≤ b') :
    SyncActual b' B l c r T :=
  ⟨h.toInTune.mono hb, h.actual, h.lc.mono hb, h.delay.mono hb⟩

theorem SyncActual.weaken (h : SyncActual b B l c r T) (hr : r' ≤ r) (ht : Ev (T' ⊆ T)) :
    SyncActual b B l c r' T' :=
  ⟨h.toInTune, h.actual, wsSmaller h.lc hr ht, h.delay.weaken hr ht⟩

theorem SyncActual.pull (h : SyncActual b B l c r T) (hf : Ev (f.Fits B' B)) :
    SyncActual b B' (f.pull l) c r T :=
  ⟨h.toInTune.pull hf, pullAt h.actual hf, h.lc.box_pull wsV hf, h.delay.pull hf⟩

theorem Soft.congr {w w' : Hy (WaveChoice 3)} (h : Soft b w) (he : Ev (w = w')) :
    Soft b w' := by
  obtain ⟨g, p, hg, h⟩ := h
  exact ⟨g, p, by filter_upwards [he, hg] with _ e hg using e ▸ hg, h⟩

theorem Sync.vertex (h : Sync b B l c T) {S : Hy (Finset ℕ)} (hs : Ev (S ⊆ B.axes)) :
    Gentle b (vertex S l) c T where
  para := ev_at.mp h.para S hs
  soft := by
    obtain ⟨w, he, hw⟩ := h.choice
    exact hw.congr (by filter_upwards [hs, he] with _ hs he using (he.vertex hs).symm)
  damp := by
    obtain ⟨d, hd⟩ := h.damp
    exact ⟨d, ev_at.mp hd S hs⟩
  st := h.st
  lc := h.lc.vertex hs

variable {L : Hy (Machine I)}

theorem Gentle.sync (h : Gentle b L c T) (B : Hy Box) : Sync b B L c T where
  st := h.st
  damp := h.damp.imp (by intro _ hd; filter_upwards [hd] with _ hd _ _ using hd)
  knobs := .inl (.of_forall ⟨L.k, fun _ _ => rfl⟩)
  para := ev_at.mpr (fun _ _ => h.para)
  choice := ⟨L.choice, ev_at.mpr (fun _ _ => .of_forall rfl), h.soft⟩
  lc := h.lc.const_box wsV _

variable {a z : Hy ℝ}

theorem Planned.erase (h : Planned b B l c r a z) : Planned b B l c.erase r a z :=
  fun S hs => (h S hs).erase

theorem Planned.mono (h : Planned b B l c r a z) (hb : b ≤ b') :
    Planned b' B l c r a z := fun S hs => (h S hs).mono hb

theorem Planned.of_le (h : Planned b B l c r a z) (ht : threshold ≤ r') (hr : r' ≤ r) :
    Planned b B l c r' a z := fun S hs => (h S hs).of_le ht hr

theorem Planned.pull (h : Planned b B l c r a z) (hf : Ev (f.Fits B' B)) :
    Planned b B' (f.pull l) c r a z :=
  fun S _ => h (f.map S) (by filter_upwards [hf] with _ hf using hf.map _)

theorem Planned.empty (h : Planned b B l c r a z) : Plan b (vertex ∅ l) c r a z :=
  h ∅ (.of_forall (by simp))

theorem Planned.ready (h : Planned b B l c r a z) : Ev (B.At (l.Ready c r (Icc a z))) :=
  ev_at.mpr (fun S hs => (h S hs).ready)

theorem Planned.aligned (h : Planned b B l c r a z) : Ev (B.At (l.Aligned a)) :=
  ev_at.mpr (fun S hs => (h S hs).aligned)

theorem Plan.planned (h : Plan b L c r a z) (B : Hy Box) : Planned b B L c r a z :=
  fun _ _ => h

end Machine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
