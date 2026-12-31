module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Guide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.QuayWharf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.GradeFestival

/-!
# Transition agendas in the axial era

ADS dann; F D.
A transition wave geometry comes in two versions over one roll:
G-only and the joint setup. Here are the choices for coupling
to G in the joint setup; in particular we install the lamp
(the extra clock velocity on G labels) and choose G budgets
and width regimes for a show.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
@[expose] public section
noncomputable section

section

open ZoomCalc Aurora Place Geo

variable [Request] [Design] [Forecast] [Zoom]

def Aurora.Jar.eChi {b : Book} (j : Jar b) : G.EChi where
  M := j.a.lamp.M
  apron := {X | b.Lit X}
  xi η X := KC.wave (η * j.yaw 0 X)
  lam := {(b.lam : KC)}

def Season.step : Season → ℝ
  | .warm => 0
  | .active r => r

variable [Camera]

def Season.scopes (i : G.Issue) : Season → Set G.Wx.Scope
  | .warm => G.Wx.warm i.y
  | .active r => G.Wx.active i.y (G.Wx.down i.y i.reel r)

/-- G agenda for an era show. In idle this is at warm or
active broad width; otherwise day width, permitting an
optional cellar (lock the mask to a specific mesh point). -/
def Aurora.Show.wharf (i : G.Issue) {j : Jar (.openSet i.y i.h)}
    (s : Show j) (τ : Season) : G.Wharf i where
  e := j.eChi
  T := s.time
  B := s.x
  mask := 400 + 100 * s.program.raw
  limit := knob j.g.limit s.program.raw
  gleam := gleam s.program.stage
  idle := s.program.stage == .idle
  cold := if s.program.stage = .idle then τ.scopes i else {s.day}
  exhibit := i.reel
  step := τ.step
  fixed := s.cellar.map fun (t, σ) => j.g.pool t.pool + σ / j.g.mesh t.hue

namespace Aurora.Show

variable {i : G.Issue} {j : Jar (.openSet i.y i.h)}
  {s : Show j} {τ : Season}

omit [Camera] in
theorem Sound.wxDay (hs : s.Sound) (hx : 0.9 * (Book.openSet i.y i.h).band ≤ s.x) :
    G.Wx.Day i.y s.time s.x where
  time := by
    have ht : s.time ∈ Set.Icc (0.9 * (i.y.f * Rung.tz i.y.page)) (i.y.f * Rung.tz i.y.page) :=
      hs.time
    exact ⟨le_trans (by eprice [i.y.pos]) ht.1, ht.2.trans (by eprice [i.y.pos])⟩
  width := by
    have lower : 0.9 * (i.y.f * Rung.band i.y.page) ≤ s.x := hx
    have upper : s.x ≤ i.y.f * Rung.band i.y.page := hs.x.2
    exact ⟨le_trans (by eprice [i.y.pos]) lower, upper.trans (by eprice [i.y.pos])⟩

theorem wharf_idle : (s.wharf i τ).idle = true ↔ s.program.stage = .idle :=
  beq_iff_eq

theorem wharf_idleScopes (h : (s.wharf i τ).idle = true) : (s.wharf i τ).cold = τ.scopes i :=
  ite_eq_left (wharf_idle.mp h)

theorem wharf_warms (h : (s.wharf i .warm).idle = true) : (s.wharf i .warm).Warms :=
  ⟨rfl, h, wharf_idleScopes h⟩

theorem wharf_active (fest : G.Wx.Festival i.y i.concert i.reel) {r : ℝ} (hr : G.Wx.Range r)
    (h : (s.wharf i (.active r)).idle = true) :
    (s.wharf i (.active r)).Active i.reel r :=
  ⟨rfl, rfl, h, fest, hr, wharf_idleScopes h⟩

theorem Sound.wharf_valid [G.Head.Flute] (cred : i.Credible) (roll : j.g = i.roll)
    (lim : KHuge j.g.limit) (fest : G.Wx.Festival i.y i.concert i.reel)
    (use : i.Usage (some j.eChi))
    (hs : s.Sound) (hx : 0.9 * (Book.openSet i.y i.h).band ≤ s.x) (ht : τ.Valid) :
    (s.wharf i τ).Valid := by
  have hk := knob_huge lim hs.program.raw
  refine ⟨cred, fest, use, hs.wxDay hx, hk.pos, ?_,
    (khuge_iff hk.pos.le).mp hk, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← roll]
    apply le_trans (le_abs_self _)
    change |knob j.g.limit s.program.raw| ≤ _
    simpa only [abs_of_pos lim.pos] using (knob_lt lim hs.program.raw).lt.le
  · change 400 + 100 * s.program.raw ∈ Set.Icc (257 : ℝ) 512
    constructor <;> linarith [hs.program.raw.1, hs.program.raw.2]
  · change gleam s.program.stage ≤ 0.8
    cases s.program.stage with
    | idle | cut => exact le_rfl
    | late =>
      change (0.75 : ℝ) ≤ 0.8
      norm_num
  · intro idle
    rw [wharf_idle] at idle
    simp only [wharf]
    match e : s.cellar with
    | none => rfl
    | some (t, σ) =>
      have ec := (hs.cellar e).1
      rw [idle] at ec
      contradiction
  · cases τ with
    | warm => exact fun h => .inl (wharf_warms h)
    | active r => exact fun h => .inr ⟨_, _, wharf_active fest ht h⟩
  · intro h
    exact ite_eq_right fun a => Bool.false_ne_true (h.symm.trans (wharf_idle.mpr a))

theorem allows [G.Head.Flute] {τ' : Season} (ht : τ'.Valid) (wider : τ.Widens τ') :
    (s.wharf i τ).Allows (s.wharf i τ') := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  change τ.step ≤ τ'.step
  cases τ <;> cases τ'
  · exact le_rfl
  · exact zero_le_one.trans ht.1
  · cases wider
  · exact wider

end Aurora.Show
end

/-! ## Frequency sectors -/

namespace Dock
open ZoomCalc

variable [Zoom]

section
variable {i : Type} [Finite i]

/-- Which subdesign a design uses at one frequency. -/
structure Runs (d s : Dock i) (k : Clock i) : Prop where
  has : d.plan.Has k ↔ s.plan.Has k
  face : d.plan.face k = s.plan.face k
  windows : d.plan.windows k = s.plan.windows k
  C : d.horn.C k = s.horn.C k
  T : d.horn.T k = s.horn.T k
  buzz (r) : d.buzz r k = s.buzz r k

variable {d e f : Dock i} {k : Clock i}

theorem Runs.trans (h : Runs d e k) (h' : Runs e f k) : Runs d f k :=
  ⟨h.has.trans h'.has, h.face.trans h'.face, h.windows.trans h'.windows,
    h.C.trans h'.C, h.T.trans h'.T, fun _ => (h.buzz _).trans (h'.buzz _)⟩

theorem Sector.trans (h : Sector d e) (h' : Sector e f) : Sector d f :=
  ⟨fun h₁ => h'.has (h.has h₁), fun h₁ => h'.basic (h.basic h₁),
    fun h₁ => h'.fine (h.fine h₁), fun h₁ h₂ => h'.sliced (h.basic h₁) (h.sliced h₁ h₂),
    fun h₁ => (h'.C (h.basic h₁)).trans (h.C h₁), fun h₁ => (h'.T (h.basic h₁)).trans (h.T h₁),
    fun _ _ h₁ => (h'.buzz _ (h.basic h₁)).trans (h.buzz _ h₁)⟩

variable {p : Clock i → Bool}

theorem Pair.runs_left (hp : Pair d e p) (hk : p k = true) : (merge d e p).Runs d k :=
  ⟨hp.has_left hk, ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, ite_eq_left hk, fun _ => ite_eq_left hk⟩

theorem Pair.runs_right (hp : Pair d e p) (hk : p k = false) : (merge d e p).Runs e k :=
  have hn : ¬ p k = true := by simp [hk]
  ⟨hp.has_right hk, ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, ite_eq_right hn, fun _ => ite_eq_right hn⟩

end

open scoped Classical ArrayFast

private theorem mask_lifts {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {R : Type} [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {D S : Type} [Reps D S] {f : D → A} {s : Set D} (h : LiftsOn f s)
    (h' : ∀ x ∈ s, CartInt (f x)) :
    LiftsOn (fun x => if f x = 0 then (1 : KC) else 0) s := by
  apply (((LiftsOn.const (1 : K)).sub (h.pairZ h)).max (.const 0)).ofK.congr
  intro x hx
  dsimp only
  split
  · rename_i e
    simp [e]
  · rename_i e
    have hp := lt_of_le_of_ne (pairZ_self_nonneg _) (Ne.symm (mt pairZ_self_eq_zero.mp e))
    have ha := IntK.zero.add_one_le ((h' x hx).pairZ (h' x hx)) hp
    rw [zero_add] at ha
    rw [max_eq_right (sub_nonpos.mpr ha)]
    simp

variable [Request] [Design] [Forecast] [Size] [Place.Socket] {m : Menu}

def pickG (k : Spool m) : Bool :=
  decide (eh k = 0 ∧ gh k ≠ 0)

def pickE (k : Spool m) : Bool :=
  decide (eh k ≠ 0)

private theorem liftedE :
    LiftsOn (fun k : Spool m => if pickE k then (1 : KC) else 0) (Clock.lattice _) := by
  apply ((LiftsOn.const 1).sub (mask_lifts (lifts_eh.restrict _) fun k h =>
    ((cartInt_decode (k := k)).mp h).1)).congr
  intro k _
  by_cases e : eh k = 0 <;> simp [pickE, e]

private theorem liftedG :
    LiftsOn (fun k : Spool m => if pickG k then (1 : KC) else 0) (Clock.lattice _) := by
  apply ((mask_lifts (lifts_eh.restrict _) fun k h => ((cartInt_decode (k := k)).mp h).1).mul
    ((LiftsOn.const 1).sub (mask_lifts (lifts_gh.restrict _) fun k h =>
      ((cartInt_decode (k := k)).mp h).2.1))).congr
  intro k _
  by_cases e : eh k = 0
  · by_cases g : gh k = 0 <;> simp [pickG, e, g]
  · simp [pickG, e]

/-- Attach the pure χ-modes to the EH deck, then attach the G deck. -/
def joint (g e c : Dock (Fin (G.dim m))) :=
  merge g (merge e c pickE) pickG

/-- Triple coupling certificate. -/
structure Coupled (d g e c : Dock (Fin (G.dim m))) : Prop where
  eq : d = joint g e c
  inner : Pair e c pickE
  outer : Pair g (merge e c pickE) pickG
  safeG : g.Safe
  safeE : e.Safe
  safePure : c.Safe

variable {d g e c : Dock (Fin (G.dim m))}

theorem coupled (hg : g.Safe) (he : e.Safe) (hc : c.Safe)
    (leg : e.plan.Λ = g.plan.Λ) (lcg : c.plan.Λ = g.plan.Λ)
    (hasG : ∀ k, g.plan.Has k → eh k = 0 ∧ gh k ≠ 0)
    (hasE : ∀ k, e.plan.Has k → eh k ≠ 0)
    (hasPure : ∀ k, c.plan.Has k → eh k = 0 ∧ gh k = 0) :
    Coupled (joint g e c) g e c := by
  refine ⟨rfl, ⟨leg.trans lcg.symm, ?_, ?_, liftedE⟩, ⟨leg.symm, ?_, ?_, liftedG⟩, hg, he, hc⟩
  · exact fun k hk => decide_eq_true (hasE k hk)
  · exact fun k hk => decide_eq_false (not_not.mpr (hasPure k hk).1)
  · exact fun k hk => decide_eq_true (hasG k hk)
  · intro k hk
    apply decide_eq_false
    rcases merge_has.mp hk with h|h
    · exact fun eq => hasE k h eq.1
    · exact fun eq => eq.2 (hasPure k h).2

namespace Coupled
variable (h : Coupled d g e c)
include h

variable {k : Spool m}

theorem runsG (he : eh k = 0) (hg : gh k ≠ 0) : d.Runs g k := by
  rw [h.eq]; exact h.outer.runs_left (decide_eq_true ⟨he, hg⟩)

theorem runsE (he : eh k ≠ 0) : d.Runs e k := by
  rw [h.eq]
  exact (h.outer.runs_right (decide_eq_false (fun e => he e.1))).trans
    (h.inner.runs_left (decide_eq_true he))

theorem runsPure (he : eh k = 0) (hg : gh k = 0) : d.Runs c k := by
  rw [h.eq]
  exact (h.outer.runs_right (decide_eq_false (fun e => e.2 hg))).trans
    (h.inner.runs_right (decide_eq_false (not_not.mpr he)))

theorem extra {f} : d.plan.extra f ↔ g.plan.extra f ∧ e.plan.extra f ∧ c.plan.extra f := by
  rw [h.eq]; rfl

theorem has : d.plan.Has k ↔ g.plan.Has k ∨ e.plan.Has k ∨ c.plan.Has k := by
  rw [h.eq, joint, merge_has, merge_has]

theorem lam : d.plan.Λ = g.plan.Λ := by rw [h.eq]; rfl

variable [GraftTheory]

theorem safeInner : (merge e c pickE).Safe :=
  h.inner.safe h.safeE h.safePure

theorem safe : d.Safe := by rw [h.eq]; exact h.outer.safe h.safeG h.safeInner

theorem sectorG : Sector g d := by
  rw [h.eq]; exact h.outer.sector_left h.safeG h.safeInner

theorem sectorInner : Sector (merge e c pickE) d := by
  rw [h.eq]; exact h.outer.sector_right h.safeG h.safeInner

theorem sectorE : Sector e d :=
  (h.inner.sector_left h.safeE h.safePure).trans h.sectorInner

theorem sectorPure : Sector c d :=
  (h.inner.sector_right h.safeE h.safePure).trans h.sectorInner

theorem background {x} : d.plan.Background x ↔
    g.plan.Background x ∧ e.plan.Background x ∧ c.plan.Background x := by
  rw [h.eq, joint, h.outer.background, h.inner.background]

theorem solid {U cost gain} (hg : g.Solid U cost gain) (he : e.Solid U cost gain)
    (hc : c.Solid U cost gain) : d.Solid U cost gain := by
  rw [h.eq]; exact h.outer.solid hg (h.inner.solid he hc)

end Coupled
end Dock

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
