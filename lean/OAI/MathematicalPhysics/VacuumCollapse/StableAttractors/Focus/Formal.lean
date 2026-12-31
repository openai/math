module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.World
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Device
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Catch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondCarveLeading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.ProgressAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Locality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Health -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.BlendAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Oculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Eval -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Interpolate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.CodesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Rows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.PencilPoly -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondTailWorldTail

-- internal

/-!
# Focused series ([V] K)

The end of the recursion for the focal construction: all variants
(Training, Carving, Probing). Produces formal solutions; downstream
there is still the passage to actual evaluations. See `World` for
the key predicates (`Atlas` = formal solution); `Progress`,
`ProgressAPI` for local steps.

The namespace `Spine` builds
* a saturation spine `solve`: run the recursion, retaining each
  slice once past that slice by a big enough margin, saturate;
* by such a recursion, `probe`, and the small-delay `pin` (response);
* the primal recursion (with on-demand response via `pin`);
* its enhancement via interpolation, for families over a disk.

Reading preview: for Training or Carving look at
`Draft` (finite stage), `launch`, `Draft.step`,
`arm` (after saturation), `train` (all together).
For families crucially we can
advance drafts over an entire disk by advancing
only at nodes (see `Combine.center`, `disk`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

-- begin internal

noncomputable section
open scoped Accelerate
open Corner hiding Pt
open Veil ER
open Rows Set

namespace Spine
open scoped Sat.Tactic

/-! ### Saturation -/

section Saturation

variable {c : Source.Config} {j : Job c} (v : j.Venue) (K : Scale) (pin : Bool) (b : ℝ)

attribute [local sat_rule] Coil.sat_slim

@[local sat_rule]
lemma sat_aim {E : Type} [Zero E] : Sat (Aim (E := E) v b) := by
  unfold Aim
  refine sat_threshold _ _ (by intros; sati) ?_
  intro d e de f h
  refine h.mono fun g x hx hn => g x hx (fun hy => hn ?_)
  obtain ⟨i, n, y, ⟨a, l, r⟩, z⟩ := hy
  exact ⟨i, n, y, ⟨a, l.trans de, r.trans de⟩, z⟩

@[local sat_rule]
lemma sat_far (h : Hub) : Sat (fun p : ℋ (Coil × Tone) => World.Far h K p.1 p.2) := by
  refine Sat.all fun l : Front => sat_threshold 0 (fun d (p : ℋ (Coil × Tone)) =>
    ∀ x : ℋ Pt, Ev (x ∈ h.dom ∧ d ≤ rad x) →
      K.g.Sym ⊤ (coef p.2 (p.1 (.front .outer l))) x 1 1) (by intros; sati) ?_
  exact fun _ _ de _ g x hx => g x (hx.mono fun hx => ⟨hx.1, de.trans hx.2⟩)

lemma sat_lite : Sat (fun p : ℋ (World j × Tone) => World.Lite v K b p.1 p.2) := by
  sati

lemma sat_band (N : ℕ) : Sat (World.Band (j := j) K (N := N)) := by
  sati

lemma sat_healthy : Sat (World.Healthy v K pin b) := by
  sati

end Saturation

attribute [local sat_rule] sat_lite sat_healthy sat_band

/-- The solution through each fixed order will come from a stage
that has reached (at least) that order, by literal agreement. -/
def Archive {A : Type} (Stage : ℕ → (ℋ A) → Prop)
    (R : ℕ → A → A → Prop) (b : ℋ A) :=
  ∀ i, ∃ n ≥ i, ∃ a : ℋ A, Stage n a ∧ Ev (R i a b)

/-- Latency-four saturation spine. Retain slices literally, not just
their asymptotics. This way no saturation lemmas are needed for the
whole recursive solution predicate at ordinary order. -/
lemma solve {A : Type} {Done : (ℋ A) → Prop}
    (start : ℕ) (Safe : (ℋ A) → Prop) (Stage : ℕ → (ℋ A) → Prop)
    (R : ℕ → A → A → Prop)
    (ref : ∀ i a, R i a a)
    (trans : ∀ {i a b c}, R i a b → R i b c → R i a c)
    (sat : Sat Safe) (safe : ∀ n ≥ start, ∀ a : ℋ A, Stage n a → Safe a)
    (begin_ : ∃ a : ℋ A, Stage start a)
    (step : ∀ n ≥ start, ∀ a : ℋ A, Stage n a →
      ∃ b : ℋ A, Stage (n+1) b ∧ ∀ i, i+4 ≤ n+1 → Ev (R i a b))
    (finish : ∀ b : ℋ A, Safe b → Archive Stage R b → Done b) :
    ∃ b : ℋ A, Done @b := by
  let T (j : ℕ) := {a : ℋ A // Stage (start+j) a}
  have next (j) (a : T j) :
      ∃ b : T (j+1), ∀ i, i+4 ≤ start+j+1 → Ev (R i a.1 b.1) := by
    obtain ⟨b, hb, h⟩ := step _ (by omega) _ a.2
    exact ⟨⟨b, hb⟩, h⟩
  obtain ⟨a, ha⟩ := begin_
  let f : ∀ j, T j := Nat.rec ⟨a, ha⟩ (fun j a => (next j a).choose)
  have chain (i n : ℕ) (h : i ≤ n) : Ev (R i (f (i+4)).1 (f (n+4)).1) := by
    induction n, h using Nat.le_induction with
    | base => exact Ev.all (ref i _)
    | succ n h ih =>
      evt [ih, (next (n+4) (f (n+4))).choose_spec i (by omega)] with h g
      exact trans h g
  let P i (b : ℋ A) := Ev (R i (f (i+4)).1 b)
  obtain ⟨b, hb, g⟩ := sat.compact_nat_in (Q := P) (fun _ => Sat.ev _) fun n =>
    ⟨_, safe _ (Nat.le_add_right ..) _ (f (n+4)).2, fun i hi => chain i n hi⟩
  exact ⟨b, finish _ hb fun i => ⟨_, by omega, _, (f (i+4)).2, g i⟩⟩

variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
variable {s : Track j} {w d : ℋ (World j)} {n : ℕ} {z : Tick}

/-- Relation for literal slice retention. -/
def Keep (i : ℕ) (w d : World j) : Prop :=
  ∀ t : Tick, t.n < i → w t = d t

lemma keep_refl : ∀ i (w : World j), Keep i w w := fun _ _ _ _ => rfl

lemma keep_trans {i : ℕ} {a b c : World j} (h : Keep i a b) (g : Keep i b c) :
    Keep i a c := fun t ht => (h t ht).trans (g t ht)

lemma keep_single (e : Ev (∀ t ≠ z, w t = d t)) : Ev (Keep z.n w d) :=
  e.mono fun e t ht => e t (mt (congrArg Tick.n) ht.ne)

lemma agrees (h : Ev (Keep n w d)) (hz : z.n < n) : World.Agrees z w d :=
  fun t ht => h.mono fun h => h t (ht.1.trans_lt hz)

lemma le_cut {t : Tick} (h : t.n ≤ n) : t ≤ ⟨n, true⟩ :=
  ⟨h, show t.δ ≤ ⊤ from le_top⟩

/-- Solution at a finite stage (without application-specific extras). -/
structure Partial (s : Track j) (z : Tick) (w : ℋ (World j)) : Prop where
  healthy : s.Healthy w
  opening : s.Opening w
  runs : ∀ t ≤ z, s.Runs w t

/-- Common part of the saturable invariant: includes estimates even
at nonstandard orders. Unlike `Partial`, no `Runs` required here. -/
def Clean (s : Track j) (w : ℋ (World j)) :=
  s.Healthy w ∧ ∀ t : ℋ Tone, s.Lite w t

abbrev Full (s : Track j) :=
  World.Atlas s.v s.K s.pin s.b s.e s.u s.r

lemma Partial.clean [c.Ready] (h : Partial s z w) (f : s.Fits)
    (later : ∀ t : ℋ Tone, Ev (¬ t.tick ≤ z) → s.Lite w t) :
    Clean s w := by
  refine ⟨h.healthy, fun t => ?_⟩
  by_cases ht : Ev (t.tick ≤ z)
  · obtain ⟨u, hu, e⟩ := Ev.exists_mem_const z.through.finite_toSet
      (ht.mono fun ht => Tick.mem_through.mpr ht)
    have h : s.Lite w u :=
      (h.runs _ (Tick.mem_through.mp hu)).lite f.ground f.sound f.width u
    have hs : Sat (s.Lite w) := by sati
    exact (hs.congr_iff e).mpr h
  exact later t (Ev.not_iff.mpr ht)

lemma Partial.clean_fin [c.Ready] (h : Partial s z w) (f : s.Fits)
    (fin : Ev (w.Ends z)) : Clean s w :=
  h.clean f fun _ ht =>
    World.lite_zero (ht.mono (by intro _ ht e; rw [e] at ht; simp at ht))
      (by evt [fin, ht]; exact fin _ ht)

/-- Full solution by transferring from arbitrarily late stages.
E.g. to get `Runs` at tick `t`, we ask the archive for agreement
through order `t.n`. -/
lemma full [c.Ready] {S : ℕ → (ℋ (World j)) → Prop} (f : s.Fits) (h : Clean s w)
    (get : Archive S Keep w)
    (has : ∀ n w, S n w → Partial s ⟨n, true⟩ w) :
    Full s w := by
  refine ⟨h.1, fun t => ?_, h.2, ?_⟩
  · obtain ⟨_, hn, _, p, e⟩ := get (t.n+1)
    have p := has _ _ p
    exact f.runs_congr p.healthy h.1 (p.runs t (le_cut (by omega))) (agrees e t.n.lt_succ_self)
  obtain ⟨_, _, _, p, e⟩ := get (s.e.n+1)
  exact (has _ _ p).opening.congr (agrees e s.e.n.lt_succ_self)

/-! ### Probe both ticks at each order -/

structure Probe (s : Track j) (n : ℕ) (w : ℋ (World j)) : Prop
    extends Partial s ⟨n, true⟩ w where
  fin : Ev (w.Ends ⟨n, true⟩)
  solo : Ev (World.Solo s.v w)
  rest : s.Rest w n

lemma probe [c.Ready] (f : s.Testing) :
    ∃ w : ℋ (World j), Full s w ∧ Ev (World.Solo s.v w) := by
  apply solve 1 (fun w => Clean s w ∧ Ev (World.Solo s.v w)) (Probe s)
    Keep keep_refl keep_trans
  · sati
  · exact fun _ _ _ p => ⟨p.clean_fin f.toFits p.fin, p.solo⟩
  · obtain ⟨w, h, o, r, e, s, t⟩ := f.start
    rw [f.insert] at r e
    exact ⟨w, ⟨h, o, r⟩, e, s, t⟩
  · intro n hn w p
    obtain ⟨d, h, r, fin, a, t, e⟩ := f.advance (Nat.lt_succ_of_le hn)
      p.healthy p.runs p.fin p.solo p.rest
    have eq (i : ℕ) (hi : i ≤ n+1) : Ev (Keep i w d) :=
      e.mono fun e t ht => e t (by omega)
    have l : s.e.n < n+1 := by rw [f.insert]; exact Nat.lt_succ_of_le hn
    exact ⟨d, ⟨⟨h, p.opening.congr (agrees (eq _ le_rfl) l), r⟩, fin, a, t⟩,
      fun i hi => eq i (by omega)⟩
  · exact fun _ g get => ⟨full f.toFits g.1 get (fun _ _ p => p.toPartial), g.2⟩

/-! ### Pinned variations from order four

Unlike in probing, start with an all-order solution, with no variation.
Then solve varying the target. `Pin s w n d` is this construction
through order `n`, on top of primal solution `w`, and with target
specified in `s`.
-/

def Untouched (n : ℕ) (t : Tick) : Prop :=
  t.δ = false ∨ n < t.n

structure Pin (s : Track j) (w : ℋ (World j)) (n : ℕ) (d : ℋ (World j)) : Prop
    extends Partial s ⟨n, true⟩ d where
  anchor : Ev (∀ t, Untouched n t → w t = d t)

lemma lower {x y : Tick} (h : x ≤ y) (g : y.δ = false) : x.δ = false :=
  le_bot_iff.mp (show x.δ ≤ false from g ▸ h.2)

lemma Pin.agree (p : Pin s w n d) {t : Tick} (ht : t.δ = false) : World.Agrees t w d :=
  fun _ h => p.anchor.mono fun a => a _ (.inl (lower h ht))

lemma pin [c.Ready] (f : s.Funded)
    (w0 : Full {s with r := Target.zero} w)
    (base : Ev (w.primal = w))
    (stop : j.order = 1 → s.Halt w) :
    ∃ d : ℋ (World j), Ev (d.primal = w) ∧ Full s d := by
  have primal (t : Tick) (h : t.δ = false ∨ t.n < 4) : s.Runs w t :=
    (w0.runs t).target f.ground f.sound f.force w0.toHealthy h
  apply solve 3 (fun d => Clean s d ∧ Ev (d.primal = w)) (Pin s w) Keep keep_refl keep_trans
  · sati
  · intro n _ d p
    -- Cleanliness through order n follows from Runs. Later it
    -- follows from the original solution since untouched.
    refine ⟨p.clean f.toFits (fun t ht => (w0.lite t).congr ?_), ?_⟩
    · evt [p.anchor, ht] with a h
      exact a _ (.inr (lt_of_not_ge (mt le_cut h)))
    evt [base, p.anchor] with b a
    refine Eq.trans ?_ b
    funext t
    unfold World.primal
    split
    · rfl
    · next ht => exact (a t (.inl (Bool.eq_false_iff.mpr ht))).symm
  · exact ⟨w, ⟨w0.toHealthy, w0.opening,
      fun t ht => primal t (.inr (Nat.lt_succ_of_le ht.1))⟩, Ev.all (fun _ _ => rfl)⟩
  · intro n hn d p
    -- Can advance: even through primal tick n+1 we have a solution.
    have low : ∀ t < ⟨n+1, true⟩, s.Runs d t := by
      intro t ht
      cases h : t.δ
      · exact f.runs_congr w0.toHealthy p.healthy (primal t (.inl h)) (p.agree h)
      apply p.runs _ (le_cut _)
      refine Nat.lt_succ_iff.mp (lt_of_not_ge (fun g => ht.not_ge ⟨g, ?_⟩))
      exact h.ge
    have zero : Ev (d ⟨n+1, true⟩ = 0) := by
      evt [p.anchor, base] with a b
      rw [← a _ (.inr (Nat.lt_succ_self n)), ← b]
      rfl
    obtain ⟨x, h, r, e⟩ := f.pinStep (Nat.succ_le_succ hn) p.healthy p.opening
      (fun o => (stop o).congr (p.agree (t := ⟨2, false⟩) rfl _ le_rfl)) low zero
    -- Primal ticks out of reach; opening unaffected.
    have eq (t : Tick) (ht : t.δ = false) :
        t ∉ Icc (⟨n+1-4, true⟩ : Tick) ⟨n+1, true⟩ :=
      fun mem => Bool.noConfusion (lower mem.1 ht)
    refine ⟨x, ⟨⟨h, p.opening.congr ?_, r⟩, ?_⟩, fun i hi => ?_⟩
    · intro t ht
      exact e.mono fun e => e t (eq t (lower ht (by rw [f.inject])))
    · evt [p.anchor, e] with a g
      rintro t (t0 | gt)
      · exact (a t (.inl t0)).trans (g t (eq t t0))
      · exact (a t (.inr (by omega))).trans (g t (fun h => gt.not_ge h.2.1))
    · evt [e]
      exact fun t ht => e t (fun g => (show t.n < n+1-4 by omega).not_ge g.1.1)
  · exact fun _ g get => ⟨g.2, full f.toFits g.1 get (fun _ _ p => p.toPartial)⟩

/-! ### The primal induction -/

def job (v : j.Venue) (K : Scale) (u : ℋ (Harp j)) : Track j :=
  ⟨v, K, 0, ⟨j.order, false⟩, u, Target.zero⟩

/-- Primal stage. `fin`: empty above the cap, including all
variation. Special halt condition when training. -/
structure Draft (s : Track j) (n : ℕ) (w : ℋ (World j)) : Prop
    extends Partial s ⟨n, false⟩ w where
  fin : Ev (w.Ends ⟨n, false⟩)
  halt : j.order = 1 → 2 ≤ n → s.Halt w

def Safe (s : Track j) (w : ℋ (World j)) : Prop :=
  Clean s w ∧ Ev (w.primal = w)

lemma Draft.safe [c.Ready] (p : Draft s n w) (f : s.Fits) : Safe s w :=
  ⟨p.clean_fin f p.fin, p.fin.mono fun h => h.primal⟩

section Ready

variable [c.Ready] {u : ℋ (Harp j)}

lemma Draft.augment (f : (job v K u).Funded) (p : Draft (job v K u) n w) :
    Partial (job v K u) ⟨n, true⟩ w := by
  refine ⟨p.healthy, p.opening, ?_⟩
  rintro ⟨i, δ⟩ h
  have hp := p.runs ⟨i, false⟩ ⟨h.1, le_rfl⟩
  cases δ
  · exact hp
  · exact f.activate rfl (Ev.all rfl) p.healthy (p.safe f.toFits).2 hp

/-- From saturated primal to full Armed solution:
activate the zero variation through each draft's own order and
transfer via `full`; then each response task gets its own
variation solve over the saturated primal. -/
lemma arm (f : (job v K u).Funded) (hw : Safe (job v K u) w)
    (get : Archive (Draft (job v K u)) Keep w) :
    World.Armed v K u w := by
  have fullW := full f.toFits hw.1 get (fun _ _ p => p.augment f)
  have stop (o : j.order = 1) : (job v K u).Halt w := by
    obtain ⟨n, h, d, p, e⟩ := get 3
    exact (p.halt o (by omega)).congr (e.mono fun e => e _ (by decide))
  refine ⟨fullW, hw.2, stop, fun r hr => ?_⟩
  have fund : Track.Funded { job v K u with r := r } :=
    { f with force := hr, untargeted := by intro h; contradiction }
  exact pin fund fullW hw.2 stop

/-- Through the wave insertion: the lower data don't depend on
the inserted control. -/
lemma launch (v : j.Venue) (K : Scale) :
    ∃ w₀ : ℋ (World j), ∀ u : ℋ (Harp j), (job v K u).Funded →
      ∃ w : ℋ (World j), Draft (job v K u) j.order w ∧
        Ev (Keep j.order w₀ w) := by
  obtain ⟨w₀, h⟩ := Track.begin_pinned v K
  refine ⟨w₀, fun u f => ?_⟩
  obtain ⟨w, h, o, r, a, e⟩ := h u f
  exact ⟨w, ⟨⟨h, o, r⟩, a, fun _ _ => by omega⟩, keep_single e⟩

lemma Draft.step (f : (job v K u).Funded) (hn : j.order ≤ n) (p : Draft (job v K u) n w) :
    ∃ d : ℋ (World j), Draft (job v K u) (n+1) d ∧ Ev (Keep (n+1) w d) := by
  have old (t : Tick) (ht : t < ⟨n+1, false⟩) : t ≤ ⟨n, false⟩ :=
    ⟨Nat.lt_succ_iff.mp (lt_of_not_ge (fun h => ht.not_ge ⟨h, bot_le⟩)), ht.le.2⟩
  obtain ⟨d, h, r, stop, e⟩ := f.advance (Ev.all rfl) (Nat.lt_succ_of_le hn)
    p.healthy p.opening (fun t ht => p.runs t (old t ht)) p.fin
  have eq : Ev (Keep (n+1) w d) := keep_single e
  refine ⟨d, ⟨⟨h, p.opening.congr (agrees eq (Nat.lt_succ_of_le hn)), ?_⟩, ?_, ?_⟩, eq⟩
  · intro t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact r
    have lt := old t ht
    exact f.runs_congr p.healthy h (p.runs t lt) (agrees eq (Nat.lt_succ_of_le lt.1))
  · evt [e, p.fin] with e a
    intro t ht
    rw [← e t (fun g => ht g.le)]
    exact a t (fun g => ht (g.trans ⟨Nat.le_succ n, le_rfl⟩))
  · intro o l
    rcases l.eq_or_lt with eqn | lt
    · exact stop o eqn.symm
    · exact (p.halt o (Nat.lt_succ_iff.mp lt)).congr (eq.mono fun e => e _ lt)

lemma train (f : (job v K u).Funded) : ∃ w, World.Armed v K u w := by
  apply solve j.order (Safe (job v K u)) (Draft (job v K u)) Keep keep_refl keep_trans
  · sati
  · exact fun _ _ _ p => p.safe f.toFits
  · obtain ⟨_, h⟩ := launch v K
    obtain ⟨w, p, _⟩ := h u f
    exact ⟨w, p⟩
  · intro n hn w p
    obtain ⟨d, p, e⟩ := p.step f hn
    exact ⟨d, p, fun i hi => e.mono fun e t ht => e t (by omega)⟩
  · exact fun _ => arm f

end Ready

/-! ### Interpolating finite stages

For Carving we have a parameter disk. The finite-order solution
conditions are compatible with blending: data at interpolation
nodes and at a center related via `Blend`. Here we give some
purely internal steps (not `Ev`), notably for differentiating
and propagating the relation through the exterior equations.
All these equation calculations are polynomial through the tick of
the equation (see the definition `Grid` and its lemmas).
-/

section Internal
open Filter Topology
variable {ι : Type} [Fintype ι] {B : Blend ι}

lemma match_rel {E : Type} [AddCommGroup E] [Module ℝ E]
    {a b : ι → E} {x y : E}
    (h : B.Rel z a x) (g : B.Rel z b y) (e : ∀ i, a i = b i) : x = y := by
  rw [← h.eq, ← g.eq, funext e]

lemma zero_rel {E : Type} [AddCommGroup E] [Module ℝ E]
    {a : ι → E} {x : E} (h : B.Rel z a x) (e : ∀ i, a i = 0) : x = 0 :=
  match_rel h (.const _) e

/-- Interpolation on exterior pencil coefficients. -/
def Span (B : Blend ι) (x : Pt) (a : ι → Sheet) (s : Sheet) :=
  B.RowsRel (fun i => atPt x (a i)) (atPt x s)

variable {x : Pt} {a : ι → Sheet} {s : Sheet}

lemma Span.const (s : Sheet) : Span B x (fun _ => s) s := fun _ _ => .const _

def poly (B : Blend ι) (x : Pt) : PolyRel ι Sheet Sheet where
  rel _ := Span B x
  zero _ := Span.const _
  rat _ := Span.const _
  add := Blend.RowsTo.add
  mul ha hb := by
    simp only [Span, atPt_mul]
    exact Blend.RowsRel.mul ha hb

lemma Span.ang (h : Span B x a s) : Span B x (fun i => angDer (a i)) (angDer s) :=
  fun t ht => (h t ht).map (LinearMap.mul ℝ ℂ _)

/-- Also impose smoothness and blending as germs so we can differentiate.
We use this only for inputs which are to be differentiated; e.g.,
for ports we use `Span` directly. -/
def Sprout (B : Blend ι) (x : Pt) (a : ι → Sheet) (s : Sheet) :=
  ∀ t : Tone, t.tick ≤ B.cap → (∀ i, CAt ⊤ (coef t (a i)) x) ∧ CAt ⊤ (coef t s) x ∧
    ∀ᶠ y in 𝓝 x, B.Rel t.tick (fun i => coef t (a i) y) (coef t s y)

lemma Sprout.span (h : Sprout B x a s) : Span B x a s :=
  fun t ht => (h t ht).2.2.self_of_nhds

lemma Sprout.diffSheet (h : Sprout B x a s) (d : Fin 4) :
    Sprout B x (fun i => sdiff d (a i)) (sdiff d s) := by
  intro t ht
  obtain ⟨ha, hs, r⟩ := h t ht
  refine ⟨fun i => (ha i).pd d le_top, hs.pd d le_top, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => near_diff (ha i)), near_diff hs, r.eventually_nhds]
    with y h g e
  exact Blend.Rel.pd e h g d

lemma span_outer
    {p : ι → Ports Sheet} {g v : ι → Ten Sheet} {p' : Ports Sheet} {g' v' : Ten Sheet}
    (port : ∀ l, Span B x (fun i => p i l) (p' l))
    (bulk : ∀ l, Sprout B x (fun i => g i l) (g' l))
    (phase : Sprout B x a s)
    (amp : ∀ l, Sprout B x (fun i => v i l) (v' l)) (l : Slot) :
    Span B x (fun i => outer (p i) (g i) (a i) (v i) l) (outer p' g' s v' l) := by
  simp only [outer, pencil, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
  cases l
  · exact .const _
  · exact port _
  · exact (bulk _).span
  · exact ((bulk _).diffSheet _).span
  · exact (((bulk _).diffSheet _).diffSheet _).span
  · exact (phase.diffSheet _).span
  · exact ((phase.diffSheet _).diffSheet _).span
  · exact (amp _).span
  · exact ((amp _).diffSheet _).span
  · exact (((amp _).diffSheet _).diffSheet _).span
  · exact (amp _).span.ang
  · exact (amp _).span.ang.ang
  · exact ((amp _).diffSheet _).span.ang

lemma span_book {a : ι → Book ScalF} {s : Book ScalF}
    (h : ∀ z ≤ B.cap, B.Rel z (fun i => a i z x) (s z x)) :
    Span B x (fun i => (a i).sheet) s.sheet := by
  intro t ht
  simp only [coef_atPt, Book.sheet, coef_mk]
  split
  · exact (h _ ht).map Complex.ofRealCLM.toLinearMap
  · exact .const _

lemma cat_book {s : Book ScalF} {t : Tone} (h : CAt ⊤ (s t.tick) x) :
    CAt ⊤ (coef t s.sheet) x := by
  simp only [Book.sheet, coef_mk]
  split
  · exact h.clm Complex.ofRealCLM
  · exact CAt.const _

/-- The Blend relation on all ticks through the cap. -/
def Grid (B : Blend ι) (d : ι → World j) (w : World j) :=
  ∀ z ≤ B.cap, B.Rel z (fun i => d i z) (w z)

namespace Grid
variable {d : ι → World j} {w : World j} (g : Grid B d w)
include g

lemma chord (h : z ≤ B.cap) :
    B.Rel z (fun i => (d i z).chord) (w z).chord :=
  (g z h).map ⟨⟨Leaf.chord, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma ink (h : z ≤ B.cap) :
    B.Rel z (fun i => (d i).ink z) (w.ink z) :=
  (g z h).map ⟨⟨Leaf.ink, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma phase (h : z ≤ B.cap) :
    B.Rel z (fun i => (d i).scroll.phase z) (w.scroll.phase z) :=
  (g z h).map ⟨⟨Leaf.phase, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable {t : Tone}

lemma amp (h : t.tick ≤ B.cap) :
    B.Rel t.tick (fun i => (d i).scroll.A t) (w.scroll.A t) :=
  (g _ h).map ⟨⟨fun x => x.notes t.k, fun _ _ => rfl⟩, fun _ _ => rfl⟩

lemma P (x : Pt) (l : Port) : Span B x (fun i => (d i).ink.P l) (w.ink.P l) := by
  exact span_book fun _ h => ((g.ink h).map (.proj x)).map (.proj l)

lemma G (x : Pt) (l : IdS) : Span B x (fun i => (d i).scroll.G l) (w.scroll.G l) := by
  exact span_book fun _ h => (((g.chord h).map (.fst ..)).map (.proj x)).map (.proj l)

lemma phi (x : Pt) :
    Span B x (fun i => (d i).scroll.phase.sheet) w.scroll.phase.sheet := by
  exact span_book fun _ h => (g.phase h).map (.proj x)

lemma A (x : Pt) (l : IdS) :
    Span B x (fun i => (d i).scroll.amp l) (w.scroll.amp l) :=
  fun _ h => ((g.amp h).map (.proj x)).map (.proj l)

lemma coil (r : j.Id) (n : ℤ) (l : Strand) :
    B.RowsRel (fun i => (d i).coil r n l) (w.coil r n l) := by
  intro t h
  cases l with
  | bg l =>
    refine Blend.rel_pi.mpr (fun x => ?_)
    cases l with
    | bulk l => exact g.G _ _ _ h
    | port l => exact g.P _ _ _ h
  | front f l =>
    exact (g _ h).map ⟨⟨fun x => x.fork r n f l t.k, fun _ _ => rfl⟩, fun _ _ => rfl⟩

section Exterior
variable (hd : ∀ i, Scroll.Neat v (d i).scroll) (hw : Scroll.Neat v w.scroll)
include hd hw

lemma pen (hx : x ∈ v.exterior) (l : Slot) :
    Span B x (fun i => (d i).pen l) (w.pen l) := by
  have smooth (f : Scroll c → Sheet)
      (hh : ∀ y, Span B y (fun i => f (d i).scroll) (f w.scroll))
      (cat : ∀ a : Scroll c, Scroll.Neat v a → ∀ t, CAt ⊤ (coef t (f a)) x) :
      Sprout B x (fun i => f (d i).scroll) (f w.scroll) :=
    fun t ht => ⟨fun i => cat _ (hd i) t, cat _ hw t, .of_forall fun y => hh y t ht⟩
  exact span_outer (g.P x)
    (fun l => smooth (fun a => a.G l) (fun y => g.G y l) fun _ ha _ =>
      cat_book (CAt.pi_iff.mp (ha.smetric _ _ hx.1) l))
    (smooth (fun a => a.phase.sheet) g.phi fun _ ha _ => cat_book (ha.sphase _ _ hx))
    (fun l => smooth (fun a => a.amp l) (fun y => g.A y l) fun _ ha _ =>
      CAt.pi_iff.mp (ha.samp _ _ hx) l) l

lemma wave (h : t.tick ≤ B.cap) (ha : ∀ i, World.Wave v (d i) t) :
    World.Wave v w t := by
  intro l x hx
  have s := Pencil.wave.polyrel (poly B x) (fun i => (d i).pen) w.pen (g.pen hd hw hx) l
  exact zero_rel (s t h) (fun i => ha i l hx)

lemma eik (h : t.tick ≤ B.cap) (ha : ∀ i, World.Eik v (d i) t) :
    World.Eik v w t := by
  intro x hx
  have s := Pencil.eik.polyrel (poly B x) (fun i => (d i).pen) w.pen (g.pen hd hw hx.1)
  exact zero_rel (s t h) (fun i => ha i hx)

lemma reads [c.Ready] (hg : Ground j) (hv : v.Sound)
    {r : Target} (hr : COn ⊤ r.fields univ) (h : z ≤ B.cap)
    (ha : ∀ i, World.Reads r (d i) z) : World.Reads r w z :=
  match_rel (g.ink h)
    (hw.codes_blend hg hv B _ hd hr z h
      (fun _ le => g.chord (le.trans h))
      (fun _ le _ => g.phase (le.trans h))
      (fun _ le _ => g.amp (le.trans h))) ha

end Exterior

lemma mix (r : j.Id) (n : ℤ) (h : Hub) :
    B.RowsRel (fun i => ((d i).coil r n).mix h .outer) ((w.coil r n).mix h .outer) :=
  Blend.RowsTo.add
    (Blend.RowsRel.mul (fun _ _ => .const _) (g.coil r n _))
    (Blend.RowsRel.mul (fun _ _ => .const _) (g.coil r n _))

lemma sync (h : t.tick ≤ B.cap) (ha : ∀ i, World.Sync v (d i) t) :
    World.Sync v w t := by
  constructor
  · intro r n l x hx
    let y := (v.hub r 0).home (j.echo n 0) x
    exact match_rel (g.A x l t h)
      (((g.coil r n (.front .outer (.amp l)) t h).map (.proj y)).smul (rad y)⁻¹)
      (fun i => (ha i).1 r n l hx)
  · intro r n x hx
    let y := (v.hub r 0).home (j.echo n 0) x
    exact match_rel (g.phi x t h)
      ((Blend.Rel.const _).add (((g.mix r n (v.hub r 0) t h).map (.proj y)).smul (rad y)))
      (fun i => (ha i).2 r n hx)

end Grid

lemma blend_rel {d : ι → Harp j} {u : Harp j} (h : B.Rel z d u)
    (r : j.Id) (k : ℤ) (y : Pt) (v : Fin 2 → Ten ℝ) :
    B.Rel z (fun i => blend v (d i r k y)) (blend v (u r k y)) := by
  have h := ((h.map (.proj r)).map (.proj k)).map (.proj y)
  exact h.map ((Fintype.linearCombination ℂ (fun i l => (v i l : ℂ))).restrictScalars ℝ)

end Internal

/-! ### Blending solved drafts through the cap -/

section Interpolate

variable {ι : Type} [Fintype ι]

/-- Data of solved drafts to be blended, and their blend:
node harps `U` and solutions `a`, center harp `u` and solution `w`
(the latter to be verified). We use both the global averaging law
`eq` and the graded blending `grid` through the cap. -/
structure Combine (v : j.Venue) (K : Scale) (n : ℕ)
    (B : ℋ (Blend ι))
    (U : ℋ (ι → Harp j)) (u : ℋ (Harp j))
    (a : ℋ (ι → World j)) (w : ℋ (World j)) : Prop where
  not_one : j.order ≠ 1
  le : j.order ≤ n
  fund : (job v K u).Funded
  draft (i : ι) : Draft (job v K (U i)) n (a i)
  cap : Ev (B.cap = ⟨n, false⟩)
  wt (i : ι) : K.Bd 0 (B.wt i)
  eq : Ev (B.avg a = w)
  harp : Ev (B.Rel j.insertTick U u)
  grid : Ev (Grid B a w)

namespace Combine
variable {B : ℋ (Blend ι)}
  {U : ℋ (ι → Harp j)} {u : ℋ (Harp j)}
  {a : ℋ (ι → World j)}
variable (h : Combine v K n B U u a w)
include h

lemma fin : Ev (w.Ends ⟨n, false⟩) := by
  evt [h.eq, Ev.forall_finite.mpr fun i => (h.draft i).fin] with e ha
  rw [← e]
  intro t ht
  unfold Blend.avg
  simp only [Finset.sum_apply, Pi.smul_apply, ha _ _ ht, smul_zero, Finset.sum_const_zero]

lemma low : Ev (j.insertTick ≤ B.cap) :=
  h.cap.mono fun e => by rw [e]; exact ⟨h.le, le_rfl⟩

lemma healthy : (job v K u).Healthy w :=
  World.Healthy.sum B.wt a
    (Ev.all B.sum_wt) h.wt (fun i => (h.draft i).healthy) h.eq

lemma neat : Ev ((∀ i, Scroll.Neat v (a i).scroll) ∧ Scroll.Neat v w.scroll) :=
  (Ev.forall_finite.mpr (fun i => (h.draft i).healthy.neat)).and h.healthy.neat

variable [c.Ready]

lemma good (r : j.Id) : (v.hub r 0).Good := by
  have s : v.Sound := h.fund.sound
  have hp : 0 < j.w / 8 := h.fund.width.2
  exact s.hub_good h.fund.ground.deck ⟨le_rfl, by linarith⟩ _

lemma opening : World.Opening v K 0 j.insertTick u w := by
  constructor
  · intro z hz ne
    evt [Ev.forall_finite.mpr fun i => (h.draft i).opening.quiet z hz ne, h.grid, h.low] with g r l
    exact ⟨zero_rel (r.chord (hz.trans l)) (fun i => (g i).1),
      zero_rel (r.phase (hz.trans l)) (fun i => (g i).2.1),
      zero_rel (r.ink (hz.trans l)) (fun i => (g i).2.2)⟩
  · intro t ht
    evt [Ev.forall_finite.mpr fun i => (h.draft i).opening.mute t ht, h.grid, h.low] with g r l
    exact zero_rel (r.amp (ht.le.trans l)) g
  · intro t ht r n
    evt [Ev.forall_finite.mpr fun i => (h.draft i).opening.enters t ht r n, h.grid, h.low, h.harp]
      with g d l rel
    rw [← ht] at rel l
    exact fun x hx => match_rel ((d.amp l).map (.proj (j.echo n x)))
      (blend_rel rel r t.k _ _) (fun i => g i hx)
  · intro r
    exact Job.Venue.Sound.tip_ok h.fund.ground h.fund.sound r _ h.fund.width h.fund.harp
  · intro r n
    refine Coil.Starts.interpolate (b := B) (s := fun i => v.tip (U i) r)
      (c := fun i => (a i).coil r n)
      (fun i => (h.draft i).opening.starts r n) h.low
      (h.grid.mono fun d => d.coil r n) ?_ (h.good r)
    evt [h.harp] with rel
    intro t _
    have g : B.Rel j.insertTick (fun i => v.tip (U i) r t.k) (v.tip u r t.k) :=
      Blend.rel_pi.mpr fun _ => blend_rel rel _ _ _ _
    exact fun x _ => congrFun g.eq x

lemma tail (hz : z ≤ ⟨n, false⟩) :
    World.Dug K w z ∧ ∀ t : Tone, t.tick = z → World.Incident v K j.insertTick u w t := by
  have s := World.blend_tail (cap := ⟨n, false⟩) (u := u) (e := j.insertTick)
    h.fund.ground B a U h.healthy (fun i => (h.draft i).healthy)
    (by
      evt [h.cap, h.grid, h.harp] with he g m
      exact ⟨he, fun t lt => g t (by rwa [he]), m⟩) h.wt
    (fun i t l => ((h.draft i).runs t l).dug)
    (fun i t l => ((h.draft i).runs _ l).incident t rfl)
  exact ⟨s.1 z hz, fun t e => s.2 t (e.trans_le hz)⟩

lemma center : Draft (job v K u) n w := by
  refine ⟨⟨h.healthy, h.opening, fun z hz => ?_⟩, h.fin, fun o => (h.not_one o).elim⟩
  have low : Ev (z ≤ B.cap) := h.cap.mono fun e => by rwa [e]
  have node := fun i => (h.draft i).runs z hz
  refine ⟨?_, (h.tail hz).1, ?_, ?_, (h.tail hz).2, ?_, ?_⟩
  · evt [Ev.forall_finite.mpr fun i => (node i).reads, h.grid, h.neat, h.fund.force.smooth, low]
      with e g ne sm l
    exact g.reads ne.1 ne.2 h.fund.ground h.fund.sound sm l e
  · intro t ht
    evt [Ev.forall_finite.mpr fun i => (node i).eik t ht, h.grid, h.neat, low] with e g ne l
    exact g.eik ne.1 ne.2 (ht.le.trans l) e
  · intro t ht
    evt [Ev.forall_finite.mpr fun i => (node i).wave t ht, h.grid, h.neat, low] with e g ne l
    exact g.wave ne.1 ne.2 (ht.le.trans l) e
  · intro t ht
    evt [Ev.forall_finite.mpr fun i => (node i).sync t ht, h.grid, low] with e g l
    exact g.sync (ht.le.trans l) e
  · intro r m
    exact Coil.interpolate (b := B) (c := fun i => (a i).coil r m)
      (h.good r) (fun i => (node i).works r m) low h.wt (h.grid.mono fun g => g.coil r m)

end Combine
end Interpolate

/-! ### Solving on a disk -/

variable {N : ℕ}

open Nodes

lemma mix_fits (u : Fin N → Harp j) : Fits 1 (Harp.mix u) :=
  Fits.id.map (Fintype.linearCombination ℝ u)

lemma mix_ok {u : ℋ (Fin N → Harp j)} (hu : ∀ i : Fin N, Harp.OK j K 0 (u i))
    (z : ℋ (X N)) (hz : Ev (‖z‖ ≤ 1)) : Harp.OK j K 0 (Harp.mix u z) := by
  have eq (u : Fin N → Harp j) (z : X N) r k :
      Harp.mix u z r k = fun x => ∑ i, z i • u i r k x := by
    funext x
    simp [Harp.mix, Finset.sum_apply]
  constructor
  · intro r k
    evt [Ev.forall_finite.mpr fun i => (hu i).smooth r k] with this
    rw [eq]
    intro x hx
    exact ContDiffAt.sum fun i _ => (contDiffAt_const (c := z i)).smul (this i x hx)
  · intro r k
    evt [Ev.forall_finite.mpr fun i => (hu i).real r k] with this
    intro x hx
    simp only [eq, this _ _ hx, star_sum, star_smul, star_trivial]
  · intro r
    evt [Ev.forall_finite.mpr fun i => (hu i).mean r] with this
    intro x hx
    simp only [eq, this _ _ hx, smul_zero, Finset.sum_const_zero]
  · intro r k e he
    refine Ev.mono (Ev.forall_finite.mpr (fun i => (hu i).support r k e he)) ?_
    intro _ h x hx ne
    by_contra bad
    apply ne
    rw [eq]
    exact Finset.sum_eq_zero fun i _ => by rw [not_ne_iff.mp (mt (h i x hx) bad), smul_zero]
  · intro r k x hx
    simp only [eq]
    refine Gauge.Sym.sum _ (fun i _ => ?_)
    have hb : K.g.Dom (z i) 1 := .of_le (by evt [hz]; simpa using (norm_le_pi_norm z i).trans hz)
    simpa only [mul_one] using (Gauge.Sym.const hb).smul ((hu i).sym r k x hx)

lemma mild_stage (N d : ℕ) :
    ∃ b : ℝ, (Nodes.count N d : ℝ) ≤ b ∧
      ∀ i : Idx N d, ∀ x y : X N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        dist (wt x i) (wt y i) ≤ b * dist x y := by
  choose L h using (wt_lipschitz (n := N) (d := d))
  obtain ⟨b, hb⟩ := (Set.finite_range fun i => (L i : ℝ)).bddAbove
  refine ⟨_, le_max_left _ b, fun i x y hx hy => ?_⟩
  have le : (L i : ℝ) ≤ b := hb ⟨i, rfl⟩
  exact ((h i).dist_le_mul x (by simpa using hx) y (by simpa using hy)).trans
    (mul_le_mul_of_nonneg_right (le.trans (le_max_right _ _)) dist_nonneg)

lemma wt_bd {x : ℋ (X N)} (hx : Ev (‖x‖ ≤ 1)) (i : Idx N n) : K.Bd 0 (wt x i) := by
  have c := (wt_smooth i).continuous
  obtain ⟨b, h⟩ := (isCompact_closedBall (0 : X N) 1).exists_bound_of_continuousOn c.continuousOn
  refine (K.const_bd b).mono_left ?_
  evt [hx]
  exact (h x (by simpa using hx)).trans (le_abs_self _)

/-- Coefficientwise degree through all ticks. -/
def Covers (w : X N → World j) :=
  ∀ t : Tick, Fits t.degree (fun x => w x t)

/-- Joining node data at a new order. Having advanced in primal
ticks through order `n`, interpolate with degree `n`. On the
strictly lower orders we retain old data literally; the higher
orders go through the same interpolation harmlessly (in fact
zero here). -/
lemma join (old : X N → World j) (hc : Covers old)
    (a : Idx N n → World j)
    (eq : ∀ i, Keep n (old (pt i)) (a i)) :
    Covers (interp a) ∧ ∀ x : X N, ‖x‖ ≤ 1 → Keep n (old x) (interp a x) := by
  have val (x) (t) : interp a x t = interp (fun i => a i t) x := by
    simp [interp, Finset.sum_apply]
  have low (x : X N) (hx : ‖x‖ ≤ 1) : Keep n (old x) (interp a x) := by
    intro t lt
    have le : t.degree ≤ n := by unfold Tick.degree; cases t.δ <;> simp <;> omega
    simp only [val, ← eq _ _ lt]
    exact ((hc t).mono le x hx).symm
  refine ⟨fun t => ?_, low⟩
  rcases lt_or_ge t.n n with lt | le
  · exact (hc t).congr fun x hx => low x hx t lt
  simp only [val]
  exact (fits_interp _).mono (le.trans (Nat.le_add_right ..))

/-- Stage condition for a family. `u`: basis launch data. -/
structure SheetRun (v : j.Venue) (K : Scale) (u : ℋ (Fin N → Harp j)) (n : ℕ)
    (w : ℋ (X N → World j)) : Prop where
  covers : Ev (Covers w)
  draft (x : ℋ (X N)) (_ : Ev (‖x‖ ≤ 1)) :
    Draft (job v K (Harp.mix u x)) n (w x)

/-- All degrees in use at a finite stage are ordinary, so the
constants for each are mild automatically. -/
lemma band {u : ℋ (Fin N → Harp j)} {w : ℋ (X N → World j)}
    (p : SheetRun v K u n w) : World.Band K w := by
  refine ⟨p.covers, fun t ht => ?_⟩
  obtain ⟨x, hx, ne⟩ := Ev.exists_and.mp ht
  have le : Ev (t ∈ Finset.Iic (⟨n, false⟩ : Tick)) := by
    evt [ne, (p.draft _ hx).fin] with ne h
    exact Finset.mem_Iic.mpr (of_not_not (mt (h _) ne))
  obtain ⟨t₀, _, eq⟩ := Ev.exists_mem_const (Finset.Iic _).finite_toSet le
  obtain ⟨b, hb⟩ := mild_stage N t₀.degree
  refine ⟨b, K.const_bd _, ?_⟩
  evt [eq]
  rwa [eq]

section Carve

variable [c.Ready] {u : ℋ (Fin N → Harp j)}
  (order : 8 ≤ j.order)
  (f : ∀ x : ℋ (X N), Ev (‖x‖ ≤ 1) → (job v K (Harp.mix u x)).Funded)
include order f

/-- Solve only at interpolation nodes; then the equations hold
everywhere by blending. -/
lemma disk (hn : j.order ≤ n)
    (old : ℋ (X N → World j)) (hc : Ev (Covers old))
    (go : ∀ x : ℋ (X N), Ev (‖x‖ ≤ 1) →
      ∃ w : ℋ (World j), Draft (job v K (Harp.mix u x)) n w ∧
        Ev (Keep n (old x) w)) :
    ∃ w : ℋ (X N → World j), SheetRun v K u n w ∧
      Ev (∀ x, ‖x‖ ≤ 1 → Keep n (old x) (w x)) := by
  let cap : Tick := ⟨n, false⟩
  have hp : 0 < cap :=
    lt_of_le_not_ge (Tick.zero_le cap) (fun h => by have : n ≤ 0 := h.1; omega)
  choose nodes h eq using fun i : Idx N cap.degree => go (pt i) (Ev.all (pt_norm i))
  let a : ℋ (Idx N cap.degree → World j) := fun i => nodes i
  let U : ℋ (Idx N cap.degree → Harp j) := fun i => Harp.mix u (pt i)
  have he : Ev (∀ i, Keep n (old (pt i)) (a i)) := Ev.forall_finite.mpr eq
  obtain ⟨cov, keep⟩ : Ev (Covers (interp a)) ∧ Ev (∀ x, ‖x‖ ≤ 1 → Keep n (old x) (interp a x)) :=
    Ev.and_iff.mp (by evt [hc, he]; exact join old hc a he)
  refine ⟨interp a, ⟨cov, fun x hx => ?_⟩, keep⟩
  apply Combine.center (B := scheme cap hp x) (U := U) (a := a)
  refine ⟨by omega, hn, f _ hx, h, Ev.all rfl, fun i => wt_bd hx i, Ev.all rfl, ?_, ?_⟩
  · evt [hx]
    have lc : 1 ≤ j.insertTick.degree := by
      simp only [Job.insertTick, Tick.degree]
      omega
    have le : j.insertTick ≤ cap := ⟨hn, le_rfl⟩
    exact ((mix_fits u).mono lc).rel hp le hx
  · evt [cov, hx]
    intro t ht
    simpa only [Function.comp_def, interp_pt] using
      (cov t).rel hp (show t ≤ cap from ht) hx

lemma carve :
    ∃ w : ℋ (X N → World j), World.Band K w ∧
      ∀ z : ℋ (X N), Ev (‖z‖ ≤ 1) →
        Harp.OK j K 0 (Harp.mix u z) ∧ World.Armed v K (Harp.mix u z) (w z) := by
  apply solve j.order
    (fun w => World.Band K w ∧ ∀ z : ℋ (X N), Ev (‖z‖ ≤ 1) →
      Safe (job v K 0) (w z))
    (SheetRun v K u)
    (fun i a b => ∀ x, ‖x‖ ≤ 1 → Keep i (a x) (b x))
    (fun _ _ _ _ => keep_refl _ _)
    (fun h g x hx => keep_trans (h x hx) (g x hx))
  · sati
  · exact fun _ _ _ p => ⟨band p, fun x hx => (p.draft x hx).safe (f _ hx).toFits⟩
  · obtain ⟨a, h⟩ := launch v K
    obtain ⟨w, p, _⟩ := disk order f le_rfl (fun _ => a)
      (Ev.all (fun _ => Fits.const _ _)) (fun _ hx => h _ (f _ hx))
    exact ⟨w, p⟩
  · intro n hn a p
    obtain ⟨w, q, e⟩ := disk order f (hn.trans (Nat.le_succ n)) a p.covers fun x hx =>
      (p.draft x hx).step (f _ hx) hn
    exact ⟨w, q, fun i hi => e.mono fun e x hx t ht => e x hx t (by omega)⟩
  · intro w h get
    refine ⟨h.1, fun x hx => ⟨(f x hx).harp, arm (f x hx) (h.2 x hx) (fun i => ?_)⟩⟩
    obtain ⟨n, hn, a, p, e⟩ := get i
    refine ⟨n, hn, a x, p.draft x hx, ?_⟩
    evt [hx, e]
    exact e x hx

end Carve
end Spine
end

-- end internal

variable {c : Source.Config} [c.Ready] {j : Job c} {v : j.Venue} {K : Scale}

/-- Training: at order one, with feedback control assumed,
obtain a formal solution including the ability to respond to
admissible targets. -/
public theorem train_formal (order : j.order = 1)
    (hg : Ground j) (sound : v.Sound) (seams : v.Seams)
    (hc : j.root.Catch j.box)
    {u : ℋ (Harp j)} (hu : Controller v K u) :
    ∃ w, World.Armed v K u w := /-impl-/ by
  have pos : 0 < j.order := by omega
  exact Spine.train ⟨⟨⟨hg, sound⟩, ⟨le_rfl, div_pos sound.pos (by norm_num)⟩, pos, hu.harp,
    admissible_zero j K, fun _ => Ev.all rfl, fun _ => seams⟩, rfl, rfl, rfl,
    fun _ => ⟨hc, hu⟩, fun h => (h order).elim⟩

/-- Carving: insert at high order, varying the leading control,
on a stable background. Obtain a band of formal solutions. -/
public theorem carve_formal (order : 8 ≤ j.order)
    (hg : Ground j) (sound : v.Sound) (seams : v.Seams)
    (stable : j.root.Stable)
    {N : ℕ} (u : ℋ (Fin N → Harp j))
    (hu : ∀ i : Fin N, Harp.OK j K 0 (u i)) :
    ∃ w : ℋ (X N → World j), World.Band K w ∧
      ∀ z : ℋ (X N), Ev (‖z‖ ≤ 1) →
        Harp.OK j K 0 (Harp.mix u z) ∧ World.Armed v K (Harp.mix u z) (w z) := /-impl-/ by
  have pos : 0 < j.order := by omega
  apply Spine.carve order
  exact fun x hx => ⟨⟨⟨hg, sound⟩, ⟨le_rfl, div_pos sound.pos (by norm_num)⟩, pos,
    Spine.mix_ok hu x hx, admissible_zero j K, fun _ => Ev.all rfl, fun _ => seams⟩,
    rfl, rfl, rfl, fun _ => by omega, fun _ => ⟨order, stable⟩⟩

/-- Probing: insert at order one variation. Obtain a formal solution
and a phase partner, without training control hypotheses. -/
public theorem probe_formal (order : j.order = 1)
    (hg : Ground j) (sound : v.Sound)
    {b : ℝ} {u : ℋ (Harp j)}
    (hb : 0 ≤ b) (hw : b < j.w / 8) (hu : Harp.OK j K b u) :
    ∃ (d : ℋ (Harp j)) (w p : ℋ (World j)),
      Harp.OK j K b d ∧ World.Single v K b u w ∧
      World.Single v K b d p ∧ Ev (World.Pair w p) := /-impl-/ by
  let s : Track j := ⟨v, K, b, ⟨1, true⟩, u, Target.zero⟩
  have f : s.Testing :=
    ⟨⟨⟨hg, sound⟩, ⟨hb, hw⟩, Nat.zero_lt_one, hu, admissible_zero j K, fun _ => Ev.all rfl,
      by intro h; contradiction⟩, rfl, order⟩
  obtain ⟨w, a, h⟩ := Spine.probe f
  have g : World.Single v K b u w := ⟨a, h⟩
  obtain ⟨d, p, t, e⟩ := g.partner hg sound ⟨hb, hw⟩ order hu
  exact ⟨d, w, p, t, g, e⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
