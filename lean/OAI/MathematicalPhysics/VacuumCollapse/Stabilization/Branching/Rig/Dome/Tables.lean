module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome

/-!
# The list of active sites; weights

We organize the pulse array over all lifted slots. Tails are finite,
cut in the tubes of the prismatic charts; by control of log-scale
they give locally finite sums, including on continuous families.

* `Venue`: hypotheses for these purposes (and `Stage` for families).
* `Plays` is the support condition. `Carols` describes a continuous
  array with lift covariance.
* `roster`: list all the sites visible in the tube width 3 (`View`).
  `roll` is a larger list for use locally uniformly in the families.
* `fee`, `wool`, `ledger`: scalar weights for shell estimates (Ml4 and Mn);
  the intent is that pointwise estimates against any one summand at a
  point can be spent against the weight there.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig
open SmoothBranching.Rig.Zoom Bench SmoothBranching.Rig.Pulse SmoothBranching.Ultra Filter Set
open SmoothBranching.Cyl hiding back
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable [Zoom] [Depth] [Bench]

def countCost : Hy ℝ :=
  if weak then 1 else b⁻¹

structure Venue (d : Hy Kit) : Prop where
  prism {i : Hy Lift} : Ev (d.has i) → Prism d i
  ready : Ev (∀ i ∈ d.slots, Ready cap budget d.g (d.v i))
  period_eq : Ev (d.period = period)
  count : d.slots.card ≲[subp] countCost
  spaced : Ev (d.Spaced (Kit.clearance b))

structure Stage (a : Hy Lot) : Prop where
  venue {p : Hy Param} : Ev (p ∈ a.K) → Venue (a.d p)
  steady : Ev (a.Steady 0)
  thread : Prism.Thread a

variable {d : Hy Kit} {a : Hy Lot} {p : Hy Param}
  {x y : Hy (V 4)} {i j : Hy Lift} {s t : Hy ℝ} {β : Budget}

/-- Collar where we give layer estimates. -/
def Crown : Hy (V 4 → Prop) :=
  fun x => cap - budget⁻¹ ≤ lat x

section
omit [Depth]

omit [Zoom] in
lemma box_tick [Brief] : Ev (1 ≤ budget) ∧ budget ≐[mac] 1 := by
  ugrow [budget_one, budget_std.level_bound]

lemma count_tick [Early] :
    Ev (1 ≤ countCost) ∧ countCost ≲ b⁻¹ ∧ countCost ≐[poly] 1 := by
  cases e : weak <;> simp only [countCost, e, Bool.false_eq_true, ↓reduceIte] <;>
    tempoB []

lemma weak_cost (hw : weak = true) : Ev (countCost = 1) :=
  .of_forall (by intro; unfold countCost; rw [ite_eq_left hw])

omit [Bench] in
lemma clear_tick [Early] :
    Ev (0 < Kit.clearance b) ∧ Kit.clearance b ≺[subp] 1 ∧ Kit.clearance b ≐[poly] 1 := by
  unfold Kit.clearance
  rw [show (10 ^ 6 : ℕ) = 1000000 from rfl]
  tempoB []

end

namespace Venue

variable (hd : Venue d)
include hd

lemma sight (h : Ev (Screen t d i x)) : Sight d i x :=
  .of_screen (hd.prism (h.mono fun h => h.1)) h

lemma rep (hi : Ev (d.has i)) : Ev (Ready cap budget d.g (d.v i.1)) := by
  filter_upwards [hd.ready, hi] with _ h hi using h i.1 hi

lemma lift_length (hi : Ev (d.has i)) : Ev (0 < (d.vertex i).L) :=
  (hd.rep hi).mono fun h => mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) h.pos

lemma lift_lat (hi : Ev (d.has i)) : Ev (lat (d.vertex i).x ≤ cap - 2 / budget) := by
  filter_upwards [hd.rep hi] with _ h
  change lat (dy _ _) ≤ _
  rw [lat_dy]; exact h.lat

lemma rep_rad [Brief] (hi : Ev (d.has i)) :
    Ev ((d.v i.1).x ≠ 0 ∧ 0 < rad (d.v i.1).x) ∧
    rad (d.v i.1).x ≐[mac] 1 := by
  have h : Ev ((d.v i.1).x ≠ 0 ∧ budget⁻¹ ≤ rad (d.v i.1).x ∧ rad (d.v i.1).x ≤ budget) :=
    (hd.rep hi).mono fun h => ⟨h.mem, h.rad⟩
  refine ⟨(h.mono And.left).and ?_, ?_⟩ <;> ugrow [h.mono And.right, box_tick]

lemma rep_ell [Brief] (hi : Ev (d.has i)) : ell (d.v i.1).x ≲[mac] 1 :=
  log_ok ((hd.rep_rad hi).1.mono And.right) (hd.rep_rad hi).2

variable [Early] [Slow] [Brief]

lemma vertex_lit (hi : Ev (d.has i)) : Ev (Lit d i (d.vertex i).x) :=
  screen_nest (.of_forall (by intro; norm_num)) (.of_forall (by intro; norm_num))
    (vertex_screen (hd.prism hi) hi)

lemma vertex (hi : Ev (d.has i)) : Sight d i (d.vertex i).x :=
  hd.sight (hd.vertex_lit hi)

lemma near_vertex (hi : Ev (d.has i)) (hx : ‖x - (d.vertex i).x‖ ≺[subp] rad (d.vertex i).x) :
    Ev (Lit d i x) :=
  (hd.vertex hi).margin le_rfl (by norm_num) (by norm_num) (vertex_screen (hd.prism hi) hi) hx

lemma high_age (hi : Ev (Screen t d i x)) (hx : Ev (Crown x)) :
    age d i x ≐[subp] 1 := by
  have p := hd.sight hi
  have h : Ev (budget⁻¹ ≤ -(lat (d.vertex i).x - lat x)) := by
    filter_upwards [hd.lift_lat p.has, hx] with _ h hx
    unfold Crown at hx
    rw [div_eq_mul_inv] at h
    linarith only [h, hx]
  have g := lat_diff (y := (d.vertex i).x) p.rad_pos
  have e : Ev (‖(d.vertex i).x - x‖ = ‖x - (d.vertex i).x‖) := .of_forall (norm_sub_rev ..)
  ugrow [g, e, h, p.ticks, p.displacement_age, box_tick, mac_subp]

omit [Slow] [Brief] in
lemma repel (hi : Ev (d.has i)) (hj : Ev (d.has j)) (hij : Ev (i ≠ j)) :
    rad x ≲[poly] ‖x - (d.vertex i).x‖ + ‖x - (d.vertex j).x‖ := by
  have e : Ev (Kit.clearance b * rad (d.vertex i).x ≤ ‖x - (d.vertex i).x‖ + ‖x - (d.vertex j).x‖) := by
    filter_upwards [hd.spaced, hi, hj, hij] with _ h hi hj hij
    refine (h i hi j hj hij).trans ?_
    simpa only [sub_sub_sub_cancel_left] using norm_sub_le (x - (d.vertex i).x) (x - (d.vertex j).x)
  ugrow [radius_tick (d.vertex i).x, e, radius_diff (d.vertex i).x x, clear_tick]

lemma repel_age (hi : Ev (Screen s d i x)) (hj : Ev (Screen t d j x)) (hij : Ev (i ≠ j)) :
    age d i x + age d j x ≐[poly] 1 := by
  have p := hd.sight hi
  have q := hd.sight hj
  ugrow [p.ticks, q.ticks, p.displacement_age, q.displacement_age,
    hd.repel (x := x) p.has q.has hij, subp_poly]

lemma clear (hw : weak = true) (hi : Ev (d.has i)) (hj : Ev (Screen t d j x)) (hij : Ev (i ≠ j)) :
    rad x ≲[mac] ‖x - (d.vertex i).x‖ := by
  have q := hd.sight hj
  have e : Ev (δ * rad (d.vertex i).x < ‖x - (d.vertex i).x‖) := by
    filter_upwards [q.here.clear hw, q.right, hi, hij] with _ h e hi hij
    rw [e] at h; exact lt_of_not_ge (h i hi hij)
  ugrow [e, (hd.vertex hi).ticks, q.ticks, δ_tick, radius_diff (d.vertex i).x x]

lemma clear_age (hw : weak = true) (hi : Ev (Screen s d i x))
    (hj : Ev (Screen t d j x)) (hij : Ev (i ≠ j)) :
    age d i x ≐[subp] 1 := by
  have p := hd.sight hi
  ugrow [p.ticks, p.displacement_age, hd.clear hw p.has hj hij, mac_subp]

end Venue

/-! ## The local lists -/

def roll : Hy (Finset ℕ → V 4 → Finset Lift) :=
  fun s x => rollCall s period (ell x) (18 * T)

open Classical in
def roster : Hy (Kit → V 4 → Finset Lift) :=
  fun d x => (roll d.slots x).filter fun i => View d i x

section
variable [Early] [Slow] [Brief]

lemma lit_view (h : Ev (Lit d i x)) : Ev (View d i x) :=
  screen_nest (.of_forall (by intro; norm_num)) (.of_forall (by intro; norm_num)) h

lemma view_window (h : Ev (View d i x)) : Ev (Window d i x) :=
  screen_nest (.of_forall (by intro; norm_num)) (.of_forall (by intro; norm_num)) h

namespace Venue

variable (hd : Venue d)
include hd

lemma in_roll (hx : Ev (|ell y - ell x| ≤ T)) (hy : Ev (Screen t d i y)) :
    Ev (i ∈ roll d.slots x) := by
  have p := hd.sight hy
  have ht : Ev (|ell (d.v i.1).x| ≤ T) := by ugrow [hd.rep_ell p.has, T_tick]
  filter_upwards [period_pos, hd.period_eq, p.has, (hd.rep_rad p.has).1, p.ell_span, hx, ht]
    with _ hp ep hi hv h hx ht
  unfold roll
  rw [←ep, show 18 * T = 17 * T + T by ring]
  exact rollCall_of_vertex (ep.symm ▸ hp) hi hv.1 ht (by
    rw [abs_sub_comm] at h
    exact (abs_sub_le _ (ell y) _).trans (by linarith only [h, hx]))

lemma card_roll (x : Hy (V 4)) : (roll d.slots x).card ≲[subp] countCost := by
  have g : Ev (0 ≤ ((roll d.slots x).card : ℝ) ∧
      ((roll d.slots x).card : ℝ) ≤ d.slots.card * (2 * (18 * T) / Real.log 2 + 1)) := by
    filter_upwards [period_pos, T_tick.1] with _ hp ht using
      ⟨Nat.cast_nonneg _, card_rollCall _ hp _ (by positivity)⟩
  ugrow [hd.count, g, T_tick]

lemma mem_roster :
    Ev (i ∈ roster d x) ↔ Ev (View d i x) := by
  simp only [roster, Finset.mem_filter, ev_and]
  refine ⟨And.right, fun h => ⟨hd.in_roll ?_ h, h⟩⟩
  ugrow [T_tick]

lemma card_roster (x : Hy (V 4)) : (roster d x).card ≲[subp] countCost := by
  classical
  have g : Ev (0 ≤ ((roster d x).card : ℝ) ∧
      ((roster d x).card : ℝ) ≤ (roll d.slots x).card) :=
    .of_forall ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Finset.card_filter_le ..)⟩
  ugrow [hd.card_roll x, g]

lemma screen_closure' (hs : Ev (s < t)) (ht : Ev (1 ≤ t ∧ t ≤ 4)) :
    Ev (closure {x | Screen s d i x} ⊆ {x | Screen t d i x}) := by
  by_cases hi : Ev (d.has i)
  · exact screen_closure (hd.prism hi) hi hs ht
  · filter_upwards [ev_not.mpr hi] with _ hi
    rw [show {x | Screen s d i x} = ∅ from eq_empty_of_forall_notMem (fun _ h => hi h.1),
        closure_empty]
    exact empty_subset _

lemma off_lit (h : Ev (¬View d i x)) :
    Ev (∀ᶠ y in 𝓝 x, ¬Lit d i y) := by
  have hsub := hd.screen_closure' (i := i) (s := 2) (t := 3) (.of_forall (by intro; norm_num))
    (.of_forall (by intro; norm_num))
  filter_upwards [hsub, h] with _ g h
  have hn : x ∈ (closure {y | Lit d i y})ᶜ := fun hx => h (g hx)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy using
    fun h => hy (subset_closure h)

lemma roll_rule :
    Ev (∀ x y, |ell y - ell x| ≤ T → ∀ i, Lit d i y → i ∈ roll d.slots x) :=
  ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr fun he =>
    ev_forall.mpr fun _ => ev_imp.mpr (hd.in_roll he)

omit hd [Bench] [Brief] in
lemma near_ell (hx : Ev (x ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, |ell y - ell x| ≤ T) := by
  filter_upwards [hx, T_tick.1] with _ hx h
  simpa only [Metric.mem_closedBall, Real.dist_eq] using
    (contDiffAt_ell (m := 0) hx).continuousAt.eventually (Metric.closedBall_mem_nhds _ h)

lemma local_roster (hx : Ev (x ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ i, Lit d i y → i ∈ roster d x) := by
  have g : Ev (∀ i, ∀ᶠ y in 𝓝 x, Lit d i y → i ∈ roster d x) := by
    refine ev_forall.mpr fun i => ?_
    by_cases h : Ev (View d i x)
    · exact (hd.mem_roster.mpr h).mono fun h => .of_forall (fun _ _ => h)
    · exact (hd.off_lit (ev_not.mpr h)).mono fun h => h.mono fun _ h h' => (h h').elim
  filter_upwards [g, near_ell hx, hd.roll_rule] with _ g h r
  filter_upwards [h, (roll d.slots x).eventually_all.mpr (fun i _ => g i)] with y hy g
    using fun i hi => g i (r x y hy i hi) hi

end Venue

lemma Stage.local_roll (ha : Stage a) (hx : Ev (x ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ p ∈ a.K, ∀ i, Lit (a.d p) i y → i ∈ roll a.slots x) := by
  have g : Ev (∀ p ∈ a.K, ∀ x y, |ell y - ell x| ≤ T →
      ∀ i, Lit (a.d p) i y → i ∈ roll (a.d p).slots x) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hp => (ha.venue hp).roll_rule
  filter_upwards [ha.steady, g, Venue.near_ell hx] with _ s g h
  filter_upwards [h] with y hy p hp
  rw [← s.slots p hp]; exact g p hp x y hy

end

/-! ## Field arrays -/

variable {E : Type*}

/-- Each field has closed support in `Lit`. -/
def Plays [Zero E] (d : Hy Kit) (f : Hy (Fans E)) : Prop :=
  Ev (∀ i x, ¬Lit d i x → ∀ᶠ y in 𝓝 x, f i y = 0)

/-- Likewise with extra variables, still supported there (also taking the
closed union over the extra variables for each i). -/
def PlaysNil [Zero E] (d : Hy Kit) (u : Hy (Gusts E)) : Prop :=
  Ev (∀ i x, ¬Lit d i x → ∀ᶠ y in 𝓝 x, ∀ t, u i t y = 0)

abbrev gust [AddCommMonoid E] (u : Gusts E) : Nil E :=
  fun t => chorus (fun i => u i t)

variable {f g : Hy (Fans E)} {u v : Hy (Gusts E)}

section
variable [Zero E]

lemma Plays.nil (hf : Plays d f) : PlaysNil d (fun i _ => f i) :=
  hf.mono fun h i x hx => (h i x hx).mono fun _ h _ => h

lemma PlaysNil.fixed (hu : PlaysNil d u) (t : Hy (V 2)) : Plays d (fun i => u i t) :=
  hu.mono fun h i x hx => (h i x hx).mono fun _ h => h t

lemma Plays.point (hf : Plays d f) :
    Ev (∀ i x, ¬Lit d i x → f i x = 0) :=
  hf.mono fun h i x hx => (h i x hx).self_of_nhds

lemma Plays.origin (hf : Plays d f) : Ev (∀ i, f i 0 = 0) :=
  hf.point.mono fun h i => h i 0 fun he => he.2.1 rfl

lemma Plays.absent (hf : Plays d f) (hi : Ev (¬d.has i)) : Ev (f i = 0) := by
  filter_upwards [hf.point, hi] with _ h hi using funext (fun x => h i x (fun e => hi e.1))

lemma PlaysNil.point (hu : PlaysNil d u) :
    Ev (∀ i x, ¬Lit d i x → ∀ t, u i t x = 0) :=
  hu.mono fun h i x hx => (h i x hx).self_of_nhds

lemma PlaysNil.origin (hu : PlaysNil d u) :
    Ev (∀ i t, u i t 0 = 0) :=
  hu.point.mono fun h i => h i 0 fun he => he.2.1 rfl

lemma PlaysNil.off (hu : PlaysNil d u) (hx : Ev (¬Lit d i x)) :
    Ev (∀ᶠ p in 𝓝 ((0 : V 2), x), u i p.1 p.2 = 0) := by
  filter_upwards [hu, hx] with _ h hx
  exact (continuous_snd.continuousAt.eventually (h i x hx)).mono fun p h => h p.1

variable [Early] [Slow] [Brief]

lemma PlaysNil.roll (hu : PlaysNil d u) (hd : Venue d) (hx : Ev (x ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ i, i ∉ roster d x → ∀ t, u i t y = 0) := by
  filter_upwards [hu.point, hd.local_roster hx] with _ h e
  exact e.mono fun y g i hi => h i y (mt (g i) hi)

lemma Plays.roll (hf : Plays d f) (hd : Venue d) (hx : Ev (x ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ i, i ∉ roster d x → f i y = 0) :=
  (hf.nil.roll hd hx).mono fun h => h.mono fun _ g i hi => g i hi 0

end

section
variable [AddCommMonoid E]

lemma Plays.add (hf : Plays d f) (hg : Plays d g) : Plays d (fun i x => f i x + g i x) := by
  filter_upwards [hf, hg] with _ h g i x hx
  filter_upwards [h i x hx, g i x hx] with y e f
  rw [e, f, add_zero]

lemma PlaysNil.add (hu : PlaysNil d u) (hv : PlaysNil d v) :
    PlaysNil d (fun i t y => u i t y + v i t y) := by
  filter_upwards [hu, hv] with _ h g i x hx
  filter_upwards [h i x hx, g i x hx] with y e f t
  rw [e, f, add_zero]

lemma Plays.chorus_origin (hf : Plays d f) : Ev (chorus f 0 = 0) :=
  hf.origin.mono chorus_eq_zero

lemma PlaysNil.gust_origin (hu : PlaysNil d u) : Ev (∀ t, gust u t 0 = 0) :=
  hu.origin.mono fun h t => chorus_eq_zero fun i => h i t

variable [Early] [Slow] [Brief]

lemma Plays.local_chorus (hf : Plays d f) (hd : Venue d) (hx : Ev (x ≠ 0)) :
    Ev (chorus f =ᶠ[𝓝 x] ∑ i ∈ roster d x, f i) :=
  (hf.roll hd hx).mono chorus_ev

lemma PlaysNil.around (hu : PlaysNil d u) (hd : Venue d) (hx : Ev (x ≠ 0)) :
    Ev (∀ᶠ y in 𝓝 x, ∀ t, gust u t y = ∑ i ∈ roster d x, u i t y) :=
  (hu.roll hd hx).mono fun h => h.mono fun _ e t => chorus_eq fun i hi => e i hi t

lemma PlaysNil.local_gust (hu : PlaysNil d u) (hd : Venue d) (hx : Ev (x ≠ 0)) :
    Ev (∀ᶠ p in 𝓝 ((0 : V 2), x), gust u p.1 p.2 = ∑ i ∈ roster d x, u i p.1 p.2) :=
  (hu.around hd hx).mono fun h =>
    (continuous_snd.continuousAt.eventually h).mono fun p h => h p.1

lemma Plays.eq (hf : Plays d f) (hd : Venue d) :
    Ev (∀ x, chorus f x = ∑ i ∈ roster d x, f i x) := by
  have g : Ev (∀ i x, Lit d i x → i ∈ roster d x) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr (hd.mem_roster.mpr ∘ lit_view)
  filter_upwards [g, hf.point] with _ g h x using chorus_eq (fun i hi => h i x (mt (g i x) hi))

lemma Plays.chorus_add (hf : Plays d f) (hd : Venue d) (hg : Plays d g) :
    Ev (chorus (fun i x => f i x + g i x) = chorus f + chorus g) := by
  filter_upwards [hf.eq hd, hg.eq hd, (hf.add hg).eq hd] with _ e f g
  funext x; rw [g, Pi.add_apply, e, f, Finset.sum_add_distrib]

end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Hy ℝ}

protected lemma PlaysNil.vari (hu : PlaysNil d u) (i : Fin 2) :
    Plays d (fun j => vari i (u j)) :=
  hu.mono fun h j x hx => (h j x hx).mono fun y hy => by simp only [vari, hy, pd_const]

lemma PlaysNil.at_lit (hu : PlaysNil d u) (h : Ev (Lit d i x) → Joint β A s (u i) x) :
    Joint β A s (u i) x := by
  by_cases hx : Ev (Lit d i x)
  · exact h hx
  · exact Joint.zero.congr (hu.off (ev_not.mpr hx))

section
variable [Early] [Slow] [Brief]

lemma PlaysNil.at_view (hu : PlaysNil d u) (h : Ev (View d i x) → Joint β A s (u i) x) :
    Joint β A s (u i) x :=
  hu.at_lit (h ∘ lit_view)

lemma PlaysNil.joint (hu : PlaysNil d u) (hd : Venue d) (hx : Ev (x ≠ 0))
    (hb : subp ≤ β)
    (h : ∀ i : Hy Lift, Ev (View d i x) → Joint β A s (u i) x) :
    Joint β (countCost * A) s (gust u) x :=
  ((Joint.hsum (fun i hi => h i (hd.mem_roster.mp hi))).mono
    (by ugrow [hd.card_roster x, hb])).congr (hu.local_gust hd hx)

lemma PlaysNil.joint_poly (hu : PlaysNil d u) (hd : Venue d) (hx : Ev (x ≠ 0))
    (h : ∀ i : Hy Lift, Ev (View d i x) → Joint poly A s (u i) x) :
    Joint poly A s (gust u) x :=
  (hu.joint hd hx subp_poly h).mono (by ugrow [count_tick])

lemma Plays.solo (hf : Plays d f) (hd : Venue d) (hx : Ev (x ≠ 0)) (hb : subp ≤ β)
    (h : ∀ i : Hy Lift, Ev (View d i x) → Solo β A s (f i) x) :
    Solo β (countCost * A) s (chorus f) x :=
  (hf.nil.joint hd hx hb (fun i hi => (h i hi).joint)).solo

lemma Plays.solo_poly (hf : Plays d f) (hd : Venue d) (hx : Ev (x ≠ 0))
    (h : ∀ i : Hy Lift, Ev (View d i x) → Solo poly A s (f i) x) :
    Solo poly A s (chorus f) x :=
  (hf.nil.joint_poly hd hx (fun i hi => (h i hi).joint)).solo

lemma PlaysNil.less_one (hu : PlaysNil d u) (hd : Venue d) (hx : Ev (x ≠ 0))
    (hb : subp ≤ β) (hi : Ev (View d i x))
    (h : ∀ j : Hy Lift, Ev (View d j x) → Ev (j ≠ i) → Joint β A s (u j) x) :
    Joint β (countCost * A) s (fun t y => gust u t y - u i t y) x := by
  let l : Hy (Finset Lift) := (roster d x).erase i
  have hs : Joint β (l.card * A) s (fun t y => ∑ j ∈ l, u j t y) x :=
    Joint.hsum (w := u) fun j hj =>
      h j (hd.mem_roster.mp (hj.mono Finset.mem_of_mem_erase)) (hj.mono Finset.ne_of_mem_erase)
  have hc : Ev (0 ≤ (l.card : ℝ) ∧ (l.card : ℝ) ≤ (roster d x).card) :=
    .of_forall ⟨Nat.cast_nonneg _, Nat.cast_le.mpr Finset.card_erase_le⟩
  apply (hs.mono (by ugrow [hc, hd.card_roster x, hb])).congr
  filter_upwards [hu.local_gust hd hx, hd.mem_roster.mpr hi] with _ e hi
  exact e.mono fun q e => by rw [e, sub_eq_iff_eq_add]; exact (Finset.sum_erase_add _ _ hi).symm

lemma PlaysNil.joint_sharp (hu : PlaysNil d u) (hd : Venue d) (hx : Ev (x ≠ 0))
    (h : ∀ i : Hy Lift, Ev (View d i x) → Joint subp A s (u i) x)
    (g : ∀ i : Hy Lift, Ev (View d i x) → 1 ≲[poly] age d i x →
      Joint subp (b * A) s (u i) x) :
    Joint subp A s (gust u) x := by
  have hc : countCost * (b * A) ≲[subp] A := by ugrow [b_tick, count_tick]
  by_cases hnear : ∃ i : Hy Lift, Ev (View d i x) ∧ age d i x ≺[poly] 1
  · obtain ⟨i, hi, ni⟩ := hnear
    have e := (hu.less_one hd hx le_rfl hi (fun j hj ne => g j hj
      (by ugrow [hd.repel_age hj hi ne, ni]))).mono hc
    simpa only [sub_add_cancel] using e.add (h i hi)
  · exact (hu.joint hd hx le_rfl (fun i hi => g i hi
      (of_not_not fun ni => hnear ⟨i, hi, ni⟩))).mono hc

lemma PlaysNil.joint_age [Deep] (hu : PlaysNil d u) (hd : Venue d) (hx : Ev (x ≠ 0))
    (h : ∀ i : Hy Lift, Ev (View d i x) → Joint subp (A * r / age d i x) s (u i) x) :
    Joint subp A s (gust u) x :=
  hu.joint_sharp hd hx (fun i hi => (h i hi).mono (by ugrow [(hd.sight hi).ticks]))
    (fun i hi n => (h i hi).mono (by tempo [n]))

lemma PlaysNil.vari_gust (hu : PlaysNil d u) (hd : Venue d)
    (h : ∀ i : Hy Lift, ∀ x : Hy (V 4), Ev (View d i x) →
      Ev (DifferentiableAt ℝ (fun t => u i t x) 0)) :
    Ev (∀ k, vari k (gust u) = chorus (fun i => vari k (u i))) := by
  have hg : Ev (∀ i x, DifferentiableAt ℝ (fun t => u i t x) 0) := by
    refine ev_forall.mpr fun i => ev_forall.mpr fun x => ?_
    by_cases hx : Ev (Lit d i x)
    · exact h i x (lit_view hx)
    · filter_upwards [hu.point, ev_not.mpr hx] with _ h hx
      simp only [h i x hx]; exact differentiableAt_const _
  have hr : Ev (∀ x i, Lit d i x → i ∈ roster d x) :=
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_imp.mpr (hd.mem_roster.mpr ∘ lit_view)
  filter_upwards [hg, hr, hu.point] with _ g r h k
  funext x
  exact vari_chorus (fun i => g i x) (fun i hi => h i x (mt (r x i) hi)) k

end

/-- A family of arrays with tube support, lift covariance and continuity. -/
structure Carols (a : Hy Lot) (F : Hy (Param → Fans E)) : Prop where
  plays {p : Hy Param} : Ev (p ∈ a.K) → Plays (a.d p) (F p)
  beat {p : Hy Param} : Ev (p ∈ a.K) → Ev (OnBeat period (F p))
  tracks (n : ℕ) : Ev (∀ i, Tracks n a.K (fun p => F p i))

variable {F : Hy (Param → Fans E)}

lemma Carols.echo (h : Carols a F) (hp : Ev (p ∈ a.K)) :
    Ev (Echo period (chorus (F p))) :=
  (h.beat hp).mono OnBeat.chorus

section
variable [Early] [Slow] [Brief]

lemma Stage.chorus_tracks (ha : Stage a)
    (hf : ∀ p : Hy Param, Ev (p ∈ a.K) → Plays (a.d p) (F p))
    {n : ℕ} (h : Ev (∀ i, Tracks n a.K (fun p => F p i))) :
    Ev (Tracks n a.K (fun p => chorus (F p))) := by
  have g : Ev (∀ p ∈ a.K, ∀ i x, ¬Lit (a.d p) i x → F p i x = 0) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => (hf p hp).point
  refine ev_forall.mpr fun p => ev_imp.mpr fun hp =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  filter_upwards [h, g, hp, hx, ha.local_roll hx] with _ h g hp hx r
  have he : ∀ᶠ y in 𝓝 x, ∀ p ∈ a.K,
      (∑ i ∈ roll a.slots x, F p i y) = chorus (F p) y :=
    r.mono fun y r p hp => (chorus_eq fun i hi => g p hp i y (mt (r p hp i) hi)).symm
  refine (TendsCAt.sum (s := roll a.slots x) (fun i _ => h i p hp x hx)).congr ?_
    (he.mono fun _ e => e p hp)
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin, tendsto_snd.eventually he]
    with q hq e using e q.1 hq

lemma Carols.chorus_tracks (h : Carols a F) (ha : Stage a) (n : ℕ) :
    Ev (Tracks n a.K (fun p => chorus (F p))) :=
  ha.chorus_tracks (fun _ hp => h.plays hp) (h.tracks n)

end

/-! ## Tube stability on the stage -/

namespace Stage

variable (ha : Stage a)
include ha

lemma slot (hp : Ev (p ∈ a.K)) (i : Hy Lift) :
    Ev (∀ q ∈ a.K, ((a.d q).has i ↔ (a.d p).has i) ∧ tube (a.d q) i = tube (a.d p) i) := by
  filter_upwards [ha.steady, hp] with _ s hp q hq
  unfold Kit.has tube
  rw [s.slots q hq, s.slots p hp, s.beam q hq, s.beam p hp]
  exact ⟨.rfl, rfl⟩

lemma tracks_back (hp : Ev (p ∈ a.K)) (hx : Ev (Screen t (a.d p) i x)) (n : ℕ) :
    Ev (TendsCAt n (𝓝[a.K] p) (fun q => back (a.d q) i) (back (a.d p) i) x) := by
  filter_upwards [ha.thread.back n, hp, hx] with _ h hp hx
  exact h p hp i hx.1 x ⟨_, hx.2.2.2⟩

open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise in
lemma tracks_mount (hp : Ev (p ∈ a.K)) (hx : Ev (Screen t (a.d p) i x)) (n : ℕ) :
    Ev (TendsCAt n (𝓝[a.K] p) (fun q => mount (a.d q) i) (mount (a.d p) i) x) := by
  filter_upwards [ha.thread.M n, hp, hx, ha.tracks_back hp hx n] with _ h hp hx hb
  exact hb.andThen (h p hp i hx.1 _ hx.2.2.2.1)

variable [Early] [Slow] [Brief]

lemma stable (hp : Ev (p ∈ a.K)) {w : ℝ} (hw : 1 ≤ w) (hw' : w < 4)
    (hx : Ev (Screen w (a.d p) i x)) :
    Ev (∀ᶠ z in 𝓝[a.K] p ×ˢ 𝓝 x, Screen w (a.d z.1) i z.2) := by
  let f : Hy (Param → V 4) := fun q => (chart (a.d q) i).ψ (back (a.d p) i x)
  have g := (ha.venue hp).sight hx
  have h : Ev (∀ q ∈ a.K, ∀ y, ‖y - f q‖ < b * rad (f q) → Screen 4 (a.d q) i y) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ev_forall.mpr fun y =>
      ev_imp.mpr fun hy => ?_
    have he := ((ha.slot hp i).and hq).mono fun ⟨h, hq⟩ => h q hq
    have hi : Ev ((a.d q).has i) := (he.and g.has).mono fun ⟨h, h'⟩ => h.1.mpr h'
    have hr : Ev (Screen w (a.d q) i (f q)) :=
      screen_ψ ((ha.venue hq).prism hi) hi (.of_forall hw'.le)
        ((he.and hx).mono fun ⟨h, hx⟩ => by rw [h.2]; exact hx.2.2.1)
    have s := (ha.venue hq).sight hr
    exact s.margin hw hw' le_rfl hr (by ugrow [hy, b_tick, s.ticks])

  filter_upwards [hp, hx, h, ha.thread.ψ 0, ha.tracks_back hp hx 0, tube_good, g.rad_pos,
    b_pos, ha.slot hp i] with _ hp hx h hψ hb ht rx bp se
  have hf : Tendsto (fun z => f z.1) (𝓝[a.K] p ×ˢ 𝓝 x) (𝓝 x) := by
    have e := (hψ p hp i hx.1 _ hx.2.2.2.1).tendsto_apply tendsto_const_nhds
    rw [hx.2.2.2.2] at e
    exact e.comp tendsto_fst
  have hc := (ht (a.d p) i w (lt_of_lt_of_le one_pos hw)).isOpen.mem_nhds hx.2.2.1
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin, hb.tendsto.eventually hc,
    (tendsto_snd.sub hf).norm.eventually_lt
      (tendsto_const_nhds (x := b) |>.mul ((continuous_rad.tendsto x).comp hf))
      (by rw [sub_self, norm_zero]; exact mul_pos bp rx)]
    with z hz hc he
  have hy := h z.1 hz z.2 he
  exact ⟨hy.1, hy.2.1, by rw [(se z.1 hz).2]; exact hc, hy.2.2.2⟩

lemma stable_off (hp : Ev (p ∈ a.K)) (hs : Ev (s < t)) (ht : Ev (1 ≤ t ∧ t ≤ 4))
    (hx : Ev (¬Screen t (a.d p) i x)) :
    Ev (∀ᶠ z in 𝓝[a.K] p ×ˢ 𝓝 x, ¬Screen s (a.d z.1) i z.2) := by
  by_cases hi : Ev ((a.d p).has i)
  swap
  · filter_upwards [ev_not.mpr hi, ha.slot hp i] with _ hi e
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with z hz h
    exact hi ((e z.1 hz).1.mp h.1)
  have hp' := (ha.venue hp).prism hi
  have him := screen_image hp' hi (ht.mono And.right)
  filter_upwards [hp, hs, ht, hx, hi, him, ha.slot hp i, ha.steady, ha.thread.ψ 0,
    tube_closure, tube_compact] with _ hp hs ht hx hi him e st hψ cl cp
  let C := closure (tube (a.d p) i s).region
  let f (z : Param × V 4) := (z.1, (chart (a.d z.1) i).ψ z.2)
  have hs4 := hs.trans_le ht.2
  have cf : ContinuousOn f (a.K ×ˢ C) := by
    rintro ⟨q, y⟩ ⟨hq, hy⟩
    have hy' : y ∈ Ω (a.d q) i := by
      unfold Ω
      rw [(e q hq).2]; exact cl _ _ _ _ hs4 (by norm_num) hy
    apply continuousWithinAt_fst.prodMk
    rw [ContinuousWithinAt, nhdsWithin_prod_eq]
    exact (hψ q hq i ((e q hq).1.mpr hi) y hy').tendsto.mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds)

  have op := ((st.compact.prod (cp _ _ _ hs4.le)).image_of_continuousOn cf).isClosed.isOpen_compl
  have hn : (p, x) ∈ (f '' (a.K ×ˢ C))ᶜ := by
    rintro ⟨⟨q, y⟩, ⟨_, hy⟩, he⟩
    have eqp : q = p := congrArg Prod.fst he
    subst q
    apply hx
    change x ∈ {x | Screen t (a.d p) i x}
    rw [him]
    exact ⟨y, cl _ _ _ _ hs ht.1 hy, congrArg Prod.snd he⟩
  have prod : 𝓝[a.K] p ×ˢ 𝓝 x ≤ 𝓝 (p, x) := by
    rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  filter_upwards [prod (op.mem_nhds hn), tendsto_fst.eventually self_mem_nhdsWithin]
    with z hz hq h
  apply hz
  refine ⟨(z.1, back (a.d z.1) i z.2), ⟨hq, subset_closure ?_⟩, Prod.ext rfl h.2.2.2.2⟩
  rw [← (e z.1 hq).2]; exact h.2.2.1

end Stage

/-! ## Choosing one aim per ordered adjacent pair -/

open SmoothBranching.Bichar

structure Bearing where
  half : Half
  sky : V 3
deriving Inhabited

def Hit : Hy (Kit → Lift → Lift → Bearing → Prop) :=
  fun d i j a =>
    let v := d.vertex i
    let w := d.vertex j
    Around (budget * b) v.x w.x ∧
    Kit.clearance b * rad v.x ≤ a.half.sign * (w.x 0 - v.x 0) ∧
    rad a.sky = 1 ∧ rad (a.sky - axis) ≤ 0.001 ∧
    (a.half ≠ d.quiet i.1 → a.sky = axis) ∧
    Through (met d.g) X (v.x 0) (sp v.x, sp (v.k a.sky)) (w.x 0) ∧
    Around (r / Kit.clearance b) w.x (Flight.pos (met d.g) v.x (sp (v.k a.sky)) (w.x 0))

/-- Used when Aim holds for the pair. -/
def aim : Hy (Kit → Lift → Lift → Bearing) :=
  fun d i j => Classical.epsilon (Hit d i j)

lemma aim_hit (h : Ev (d.Aim budget b r i j)) :
    Ev (Hit d i j (aim d i j)) := by
  filter_upwards [h] with _ h
  obtain ⟨h1, s, h2, n, hn⟩ := h
  exact Classical.epsilon_spec (p := Hit d i j) ⟨⟨s, n⟩, h1, h2, hn⟩

def Adj : Hy (Kit → Lift → Lift → Prop) :=
  fun d i j => weak = false ∧ d.Adjacent b i j

def Off : Hy (Kit → Lift → Lift → Prop) :=
  fun d i j => i ≠ j ∧ ¬Adj d i j

/-! ## Envelopes

We include 1 in each envelope. Taking suprema rather than sums here
doesn't cost beyond polynomial factors in our applications. The
definitions don't need explicit finite index sets.
-/

def envelope {ι : Type*} (p : ι → Prop) (f : ι → ℝ) :=
  sSup (insert 1 (f '' {i | p i}))

section
omit [Zoom] [Depth] [Bench]

variable {ι : Type*}

/-- Positive envelope with nonnegative entries and bounds. -/
structure Encloses (p : Hy (ι → Prop)) (f : Hy (ι → ℝ)) (x : Hy ℝ) : Prop where
  eqn : Ev (x = envelope p f)
  one : Ev (1 ≤ x)
  covers {i : Hy ι} : Ev (p i) → Ev (0 ≤ f i ∧ f i ≤ x)

namespace Encloses

variable {p : Hy (ι → Prop)} {f : Hy (ι → ℝ)} {x y : Hy ℝ}

lemma pos (h : Encloses p f x) : Ev (0 < x) :=
  h.one.mono (lt_of_lt_of_le one_pos)

lemma cover (h : Encloses p f x) {i : Hy ι} (hi : Ev (p i)) :
    f i ≲ x := by ugrow [h.covers hi]

lemma selection (h : Encloses p f x) :
    Ev (x < 2) ∨ ∃ i : Hy ι, Ev (p i) ∧ Ev (x ≤ 2 * f i) := by
  have g : Ev (x < 2 ∨ ∃ i, p i ∧ x ≤ 2 * f i) := by
    filter_upwards [h.eqn, h.pos] with _ e hp
    have lt : x / 2 < envelope p f := by rw [←e]; exact half_lt_self hp
    obtain ⟨_, (rfl | ⟨i, hi, rfl⟩), ha⟩ := exists_lt_of_lt_csSup (insert_nonempty ..) lt
    · left; linarith only [ha]
    · exact .inr ⟨i, hi, by linarith only [ha]⟩
  simpa only [ev_or, ev_exists, ev_and] using g

lemma bound (h : Encloses p f x) (g : 1 ≲[β] y)
    (hf : ∀ i : Hy ι, Ev (p i) → f i ≲[β] y) : x ≲[β] y := by
  rcases h.selection with h' | ⟨i, hi, k⟩
  · ugrow [h.one, h', g]
  · ugrow [h.one, k, hf i hi]

lemma abs_bound (h : Encloses p f x) (g : 1 ≲ y)
    (hf : ∀ i : Hy ι, Ev (p i) → f i ≲ y) : x ≲ y := by
  rcases h.selection with h' | ⟨i, hi, k⟩
  · ugrow [h.one, h', g]
  · ugrow [h.one, k, hf i hi]

lemma build [Nonempty ι] (hf : ∀ i : Hy ι, Ev (p i) → Ev (0 ≤ f i) ∧ f i ≲[β] y) :
    Encloses p f (envelope p f) := by
  obtain ⟨C, _, _, hc⟩ := β.uniform p f (fun _ => y) (fun i hi => (hf i hi).2)
  have hg : Ev (BddAbove (insert 1 (f '' {i | p i}))) := by
    filter_upwards [hc] with _ hc
    exact BddAbove.insert _ ⟨C * |y|, by rintro _ ⟨i, hi, rfl⟩; exact (le_abs_self _).trans (hc i hi)⟩

  refine ⟨.of_forall rfl, hg.mono fun g => le_csSup g (mem_insert ..), ?_⟩
  intro i hi
  exact (hf i hi).1.and ((hg.and hi).mono fun ⟨g, hi⟩ => le_csSup g (.inr ⟨i, hi, rfl⟩))

end Encloses
end

/-- Ratio e=d/R. -/
def aspect : Hy (Kit → Lift → V 4 → ℝ) :=
  fun d i x => thin d i x / age d i x

def AimCone : Hy (Kit → Lift → Lift → V 4 → Prop) :=
  fun d i j x => Cone d i (aim d i j).half x

def angle : Hy (Kit → Lift → Lift → V 4 → ℝ) :=
  fun d i j x => rad (sky d i (aim d i j).half x - (aim d i j).sky)

/-- q in Ml4 (angular cost). -/
def glint : Hy (Kit → Lift → V 4 → ℝ) :=
  fun d i x => envelope (fun j => Adj d i j ∧ AimCone d i j x)
    (fun j => (angle d i j x + aspect d i x)⁻¹)

/-- Q in Mm2 (crossing cost). -/
def crossing : Hy (Kit → Lift → V 4 → ℝ) :=
  fun d i x => envelope (fun j => Off d i j ∧ View d j x)
    (fun j => (aspect d i x + thin d j x)⁻¹)

/-- Envelope for a single layer cost. -/
def fee : Hy (Kit → V 4 → ℝ) :=
  fun d x => envelope (fun i => View d i x) (fun i => (thin d i x)⁻¹)

/-- With the inverse-radius factor. -/
def wool : Hy (Kit → V 4 → ℝ) :=
  fun d x => envelope (fun i => View d i x) (fun i => (age d i x * thin d i x)⁻¹)

def dues : Hy (Kit → V 4 → ℝ) :=
  fun d x => envelope (fun i => View d i x)
    (fun i => glint d i x / (age d i x ^ 2 * thin d i x))

def offDues : Hy (Kit → V 4 → ℝ) :=
  fun d x => envelope (fun p : Lift × Lift =>
      View d p.1 x ∧ View d p.2 x ∧ Off d p.1 p.2)
    (fun p => (thin d p.1 x * thin d p.2 x)⁻¹)

/-- The W* weight in Ml4. -/
def ledger : Hy (Kit → V 4 → ℝ) :=
  fun d x => dues d x + offDues d x

lemma angle_nonneg (d : Hy Kit) (i j : Hy Lift) (x : Hy (V 4)) :
    Ev (0 ≤ angle d i j x) :=
  .of_forall (rad_nonneg _)

variable [Early] [Slow] [Brief]

namespace Sight

variable (pt : Sight d i x)
include pt

lemma ratio :
    Ev (0 < aspect d i x ∧ aspect d i x ≤ 1 ∧
      aspect d i x = thin d i x / age d i x) := by
  unfold aspect
  ugrow [pt.ticks]

lemma glint_env : Encloses (fun j => Adj d i j ∧ AimCone d i j x)
    (fun j => (angle d i j x + aspect d i x)⁻¹) (glint d i x) :=
  .build (β := subp) (y := (aspect d i x)⁻¹) fun j _ =>
    by ugrow [angle_nonneg d i j x, pt.ratio]

lemma glint_tick :
    Ev (1 ≤ glint d i x) ∧ glint d i x ≲ (aspect d i x)⁻¹ :=
  ⟨pt.glint_env.one, pt.glint_env.abs_bound (by ugrow [pt.ratio])
    (fun j _ => by ugrow [angle_nonneg d i j x, pt.ratio])⟩

lemma glint_cover (h : Ev (Adj d i j)) (hc : Ev (AimCone d i j x)) :
    (angle d i j x + aspect d i x)⁻¹ ≲ glint d i x :=
  pt.glint_env.cover (h.and hc)

end Sight

namespace Venue

variable (hd : Venue d)
include hd

lemma crossing_env (hi : Ev (Screen t d i x)) :
    Encloses (fun j => Off d i j ∧ View d j x)
      (fun j => (aspect d i x + thin d j x)⁻¹) (crossing d i x) :=
  .build (β := subp) (y := (aspect d i x)⁻¹) fun _ hj =>
    by ugrow [(hd.sight hi).ratio, (hd.sight (hj.mono And.right)).ticks]

lemma crossing_tick (hi : Ev (Screen t d i x)) :
    Ev (1 ≤ crossing d i x) ∧ crossing d i x ≲ (aspect d i x)⁻¹ :=
  ⟨(hd.crossing_env hi).one,
    (hd.crossing_env hi).abs_bound (by ugrow [(hd.sight hi).ratio])
      (fun _ hj => by ugrow [(hd.sight hi).ratio, (hd.sight (hj.mono And.right)).ticks])⟩

lemma crossing_cover (hi : Ev (Screen t d i x))
    (h : Ev (Off d i j)) (hj : Ev (View d j x)) :
    (aspect d i x + thin d j x)⁻¹ ≲ crossing d i x :=
  (hd.crossing_env hi).cover (h.and hj)

lemma fee_env (x : Hy (V 4)) :
    Encloses (fun i => View d i x) (fun i => (thin d i x)⁻¹) (fee d x) :=
  .build (β := subp) (y := r⁻¹) fun _ hi => by ugrow [(hd.sight hi).ticks]

lemma wool_env (x : Hy (V 4)) :
    Encloses (fun i => View d i x)
      (fun i => (age d i x * thin d i x)⁻¹) (wool d x) :=
  .build (β := subp) (y := (r⁻¹) ^ 2) fun _ hi => by ugrow [(hd.sight hi).ticks]

lemma dues_env (x : Hy (V 4)) :
    Encloses (fun i => View d i x)
      (fun i => glint d i x / (age d i x ^ 2 * thin d i x)) (dues d x) :=
  .build (β := subp) (y := (r⁻¹) ^ 3) fun _ hi => by
    have p := hd.sight hi
    ugrow [p.ticks, p.ratio, p.glint_tick]

lemma off_env (x : Hy (V 4)) :
    Encloses (fun p : Lift × Lift => View d p.1 x ∧ View d p.2 x ∧ Off d p.1 p.2)
      (fun p => (thin d p.1 x * thin d p.2 x)⁻¹) (offDues d x) :=
  .build (β := subp) (y := (r⁻¹) ^ 2) fun _ h => by
    ugrow [(hd.sight (h.mono And.left)).ticks, (hd.sight (h.mono fun h => h.2.1)).ticks]

lemma ledger_eq (x : Hy (V 4)) :
    Ev (1 ≤ dues d x ∧ 1 ≤ offDues d x ∧ ledger d x = dues d x + offDues d x) :=
  (hd.dues_env x).one.and ((hd.off_env x).one.and (.of_forall rfl))

lemma ledger_one (x : Hy (V 4)) : Ev (1 ≤ ledger d x) := by ugrow [hd.ledger_eq x]

lemma fee_tick (x : Hy (V 4)) :
    Ev (1 ≤ fee d x) ∧ fee d x ≲ r⁻¹ :=
  ⟨(hd.fee_env x).one, (hd.fee_env x).abs_bound (by ugrow [r_pos, r_lt])
    (fun _ hi => by ugrow [(hd.sight hi).ticks])⟩

lemma wool_tick (x : Hy (V 4)) :
    Ev (1 ≤ wool d x) ∧ wool d x ≲ (r⁻¹) ^ 2 :=
  ⟨(hd.wool_env x).one, (hd.wool_env x).abs_bound (by ugrow [r_pos, r_lt])
    (fun _ hi => by ugrow [(hd.sight hi).ticks])⟩

lemma ledger_tick (x : Hy (V 4)) :
    Ev (1 ≤ ledger d x) ∧ ledger d x ≲ (r⁻¹) ^ 3 := by
  have a : dues d x ≲ (r⁻¹) ^ 3 := by
    apply (hd.dues_env x).abs_bound (by ugrow [r_pos, r_lt])
    intro i hi
    have p := hd.sight hi
    ugrow [p.ticks, p.ratio, p.glint_tick]
  have b : offDues d x ≲ (r⁻¹) ^ 2 := by
    apply (hd.off_env x).abs_bound (by ugrow [r_pos, r_lt])
    intro _ h
    ugrow [(hd.sight (h.mono And.left)).ticks, (hd.sight (h.mono fun h => h.2.1)).ticks]
  ugrow [a, b, r_pos, r_lt, hd.ledger_eq x]

lemma pays_fee (hi : Ev (View d i x)) :
    (thin d i x)⁻¹ ≲ fee d x :=
  (hd.fee_env x).cover hi

lemma pays_wool (hi : Ev (View d i x)) :
    (age d i x * thin d i x)⁻¹ ≲ wool d x :=
  (hd.wool_env x).cover hi

lemma pays_glint (hi : Ev (View d i x)) :
    glint d i x / (age d i x ^ 2 * thin d i x) ≲ ledger d x := by
  ugrow [(hd.dues_env x).cover hi, hd.ledger_eq x]

lemma pays (hi : Ev (View d i x)) :
    (age d i x ^ 2 * thin d i x)⁻¹ ≲ ledger d x := by
  ugrow [hd.pays_glint hi, (hd.sight hi).glint_tick]

lemma pays_pair (hi : Ev (View d i x)) (hj : Ev (View d j x)) (h : Ev (Off d i j)) :
    (thin d i x * thin d j x)⁻¹ ≲ ledger d x := by
  have g : (thin d i x * thin d j x)⁻¹ ≲ offDues d x :=
    (hd.off_env x).cover (i := (i, j)) (hi.and (hj.and h))
  ugrow [g, hd.ledger_eq x]

lemma fee_wool (x : Hy (V 4)) : fee d x ≲[subp] wool d x :=
  (hd.fee_env x).bound (by ugrow [hd.wool_tick x])
    (fun _ hi => by ugrow [(hd.sight hi).ticks, hd.pays_wool hi])

lemma wool_ledger (x : Hy (V 4)) : wool d x ≲[subp] ledger d x :=
  (hd.wool_env x).bound (by ugrow [hd.ledger_one x])
    (fun _ hi => by ugrow [(hd.sight hi).ticks, hd.pays hi])

lemma fee_ledger (x : Hy (V 4)) : fee d x ≲[subp] ledger d x :=
  (hd.fee_wool x).trans (hd.wool_ledger x)

lemma high_wool (hx : Ev (Crown x)) : wool d x ≐[subp] fee d x :=
  ⟨(hd.wool_env x).bound (by ugrow [hd.fee_tick x]) (fun _ hi =>
    by ugrow [hd.pays_fee hi, hd.high_age hi hx]), hd.fee_wool x⟩

lemma ledger_cases (x : Hy (V 4)) :
    ledger d x ≲ 1 ∨
    (∃ i : Hy Lift, Ev (View d i x) ∧
      ledger d x ≲ glint d i x / (age d i x ^ 2 * thin d i x)) ∨
    ∃ i j : Hy Lift, Ev (View d i x) ∧ Ev (View d j x) ∧ Ev (Off d i j) ∧
      ledger d x ≲ (thin d i x * thin d j x)⁻¹ := by
  have e := hd.ledger_eq x
  rcases bound_total (offDues d x) (dues d x) with h | h
  · rcases (hd.dues_env x).selection with g | ⟨i, hi, g⟩
    · left; ugrow [e, h, g]
    · right; left; exact ⟨i, hi, by ugrow [e, h, g]⟩
  · rcases (hd.off_env x).selection with g | ⟨p, hp, g⟩
    · left; ugrow [e, h, g]
    · right; right
      simp only [ev_and] at hp
      exact ⟨p.1, p.2, hp.1, hp.2.1, hp.2.2, by ugrow [e, h, g]⟩

end Venue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Dome
