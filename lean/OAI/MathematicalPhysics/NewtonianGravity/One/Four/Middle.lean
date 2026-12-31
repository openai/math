module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Four.Switch
public import OAI.MathematicalPhysics.NewtonianGravity.One.Occupation
public import OAI.MathematicalPhysics.NewtonianGravity.One.Code
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.One.Sites.Strip
import OAI.MathematicalPhysics.NewtonianGravity.One.Angle
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Radial
import OAI.MathematicalPhysics.NewtonianGravity.LevelBasic
import OAI.MathematicalPhysics.NewtonianGravity.Mass.Dynamics
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import OAI.MathematicalPhysics.NewtonianGravity.Cluster

/-!
# Geometry, choosing a switch, and the middle obstruction

* Flight geometry: control of edges on the two relevant scales.
* Angular momentum from both sides: get aim at the middle.
* Combined choice of scales and switch (`Schedule.ae`):
  an anomalous seed not yet excluded by an a.e. test must “pay” for its targets.
* Counting at middle (`CenterCut.obstruction`):
  rules out space and requires a substantial gap in the plane.

## Geometry of a switch

Paper I X.3. B moves (relative to A) along a direction of positive outward projection.
In particular one edge (AC) grows ballistically. For the returning
edge (BC) get a sublinear growth bound, as needed to integrate
torque. We prove the latter via flight variation on a subinterval.

We take the middle at a small fraction (order 1/D) in distance;
no exact crossing times are needed.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.Four

open Set Ul
open scoped Gauge Trail Layout Superscripts

@[expose] public section

open Site
variable [World] {d : ℕ}

namespace Trail.Switch

private lemma plus (x y z : Ul (V d)) : inn x (y + z) = inn x y + inn x z := by
  transfer; exact inner_add_right ..

private lemma minus (x y z : Ul (V d)) : inn x (y - z) = inn x y - inn x z := by
  transfer; exact inner_sub_right ..

private lemma scale (x : Ul (V d)) (a : R) (y : Ul (V d)) :
    inn x (a • y) = a * inn x y := by
  transfer; exact real_inner_smul_right ..

variable {m : Mass (Fin 4)} {T : Trail m d} {s : Layout m}
  {a b t : R} (g : T.Switch s a b)

/-- Reference speed. -/
@[ultra] def v (_g : T.Switch s a b) := T.W s a
/-- Departure distance. -/
@[ultra] def r (_g : T.Switch s a b) := un (T.X s a)
@[ultra] def span (t : R) := g.r + (t - a) * g.v

attribute [scoped utrop] v r span

include g

lemma size : 0 < g.r ∧ T.P ≼₀ g.r ∧ 0 < g.v ∧ 1 ≺⟦T.G⟧ g.v := by
  utrop [g.dep.groups.X_size, T.lower g.start.mem, g.start.pos, g.start.fast]

lemma end_BC : un (s.uedge B C (T.q b)) ≼₀ T.D / g.v² := by
  utrop <Short> [g.arr, g.size, g.steady g.right]

lemma start_BC : un (s.uedge B C (T.q a)) ≍₀ g.r := by
  rw [s.edgeBC]; utrop [g.size, g.dep.Y_small]

lemma length : g.r ≼₀ (b - a) * g.v := by
  obtain ⟨_, h, e⟩ := g.line g.right B C
  utrop [h, e, g.size, g.end_BC, g.start_BC, s.edge_le (T.v a) B C]

private lemma aim_error :
    un ((T.X s a + (b - a) • T.w s a) - (b - a) • (s.β • T.y s a)) ≺₀ (b - a) * g.v := by
  obtain ⟨e, h, err⟩ := g.line g.right B C
  -- BC ends short, so its endpoint by straight extrapolation is small
  -- compared with how far one can travel at departure speed.
  have rel : un (s.uedge B C (T.q a) + (b - a) • s.uedge B C (T.v a)) ≺₀ (b - a) * g.v := by
    utrop [err, h, g.end_BC, g.size, g.length]
  rw [s.edgeBC, s.edgeBC, smul_sub, sub_add_sub_comm, ← sub_sub, sub_right_comm] at rel
  utrop [g.length, g.size, rel, g.dep.Y_small]

private lemma push_w :
    0 < inn (T.X s a) (T.w s a) ∧ inn (T.X s a) (T.w s a) ≍₀ g.r * un (T.w s a) := by
  utrop [g.dep.radial, g.dep.rate, g.dep.groups.X_size]

/-- The traveler goes out fast in projection. -/
lemma push :
    0 < inn (T.X s a) (T.y s a) ∧ inn (T.X s a) (T.y s a) ≍₀ g.r * g.v := by
  -- X and w term can't cancel; in projection both contribute
  -- positively. Thus the y term must match.
  have p := sub_pos.mpr g.lt
  have reach : g.r + (b - a) * un (T.w s a) ≍₀ (b - a) * g.v := by
    utrop [g.length, s.W_split (T.v a), p, g.size, g.aim_error]
  have err : inn (T.X s a)
      ((T.X s a + (b - a) • T.w s a) - (b - a) • (s.β • T.y s a)) ≺₀ g.r * ((b - a) * g.v) := by
    utrop [g.aim_error, g.size]
  rw [minus, plus, inn_self, scale, scale, scale] at err
  utrop [g.push_w, p, reach, g.size, err]

lemma traveler (ht : t ∈ Icc a b) : un (T.y s t) ≍₀ g.v := by
  utrop [g.push, g.y_change ht, g.size, T.y_bound s a]

lemma envelope (ht : t ∈ Icc a b) (i j) :
    un (s.uedge i j (T.q t)) ≼₀ g.span t := by
  obtain ⟨_, h, err⟩ := g.line ht i j
  utrop [g.size, s.edge_le (T.v a) i j, s.uedge_bound i j (T.q a), T.R_asymp a,
    g.dep.groups.X_size, sub_nonneg.mpr ht.1, h, err]

/-- The edge opposite the traveler grows ballistically. -/
lemma AC (ht : t ∈ Icc a b) :
    un (s.uedge A C (T.q t)) ≍₀ g.span t := by
  have dt := sub_nonneg.mpr ht.1
  have vout : 0 < inn (T.X s a) (s.uedge A C (T.v a)) ∧
      inn (T.X s a) (s.uedge A C (T.v a)) ≍₀ g.r * g.v := by
    rw [s.edgeAC, plus, scale]
    utrop [g.push_w, g.push, T.w_bound s a]
  have init : 0 < inn (T.X s a) (s.uedge A C (T.q a)) ∧
      inn (T.X s a) (s.uedge A C (T.q a)) ≍₀ g.r² := by
    change 0 < inn (s.outer (T.q a)) _ ∧ inn (s.outer (T.q a)) _ ≍₀ _
    rw [s.edgeAC, plus, inn_self]
    utrop [g.dep.Y_small, g.size]
  obtain ⟨_, h, err⟩ := g.line ht A C
  have pr : inn (T.X s a)
      (s.uedge A C (T.q a) + (t - a) • s.uedge A C (T.v a)) ≍₀ g.r * g.span t := by
    rw [plus, scale]
    utrop [dt, vout, init, g.size]
  utrop [pr, dt, g.size, h, err, g.envelope ht A C]

/-- After the short departure edge has opened. -/
lemma opened (ht : t ∈ Icc a b) (run : T.D ≺₀ (t - a) * g.v³) :
    un (T.Y s t) ≍₀ (t - a) * g.v ∧ 0 < inn (T.Y s t) (T.y s t) := by
  have err : un (T.Y s t - (t - a) • T.y s t) ≺₀ (t - a) * g.v := by
    obtain ⟨_, h, e⟩ := g.line ht A B
    vtrop [g.dep.short, g.y_change ht, e, h, run, g.size] via [(t - a) • (T.y s t - T.y s a)]
  have ip : inn (T.y s t) (T.Y s t - (t - a) • T.y s t) ≺₀ (t - a) * g.v² := by
    trop [err, g.traveler ht]
  rw [minus, scale, inn_self, inn_comm] at ip
  trop [sub_nonneg.mpr ht.1, ip, err, g.traveler ht]

/-- The first part: Y still small compared to departure distance. -/
structure Early (t : R) : Prop where
  start : a ≤ t
  size : (t - a) * g.v ≺₀ g.r

namespace Early

variable {g}

lemma mem (h : g.Early t) : t ∈ Icc a b := by
  refine ⟨h.start, ?_⟩
  by_contra! l
  trop [g.length, h.size, sub_pos.mpr g.lt, sub_le_sub_right l.le a]

lemma mono (h : g.Early t) {u} (hu : u ∈ Icc a t) : g.Early u :=
  ⟨hu.1, by trop [sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 a, h.size]⟩

lemma small (h : g.Early t) : un (T.Y s t) ≺₀ g.r := by
  obtain ⟨_, he, e⟩ := g.line h.mem A B
  utrop [he, e, g.traveler g.left, h.size, g.size, g.dep.Y_small]

/-- X moves by a small fraction. -/
lemma drift (h : g.Early t) : un (T.X s t - T.X s a) ≺₀ g.r := by
  obtain ⟨u, hu, m⟩ := plain (T.X s) a t
  have ui := uIcc_subset_Icc g.left h.mem hu
  utrop [m (T.deriv_X s (g.sub ui)), T.w_bound s u, g.steady ui, h.size]

lemma outer (h : g.Early t) : un (T.X s t) ≍₀ g.r := by utrop [h.drift]

lemma AC (h : g.Early t) : un (s.uedge A C (T.q t)) ≍₀ g.r := by
  rw [s.edgeAC]; utrop [h.outer, h.small]

lemma BC (h : g.Early t) : un (s.uedge B C (T.q t)) ≍₀ g.r := by
  rw [s.edgeBC]; utrop [h.outer, h.small]

lemma split (h : g.Early t) : T.Split s.sib t :=
  (g.near h.mem).split (by trop [h.small, h.outer, T.X_bound s t])

lemma radius (h : g.Early t) : T.R t ≍₀ g.r := by trop [h.split.X_size, h.outer]

lemma w (h : g.Early t) : un (T.w s t - T.w s a) ≼₀ 1 / (g.r * g.v) := by
  obtain ⟨u, hu, m⟩ := plain (T.w s) a t
  rw [uIcc_of_le h.start] at hu
  have eu := h.mono hu
  trop [m (T.deriv_w s (g.sub eu.mem)), eu.split.outer, eu.radius, h.size, g.size]

end Early

/-! ### Return of BC

We need a bit more work for the edge across which the traveler is
returning. The same sublinear bound X2 will suffice. -/

omit g in
private lemma component (f : R → R) {r : R} (ht : t ∈ Icc a b)
    (c : ∀ u ∈ Icc a b, UContinuousAt f u)
    (fa : f a ≤ r) (fb : f b ≤ r) (ft : r ≤ f t) :
    ∃ x ∈ Icc a t, ∃ y ∈ Icc t b, f x = r ∧ f y = r ∧ ∀ u ∈ Icc x y, r ≤ f u := by
  obtain ⟨x, hx, fx, left⟩ := ulast ht.1 (fun _ _ => .const _)
    (fun u hu => c u (Icc_subset_Icc_right ht.2 hu)) fa ft
  obtain ⟨y, hy, fy, right⟩ := ufirst ht.2 (fun _ _ => .const _)
    (fun u hu => c u (Icc_subset_Icc_left ht.1 hu)) ft fb
  refine ⟨x, hx, y, hy, fx.symm, fy.symm, fun u hu => ?_⟩
  rcases le_total u t with l | l
  · rcases hu.1.eq_or_lt with e | h
    · exact e ▸ fx.le
    exact (left u ⟨h, l⟩).le
  · rcases hu.2.eq_or_lt with e | h
    · exact e ▸ fy.le
    exact (right u ⟨l, h⟩).le

lemma return_margin (ht : t ∈ Icc a b) {r} (rp : 0 < r) (high : g.r ≺₀ r)
    (far : r ≺₀ un (s.uedge B C (T.q t))) :
    s.Margin r (T.q t) (· ≤ ·) := by
  have total := g.envelope ht B C
  refine ⟨by utrop [g.binary ht, high, rp, g.size], fun i j ne =>
    Layout.edges (P := fun i j => r ≤ un (s.uedge i j (T.q t)))
      (fun i j h => by rwa [s.uedge_swap _ i j, un_neg]) ?_ ?_ (by trop [far]) ne⟩
  · have run : T.D ≺₀ (t - a) * g.v³ := by utrop [total, high, far, g.size]
    utrop [(g.opened ht run).1, total, high, far]
  · trop [g.AC ht, total, far]

/-- Return bound X2. -/
lemma BC (ht : t ∈ Icc a b) :
    (un (s.uedge B C (T.q t)))³ ≼₀ g.r³ + (t - a)² := by
  let f u := un (s.uedge B C (T.q u))
  have dt := sub_nonneg.mpr ht.1
  by_contra! bad
  -- If it grows faster, look at an interval on which it was already big
  -- and now got much bigger before dropping back. The velocity variation
  -- estimate is too good for this to happen.
  let r := sqrt ((g.r + (t - a)² / (f t)²) * f t)
  let ρ := sqrt (r * f t)
  have hi : 0 < r ∧ g.r ≺₀ r ∧ r ≺₀ ρ ∧ ρ ≺₀ f t := by utrop [bad, g.size]
  obtain ⟨x, hx, y, hy, fx, fy, along⟩ := component f (r := ρ) ht
    (fun u hu => ((T.deriv_q (g.sub hu)).uedge s B C).continuous.un)
    (by utrop [g.start_BC, hi]) (by utrop [hi, g.size, g.end_BC]) (by utrop [hi])
  have mid : t ∈ Icc x y := ⟨hx.2, hy.1⟩
  have lx : x ∈ Icc x y := left_mem_Icc.mpr (hx.2.trans hy.1)
  have sub := Icc_subset_Icc hx.1 hy.2
  have gaps u (hu : u ∈ Icc x y) : s.Margin r (T.q u) (· ≤ ·) :=
    g.return_margin (sub hu) hi.1 hi.2.1 (by utrop [along u hu, hi])
  have tiny : (t - x) / sqrt r ≺₀ f t := by
    utrop [sub_nonneg.mpr hx.2, sub_le_sub_left hx.1 t, dt, bad, g.size]
  suffices f t ≺₀ f t by trop [this]
  refine interpolate B C (sub.trans g.sub) mid (by utrop [fx, hi]) (by utrop [fy, hi]) ?_
  intro u hu
  have var := edge_variation (r := r) (g.sub (sub lx)) (g.sub (sub hu)) (by utrop [hi])
    (fun v hv => gaps v (uIcc_subset_Icc lx hu hv)) B C
  trop [tiny, var]

end Trail.Switch

/-!
## Two angular restrictions

Paper I X.3. Control angular momentum for AB from departure
and for BC from arrival, integrating the torques (for the whole
edge including binary spin). Deduce the mixed aim bound at the
middle, also targeting from earlier in the flight.
-/

lemma wedge_sub (x y z : Ul (V d)) : uwedge x (y - z) = uwedge x y - uwedge x z := by
  transfer; vector

private lemma wedge_shift (x y z : Ul (V d)) (a : R) :
    uwedge (x - a • y) z = uwedge x z - a • uwedge y z := by
  transfer; vector

lemma wedge_chain (x y z : Ul (V d)) :
    un y * un (uwedge x z) ≼₀ un (uwedge x y) * un z + un x * un (uwedge y z) := by
  rw [← sub_add_cancel (uwedge x z) ((inn x y / (un y)²) • uwedge y z), ← wedge_shift]
  trop [SB.proj_bound x y]

lemma wedge_sym (x y : Ul (V d)) : un (uwedge x y) = un (uwedge y x) := by
  rw [uwedge_swap, un_neg]

namespace Trail.Switch

variable {m : Mass (Fin 4)} {T : Trail m d} {s : Layout m} {a b t : R}
  (g : T.Switch s a b)

lemma correction (ht : t ∈ Icc a b) {i j} (ne : i ≠ j) :
    un (s.moment i j (T.z t) - uwedge (s.uedge i j (T.q t)) (s.uedge i j (T.v t))) ≼₀ 1 / g.v := by
  utrop [s.moment_sub ne (T.z t), (g.near ht).small_spin, g.steady ht]

lemma start_moment : un (s.moment A B (T.z a)) ≼₀ T.D / g.v := by
  utrop [g.correction g.left A_ne_B, g.dep.short, g.traveler g.left, g.size]

lemma end_moment : un (s.moment B C (T.z b)) ≼₀ T.D / g.v := by
  utrop [g.correction g.right (show B ≠ C from B_ne_out), g.end_BC,
    s.edge_le (T.v b) B C, g.steady g.right]

namespace Early
variable {g}

lemma torque (h : g.Early t) : un (s.torque A B (T.q t)) ≼₀ 1 / g.r := by
  obtain ⟨i, j, ih, aj, bj, e⟩ := (g.clear h.mem).torque_bound A_ne_B
  have : j = C := by
    cases j using cases3
    · exact absurd rfl aj
    · exact absurd rfl bj
    · rfl
  subst j
  have size : un (s.uedge i C (T.q t)) ≍₀ g.r :=
    ih.elim (fun e => e ▸ h.AC) (fun e => e ▸ h.BC)
  utrop [h.small, size, e]

lemma AB_spin (h : g.Early t) :
    un (uwedge (T.Y s t) (T.y s t)) ≼₀ T.D / g.v := by
  obtain ⟨u, hu, m⟩ := plain (fun t => s.moment A B (T.z t)) a t
  rw [uIcc_of_le h.start] at hu
  have k := h.mono hu
  utrop [m (s.deriv_moment _ (g.sub k.mem) A B), k.torque, h.size, g.size,
    g.start_moment, g.correction h.mem A_ne_B]

lemma outer_spin (h : g.Early t) :
    un (uwedge (T.X s t) (T.w s t)) ≼₀ 1 :=
  (g.near h.mem).angular (by trop [h.AB_spin, g.size])

end Early

/-- The middle: early, but Y already of the same order as departure distance
if we can ignore factors of D. -/
structure Middle (t : R) : Prop where
  start : a ≤ t
  range : t - a ≍₀ g.r / (T.D * g.v)

namespace Middle
variable {g}

lemma early (h : g.Middle t) : g.Early t :=
  ⟨h.start, by trop [h.range, g.size]⟩

lemma Y_size (h : g.Middle t) : un (T.Y s t) ≍₀ g.r / T.D := by
  trop [h.range, g.size, (g.opened h.early.mem (by trop [h.range, g.size])).1]

lemma torque (h : g.Middle t) {u} (hu : u ∈ Icc t b) :
    un (s.torque B C (T.q u)) ≼₀
      un (s.uedge B C (T.q u)) / ((u - a) * g.v)² := by
  have ui : u ∈ Icc a b := ⟨h.start.trans hu.1, hu.2⟩
  obtain ⟨i, j, ih, bj, cj, e⟩ :=
    (g.clear ui).torque_bound (show B ≠ C from B_ne_out)
  have : j = A := by
    cases j using cases3
    · rfl
    · exact absurd rfl bj
    · exact absurd rfl cj
  subst j
  rw [s.uedge_swap _ A i, un_neg] at e
  have dt := sub_nonneg.mpr h.start
  have du := sub_le_sub_right hu.1 a
  have run : T.D ≺₀ (u - a) * g.v³ := by trop [h.range, dt, du, g.size]
  rcases ih with rfl | rfl
  · utrop [e, (g.opened ui run).1]
  · utrop [e, g.AC ui, g.size, dt, du, run]

lemma BC_spin (h : g.Middle t) :
    un (uwedge (s.uedge B C (T.q t)) (s.uedge B C (T.v t))) ≼₀ T.D / g.v := by
  obtain ⟨u, hu, m⟩ := decay (fun u => s.moment B C (T.z u))
    (fun u => sqrt (sqrt (u - a))) t b
  rw [uIcc_of_le h.early.mem.2] at hu
  have ui : u ∈ Icc a b := ⟨h.start.trans hu.1, hu.2⟩
  have dt := sub_nonneg.mpr h.start
  have du := sub_le_sub_right hu.1 a
  have p : 0 < u - a := by trop [h.range, dt, du, g.size]
  specialize m (s.deriv_moment _ (g.sub ui) B C)
    (((UDeriv.id.sub_const a).sqrt p.ne').sqrt (by trop [p])) (by trop [p])
  have small : un (s.moment B C (T.z t)) ≼₀ T.D / g.v := by
    trop [m, h.torque hu, g.BC ui, dt, du, sub_le_sub_right hu.2 a,
      h.range, g.size, g.end_moment]
  trop [small, g.correction h.early.mem (show B ≠ C from B_ne_out)]

private lemma expand (X Y w y : Ul (V d)) (β : R) :
    uwedge (X - β • Y) (w - β • y) =
      uwedge X w - β • (uwedge X y + uwedge Y w) + β² • uwedge Y y := by
  transfer; vector

lemma mixed (h : g.Middle t) :
    un (uwedge (T.X s t) (T.y s t) + uwedge (T.Y s t) (T.w s t)) ≼₀ 1 := by
  have e := h.BC_spin
  rw [s.edgeBC, s.edgeBC, expand] at e
  utrop [e, g.size, h.early.AB_spin, h.early.outer_spin]

/-- The second restriction at middle, in addition to `AB_spin`. -/
lemma aim (h : g.Middle t) :
    un (uwedge (T.X s t) (T.y s t)) ≼₀ 1 ∧
      un (uwedge (T.w s t) (T.y s t)) ≼₀ g.v / g.r := by
  -- Close using |Y| ≺ |X|: up to bounded errors, the mixed estimate would
  -- require |X ∧ y| ≲ |Y ∧ w|, but the chain inequalities give
  -- |Y ∧ w| ≲ |Y|/|X| * |X ∧ y|.
  have l := wedge_chain (T.y s t) (T.X s t) (T.w s t)
  rw [wedge_sym (T.y s t) (T.X s t)] at l
  utrop [h.mixed, l, wedge_chain (T.Y s t) (T.y s t) (T.w s t), g.size,
    wedge_sym (T.y s t) (T.w s t),
    h.early.AB_spin, h.early.outer_spin, h.early.small, h.early.outer,
    T.w_bound s t, g.steady h.early.mem, g.traveler h.early.mem]

private lemma wedge_sub_left (x y z : Ul (V d)) :
    uwedge (x - y) z = uwedge x z - uwedge y z := by
  transfer; vector

/-- Also aim from earlier X. -/
lemma target (h : g.Middle t) {l} (hl : l ∈ Icc a t) :
    un (uwedge (T.X s l) (T.y s t)) ≼₀ 1 := by
  obtain ⟨u, hu, m⟩ := plain (fun x => uwedge (T.X s x) (T.y s t)) l t
  rw [uIcc_of_le hl.2] at hu
  have eu := h.early.mono ⟨hl.1.trans hu.1, hu.2⟩
  have dw : un (T.w s u - T.w s t) ≼₀ 1 / (g.r * g.v) := by
    vtrop [eu.w, h.early.w]
  have tiny : un (uwedge (T.w s u - T.w s t) (T.y s t)) ≼₀ 1 / g.r := by
    trop [dw, g.traveler h.early.mem]
  rw [wedge_sub_left] at tiny
  specialize m ((T.deriv_X s (g.sub eu.mem)).uwedge (.const _))
  trop [m, tiny, h.aim, sub_nonneg.mpr hl.2, sub_le_sub_left hl.1 t,
    h.range, g.size]

end Middle
end Trail.Switch
end

/-!
## Checkpoint selection

Given a speed threshold schedule K(n), choose radius checkpoints
P(n) so that for almost every orbit, if anomalous then for all
sufficiently large n there is a high-speed tail starting at radius
P(n), with radial speed at least K(n).

Thus we start at a deterministic radius, rather than have to
sum over all radii. This will set up the gap charging strategy
in the four-body plane problem.
-/

section Funding

open Filter MeasureTheory Occupation

variable {d : ℕ} {m : Mass (Fin 4)}

section

lemma diagonal {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (s : ℕ → ℕ → Set X) (ms : ∀ n p, MeasurableSet (s n p)) (down : ∀ n, Antitone (s n)) :
    ∃ p : ℕ → ℕ, ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (∃ q, x ∉ s n q) → x ∉ s n (p n) := by
  obtain ⟨ε, pos, small⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  let b n p := s n p \ ⋂ q, s n q
  have step n : ∃ p, μ.toFinite (b n p) < ε n := by
    have anti : Antitone (b n) := fun _ _ le _ h => ⟨down n le h.1, h.2⟩
    have m p := (ms n p).diff (MeasurableSet.iInter (ms n))
    have lim := tendsto_measure_iInter_atTop (μ := μ.toFinite) (s := b n)
      (fun p => (m p).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
    have empty : ⋂ p, b n p = ∅ := eq_empty_of_forall_notMem fun x h =>
      (mem_iInter.mp h 0).2 (mem_iInter.mpr fun p => (mem_iInter.mp h p).1)
    rw [empty, measure_empty] at lim
    exact (lim.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr (pos n)))).exists
  choose p bound using step
  refine ⟨p, ?_⟩
  rw [← ae_toFinite]
  have ae := ae_eventually_notMem ((ENNReal.tsum_le_tsum (fun n => (bound n).le)).trans_lt small).ne
  exact ae.mono fun x hx => hx.mono fun n hn ⟨q, hq⟩ bad =>
    hn ⟨bad, fun h => hq (mem_iInter.mp h q)⟩

def Ready (m : Mass (Fin 4)) (z : Phase (Fin 4) d) (K P : ℝ) : Prop :=
  ∃ a ∈ (m.vf d).times z, m.radius ((m.vf d).flow a z).1 = P ∧
    ∀ t ∈ (m.vf d).times z, a ≤ t → K ≤ m.radSpeed ((m.vf d).flow t z)

lemma checkpoints (hm : m.Pos) (e : ℝ) (j : Biv d) (K : ℕ → ℝ) :
    ∃ P : ℕ → ℝ, Tendsto P atTop atTop ∧
      ∀ᵐ z ∂m.vol (.joint e j), m.Anomalous .future z →
        m.com z = 0 ∧ ∀ᶠ n in atTop, Ready m z (K n) (P n) := by
  let X := m.vf d
  let r t z := m.radius (X.flow t z).1
  let s t z := m.radSpeed (X.flow t z)
  -- Past high enough radius on an anomaly, the speed guarantee will kick in.
  -- Make this deterministic by diagonalizing over an open condition saying
  -- this has failed (in the sense that somewhere at or after some high-radius
  -- time we had low speed).
  let bad (n p : ℕ) := {z | ∃ t ∈ X.times z, 0 ≤ t ∧ (p : ℝ) < r t z ∧
    ∃ u ∈ X.times z, t ≤ u ∧ s u z < K n}
  have op n p : IsOpen (bad n p) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨t, ht, tp, big, u, hu, le, slow⟩
    have cr : ContinuousAt (r t) z :=
      m.continuous_radius.continuousAt.comp (X.continuousAt_flow_const ht).fst
    have cs : ContinuousAt (s u) z :=
      (hm.contDiffAt_radSpeed (n := 0) (m.flow_ordinary hu)).continuousAt.comp
        (X.continuousAt_flow_const hu)
    filter_upwards [(X.isOpen_source t).mem_nhds ht, cr.eventually (lt_mem_nhds big),
      (X.isOpen_source u).mem_nhds hu, cs.eventually (gt_mem_nhds slow)]
    exact fun y a b c d => ⟨t, a, tp, b, u, c, le, d⟩
  have down n : Antitone (bad n) := by
    rintro a b l z ⟨t, v, t0, h, k⟩
    exact ⟨t, v, t0, (Nat.cast_le.mpr l).trans_lt h, k⟩
  obtain ⟨p, ae⟩ := diagonal (m.vol (.joint e j)) bad
    (fun n k => (op n k).measurableSet) down
  let P (n : ℕ) := max (n : ℝ) ((p n : ℝ) + 1)
  have lb : Tendsto P atTop atTop := tendsto_atTop_mono (fun _ => le_max_left ..)
    tendsto_natCast_atTop_atTop
  refine ⟨P, lb, ?_⟩
  filter_upwards [ae, m.ae_mem_locus _] with z hz loc az
  refine ⟨m.com_of_mem_locus _ loc rfl, ?_⟩
  have sub {t} (ht : t ∈ X.times z) : Icc 0 t ⊆ X.times z :=
    (X.ordConnected_times z).out (X.zero_mem_times.mpr az.mem) ht
  have c {t} (ht : t ∈ X.times z) : ContinuousOn (fun t => r t z) (Icc 0 t) :=
    fun _ h => (hm.hasDerivAt_radius (sub ht h)).continuousAt.continuousWithinAt
  filter_upwards [hz, lb.eventually (eventually_ge_atTop (r 0 z))] with n hn lo
  have good : z ∉ bad n (p n) := by
    obtain ⟨a, ha, _, high⟩ := (X.eventually_endFilter_iff az.mem).mp
      ((az.tendsto_radSpeed hm).eventually (eventually_ge_atTop (K n)))
    obtain ⟨b, ub⟩ := (isCompact_Icc.image_of_continuousOn (c ha)).bddAbove
    obtain ⟨q, hq⟩ := exists_nat_gt b
    refine hn ⟨q, ?_⟩
    rintro ⟨t, _, t0, ht, u, hu, l, low⟩
    rcases le_total t a with h | h
    · exact (hq.trans ht).not_ge (ub ⟨t, ⟨t0, h⟩, rfl⟩)
    · exact low.not_ge (high u hu (h.trans l))
  obtain ⟨t, ht, tp, high⟩ := (X.eventually_endFilter_iff az.mem).mp
    ((az.tendsto_radius hm).eventually (eventually_ge_atTop (P n)))
  obtain ⟨a, ha, e⟩ := intermediate_value_Icc tp.le (c ht) ⟨lo, high t ht le_rfl⟩
  have big : (p n : ℝ) < P n := (lt_add_one _).trans_le (le_max_right ..)
  exact ⟨a, sub ht ha, e, fun u hu l => le_of_not_gt fun h =>
    good ⟨a, sub ht ha, ha.1, big.trans_le e.ge, u, hu, l, h⟩⟩

variable [World] {z : Phase (Fin 4) d}

lemma build_trail (hm : m.Pos) (az : m.Anomalous .future z) (center : m.com z = 0)
    {D P : R} (dp : 0 < D) (dh : 1 ≺₀ D) (ph : 1 ≺₀ P)
    (ready : std (Ready m z) (exp D) P) :
    ∃ T : Trail m d, Follows univ (std z) T.toUArc ∧ T.D = D ∧ T.P = P ∧ T.Boosts := by
  obtain ⟨a, ha, hP, fast⟩ :
      ∃ a ∈ m.utimes (std z), m.uR (m.uflow a (std z)).fst = P ∧
        ∀ t ∈ m.utimes (std z), a ≤ t → exp D ≤ m.uRS (m.uflow t (std z)) := by
    transfer [ready]; exact id
  have later (r : R) (t) (ht : t ∈ m.utimes (std z)) :
      ∃ u ∈ m.utimes (std z), t ≤ u ∧
      ∀ x ∈ m.utimes (std z), u ≤ x → r ≤ m.uRS (m.uflow x (std z)) := by
    transfer [ht]
    rename_i i
    intro ht
    obtain ⟨u, hu, _, h⟩ := ((m.vf d).eventually_endFilter_iff az.mem).mp
      ((az.tendsto_radSpeed hm).eventually (eventually_ge_atTop (r.rep i)))
    rcases le_total (t.rep i) u with l | l
    · exact ⟨u, hu, l, h⟩
    · exact ⟨_, ht, le_rfl, fun x hx k => h x hx (l.trans k)⟩
  let threshold t := D * (1 + un (m.uflow t (std z)).snd)
  obtain ⟨u, hu, au, high⟩ := later (threshold a) a ha
  obtain ⟨b, hb, ub, last⟩ := later (threshold u) u hu
  let X := UArc.ofFlow hm (std z) (au.trans ub) ha hb
  have val (t : R) : X.z t = m.uflow t (std z) := UArc.ofFlow_z ..
  have times t (ht : t ∈ X.I) : t ∈ m.utimes (std z) := Mass.Icc_utimes ha hb ht
  have base : X.R X.lo = P := by rw [UArc.R, UArc.q, val]; exact hP
  have ce : X.Centered := UArc.ofFlow_centered _ _ _ _ (by transfer; exact center)
  have en : X.energy = std (m.H z) := by
    change m.uH (std z) = _
    transfer; rfl
  have ar t : un (m.uJ (X.z t)) ≼₀ 1 := by
    have h : m.uJ (X.z t) = std (m.J z) := by
      rw [val]
      transfer; exact m.J_flow ..
    rw [h, un_std]
    trop
  let T : Trail m d := {
    toUArc := X
    D := D
    G := fog D
    slack := ⟨dp, dh, (Gauge.Scale.height_unit dp dh).1⟩
    centered := ce
    bounded := by rw [en]; trop
    angular := fun _ _ => ar _
    large := by rw [base]; exact ph
    fast := fun t ht => by
      rw [val]
      have pos : 0 < exp D := by transfer; exact Real.exp_pos _
      trop [pos, fast t (times t ht) ht.1, exp_large dp dh]
  }
  have boost {x y} (h : threshold x ≤ m.uRS (m.uflow y (std z))) :
      un (T.v x) ≺₀ T.speed y := by
    change un (X.z x).snd ≺₀ m.uRS (X.z y)
    rw [val, val]; utrop [h, dp, dh]
  exact ⟨T, fun t ht => ⟨by transfer; trivial, times t ht, val t⟩, rfl, base,
    u, ⟨au, ub⟩, fun x hx => boost (high x (Mass.Icc_utimes hu hb hx) hx.1),
    boost (last b hb le_rfl)⟩

end

/-!
## Probes on the trail

Collect the measure-theoretic inputs to the four-body argument.
We get to specify a few open target tests, each taking two bin
parameters, and optionally going into new units specified by one
of the bins.

We want a.e. seed on the centered joint to satisfy: if anomalous then
there is a trail with sampling available for these tests — any target
containing a corresponding sample must be rich.
We pick a radial speed threshold K = exp D; we'll then have a coarse
gauge that can absorb powers of D but still sees the speeds as huge.
-/

variable {κ : Type}

@[expose] public section

abbrev Space (d : ℕ) := Phase (Fin 4) d × ℝ

/-- Test taking D, P and two bins. -/
abbrev Test (κ : Type) (d : ℕ) := κ → ℝ → ℝ → ℝ → ℝ → Probe (Space d)

variable [World] {T : Trail m d} {s : Layout m} {a b : R}

@[ultra] def tax (D v u : R) := (sqrt D)⁻¹ * ((sqrt v)⁻¹ * (sqrt u)⁻¹)

/-- At any pair of desired scales we can find close bins v, u, and
observe the switch at a prescribed early order of elapsed time,
at a paid point (for the probes corresponding to those bins).
Here t is physical, l is a dummy coordinate sized according to the
scaled time unit. -/
def Fund (g : T.Switch s a b) (scale : R → R) (X : Test κ d) : Prop :=
  ∀ x y : R, 1 ≤ x → 1 ≤ y → ∀ δ : R, 0 < δ → δ * g.v ≺₀ g.r →
  ∃ v u t l, (v ≤ x ∧ x ≤ 4 * v) ∧ (u ≤ y ∧ y ≤ 4 * u) ∧ g.Early t ∧ t - a ≍₀ δ ∧
    (scale v)³ * δ * l ≼₀ 1 ∧ ∀ k,
      Paid m (tax T.D v u * (scale v) ^ jointExp 4 d) (std (X k) T.D T.P v u)
        (usim (scale v) (T.z t)) l

end

namespace Schedule

def D (n : ℕ) : ℝ := ((2 : ℝ) ^ n)²

lemma Dpos (n) : 0 < D n := by unfold D; positivity

abbrev Index := ℕ × ℕ × ℕ

def unit (n) := (Real.sqrt (D n))⁻¹

def price (i : Index) : ℝ := unit i.1 * (unit i.2.1 * unit i.2.2)

lemma prices : Summable price := by
  have h : Summable unit := (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹)
    (by norm_num) (by norm_num)).congr fun n => by
      unfold unit D
      rw [Real.sqrt_sq (by positivity), inv_pow]
  have p : ∀ n, 0 ≤ unit n := fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have t := h.mul_of_nonneg h p p
  have all := h.mul_of_nonneg t p (fun i => mul_nonneg (p i.1) (p i.2))
  exact all

lemma price_pos (i) : 0 < price i := by unfold price unit D; positivity

lemma bin [World] {x : R} (h : 1 ≤ x) :
    ∃ n : Ul ℕ, std D n ≤ x ∧ x ≤ 4 * std D n := by
  transfer [h]
  intro h
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near h (y := 2 ^ 2) (by norm_num)
  refine ⟨n, ?_, ?_⟩
  · rw [D, pow_right_comm]; exact lo
  rw [D, pow_right_comm (2 : ℝ) n 2]
  exact hi.le.trans_eq (by rw [pow_succ']; norm_num)

/-- Applying genericity to summably priced probes. We index by n (choosing
D, K and P together) and two dyadic (base 4) scale indices. -/
lemma ae_fund [World] (hm : m.Pos) (ht : m.total = 1)
    (e : ℝ) (j : Biv d) (P : ℕ → ℝ) [Finite κ]
    (scale : ℝ → ℝ) (pos : ∀ v, 0 < v → 0 < scale v) (X : Test κ d) :
    ∀ᵐ z ∂m.vol (.joint e j), m.Anomalous .future z →
      ∀ {T : Trail m d}, Follows univ (std z) T.toUArc →
        ∀ n : Ul ℕ, T.D = std D n → T.P = std P n →
          ∀ {s a b} (g : T.Switch s a b), Fund g (std scale) X := by
  let W (i : Index) := scale (D i.2.1)
  let probes (i : Index) k := X k (D i.1) (P i.1) (D i.2.1) (D i.2.2)
  have wp i : 0 < W i := pos _ (Dpos _)
  filter_upwards [ae_solvent hm e j wp price_pos prices probes (fun i => D i.1)]
    with z hz az T follow n hd hp s a b g x y xp yp δ dp small
  obtain ⟨K, generic⟩ := hz az
  obtain ⟨i, vx⟩ := bin xp
  obtain ⟨j, uy⟩ := bin yp
  let v := std D i
  let u := std D j
  have solvent : USolvent m univ (std scale v) (tax T.D v u)
      (fun k => std (X k) T.D T.P v u) (std z) := by
    have high : std K ≤ T.D := by trop
    rw [hd] at high
    rw [hd, hp]
    unfold v u
    transfer [high]
    rename_i k
    exact fun h => ⟨_, fun _ => rfl, generic (n.rep k, i.rep k, j.rep k) h⟩
  have wpos : 0 < std scale v := by unfold v; transfer; exact pos _ (Dpos _)
  have fee : 0 < tax T.D v u := by utrop <tax> [vx, xp, uy, yp]
  have hit t (h : t ∈ Icc (a + δ) (a + δ + δ)) : g.Early t ∧ t - a ≍₀ δ := by
    rw [add_assoc] at h
    have e : t - a ≍₀ δ := by
      trop [le_sub_iff_add_le'.mpr h.1, sub_le_iff_le_add'.mpr h.2, dp]
    exact ⟨⟨(le_add_of_nonneg_right dp.le).trans h.1, by trop [e, small]⟩, e⟩
  obtain ⟨t, h, l, tiny, paid⟩ := solvent.sample hm ht wpos fee follow
    (lt_add_of_pos_right _ dp) (fun t h => g.sub (hit t h).1.mem)
  rw [add_sub_cancel_left] at tiny
  rw [Fintype.card_fin] at paid
  exact ⟨v, u, t, l, vx, uy, (hit t h).1, (hit t h).2, tiny, fun k => (paid k).1⟩

variable [World]

/-- Almost sure input to both target arguments: X in first-bin speed
units, Y in physical units. -/
theorem ae (hm : m.Pos) (ht : m.total = 1)
    (e : ℝ) (j : Biv d)
    {κ κ' : Type} [Finite κ] [Finite κ'] (X : Test κ d) (Y : Test κ' d) :
    ∀ᵐ z ∂m.vol (.joint e j), m.Anomalous .future z →
      ∃ (T : Trail m d) (s : Layout m) (a b : R) (g : T.Switch s a b),
        Fund g id X ∧ Fund g (fun _ => 1) Y := by
  obtain ⟨P, pl, hz⟩ := checkpoints hm e j (fun n => Real.exp (D n))
  filter_upwards [hz, ae_fund hm ht e j P id (fun _ => id) X,
    ae_fund hm ht e j P (fun _ => 1) (fun _ _ => zero_lt_one) Y] with z cp fx fy az
  obtain ⟨center, cp⟩ := cp az
  -- Take the checkpoint at an unlimited index.
  obtain ⟨r, rp, rh⟩ := exists_unlimited
  obtain ⟨n, ph', dh', ready⟩ : ∃ n : Ul ℕ, r ≤ std P n ∧ r ≤ std D n ∧
      std (Ready m z) (exp (std D n)) (std P n) := by
    transfer
    rename_i i
    have dl : Tendsto D atTop atTop :=
      (tendsto_pow_atTop (n := 2) (by decide)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    exact ((pl.eventually (eventually_ge_atTop _)).and
      ((dl.eventually (eventually_ge_atTop _)).and cp)).exists
  have ph : 1 ≺₀ std P n := by trop [ph', rh, rp]
  have dh : 1 ≺₀ std D n := by trop [dh', rh, rp]
  have dp := rp.trans_le dh'
  obtain ⟨T, follow, hd, hp, boosts⟩ := build_trail hm az center dp dh ph ready
  obtain ⟨s, a, b, g⟩ := boosts.find
  rw [show (std (@id ℝ)).app = id by funext; transfer; rfl] at fx
  rw [show (std (fun _ : ℝ => (1 : ℝ))).app = fun _ => 1 by funext; transfer; rfl] at fy
  exact ⟨T, s, a, b, g, fx az follow n hd hp g, fy az follow n hd hp g⟩

end Schedule
end Funding

/-!
## Counting at the middle

Paper I X.4. Apply the cut lemma (SB) at a middle time, in
switch-speed units. The reduced packet at the cut has low entropy
due to two angular restrictions. This resolves

* plane when the departure size is not too much bigger than P;
* space always.
-/

open scoped FastEntropy in
/-- Elementary price: restrict radius and transverse size. -/
public lemma axial_code [World] {G : Gauge R} {d : ℕ} {x : Ul (V d)} {r w : R}
    {α : Type} {S : Set α} {p : α → Ul (V d)}
    (hx : 0 < un x)
    (h : ∀ i ∈ S, un (p i) ≼⟦G⟧ r ∧ un (uwedge x (p i)) ≼⟦G⟧ w) :
    Code G S p (fun _ => r * (w / un x) ^ (d - 1)) :=
  Code.wedge (un_pos_iff.mp hx)
    (fun i hi j hj => by trop [h i hi, h j hj])
    (fun i hi j hj => by rw [wedge_sub]; trop [h i hi, h j hj])

namespace CenterCut

open Site

variable {m : Mass (Fin 4)} {d : ℕ}

abbrev Tag (m : Mass (Fin 4)) := Layout m × Site Unit × Site Unit

def probe (D L v : ℝ) : Probe (Packet Unit d) where
  hit _ := {x |
    L / D < ‖x.1 ()‖ ∧
    ‖x.1 ()‖ < D * L ∧
    ‖wedge (x.1 ()) (x.2.1 ())‖ < D * v ∧
    ‖wedge (x.1 ()) x.2.2‖ < D * v}
  mono := monotone_const
  isOpen _ := by
    simp only [ofPred_and]
    repeat' apply IsOpen.inter
    all_goals apply isOpen_lt <;> fun_prop

def test (m : Mass (Fin 4)) (d : ℕ) : Test (Tag m) d := fun tag D P v u =>
  tag.1.gate tag.2.1 tag.2.2 (probe D (P * u * v²) v)

variable [World]

lemma mem {D L v h : R} {x : Ul (Packet Unit d)} :
    x ∈ Probe.uhit (std probe D L v) h ↔
      L / D < un (x.fst.at ()) ∧
      un (x.fst.at ()) < D * L ∧
      un (uwedge (x.fst.at ()) (x.snd.fst.at ())) < D * v ∧
      un (uwedge (x.fst.at ()) x.snd.snd) < D * v := by
  transfer; rfl

lemma pos_bound (s : Layout m) {q : Ul (Config (Fin 4) d)}
    (c : m.uc Finset.univ q = 0) (i) :
    un (s.upos i q) ≼₀ s.W q := by
  have e : s.upos C q = std (m.weight s.sib / (m.weight s.sib + s.wt C)) • s.outer q := by
    transfer [c]
    rename_i w
    intro c
    have h := s.hm.center_sub_center_union s.disjC (q.rep w)
    rw [s.unionC, c, sub_zero] at h
    exact h
  utrop <Sites.uedge> [congrArg un e, s.X_bound q, s.edge_le q C i]

lemma scale (s : Layout m) (c : R) (q : Ul (Config (Fin 4) d)) :
    s.outer (c • q) = c • s.outer q ∧ s.ux (c • q) = c • s.ux q := by
  transfer
  rename_i i
  refine ⟨?_, map_smul (s.x) _ _⟩
  exact congrFun (map_smul s.X (c.rep i) (q.rep i)) ()

lemma edge (s : Layout m) (c : R) (q : Ul (Config (Fin 4) d)) (i j) :
    s.uedge i j (c • q) = c • s.uedge i j q := by
  transfer; exact map_smul (s.edge i j) _ _

lemma spin (x y : Ul (V d)) (a b : R) :
    uwedge (a • x) (b • y) = a • b • uwedge x y := by
  transfer; vector

lemma inner₁ (x y : Ul (V d)) (a b : R) :
    inn (a • x) (b • y) = a * (b * inn x y) := by
  transfer; rw [real_inner_smul_left, real_inner_smul_right]

variable {T : Trail m d} {G : Gauge R} {s : Layout m} {a b : R} {g : T.Switch s a b}
open scoped Trail.Switch

/-- At middle we have a cut in switch-speed units, satisfying both angular target
constraints (`probe`). L is an estimate of the departure size in those units. -/
lemma cut {v t L : R}
    (hv : 0 < v ∧ v ≍₀ g.v)
    (hl : 0 < L ∧ L ≍₀ g.r * v²)
    (mid : g.Middle t) :
    let z := usim v (T.z t)
    s.Cut T.G z.fst z.snd ∧
      s.uclock z.fst z.snd ≍₀ g.r * v² / T.D ∧
      s.upacket z.fst z.snd ∈ Probe.uhit (std probe T.D L v) 0 := by
  simp only [usim_fst, usim_snd]
  let q := v² • T.q t
  let p := v⁻¹ • T.v t
  change s.Cut T.G q p ∧ s.uclock q p ≍₀ _ ∧ s.upacket q p ∈ _
  have size := g.size
  have time := mid.early.mem
  -- Relative velocity is order one. We work at order up to constants
  -- until checking conditions of Cut which use the coarser gauge.
  have pe := edge s v⁻¹ (T.v t)
  have qe := edge s (v²) (T.q t)
  have y : s.uY p = v⁻¹ • T.y s t := pe _ _
  have Y : s.uY q = v² • T.Y s t := qe _ _
  have X : s.outer q = v² • T.X s t := (scale ..).1
  have w : s.outer p = v⁻¹ • T.w s t := (scale ..).1
  have speed : un (s.uY p) ≍₀ 1 := by rw [y]; trop [g.traveler time, hv]
  have gap : un (s.uY q) ≍₀ g.r * v² / T.D := by rw [Y]; trop [mid.Y_size]
  -- AB angular bound means small (order D) impact parameter,
  -- so projection onto the velocity gives a good clock.
  have align : un (s.uY q - s.uclock q p • s.uY p) ≼₀ T.D := by
    have low : un (uwedge (s.uY q) (s.uY p)) ≼₀ T.D := by
      rw [Y, y, spin]; trop [mid.early.AB_spin, hv]
    unfold Sites.uclock
    trop [low, speed, SB.proj_bound (s.uY q) (s.uY p)]
  have clock : s.uclock q p ≍₀ g.r * v² / T.D := by trop [speed, gap, align, size, hv]
  have pos : 0 < s.uclock q p := by
    have h := (g.opened time (by trop [mid.range, size])).2
    apply div_pos _ (by trop [speed])
    rw [Y, y, inner₁]
    trop [h, hv]
  -- Retroprojected X is an anchor.
  have rel : (s.uretro q p).at () = s.outer q - s.uclock q p • s.outer p := by
    transfer; rfl
  have retro : un ((s.uretro q p).at ()) ≍₀ g.r * v² := by
    rw [rel, X, w]
    utrop [mid.early.outer, clock, T.w_bound s t, g.steady time, size, hv]
  refine ⟨⟨pos, by trop [speed], by utrop [align], ?_, ?_, ?_, ?_⟩, clock, ?_⟩
  · rw [(scale ..).2]
    utrop [g.binary time, hv]
  · intro i
    have e : s.upos i p = v⁻¹ • s.upos i (T.v t) := by
      unfold p; transfer; exact map_smul (m.center _) _ _
    rw [e]
    utrop [pos_bound s (T.centered t (g.sub time)).2 i, g.steady time, hv]
  · intro i j ne
    refine Layout.edges (P := fun i j => 1 ≺⟦T.G⟧ un (s.uedge i j q))
      (fun i j h => by rwa [s.uedge_swap _ i j, un_neg]) ?_ ?_ ?_ ne
    · utrop [gap, size, hv]
    · rw [qe]; utrop [mid.early.AC, size, hv]
    · rw [qe]; utrop [mid.early.BC, size, hv]
  · refine ⟨A, C, nofun, ?_⟩
    have e (x : Ul (Config Unit d)) : Sites.uredge A C x = x.at () := by
      transfer; exact sub_zero _
    rw [e]
    utrop [clock, retro]
  · -- Main restrictions in these coordinates: small transverse
    -- speed about retroprojected X, for both velocities.
    rw [mem]
    simp only [Sites.upacket, fst_pair, snd_pair]
    refine ⟨by trop [retro, hl], by trop [retro, hl], ?_, ?_⟩
    · have e : (s.uX p).at () = s.outer p := s.uX_at p ()
      rw [e, rel, wedge_shift, uwedge_self, smul_zero, sub_zero, X, w, spin]
      trop [mid.early.outer_spin, hv]
    · rw [rel, wedge_shift, X, w, y, spin, spin]
      trop [mid.aim, clock, hv, size]

open scoped FastEntropy

lemma axis_cost
    {x : Ul (V d)} {L v : R} (pos : 0 < L) (width : un x ≍⟦G⟧ L)
    {α : Type} {S : Set α} {p : α → Ul (V d)}
    (bound : ∀ i ∈ S, un (p i) ≼⟦G⟧ 1 ∧ un (uwedge x (p i)) ≼⟦G⟧ v) :
    Code G S p (fun _ => (v / L) ^ (d - 1)) := by
  refine (axial_code (by trop [pos, width]) bound).mono fun _ _ => ?_
  rw [one_mul]
  exact Cloud.pow_mono (by trop [width]) _

lemma unit_code {α : Type} {S : Set α} {f : α → Ul (Config Unit d)}
    {r : α → R} (h : Code G S (fun i => (f i).at ()) r) :
    Code G S f r := by
  have e (x : Ul (Config Unit d)) :
      x.at () = std (LinearEquiv.funUnique Unit ℝ (V d) : (_ → _) → _) x := by
    transfer; rfl
  exact h.via (Change.linear _) (fun _ _ => e _)

lemma packet_cost
    {D L v h : R} (dsize : 0 < D ∧ D ≍⟦G⟧ 1) (pos : 0 < L)
    {j : Ul (Biv d)} {S : Set (Ul (Packet Unit d))}
    (pass : ∀ x ∈ S, s.Regular G j x ∧ x ∈ Probe.uhit (std probe D L v) h) :
    Cost G S (L ^ d * ((v / L) ^ (d - 1) * (v / L) ^ (d - 1))) := by
  have width x (hx : x ∈ S) : un (x.fst.at ()) ≍⟦G⟧ L := by
    trop [mem.mp (pass x hx).2, dsize, pos]
  have space : Code G S Ul.fst (fun _ => L ^ d) := by
    have hdim : Module.finrank ℝ (V d) = d := finrank_euclideanSpace_fin
    have c := Code.norm (fun x hx => (width x hx).1)
    rw [hdim] at c
    exact unit_code c
  apply Code.cost_id
  refine (space.prod (k := Ul.snd) (σ := fun _ => _ * _) ?_).congr (fun x _ => pair_fst_snd x)
  intro x hx
  let S' := {y | y ∈ S ∧ y.fst = x.fst}
  have exterior : Code G S' (fun y => y.snd.fst) (fun _ => (v / L) ^ (d - 1)) := by
    refine unit_code (axis_cost pos (width x hx) ?_)
    rintro y ⟨hy, eq⟩
    rw [← eq]
    trop [(pass y hy).1.vel, un_at_le y.snd.fst (), mem.mp (pass y hy).2, dsize]
  have traveler : Code G S' (fun y => y.snd.snd) (fun _ => (v / L) ^ (d - 1)) := by
    apply axis_cost pos (width x hx)
    rintro y ⟨hy, eq⟩
    rw [← eq]
    trop [(pass y hy).1.speed, mem.mp (pass y hy).2, dsize]
  exact (exterior.prod_of traveler).congr (fun y _ => pair_fst_snd y.snd)

/-- Paying at the middle. Use as bin variables speed and ratio
(departure size to checkpoint). -/
theorem obstruction (hd : d = 2 ∨ d = 3) (fund : Fund g id (test m d)) :
    d = 2 ∧ T.P ≺⟦T.G⟧ g.r := by
  have size := g.size
  obtain ⟨v, u, t, x, vx, uy, early, dt, tiny, paid⟩ :=
    fund g.v (max 1 (g.r / T.P)) (by trop [size]) (le_max_left ..)
      (g.r / (T.D * g.v)) (by trop [size]) (by trop [size])
  rw [id] at tiny paid
  have hv : 0 < v ∧ v ≍₀ g.v := by trop [size, vx]
  have hu : 0 < u ∧ u ≍₀ g.r / T.P := by trop [size, uy]
  let L := T.P * u * v²
  have hl : 0 < L ∧ L ≍₀ g.r * v² := by utrop [hu, hv, size]
  -- The scaled phase at this time is a cut in the packet target.
  obtain ⟨cut0, clock, hit⟩ := cut hv hl (show g.Middle t from ⟨early.start, dt⟩)
  let budget := tax T.D v u * v ^ (jointExp 4 d)
  have pass (i k) : Paid m budget
      (std (s.gate i k) (std probe T.D L v)) (usim v (T.z t)) x := by
    have eq : std (s.gate i k) (std probe T.D L v) =
        std (test m d (s, i, k)) T.D T.P v u := by unfold L; transfer; rfl
    rw [eq]
    exact paid _
  obtain ⟨_, _, C, low, passC⟩ :=
    cut0.pay hd pass (by rw [m.uH_usim, T.H_eq (g.sub early.mem)]; trop [T.bounded, hv, size])
      (by utrop [clock, tiny, hv]) (by trop) hit
  -- To fit the budget, need a long gap in the plane.
  have high := packet_cost (by trop) hl.1 passC C (by exact fun _ h => h)
  have bad : budget ≼⟦T.G⟧ L ^ d * ((v / L) ^ (d - 1) * (v / L) ^ (d - 1)) := low.trans high
  unfold budget tax at bad
  rcases hd with rfl | rfl
  · rw [show jointExp 4 2 = 4 from rfl, zpow_ofNat, show 2 - 1 = 1 from rfl] at bad
    exact ⟨rfl, by utrop [bad, hv, hu, size]⟩
  · rw [show jointExp 4 3 = 5 from rfl, zpow_ofNat, show 3 - 1 = 2 from rfl] at bad
    utrop [bad, hv, hu, size]

end CenterCut

open Filter MeasureTheory
variable {m : Mass (Fin 4)}

/-- The exclusion in space. -/
public theorem spatial (hm : m.Pos) (ht : m.total = 1) (e : ℝ) (j : Biv 3) :
    ∀ᵐ z ∂m.vol (.joint e j), ¬ m.Anomalous .future z := by
  let := World.standard
  filter_upwards [Schedule.ae hm ht e j (CenterCut.test m 3) (CenterCut.test m 3)]
    with z hz az
  obtain ⟨_, _, _, _, _, fund, -⟩ := hz az
  obtain ⟨h, -⟩ := CenterCut.obstruction (.inr rfl) fund
  contradiction

/-- In the plane we set up the second count:
a switch with long gap, paying at any prescribed early scale. -/
public theorem planar [World] (hm : m.Pos) (ht : m.total = 1) (e : ℝ) (j : Biv 2)
    {κ : Type} [Finite κ] (Y : Test κ 2) :
    ∀ᵐ z ∂m.vol (.joint e j), m.Anomalous .future z →
      ∃ (T : Trail m 2) (s : Layout m) (a b : R) (g : T.Switch s a b),
        T.P ≺⟦T.G⟧ g.r ∧ Fund g (fun _ => 1) Y := by
  filter_upwards [Schedule.ae hm ht e j (CenterCut.test m 2) Y] with z hz az
  obtain ⟨T, s, a, b, g, fund, fy⟩ := hz az
  exact ⟨T, s, a, b, g, (CenterCut.obstruction (.inl rfl) fund).2, fy⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Four
