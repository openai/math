module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HarpChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HarpODE
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Radial sheets and leg geometry

Single-family high packets for the geon-like ADS belt and
junction. See `LegTheory`. This file:

* regularized radial momentum and phase;
* the exact leg eikonal, including cross-chamber terms;
* radial wave splitting with a family-wide phase;
* the criterion `Concert.assemble`.

On each radial interior sheet the far-phase offset due to the
small change in charge/level across the sector may not be negligible,
but it is sufficiently slow at the interior scale to be absorbed
into the amplitude (`phase_gap`). This uses that the level window of
the solo packet has cost zero, not cost `w`.

Likewise for the pitch change: its size times even the full radial
momentum is cheap. We use a frame-change defect that handles this
adjustment together with any other (possibly much bigger) shift
to a nearby chamber. This implements placing each family leg in
the right chamber, as in janchor, without having to posit an invariant
choice of phase for the whole family of chambers.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

noncomputable section
@[expose] public section
open scoped ZoomCalc.ZRead KArith TensorRing.Gen

open ZoomCalc Set
open scoped ComplexConjugate

variable [Zoom]

open Radial

/-! ## Below the turn

Regularization floors the square of momentum (after factoring off
the charge) at the angular scale.
-/

namespace Floor

def door (w : ℝ) (b e : K) : K :=
  K.smoothTransition ((e - b) / mon w)

variable {w : ℝ} {b e : K}

theorem closed (h : e ≤ b) : door w b e = 0 :=
  K.smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ (mon_pos _)]; karith [h])

theorem entered (h : door w b e ≠ 0) : b < e := lt_of_not_ge fun t => h (closed t)

theorem full (h : b + mon w ≤ e) : door w b e = 1 :=
  K.smoothTransition.one_of_one_le ((le_div_iff₀ (mon_pos _)).mpr (by karith [h]))

def bed (w : ℝ) (e : K) :=
  door w (mon w) e * e + (1 - door w (mon w) e) * mon w

theorem sound (e) : mon w ≤ bed w e := by
  unfold bed
  rcases le_total e (mon w) with h|h
  · rw [closed h]; simp
  · have p : 0 ≤ door w (mon w) e := K.smoothTransition.nonneg _
    karith [p * h]

theorem pos (w e) : 0 < bed w e := (mon_pos w).trans_le (sound e)

theorem low (w e) : Low w (bed w e) :=
  (ExactPrice.mon w).low.of_abs_le (by
    rw [abs_of_pos (mon_pos _), abs_of_pos (pos ..)]; exact sound e)

theorem matches_at (h : 2 * mon w ≤ e) : bed w e = e := by
  unfold bed
  rw [full (by karith [h])]
  karith

theorem turn (p : Price w e) : Price w (bed w e) := by
  have : Price 0 (door w (mon w) e) := Price.smoothTransition _
  unfold bed
  zprice [p, this]

theorem gap (a : 0 ≤ e ∨ Price w e) : Price w (bed w e - e) := by
  by_cases h : 2 * mon w ≤ e
  · rw [matches_at h, sub_self]; exact .zero
  · have u : Price w e :=
      a.elim (fun t => (show Price w (2 * mon w) by zprice []).of_le t (not_le.mp h).le) id
    exact (turn u).sub u

variable {i : Trio} {x y : K} {N : ℝ}

def f (i : Trio) (w : ℝ) (x : K) := bed w (i.energy x)

theorem not_allowed (hx : ¬ i.Allowed w x) : f i w x = mon w := by
  have h : i.energy x < 0 := lt_of_not_ge fun a => hx (.inl a)
  rw [f, bed, closed (h.le.trans (mon_pos _).le)]
  simp

theorem also {z} (a : 0 ≤ e ∨ Price w e) (d : Price w (z - e)) : 0 ≤ z ∨ Price w z := by
  rcases le_total 0 z with h|h
  · exact .inl h
  right
  rcases a with a|a
  · exact d.of_abs_le (by rw [abs_of_nonpos h, abs_of_nonpos (by karith [h, a])]; karith [a])
  rw [← sub_add_cancel z e]; exact d.add a

theorem shift_energy (hw : 0 ≤ w) (px : Price 0 x) (h : Price w (y - x)) :
    Price w (i.energy y - i.energy x) := by
  have py : Price 0 y := by rw [← sub_add_cancel y x]; exact (h.mono hw).add px
  unfold Trio.energy energy
  rw [show ∀ c, (c - y ^ 2) - (c - x ^ 2) = -((y - x) * (y + x)) by intro; karith]
  zprice [h, py, px]

variable (hi : i.Large N) (hw : 0 ≤ w)
include hi hw

theorem position (h : i.Allowed w x) : Price 0 x := by
  rcases h with h|h
  · have := hi.top.price.of_le (sq_nonneg _) (sub_nonneg.mp h)
    zprice [this]
  · have := h.mono hw
    unfold Trio.energy energy at this
    zprice [this, hi.top]

theorem move_allowed (h : i.Allowed w x) (d : Price w (y - x)) : i.Allowed w y :=
  also h (shift_energy hw (position hi hw h) d)

theorem cheap (x) : Price 0 (f i w x) := by
  by_cases h : i.Allowed w x
  · unfold f
    rw [← sub_add_cancel (bed ..) (i.energy x)]
    exact ((gap h).mono hw).add (energy_cost hi (position hi hw h))
  · rw [not_allowed h]; exact (Price.mon w).mono hw

theorem shift (d : Price w (y - x)) : Price w (f i w y - f i w x) := by
  by_cases h : i.Allowed w x
  · exact ((gap (move_allowed hi hw h d)).sub_trans
      (shift_energy hw (position hi hw h) d)).sub_trans (gap h).sub_symm
  · have k : ¬i.Allowed w y := fun a => h (move_allowed hi hw a d.sub_symm)
    rw [not_allowed k, not_allowed h, sub_self]
    exact .zero

variable [ElemTheory]

theorem hol_door (b : K) (hb : 0 ≤ b) :
    ∀ x, Hol (fun z => door w b (i.energy z)) (disc w x) := by
  apply glide_iff.mpr
  intro γ h
  refine arc_if_live fun t ht ht' => ?_
  have p := hi.position (hb.trans_lt (entered ht'))
  have p0 := h.capture ht p hw zero_mem_delta
  have g : Glide w (fun s => i.energy (γ s)) :=
    .of (glide_iff.mp (fun _ => hol_energy) h) ((energy_disc hw p0).comp h.moves)
  unfold door
  simp only [div_eq_inv_mul]
  exact glide_iff.mp hol_smoothTransition
    ((g.sub (.const _)).times (ExactPrice.mon w).low.inv (by karith))

theorem hol_f (x) : Hol (f i w) (disc w x) :=
  let u := hol_door hi hw _ (mon_pos _).le x
  (u.mul hol_energy).add (((Hol.const _).sub u).mul (Hol.const _))

theorem hol_mom [ArcTheory] (x) : Hol (i.mom w) (disc w x) := by
  have l : Low w (f i w x) := low _ _
  obtain ⟨p, e⟩ := exists_exact l.ne_zero
  have le := e.low_iff.mp l
  refine (Hol.const _).mul ((hol_sqrt e.low).comp (hol_f hi hw x)
    ((hol_f hi hw x).mapsTo_disc (fun y hy => ?_)))
  rw [← sub_add_cancel (f i w y) (f i w x)]
  exact ((shift hi hw (mem_disc.mp hy).price).mono le).add e.price

end Floor

theorem price_sqrt_sub {p q : ℝ} {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (d : Price p (x - y)) (l : Low q y) :
    Price (p - q / 2) (x.sqrt - y.sqrt) := by
  have e : Low (q / 2) (x.sqrt + y.sqrt) :=
    (l.sqrt hy).of_abs_le (by rw [abs_of_nonneg (K.sqrt_nonneg _)]; exact
      (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _))
  have g : (x.sqrt - y.sqrt) * (x.sqrt + y.sqrt) = x - y := by karith [K.sq_sqrt hx, K.sq_sqrt hy]
  zprice [g, d, e]

variable {N w : ℝ} {i : Trio} {p : Plane}

theorem momentum [ArcTheory] [ElemTheory] [IntegrationTheory]
    (hi : i.Large N) (hw : 0 ≤ w) : i.Momentum w N := by
  let f := Floor.f i w
  have pos x : 0 ≤ f x := (Floor.pos ..).le
  have l : Lifts (i.mom w) := by
    unfold Trio.mom
    zread [show Lifts i.energy from Beam.lift_energy]
    exact (mon_pos _).ne'
  have r : Lifts (i.R w) :=
    liftsOn_boxZ (.const _) .id (l.comp (.snd .id) (mapsTo_univ _ _))
  have d x : HasDifZ (i.R w) x 1 (i.mom w x) :=
    hasDifZ_primitive l (subset_univ _) (.univ ..)
  refine ⟨⟨r, fun x => hol_of_deriv (r.mono (subset_univ _)) (l.mono (subset_univ _))
    (fun _ _ => d _) (Floor.hol_mom hi hw x)⟩, fun x => (d x).difZ, ?_, ?_, ?_,
    Floor.position hi hw, fun h _ => Floor.move_allowed hi hw h, ?_⟩
  · intro x
    exact (hi.charge.price.mul ((Floor.cheap hi hw x).sqrt)).mono (by karith)
  · intro x hx
    exact hi.charge.price.mul (Floor.turn hx).sqrt
  · intro x y hx
    change Price _ (i.q * (f y).sqrt - i.q * (f x).sqrt)
    rw [← mul_sub]
    exact (hi.charge.price.mul (price_sqrt_sub (pos _) (pos _) (Floor.shift hi hw hx)
      (Floor.low _ _))).mono (by karith)
  · intro x h
    change Price _ ((i.q * (f x).sqrt) ^ 2 - i.q ^ 2 * _)
    rw [mul_pow, K.sq_sqrt (pos _), ← mul_sub]
    exact ((hi.charge.price.pow 2).mul (Floor.gap h)).mono (by norm_num)

/-! ## Leg dynamics -/

theorem thread_glide [ArcTheory] {f γ : K → K} {r} (t : Thread w f)
    (h : Glide r γ) (e : w ≤ r) : Glide r (fun x => f (γ x)) :=
  (t.skim h e).send (by karith)

theorem nudge_glide [PlaneTheory] [ArcTheory]
    (hp : p.Valid w) {δ} (hd : Price 0 δ)
    {x s : K → K} (hx : Glide w x) (hs : Glide w s) :
    Glide w (fun t => (p.nudge δ (x t, s t)).1) :=
  hx.sub ((thread_glide (thread_d hp) hs le_rfl).times hd (by karith))

namespace Legs
variable [PlaneTheory] [ArcTheory]

private theorem uniform (hp : p.Valid w) (m : i.Momentum w N)
    {y} (a : Price 0 (i.y - y)) (t) :
    UniformZ w (i.leg p w y t) := by
  have k := hp.calculus
  constructor
  · unfold Trio.leg Plane.nudge
    zread [m.uniform.lifts, k.W_uniform.lifts, k.D_uniform.lifts, k.d.uniform.lifts, k.ψ_uniform.lifts]
    all_goals exact two_ne_zero
  · intro v
    rw [disc_prod]
    suffices h : Width2 w w (i.leg p w y t) from h v
    apply Width2.glide_iff.mpr
    intro x s hx hs
    have W := glide_iff.mp k.W_uniform.hol hs
    have D := glide_iff.mp k.D_uniform.hol hs
    have d := glide_iff.mp k.d.uniform.hol hs
    have ψ := glide_iff.mp k.ψ_uniform.hol hs
    have R := glide_iff.mp m.uniform.hol (nudge_glide hp a hx hs)
    unfold Trio.leg
    simp only [div_eq_mul_inv]
    exact .add (.sub (.add (.mul (.const _) W)
      (.mul (.mul (.const _) D) (hx.arc.sub (.mul (.mul (.const _) d) (.const _)))))
      (.mul (.const _) ψ)) (.mul (.const _) R)

private def vx (p : Plane) (i : Trio) (w : ℝ) (a t : K) (v : K × K) :=
  a * i.q * p.D v.2 + t * i.mom w (p.nudge a v).1

private def vs (p : Plane) (i : Trio) (w : ℝ) (a t : K) (v : K × K) :=
  let s := v.2
  let d := p.d s
  let D := p.D s
  let dd := difZ p.d s 1
  let dD := difZ p.D s 1;
  -(a ^ 2 * i.q / 2) * difZ p.W s 1 +
    a * i.q * (dD * (v.1 - a * d / 2) - D * (a * dd / 2)) -
    (i.h + 1 / 2) * difZ p.ψ s 1 - t * i.mom w (p.nudge a v).1 * (a * dd)

open Chart in
private theorem deriv (hp : p.Valid w) (m : i.Momentum w N) (y t v c) :
    difZ (i.leg p w y t) v c = c.1 * vx p i w (i.y - y) t v + c.2 * vs p i w (i.y - y) t v := by
  let a := i.y - y
  have x := (HasDifZ.id (x := v) (v := c)).fst
  have s := (HasDifZ.id (x := v) (v := c)).snd
  have k := hp.calculus
  have W := pre_mul (-(a ^ 2 * i.q / 2)) (through k.W_uniform s)
  have ψ := pre_mul (i.h + 1 / 2) (through k.ψ_uniform s)
  have d := pre_mul a (through k.d.uniform s)
  have D := (pre_mul (a * i.q) (through k.D_uniform s)).mul (x.sub (half d))
  have R := pre_mul t (through m.uniform (x.sub d))
  refine ((((W.add D).sub ψ).add R).difZ).trans ?_
  simp only [m.deriv, vx, vs, Plane.nudge, a]
  tensor_ring!

omit [ArcTheory] in
private theorem eikonal (hp : p.Valid w) (hi : i.Large N) (a t v) :
    let x := (p.nudge a v).1
    vx p i w a t v ^2 + p.rail i.q (a * i.q) v + 2 * i.q * p.ρ v.2 ^2 * vs p i w a t v =
    (t * i.mom w x) ^ 2 - i.q ^ 2 * i.energy x := by
  have k := hp.calculus
  have e : p.ξ v.2 = p.d v.2 * p.ρ v.2 :=
    (div_mul_cancel₀ _ (hp.ρ_pos v.2).ne').symm
  simp only [vx, vs, Plane.rail, Plane.nudge, Plane.E, k.d_dif, k.D_dif, k.W_dif, k.ψ_dif,
    e, Trio.energy, energy, div_eq_mul_inv, ← inv_pow]
  tensor_ring! [mul_inv_cancel₀ (hp.ρ_pos v.2).ne', mul_inv_cancel₀ hi.charge.ne_zero]

theorem laws (hp : p.Valid w) (hi : i.Large N) (m : i.Momentum w N)
    {y t} (a : Price 0 (i.y - y)) (ht : Price 0 t) :
    i.LegLaws p w N y t (i.leg p w y t) := by
  have k := hp.calculus
  have sv v : dS (i.leg p w y t) v = vs p i w (i.y - y) t v := by
    simp [dS, deriv hp m]
  have xv v : dX (i.leg p w y t) v = vx p i w (i.y - y) t v := by
    simp [dX, deriv hp m]
  refine ⟨uniform hp m a t, ?_, ?_, ?_, ?_, xv, ?_⟩
  · intro v h
    simp only [sv, vs]
    zprice [a, ht, h, hi.charge, hi.level, hi.large,
      (thread_d hp).price v.2, (thread_D hp).price v.2,
      (thread_d hp).dif v.2, (thread_D hp).dif v.2,
      price_W' hp v.2, price_ψ' hp v.2, m.price (p.nudge (i.y - y) v).1]
  · intro v
    rw [xv, vx]
    zprice [a, ht, hi.charge, (thread_D hp).price v.2, m.price (p.nudge (i.y - y) v).1]
  · intro x s j hj
    simp only [sv, vs, Plane.nudge, k.W_dif, k.ψ_dif, k.D_dif, k.D_periodic s j hj,
      k.d.wraps s j hj, k.d.dif_periodic s j hj, k.f.wraps s j hj,
      hp.A_reg.wraps s j hj, hp.ρ_reg.wraps s j hj, hp.ξ_reg.wraps s j hj]
  · intro x s j hj
    simp only [xv, vx, Plane.nudge, k.D_periodic s j hj, k.d.wraps s j hj]
  · intro v
    rw [xv, sv]
    exact eikonal hp hi ..

end Legs

/-! ## Radial parts of the splitting

`Fork` selects one of the three sheets of the radial wave. The sign here
is *physical*: before correcting by the sign of the charge.

Every sheet is controlled after removing the same family's regularized
radial phase; the sheets might be mixed later in a spectral integral.
-/

inductive Fork where
  | plus | minus | turn

namespace Fork

def speed (b : Fork) (N w : ℝ) : ℝ :=
  match b with
  | .turn => N - w / 2
  | _ => w

def hit (b : Fork) (w : ℝ) (i : Trio) (x : K) : Prop :=
  match b with
  | .turn => Price w (i.energy x)
  | _ => i.Allowed w x

def tune (b : Fork) (t : K) : Prop :=
  match b with
  | .turn => Price 0 t
  | .plus => t = 1
  | .minus => t = -1

/-- Test the radial envelope. -/
structure Sound (b : Fork) (N w : ℝ) (i : Trio) (r : K → KC) : Prop where
  loc (x) : r x ≠ 0 → b.hit w i x
  hol (t : K) (ht : b.tune t) (x) :
    Hol (fun z => KC.phase (-(t * i.R w z)) * r z) (disc (b.speed N w) x)

variable {b : Fork} {x : K}

omit [Zoom] in
theorem range_speed (b : Fork) (r : Range N w) : w ≤ b.speed N w ∧ b.speed N w ≤ N := by
  cases b <;> simp only [speed] <;> constructor <;> karith [r.hi, r.lo]

theorem tune_price {t} (h : b.tune t) : Price 0 t := by
  cases b
  · rw [show t = 1 from h]; exact .one
  · rw [show t = -1 from h]; exact Price.one.neg
  · exact h

theorem some_tune (b : Fork) : ∃ t, b.tune t := by
  cases b
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨1, Price.one⟩

theorem allowed (h : b.hit w i x) : i.Allowed w x := by
  cases b
  · exact h
  · exact h
  · exact .inr h

theorem move (hi : i.Large N) (hw : 0 ≤ w) {y}
    (h : b.hit w i x) (d : Price w (y - x)) : b.hit w i y := by
  have a := Floor.move_allowed hi hw (allowed h) d
  cases b
  · exact a
  · exact a
  · change Price w (i.energy y)
    rw [← sub_add_cancel (i.energy y) (i.energy x)]
    exact (Floor.shift_energy hw (Floor.position hi hw (allowed h)) d).add h

end Fork

namespace Split

def veil (w : ℝ) (q h x : K) : K :=
  Floor.door w (4 * mon w) (energy q h x)

def upper (w : ℝ) (q h x : K) : KC :=
  veil w q h x • (amp q h x * KC.phase (action q h x))

def core (w : ℝ) (q h x : K) : KC :=
  (1 - veil w q h x) • (Hermite.scaled q h x : KC)

def piece (b : Fork) (w : ℝ) (q h : K) : K → KC :=
  match b with
  | .plus => upper w q h
  | .minus => fun x => conj (upper w q h x)
  | .turn => core w q h

variable {q h x : K}

theorem good (hx : mon w < energy q h x) : Interior w q h x :=
  ⟨(mon_pos w).trans hx,
   (ExactPrice.mon w).low.of_abs_le (by
    rw [abs_of_pos (mon_pos _)]; exact hx.le.trans (le_abs_self _))⟩

theorem inside (v : veil w q h x ≠ 0) : Interior w q h x :=
  good (by karith [Floor.entered v, mon_pos w])

theorem formula [HermiteTheory] (r : Range N w) (a : Large N q h) :
    Formula N w q h (amp q h) (factor h) :=
  (HermiteTheory.laws N w r.large r.lo r.hi).formula a

theorem sum [HermiteTheory] (r : Range N w) (a : Large N q h) (x) :
    piece .plus w q h x + piece .minus w q h x + piece .turn w q h x =
    (Hermite.scaled q h x : KC) := by
  change upper w q h x + conj (upper w q h x) + core w q h x = _
  unfold upper core
  by_cases v : veil w q h x = 0
  · simp [v]
  rw [(formula r a).form (inside v)]
  generalize (amp q h x * KC.phase (action q h x)) = z
  ext <;> simp
  karith

section
variable [IntegrationTheory]

private theorem lifts_action (q : K) : Lifts (fun z : K × K => action q z.1 z.2) := by
  unfold action
  refine liftsOn_boxZ (.const _) (.snd .id) ?_
  -- q may vanish; totalize
  unfold Function.uncurry energy
  simp only [div_eq_mul_inv]
  zread []

variable [HermiteTheory]

omit [IntegrationTheory] [HermiteTheory] in
theorem lifts_veil (w : ℝ) (q : K) : Lifts (fun z : K × K => veil w q z.1 z.2) := by
  unfold veil Floor.door energy
  simp only [div_eq_mul_inv]
  zread []

private theorem lifts_upper (r : Range N w) (q) :
    LiftsOn (fun z : K × K => upper w q z.1 z.2) {z | Large N q z.1} := by
  have e : LiftsOn (fun z : K × K => energy q z.1 z.2) {z | Large N q z.1} := by
    unfold energy; simp only [div_eq_mul_inv]; zread []
  refine LiftsOn.glue₂ (.lt (.const (mon w)) e) (.lt e (.const (4 * mon w))) ?_ ?_ ?_
  · intro z _
    exact (lt_or_ge (mon w) _).imp_right (fun h => h.trans_lt (by karith [mon_pos w]))
  · exact ((lifts_veil w q).mono (subset_univ _)).smul
      (((HermiteTheory.laws N w r.large r.lo r.hi).lifts_amp.comp
        (f := fun z : K × K => (q, z)) (.pair (.const _) .id)
        (fun _ hz => ⟨hz.1, good hz.2⟩)).mul ((lifts_action q).phase.mono (subset_univ _)))
  · refine (LiftsOn.const 0).congr fun z hz => ?_
    rw [upper, veil, Floor.closed hz.2.le, zero_smul]

omit [IntegrationTheory] [HermiteTheory] in
theorem lifts_scaled [ModeTheory] (q : K) :
    LiftsOn (fun z : K × K => Hermite.scaled q z.1 z.2) {z | IntK z.1} := by
  unfold Hermite.scaled
  zread [ModeTheory.hermite.lifts]
  exact fun _ h => h

theorem lifts [ModeTheory] (r : Range N w) (q) (b : Fork) :
    LiftsOn (fun z : K × K => piece b w q z.1 z.2) {z | Large N q z.1} := by
  cases b
  · exact lifts_upper r q
  · exact (lifts_upper r q).conj
  · exact ((LiftsOn.const _).sub ((lifts_veil w q).mono (subset_univ _))).smul
      (((lifts_scaled q).mono (fun _ h => h.int)).ofK)

end

/-- A radial node near the representative family. -/
structure Near (i : Trio) (N w : ℝ) (q h : K) : Prop where
  range : Range N w
  center : i.Large N
  dq : Price 0 (q - i.q)
  dh : Price 0 (h - i.h)
  int : IntK h

theorem upgrade {x y : K} (e : ExactPrice (-N) x) (p : 0 < x) (dx : High (-N) (y - x)) :
    ExactPrice (-N) y ∧ 0 < y := by
  have d := dx.abs_lt e.low
  rw [abs_of_pos p] at d
  exact ⟨by zprice [e, dx], by karith [(abs_lt.mp d).1]⟩

theorem large (hi : i.Large N) (dq : High (-N) (q - i.q)) (dh : High (-N) (h - i.h))
    (int : IntK h) : Large N q h := by
  have a := upgrade hi.charge hi.charge_pos dq
  have b := upgrade hi.level hi.level_pos dh
  exact ⟨hi.large, a.1, b.1, a.2, b.2, int⟩

namespace Near
variable (u : Near i N w q h)
include u

theorem node : Large N q h :=
  large u.center (u.dq.high (neg_lt_zero.mpr u.center.large))
    (u.dh.high (neg_lt_zero.mpr u.center.large)) u.int

theorem small : w < N := by karith [u.range.large, u.range.hi]

theorem gap (x) : Price N (i.energy x - energy q h x) := by
  unfold Trio.energy energy
  rw [sub_sub_sub_cancel_right]
  rw [show (2 * i.h + 1) / i.q - (2 * h + 1) / q = ((2 * i.h + 1) / i.q * (q - i.q) - 2 * (h - i.h)) / q by
    tensor_ring! [mul_inv_cancel₀ u.node.charge.ne_zero, mul_inv_cancel₀ u.center.charge.ne_zero]]
  zprice [u.center.top, u.node.charge, u.dh, u.dq]

theorem allowed_upper (hx : upper w q h x ≠ 0) :
    i.Allowed w x :=
  Floor.also (.inl (inside (show veil w q h x ≠ 0 by
    intro e
    exact hx (by rw [upper, e, zero_smul]))).1.le)
    ((u.gap x).mono u.small.le)

theorem overlap (vx : veil w q h x ≠ 0) {y} (hy : y ∈ disc w x) :
    2 * mon w ≤ i.energy y := by
  have hx := u.node.position (inside vx).1
  have a : High w (i.energy y - energy q h x) :=
    ((u.gap y).high u.small).sub_trans (energy_disc u.range.lo hx hy)
  have d := a.abs_lt (ExactPrice.mon w).low
  rw [abs_of_pos (mon_pos w)] at d
  karith [(abs_lt.mp d).1, Floor.entered vx, mon_pos w]

theorem momentum_gap (e : 2 * mon w ≤ i.energy x) (j : Interior w q h x) :
    Price (-w / 2) (Beam.k q h x - i.mom w x) := by
  have m : i.mom w x = i.q * (i.energy x).sqrt :=
    congrArg (fun a : K => i.q * a.sqrt) (Floor.matches_at e)
  rw [m, Beam.k, Beam.r_sq]
  have root := price_sqrt_sub
    (show 0 ≤ i.energy x by karith [e, mon_pos w]) j.1.le (u.gap x) j.2
  have top := (energy_cost u.node (u.node.position j.1)).sqrt
  have L := u.dq.mul top
  have R := u.center.charge.price.mul root
  rw [show q * (energy q h x).sqrt - i.q * (i.energy x).sqrt =
    (q - i.q) * (energy q h x).sqrt - i.q * ((i.energy x).sqrt - (energy q h x).sqrt) by karith]
  exact (L.mono (by karith [u.range.lo])).sub (R.mono (by karith))

end Near

/-! The phase comparison uses the following principle locally:
on a disc, if a real phase has velocity of at most the width cost
then its exponential has the same width. -/

end Split

theorem phase_velocity [ElemTheory] [ArcTheory]
    {f : K → K} {x} (h : Hol f (disc w x))
    (d : ∀ y ∈ disc w x, Price (-w) (difZ f y 1)) :
    Hol (fun y => KC.phase (f y)) (disc w x) := by
  refine (hol_phase (f x)).comp h (fun y hy => ?_)
  refine (h.high_sub_of_difZ (p := -w) ?_ hy mem_disc_self (mem_disc.mp hy)).mono (by karith)
  intro z hz v hv
  rw [(h.at_disc hz).difZ_eq_smul]
  exact (hv.smul (d z hz)).mono (by karith)

theorem hol_live {A : Type} [Arcs A] [Zero A] {f : K → A}
    (h : ∀ x, f x ≠ 0 → Hol f (disc w x)) (x) : Hol f (disc w x) := by
  intro γ a g
  refine arc_if_live (fun t ht hn => ?_)
  exact ((h _ hn).mono (by rw [disc_eq (g ht)])).arc a g

namespace Split
namespace Near
variable {q h : K}
variable (u : Near i N w q h)
include u

variable [HermiteTheory]

theorem dark_core {x} (hx : core w q h x ≠ 0) :
    Price w (energy q h x) := by
  by_contra e
  apply hx
  rcases lt_or_ge (energy q h x) 0 with h|p
  · rw [core, (formula u.range u.node).forbidden h (by zprice [e]), KC.ofK_zero, smul_zero]
  · have a : 4 * mon w + mon w ≤ energy q h x := by
      by_contra! gt
      exact e ((show Price w (4 * mon w + mon w) by zprice []).of_le p gt.le)
    rw [core, veil, Floor.full a, sub_self, zero_smul]

theorem hit {x} (b) (hx : piece b w q h x ≠ 0) : Fork.hit b w i x := by
  cases b
  · exact u.allowed_upper hx
  · exact u.allowed_upper (fun e => hx (by simp [piece, e]))
  · change Price w (i.energy x)
    rw [← sub_add_cancel (i.energy x) (energy q h x)]
    exact ((u.gap x).mono u.small.le).add (u.dark_core hx)

variable [IntegrationTheory] [ArcTheory] [ElemTheory]

omit [HermiteTheory] in
theorem phase_gap (m : i.Momentum w N) {x} (vx : veil w q h x ≠ 0) :
    Hol (fun y => KC.phase (action q h y - i.R w y)) (disc w x) := by
  have ak : Hol (Beam.k q h) (disc w x) :=
    ((Hol.const q).mul ((inside vx).sqrt_hol u.node u.range.lo)).congr
      fun y _ => by rw [Beam.k, Beam.r_sq]
  have A := hol_of_deriv (Beam.lift_action.mono (subset_univ _))
    (Beam.lift_k.mono (subset_univ _)) (fun _ _ => Beam.d_action) ak
  have R := m.uniform.hol x
  refine phase_velocity (A.sub R) (fun y hy => ?_)
  rw [(A.at_disc hy).difZ_sub (R.at_disc hy), Beam.d_action.difZ, m.deriv]
  exact (u.momentum_gap (u.overlap vx hy) ((inside vx).ball u.node u.range.lo hy)).mono
    (by karith [u.range.lo])

omit [HermiteTheory] [IntegrationTheory] [ArcTheory] in
theorem hol_veil (x) : Hol (veil w q h) (disc w x) :=
  Floor.hol_door (i := ⟨q, 0, h⟩) u.node u.range.lo _ (by karith [mon_pos w]) x

theorem hol_upper (m : i.Momentum w N) :
    ∀ x, Hol (fun y => KC.phase (-(i.R w y)) * upper w q h y) (disc w x) := by
  refine hol_live (fun x hx => ?_)
  have vx : veil w q h x ≠ 0 := fun e => hx (by rw [upper, e, zero_smul, mul_zero])
  refine ((u.hol_veil x).smul (((formula u.range u.node).hol (inside vx)).mul
    (u.phase_gap m vx))).congr (fun y _ => ?_)
  beta_reduce
  rw [sub_eq_add_neg, KC.phase_add, upper, KC.smul_def, KC.smul_def]
  karith

omit [IntegrationTheory] in
theorem hol_core (m : i.Momentum w N) (t) (ht : Price 0 t) :
    ∀ x, Hol (fun y => KC.phase (-(t * i.R w y)) * core w q h y) (disc (N - w / 2) x) := by
  refine hol_live (fun x hx => ?_)
  have n := right_ne_zero_of_mul hx
  have a : w ≤ N - w / 2 := by karith [u.range.hi, u.range.lo]
  have turn : Fork.hit .turn w i x := u.hit .turn n
  refine (phase_velocity (((Hol.const t).mul ((m.uniform.hol x).mono (disc_anti a))).neg)
    ?_).mul (((Hol.const _).sub ((u.hol_veil x).mono (disc_anti a))).smul
    (((formula u.range u.node).turn (u.dark_core n)).linear (Algebra.linearMap K KC)))
  intro y hy
  have dy := (mem_disc.mp hy).price.mono a
  have dm := m.turn (Fork.move u.center u.range.lo turn dy)
  have d := ((m.uniform.hol y).at_disc mem_disc_self).hasDifZ 1
  rw [(Chart.pre_mul t d).neg.difZ, m.deriv]
  exact (ht.mul dm).neg.mono (by karith)

theorem sound (b : Fork) : b.Sound N w i (piece b w q h) := by
  have m := momentum u.center u.range.lo
  refine ⟨fun _ => u.hit b, fun t ht x => ?_⟩
  cases b
  · simp only [show t = 1 from ht, one_mul]
    exact u.hol_upper m x
  · let f : KC →ₗ[K] KC :=
      ⟨⟨conj, map_add _⟩, fun a z => by
        change conj (a • z) = a • conj z
        rw [KC.smul_def, map_mul, KC.conj_ofK, KC.smul_def]⟩
    refine ((u.hol_upper m x).linear f).congr (fun y _ => ?_)
    change conj (KC.phase (-(i.R w y)) * upper w q h y) =
      KC.phase (-(t * i.R w y)) * conj (upper w q h y)
    rw [map_mul, KC.conj_phase, show t = -1 from ht, neg_one_mul]
  · exact u.hol_core m t ht x

end Near
end Split

/-! ## Passing between frames

A criterion for obtaining the three-sheet decomposition.
We work in the actual pitch frame and state widths directly on
strips. Transition to family and other frames uses the exact slip
formula and slow phase comparison; in particular it works for a
whole field, not just an individual radial mode.
-/

/-- Settings for one high packet. -/
structure Concert (p : Plane) (i : Trio) (N w : ℝ) (σ : K) (l : Label) : Prop where
  hp : p.Valid w
  range : Range N w
  large : i.Large N
  sign : σ = 1 ∨ σ = -1
  charge : Price 0 (l.q - σ * i.q)
  pitch : Price N (l.pitch - i.y)

/-- Oscillation score of one radial sheet, in the actual pitch frame. -/
def score (p : Plane) (i : Trio) (w : ℝ) (σ t : K) (v : K × K) : K :=
  -(σ * (i.h + 1 / 2)) * p.ψ v.2 + t * i.R w v.1

/-- Sheet test in the actual pitch frame. -/
structure Melody (p : Plane) (i : Trio) (N w : ℝ) (σ : K)
    (b : Fork) (g : K × K → KC) : Prop where
  hit (v) : g v ≠ 0 → b.hit w i v.1
  width (t) (ht : b.tune t) : Width2 (b.speed N w) w
    (fun v => KC.phase (-(score p i w σ t v)) * g v)

theorem phase_patch [ElemTheory] {F G : K → KC} {a : K → K}
    (d : Glide 0 a) (h : Arc G) (e : ∀ t, KC.phase (a t) * G t = F t) :
    Arc F := (d.phase.mul h).congr fun _ _ => e _

theorem phase_pair (u v w : K) (h : u + v = w) (a : KC) :
    KC.phase u * (KC.phase v * a) = KC.phase w * a := by
  rw [←mul_assoc, ←KC.phase_add, h]

namespace Concert

variable {σ : K} {l : Label} {b : Fork} {g : K × K → KC}
variable (c : Concert p i N w σ l)
include c

theorem wn : w < N := by karith [c.range.hi, c.range.large]

theorem σ_price : Price 0 σ := by rcases c.sign with h|h <;> rw [h] <;> zprice []

theorem charge_exact : ExactPrice (-N) l.q := by
  have h : ExactPrice 0 σ := by rcases c.sign with h|h <;> rw [h] <;> zprice []
  zprice [c.large.charge, c.charge, h, c.range.large]

theorem b_eq : l.b = l.pitch * l.q := (div_mul_cancel₀ _ c.charge_exact.ne_zero).symm

theorem charge_abs : Price 0 (|l.q|-i.q) := by
  have e : |σ * i.q|=i.q := by
    rcases c.sign with h|h <;> simp [h, abs_of_pos c.large.charge_pos]
  exact c.charge.of_abs_le (by nth_rw 1 [←e]; exact abs_abs_sub_abs_le_abs_sub _ _)

theorem charge_signed : l.q = σ * |l.q| := by
  have h := c.charge
  rcases c.sign with e|e
  · rw [e, one_mul] at h ⊢
    have pos := (Split.upgrade c.large.charge c.large.charge_pos
      (h.high (neg_lt_zero.mpr c.range.large))).2
    rw [abs_of_pos pos]
  · have d : Price 0 (-l.q - i.q) := by
      rw [show -l.q - i.q = -(l.q - σ * i.q) by rw [e]; karith]
      exact h.neg
    have pos := (Split.upgrade c.large.charge c.large.charge_pos
      (d.high (neg_lt_zero.mpr c.range.large))).2
    rw [e, abs_of_neg (neg_pos.mp pos)]
    karith

theorem span (h : Melody p i N w σ b g) : SpanX 0 g := by
  intro v hv
  rw [neg_zero]
  exact Floor.position c.large c.range.lo (Fork.allowed (h.hit _ hv))

variable [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

theorem natural (h : Melody p i N w σ b g) : Width2 N N g := by
  obtain ⟨t, ht⟩ := b.some_tune
  apply Width2.glide_iff.mpr
  intro x s hx hs
  have a := (h.width _ ht).arc (hx.mono (b.range_speed c.range).2) (hs.mono c.wn.le)
  have m := momentum c.large c.range.lo
  have R := hx.transport m.uniform.hol c.wn.le
    (a := -N) (fun z => by rw [m.deriv]; exact m.price z)
  have ψ := hs.transport₀ c.hp.calculus.ψ_uniform c.wn.le (price_ψ' c.hp)
  have p' : Price (-N) (-(σ * (i.h + 1 / 2))) := by zprice [c.large.level, c.σ_price, c.range.large]
  have d : Glide 0 (fun u => score p i w σ t (x u, s u)) :=
    (ψ.times p' (by karith)).add (R.times (Fork.tune_price ht) (by karith))
  exact phase_patch d a (fun u => by
    rw [←mul_assoc, ←KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul])

theorem shape (h : Melody p i N w σ b g) (lifts : Lifts g)
    (tw : Chart.Twists (p.retune l.pitch l).ell g) :
    StripShape (p.retune l.pitch l).ell g :=
  ⟨⟨N, lifts, fun v => by rw [disc_prod]; exact c.natural h v⟩, ⟨_, c.span h⟩, tw⟩

omit [PlaneTheory] in
theorem move_R {x y} (d : Price N (x - y)) : Price 0 (i.R w x - i.R w y) := by
  have m := momentum c.large c.range.lo
  refine ((m.uniform.hol y).price_sub_of_difZ (p := -N) ?_ (d.high c.wn)
    mem_disc_self d).mono (by karith)
  intro z hz v hv
  rw [((m.uniform.hol z).at_disc mem_disc_self).difZ_eq_smul, m.deriv]
  exact (hv.smul (m.price _)).mono (by karith)

/-- Change-of-frame defect, written in a form regular modulo a
cheap multiple of the cumulative drift W. -/
private def defect (p : Plane) (i : Trio) (w : ℝ) (l : Label)
    (σ y t : K) (v : K × K) : K :=
  let a := i.y - y
  let δ := l.pitch - y
  let k := δ * l.q - σ * (a * i.q)
  let j := (σ * (a ^ 2 * i.q) - δ ^ 2 * l.q) / 2
  j * p.W v.2 + (k * v.1 + j * p.d v.2) * p.D v.2 +
  σ * t * (i.R w (p.nudge δ v).1 - i.R w (p.nudge a v).1)

omit [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
private theorem defect_eq (y t v) :
    defect p i w l σ y t v + -(score p i w σ (σ * t) (p.nudge (l.pitch - y) v)) =
      -(σ * i.leg p w y t v) + p.slip l y (l.pitch - y) v := by
  simp only [defect, score, Trio.leg, Plane.slip, Plane.nudge, c.b_eq]
  karith

omit [PlaneTheory] [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem pitch_frame {y} (a : Price 0 (i.y - y)) : Price 0 (l.pitch - y) :=
  (c.pitch.mono c.range.large.le).sub_trans a

private theorem defect_glide {y t} (ya : Price 0 (i.y - y)) (tune : Price 0 (σ * t))
    {x s : K → K} (hx : Glide w x) (hs : Glide w s)
    {z} (hz : z ∈ delta) (loc : Price 0 (p.nudge (l.pitch - y) (x z, s z)).1) :
    Glide 0 (fun v => defect p i w l σ y t (x v, s v)) := by
  let a := i.y - y
  let δ := l.pitch - y
  have hδ := c.pitch_frame ya
  change Price 0 δ at hδ
  change Price 0 a at ya
  have h : Price N (δ - a) := by unfold δ a; rw [sub_sub_sub_cancel_right]; exact c.pitch
  have hk : Price 0 (δ * l.q - σ * (a * i.q)) := by
    rw [show δ * l.q - σ * (a * i.q) = (δ - a) * l.q + a * (l.q - σ * i.q) by karith]
    zprice [h, c.charge_exact, c.charge, ya]
  have hj : Price 0 ((σ * (a ^ 2 * i.q) - δ ^ 2 * l.q) / 2) := by
    rw [show σ * (a ^ 2 * i.q) - δ ^ 2 * l.q = -(a * (δ * l.q - σ * (a * i.q))) - δ * (δ - a) * l.q by karith]
    zprice [ya, hδ, h, hk, c.charge_exact]
  have d := (thread_d c.hp).skim hs le_rfl
  have D := (thread_D c.hp).skim hs le_rfl
  have price : Price 0 (x z) :=
    have p : Price 0 (x z - δ * p.d (s z)) := loc
    by zprice [p, hδ, d.cost hz]
  have X := Skim.capture (c := 0) hx (by karith) c.range.lo hz (price.mono (by karith))
  have main := (((Skim.const (c := 0) (hk.mono (by karith))).mul₀ X).add
    ((Skim.const (c := 0) (hj.mono (by karith))).mul₀ d)).mul₀ D
  let r (v) := i.R w (p.nudge δ (x v, s v)).1 - i.R w (p.nudge a (x v, s v)).1
  have arc : Arc r :=
    have m := momentum c.large c.range.lo
    (glide_iff.mp m.uniform.hol (nudge_glide c.hp hδ hx hs)).sub
      (glide_iff.mp m.uniform.hol (nudge_glide c.hp ya hx hs))
  have cheap v (hv : v ∈ delta) : Price 0 (r v) := by
    apply c.move_R
    simp only [Plane.nudge]
    rw [sub_sub_sub_cancel_left, ←sub_mul]
    zprice [h, d.cost hv]
  have rr : Glide 0 r := ⟨arc, arc.high_sub cheap⟩
  exact (((hs.W c.hp le_rfl).times hj (by karith [c.range.lo])).add
    (main.send (by karith [c.range.lo]))).add (rr.times tune (by karith))

variable {f : K4 → KC}

theorem width (hf : Profile l f) (m : Melody p i N w σ b (p.strip l l.pitch f))
    {y t} (hy : Price (b.speed N w - w) (i.y - y)) (ht : b.tune (σ * t)) :
    Width2 (b.speed N w) w (i.envelope p w σ l y t f) := by
  obtain ⟨lo, hi⟩ := b.range_speed c.range
  let δ := l.pitch - y
  have a : Price 0 (i.y - y) := hy.mono (by karith [lo])
  have d : Price (b.speed N w - w) δ := (c.pitch.mono (by karith [hi, c.range.lo])).sub_trans hy
  apply Width2.glide_iff.mpr
  intro x s hx hs
  have v : Glide (b.speed N w) (fun z => (p.nudge δ (x z, s z)).1) :=
    hx.sub ((thread_glide (thread_d c.hp) hs le_rfl).times d (by karith))
  refine arc_if_live (fun z hz live => ?_)
  rw [Trio.envelope, Chart.transition c.hp hf.flo l.pitch] at live
  have loc : Price 0 (p.nudge δ (x z, s z)).1 :=
    (c.span m _ (right_ne_zero_of_mul (right_ne_zero_of_mul live))).mono (by karith)
  refine phase_patch (c.defect_glide a (Fork.tune_price ht) (hx.mono lo) hs hz loc)
    ((m.width _ ht).arc v hs) (fun u => ?_)
  rw [Trio.envelope, Chart.transition c.hp hf.flo l.pitch y,
    ← mul_assoc (KC.phase (-(σ * _))), ← KC.phase_add]
  exact phase_pair _ _ _ (c.defect_eq y t (x u, s u)) _

omit [ArcTheory] [ElemTheory] [IntegrationTheory] in
theorem hit (hf : Profile l f) (m : Melody p i N w σ b (p.strip l l.pitch f))
    (X) (hx : f X ≠ 0) : b.hit w i (p.xiCoord i.y X) := by
  have h := (Chart.detect c.hp hf.flo l.pitch X).mp hx
  have d : Price w (p.xiCoord i.y X - p.xiCoord l.pitch X) := by
    rw [show p.xiCoord i.y X - p.xiCoord l.pitch X = (l.pitch - i.y) * p.d (X 3) by
      unfold Plane.xiCoord Plane.d; karith]
    exact (c.pitch.mul ((thread_d c.hp).price _)).mono (by karith [c.wn])
  exact Fork.move c.large c.range.lo (m.hit _ h) d

private theorem sheet (hf : Profile l f) (m : Melody p i N w σ b (p.strip l l.pitch f))
    (e : b.speed N w = w) {t} (ht : b.tune (σ * t)) :
    i.Sheet p w σ l t f := by
  refine ⟨hf, fun X h => Fork.allowed (c.hit hf m X h), fun y h => ?_⟩
  have u := c.width hf m (h.mono (by rw [e];karith)) ht
  rwa [e] at u

private theorem bend (hf : Profile l f) (m : Melody p i N w σ .turn (p.strip l l.pitch f)) :
    i.Bend p w N σ l f :=
  ⟨hf, c.hit hf m, fun _ h =>
    c.width hf m (by rw [sub_self];exact .zero) ((c.σ_price.mul h).mono (by karith))⟩

/-- Assemble profiles from a splitting in the actual pitch frame. -/
theorem assemble [TransferTheory] [FilterTheory] (hf : Profile l f)
    (g : Fork → K × K → KC)
    (lifts : ∀ b, Lifts (g b))
    (twist : ∀ b, Chart.Twists (p.retune l.pitch l).ell (g b))
    (melody : ∀ b, Melody p i N w σ b (g b))
    (sum : g .plus + g .minus + g .turn = p.strip l l.pitch f) :
    ∃ f₁ f₂ f₃, i.Sheet p w σ l 1 f₁ ∧ i.Sheet p w σ l (-1) f₂ ∧
      i.Bend p w N σ l f₃ ∧ f₁ + f₂ + f₃ = f := by
  let F b := Chart.dress p l l.pitch (g b)
  have pf b : Profile l (F b) :=
    Chart.profile c.hp _ _ (c.shape (melody b) (lifts b) (twist b))
  have m b : Melody p i N w σ b (p.strip l l.pitch (F b)) := by
    unfold F; rw [Chart.strip_dress c.hp]; exact melody b
  have turn := c.bend (pf _) (m .turn)
  have all : F .plus + F .minus + F .turn = f := by
    rw [← Chart.dress_strip c.hp hf.flo l.pitch, ←sum]
    funext X
    simp only [F, Chart.dress, Pi.add_apply, mul_add]
  rcases c.sign with e | e
  · exact ⟨_, _, _, c.sheet (pf _) (m .plus) rfl (by simp [Fork.tune, e]),
      c.sheet (pf _) (m .minus) rfl (by simp [Fork.tune, e]), turn, all⟩
  · rw [add_comm (F .plus)] at all
    exact ⟨_, _, _, c.sheet (pf _) (m .minus) rfl (by simp [Fork.tune, e]),
      c.sheet (pf _) (m .plus) rfl (by simp [Fork.tune, e]), turn, all⟩

end Concert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
