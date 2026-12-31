module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Hoist

/-!
# Small disturbances and locking at startup

We give the estimates for putting the anchor into place.
The mixed-to-target matching is only a small kick
when centered on the leading radial shift. Also
we locate the mixed points in the donor bands.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Filter Set G Helm
open scoped FastInstances Gear Stores Quick

section
variable [Zoom] [Stores]
open G.Tor

private theorem rotation {z : TS K} (h : z.Crown) {x y : K × K} {r : ℝ}
    (hr : 0 < r) (p : Price r (y-x)) :
    Price r (z.rotor y.1 y.2 - z.rotor x.1 x.2) := by
  let f := fun q : K × K => z.rotor q.1 q.2
  let i := Light.id (r:=0) (S:=(univ : Set (K × K)))
  have u : Light (Mesh.disc 0 univ).pad 0 f :=
    (Light.const z).rotor ((Light.const z).sky le_rfl (fun _ _ => h)) i.fst i.snd
  have b : Hol f (disc 0 x) := fun _ a m =>
    u.arc (Mesh.cozy_disc_univ.path trivial a m)
  have c (t) (g : t ∈ disc 0 x) : Price 0 (f t - f x) := by
    obtain ⟨q, l, v⟩ := mem_disc.mp g
    let w := mon (-q) • (t-x)
    have k : Price 0 w := ((Price.mon _).smul v).mono (by karith)
    have e := u.change (Mesh.cozy_disc_univ.path (x:=x) trivial
      ((Arc.const x).add (Arc.id.smul (.const w))) (by
        intro a ha
        change High 0 (x+a • w-x)
        rw [add_sub_cancel_left]
        exact ((mem_delta.mp ha).smul_price k).mono (by karith)))
        (mem_delta.mpr ((Price.mon q).high l))
    simpa only [w, smul_smul, ← mon_add, add_neg_cancel, mon_zero, one_smul,
      add_sub_cancel, zero_mul, zero_smul, add_zero] using e.price
  have e := (b.sub (Hol.const (f x))).price_sub_disc c (mem_disc.mpr (p.high hr)) mem_disc_self p
  simpa only [zero_add, sub_zero, sub_self] using e
end

variable [Request] [Design] [Block] [Bridge]
open scoped Bridge

namespace Trip
open G.Tor

def line (q : Seat K) := ry (day.k.entry q)
def move (q) := standard.wr (line q)
def rise (q) := standard.boost (line q).2

variable (d : Trip)

def span (f) (q : Seat K) := Wind.span f (d.k.clocks q.1 (d.k.time q))
def beta (q : Seat K) := d.k.beta q.1 (d.k.time q)
def gamma (q : Seat K) := d.k.gamma q.1 (d.k.time q)
/-- With longitude drift omitted. -/
def bearing (q : Seat K) := q.1.west.rotor (d.beta q) (d.gamma q)

theorem sail (q) :
    (d.k.out q).2 = (d.bearing q).2 + (vec3 (-(d.k.b*q.1.1)) 0 0, 0) :=
  by
    change (q.1.west.rotor (d.beta q) (d.gamma q - d.k.b*q.1.1)).2 = _
    rw [sub_eq_add_neg, TS.rotor_lon]
    rfl

theorem old_mom (q) : (d.k.mixed q).2.2 = (d.bearing q).2.2 := by
  change (d.k.out q).2.2 = _
  rw [d.sail, Prod.snd_add, add_zero]

/-- Drop in position in the kicked coordinates. -/
def loss (q) :=
  vec3 (-(move q).2) (rise q-standard.s*q.1.c) 0

theorem kick (q) :
    d.k.kick q = (d.bearing q).2.1-q.1.2.1 + (loss q - (d.k.g q).2.2) := by
  have e : (d.k.mixed q).2.1 - vec3 (-(d.k.b*q.1.1)) 0 0 =
      q.1.2.1+q.2-loss q := by
    apply funext; apply TS.three
    · change q.1.2.1 0+0+q.2 0-d.k.b*q.1.1+(move q).2 - -(d.k.b*q.1.1) = _ + _ - -(move q).2
      karith
    · change q.1.2.1 1+standard.s*q.1.c+q.2 1-rise q - 0 = _ + _ - (rise q-standard.s*q.1.c)
      karith
    · change q.1.2.1 2+0+q.2 2-0 = _+_-0
      karith
  rw [Helm.kick, d.sail, Prod.fst_add, ← sub_sub_eq_add_sub, e]
  abel

section
variable {q : Seat K} (h : standard.Board q)
include h

theorem shallow : line q ∈ standard.shallow := h.shallow day.kit

theorem shift (x) (g : x ∈ disc width (line q)) : Price (2*T.hVal) (standard.wr x) :=
  Tack.Tied.small _ (band (shallow h) (by rwa [w]))

theorem feeMove : Price (2*T.hVal) (move q) := shift h _ mem_disc_self

theorem angles :
    Price (2*T.hVal) (d.beta q) ∧ Price (2*T.hVal) (d.gamma q) := by
  have s : Price (2*T.hVal) (d.k.time q - q.1.1/d.k.a) := by
    change Price _ (q.1.1/d.k.a + (move q).1 - _)
    rw [add_sub_cancel_left]
    exact (feeMove h).fst
  have b := h.deck.band
  have e := d.kit.routes b
  have t := Wind.span_price (e.2.track mem_disc_self) s (fun _ => d.stock.costYaw _ _ b)
  have v := Wind.span_price (e.1.track mem_disc_self) s (fun _ => d.f_price _)
  have u : Price 0 q.1.c := by kgrow [b.1, b.2]
  exact ⟨v.add ((u.mul t).mono (by karith)), t⟩

theorem slip : Price (2*T.hVal) (d.bearing q - q.1.west) := by
  have t := d.angles h
  have i : Price (2*T.hVal) ((d.beta q, d.gamma q)-0) := by rw [sub_zero]; exact t.1.pair t.2
  have e := rotation h.deck.belt.crown (by eprice []) i
  rwa [Prod.fst_zero, Prod.snd_zero, h.deck.belt.crown.rotor_zero] at e

theorem mixed_near :
    High T.sVal ((d.k.mixed q).c - q.1.c) ∧
    High T.sVal ((d.k.mixed q).I - q.1.west.I) := by
  let z := q.1.west
  let v := d.k.mixed q
  let y : TS K := (z.1, vec3 (z.2.1 0) (z.2.1 1) (v.2.1 2), v.2.2)
  have n : High T.sVal (y-z) := by
    have r {x : K} : High T.sVal (x-x) := by rw [sub_self]; exact .zero
    refine r.pair (.pair (high_pi_iff.mpr (TS.three r r ?_)) ?_)
    · change High T.sVal (q.1.2.1 2+0+q.2 2-q.1.2.1 2)
      rw [add_zero, add_sub_cancel_left]
      exact (h.cost sound).apply 2 |>.high (by rw [w]; unfold width; eprice [])
    · change High T.sVal ((d.k.mixed q).2.2 - _)
      rw [d.old_mom]
      exact (d.slip h).snd.snd.high (by eprice [])
  have b := h.deck.belt.crown
  rw [← h.deck.west_c]
  exact ⟨b.high_c (y:=y) (by eprice []) n, b.high_I (y:=y) (by eprice []) n⟩

theorem mixed_c :
    (d.k.mixed q).c ∈ Icc (q.1.c-0.00001) (q.1.c+0.00001) :=
  Future.nudge ((d.mixed_near h).1.mono (by eprice []))

theorem pr : |(d.k.mixed q).2.2 1| ≤ 0.0003*standard.s*(d.k.mixed q).I := by
  have n := Future.nudge ((d.mixed_near h).2.mono (by eprice []))
  apply le_trans h.deck.west_pr
  karith [standard_scale.s_pos, standard_scale.s_pos*n.1, standard_scale.s_pos*h.deck.belt.I_lo]

theorem old_radius :
    |(d.k.mixed q).2.1 1+d.b.boost ((d.k.mixed q).2.1 2) - 3 - standard.s*(d.k.mixed q).c|
    ≤ 0.0003*standard.s := by
  have c := d.mixed_c h
  rw [d.boost ((h.mixed d.kit).lat.trans (by karith))]
  change |d.k.x q 1 - standard.boost (line q).2 + standard.boost (line q).2 - _ - _| ≤ _
  rw [sub_add_cancel, abs_le]
  have b := abs_le.mp (h.rad d.kit)
  exact ⟨by karith [b.1, standard_scale.s_pos, standard_scale.s_pos*c.2],
    by karith [b.2, standard_scale.s_pos, standard_scale.s_pos*c.1]⟩

theorem old_shore {e : K} (he : e ≤ 2) : d.k.mixed q ∈ d.b.Shore e := by
  have i := h.mixed d.kit
  have g : 0.0003*standard.s ≤ (0.006-0.0001*e)*d.b.scale := by
    rw [d.scale]; karith [standard_scale.s_pos, he*standard_scale.s_pos]
  refine ⟨⟨by karith [i.west, he], by karith [i.west, he]⟩, i.lat.trans (by karith [he]),
    by karith [(d.mixed_c h).1, h.deck.angle, he], ?_,
    (d.pr h).trans (mul_le_mul_of_nonneg_right g (TS.I_nonneg _))⟩
  apply le_trans _ g
  rw [d.scale]
  exact d.old_radius h

theorem old_wide (t : Trip) : d.k.mixed q ∈ t.b.Wide t.aperture := by
  have o := t.opening
  obtain ⟨a, b, c, _, f⟩ := d.old_shore h (show t.aperture ≤ 2 by karith [o])
  refine ⟨a, b, c, ?_, by rw [t.scale, ← d.scale]; exact f⟩
  rw [t.scale]
  change |d.k.x q 1-standard.boost (line q).2-3| ≤ _
  have i := h.window d.kit
  have k := abs_le.mp (show |standard.boost (line q).2| ≤ _ from day.kit.η_abs _)
  exact abs_le.mpr ⟨by karith [i.1, k.2, standard_scale.s_pos, o*standard_scale.s_pos],
    by karith [i.2, k.1, standard_scale.s_pos, o*standard_scale.s_pos]⟩

theorem out_far {e : K} (he : e ≤ 2) : d.k.out q ∈ d.b.Far e := by
  have g : 0.0002*standard.s ≤ (0.006-0.0001*e)*d.b.scale := by
    rw [d.scale]; karith [standard_scale.s_pos, he*standard_scale.s_pos]
  have i := h.outside (k:=d.k) sound
  refine ⟨⟨by karith [i.west, he], by karith [i.west, he]⟩, i.lat.trans (by karith [he]),
    by rw [h.out_c]; karith [h.deck.angle, he], h.deck.rad.trans g, ?_⟩
  rw [h.out_I]
  exact h.deck.west_pr.trans (mul_le_mul_of_nonneg_right g (TS.I_nonneg _))

end

/-! ## The leading gradient -/

/-- Radial term times mixed radial momentum gives the initial generator. -/
def term (z : TS K) := standard.boost (z.2.1 2)-standard.s*z.c

/-- The gradient keeping just the derivative in radial momentum. -/
def core (z : TS K) : TS K := (0, 0, vec3 0 (term z) 0)

abbrev gain : ℝ := T.sVal + s 295

variable {z : TS K}

omit [Bridge] in
theorem scaleCost : Price T.sVal standard.s := by rw [standard_s]; kgrow []

theorem term_price (hz : z.Crown) : Price T.sVal (term z) :=
  (((day.kit.η_cost _).mono (one_mul _).ge).sub
    ((scaleCost.mul (Price.one.of_le hz.c_pos.le hz.c_le)).mono (by karith)) : Price _ (_ - _))

theorem term_hol (hz : z.Crown) : Hol term (disc (s 271) z) := by
  have e : Hol standard.boost (disc (s 271) (z.2.1 2)) := by
    have k := day.kit.holη (z.2.1 2)
    rw [show standard.azimuth = s 271 from one_mul _] at k
    exact k
  have b := TS.fringe_c.hol TS.cozy_daylight hz
  intro x a m
  exact (e (a.snd.fst.apply 2) (fun _ g => (mem_disc.mp (m g)).snd.fst.apply 2)).sub
    ((Arc.const _).mul (b a (fun _ g => disc_anti (by eprice []) (m g))))

private theorem shares (hz : Chest z) :
    d.b.initialA =ᶠ[nhdsZ z] fun y => term y*y.2.2 1 :=
  mem_nhdsZ.mpr ⟨0, fun y g => by
    change d.b.initialA y = _
    rw [Booth.initialA, d.boost ((Future.nudge_abs ((mem_disc.mp g).snd.fst.apply 2)
        hz.lat).trans (by karith)), d.scale]
    rfl⟩

theorem initial_hol (hz : Chest z) : HolAt d.b.initialA z :=
  let j : HolAt term z := ⟨_, term_hol hz.crown⟩
  (j.mul (HolAt.id.snd.snd.apply 1)).congr (d.shares hz).symm

attribute [local irreducible] difZ HasDifZ

theorem part (hz : Chest z) (p : Price T.sVal (z.2.2 1)) {v} (h : Price 0 v) :
    Price gain (difZ d.b.initialA z v-term z*v.2.2 1) := by
  have f := term_hol hz.crown
  have i : HolAt term z := ⟨_, f⟩
  have a := f.price_difZ_disc
    (fun _ g => term_price (hz.crown.near ((mem_disc.mp g).mono (by eprice [])))) mem_disc_self h
  rw [difZ_congr (d.shares hz), ((i.hasDifZ v).mul (HasDifZ.id.snd.snd.apply 1)).difZ]
  convert (a.mul p).mono (show gain ≤ _ by eprice []) using 1
  karith

theorem initial (hz : Chest z) (p : Price T.sVal (z.2.2 1)) :
    Price gain (gradTS d.b.initialA z - core z) := by
  have a {t v} (h : Price 0 ((t, v, 0) : TS K)) :
      Price gain (difZ d.b.initialA z (t, v, 0)-0) := by
    simpa using d.part hz p h
  refine (a (.pair .one .zero)).pair (Price.pair
    (fun i => a (.pair .zero (.pair (single i) .zero))) ?_)
  intro i
  have h := d.part hz p (Price.zero.pair (.pair .zero (single i)))
  simp only [Pi.single_apply] at h
  fin_cases i
  · rw [ite_eq_right (by decide), mul_zero] at h; exact h
  · rw [ite_eq_left (by decide), mul_one] at h; exact h
  · rw [ite_eq_right (by decide), mul_zero] at h; exact h

theorem day_gradient (hz : Chest z) (e : z ∈ day.b.Wide day.aperture)
    (p : Price T.sVal (z.2.2 1)) : Price gain (gradTS day.k.A z - core z) := by
  have i : HolAt day.b.A z := by
    have j := day.atA hz
    rw [day_A] at j
    exact j
  have t := day.form.gradient z e
  rw [grad_sub i (day.initial_hol hz)] at t
  rw [day_A, ← sub_add_sub_cancel _ (gradTS day.b.initialA z) _]
  exact t.add (day.initial hz p)

section
variable {q : Seat K} (h : standard.Board q)
include h

theorem mixed_chest : Chest (d.k.mixed q) := (h.mixed d.kit).chest

theorem gradient : Price gain (d.k.g q - core (d.k.mixed q)) := by
  have hz := d.mixed_chest h
  have p : Price T.sVal ((d.k.mixed q).2.2 1) := by
    kgrow [d.pr h, scaleCost, hz.crown.I_exact]
  rw [← sub_add_sub_cancel _ (gradTS day.k.A (d.k.mixed q)) _]
  exact ((d.grad_gap hz).mono (by unfold width; eprice [])).add
    (day_gradient hz (d.old_wide h day) p)

theorem grad_time : Price (1.99*s 800) (d.k.g q).1 := by
  have hz := d.mixed_chest h
  have i := (d.grad_gap hz).fst
  rw [Prod.fst_sub, day_time hz, sub_zero] at i
  exact i.mono (by unfold width; eprice [])

theorem grad_phi : Price (1.99*s 800) ((d.k.g q).2.1 0) := by
  have hz := d.mixed_chest h
  have i := (d.grad_gap hz).snd.fst.apply 0
  rw [Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, day_phi hz, sub_zero] at i
  exact i.mono (by unfold width; eprice [])

theorem grad_x : Price gain (d.k.g q).2.1 := by
  have i := (d.gradient h).snd.fst
  change Price gain ((d.k.g q).2.1-0) at i
  rwa [sub_zero] at i

private theorem leading : Price gain (loss q - (core (d.k.mixed q)).2.2) := by
  refine TS.three ?_ ?_ ?_
  · change Price _ (-(move q).2-0)
    rw [sub_zero]
    exact (feeMove h).snd.neg.mono (by eprice [])
  · change Price _ (rise q-standard.s*q.1.c-(rise q-standard.s*(d.k.mixed q).c))
    rw [sub_sub_sub_cancel_left, ← mul_sub]
    exact (scaleCost.mul (d.mixed_near h).1.price).mono (by eprice [])
  · change Price _ ((0:K)-0)
    rw [sub_zero]
    exact Price.zero

theorem mild : Price gain (d.k.kick q) := by
  rw [d.kick]
  refine ((d.slip h).snd.fst.mono (by eprice [])).add ?_
  rw [← sub_sub_sub_cancel_right _ _ (core (d.k.mixed q)).2.2]
  exact (d.leading h).sub (d.gradient h).snd.snd

end

/-- Both trips can sail. -/
theorem ships : Ships standard d.k d.r :=
  ⟨d.stock, d.stock.ballast (by rw [w]; unfold width; eprice []) (fun _ => d.mild)⟩

/-! ## Comparing trips -/

theorem motionless (q : Seat K) {f : K × K → K} (e : ∀ t y, f y = f (t, y.2)) :
    d.span f q = day.span f q := by
  let t := q.1.1/d.k.a
  let u := q.1.1/day.k.a
  change Wind.span f (t, t+(move q).1, q.1.c)=Wind.span f (u, u+(move q).1, q.1.c)
  rw [← Wind.span_shift (d:=u-t) (fun x => e x (_, _)) t, add_right_comm, add_sub_cancel]

abbrev calm : ℝ := 1.99*s 800
abbrev smooth : ℝ := 1.98*s 800

section
variable {q : Seat K} (h : standard.Board q)
include h

theorem angles_gap :
    Price calm (d.beta q-day.beta q) ∧ Price calm (d.gamma q-day.gamma q) := by
  have t := h.deck.band
  have v := d.kit.routes t
  have w := day.kit.routes t
  have s := h.time_cost d.kit
  have f : Price calm (d.span d.k.f q-day.span day.k.f q) := by
    rw [← d.motionless q (by rw [day_f]; exact day_clock)]
    exact (Wind.span_sub (v.1.track mem_disc_self) (w.1.track mem_disc_self) s
      (fun x => d.f_gap x (x, q.1.c))).mono (by rw [Trip.w]; unfold width; eprice [])
  have g : Price calm (d.gamma q-day.gamma q) := by
    change Price _ (d.span d.k.yaw q-day.span day.k.yaw q)
    rw [← d.motionless q day_spin]
    exact (Wind.span_sub (v.2.track mem_disc_self) (w.2.track mem_disc_self) s
      (fun x => d.yaw_gap x (x, q.1.c))).mono (by rw [Trip.w]; unfold width; eprice [])

  refine ⟨?_, g⟩
  unfold beta Helm.beta
  rw [add_sub_add_comm, ← mul_sub]
  have a : Price 0 q.1.c := by kgrow [t.1, t.2]
  exact f.add ((a.mul g).mono (zero_add _).ge)

theorem slip_gap : Price calm (d.bearing q - day.bearing q) :=
  rotation (y:=(d.beta q, d.gamma q)) (x:=(day.beta q, day.gamma q)) h.deck.belt.crown (by eprice [])
    ((d.angles_gap h).1.pair (d.angles_gap h).2)

theorem g_gap : Price smooth (d.k.g q-day.k.g q) := by
  have e : Price calm (quiet (d.k.mixed q)-quiet (day.k.mixed q)) := by
    rw [quiet, quiet, d.old_mom, day.old_mom]
    have l {A : Type} [AddCommGroup A] [Prices A] [PriceGroup A] (x : A) : Price calm (x-x) := by
      rw [sub_self]; exact Price.zero
    exact Price.pair (l _) (Price.pair (l _) (d.slip_gap h).snd.snd)
  exact (d.compare_grad (d.mixed_chest h) (by unfold width; eprice []) (by eprice []) e).mono
    (by unfold width; eprice [])

theorem kick_gap : Price smooth (d.k.kick q-day.k.kick q) := by
  rw [d.kick, day.kick, add_sub_add_comm, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left,
    ← neg_sub (d.k.g q).2.2]
  exact ((d.slip_gap h).snd.fst.mono (by eprice [])).add (d.g_gap h).snd.snd.neg

end

theorem fix_gap (hz : standard.Deck z) : Price smooth (d.k.fix z-day.k.fix z) := by
  have i := d.kick_gap (day.ships.seat hz)
  rw [day.ships.launch hz] at i
  exact (d.ships.anchor hz).error (day.ships.fix_size hz).le i

theorem fix_size (hz : standard.Deck z) : Price gain (d.k.fix z) := by
  rw [← d.ships.launch hz]
  exact d.mild (d.ships.seat hz)

/-! ## Pulling the momenta -/

def correction (q) (v : KV 4) := difZ standard.wr (line q) (ry v)
def changeY (q) (v : KV 4) := difZ standard.boost (line q).2 (v 3)

section
variable {q : Seat K} (h : standard.Board q)
include h

private theorem wr_hol : Hol standard.wr (disc width (line q)) := by
  rw [← w]
  exact day.kit.holShift _ (shallow h)

omit h in
private theorem boost_hol : Hol standard.boost (disc (s 271) (line q).2) := by
  rw [← show standard.azimuth = s 271 from one_mul _]
  exact day.kit.holη _

theorem J_times (v) :
    d.k.J q *ᵥ v = vec4 (v 0 / d.k.a+(correction q v).1)
      (v 1-d.k.b*v 0+(correction q v).2) (v 2-changeY q v) (v 3) := by
  have i := HasDifZ.id (x:=d.k.entry q) (v:=v)
  have s : HasDifZ ry (d.k.entry q) v (ry v) :=
    (i.apply 2).pair (i.apply 3)
  have w := s.comp (g:=standard.wr) ⟨_, wr_hol h⟩
  have a := (i.apply 3).comp (g:=standard.boost) ⟨_, boost_hol⟩
  have b : HasDifZ (fun x => d.k.b*x 0) (d.k.entry q) v (d.k.b*v 0) :=
    ((HasDifZ.const _).mul (i.apply 0)).congr_value (by simp)
  have t : HasDifZ (fun x => x 0/d.k.a) (d.k.entry q) v (v 0/d.k.a) := by
    simp only [div_eq_mul_inv]
    exact ((i.apply 0).mul (.const _)).congr_value (by simp)
  rw [J, Helm.mulVec (d.kit.at_pass (h.shallow d.kit))]
  apply HasDifZ.difZ
  apply hasDifZ_pi_iff.mpr
  intro j
  fin_cases j
  · exact t.add w.fst
  · exact ((i.apply 1).sub b).add w.snd
  · exact (i.apply 2).sub a
  · exact i.apply 3

theorem correction_cost {v} (p : Price 0 v) : Price gain (correction q v) :=
  ((wr_hol h).price_difZ_disc (shift h) mem_disc_self
    ((p.apply 2).pair (p.apply 3))).mono (by unfold width; eprice [])

omit h in
theorem changeY_cost {v} (p : Price 0 v) : Price (s 380) (changeY q v) :=
  (boost_hol.price_difZ_disc (fun _ _ => day.kit.η_cost _) mem_disc_self (p.apply 3)).mono
    (by rw [show standard.dw = 1 from rfl]; eprice [])

theorem J_near {v} (p : Price 0 v) : Price (s 380) (d.k.J q *ᵥ v - v) := by
  rw [d.J_times h]
  have c := (correction_cost h p).mono (show (s 380:ℝ) ≤ gain by eprice [])
  intro i; fin_cases i
  · change Price _ (v 0/d.k.a+(correction q v).1 - v 0)
    rw [add_sub_right_comm]
    exact ((d.divide (p 0)).mono (by eprice [])).add c.fst
  · change Price _ (v 1-d.k.b*v 0+_-v 1)
    rw [add_sub_right_comm, sub_right_comm, sub_self, zero_sub]
    exact ((d.fee.mul (p 0)).neg.mono (by eprice [])).add c.snd
  · change Price _ (v 2-changeY q v - v 2)
    rw [sub_right_comm, sub_self, zero_sub]
    exact (changeY_cost p).neg
  · change Price _ (v 3-v 3)
    rw [sub_self]
    exact Price.zero

omit h [Bridge] in
theorem dot_four (x : KV 4) (a b c d) :
    x ⬝ᵥ vec4 a b c d = x 0*a + x 1*b + x 2*c + x 3*d := by
  rw [dotProduct, Fin.sum_univ_four]; rfl

theorem pull (j : Fin 4) :
    d.k.pull q j = let v : KV 4 := Pi.single j 1
      d.k.cov q 0 * (v 0/d.k.a+(correction q v).1) +
      d.k.cov q 1 * (v 1-d.k.b*v 0+(correction q v).2) +
      d.k.cov q 2 * (v 2-changeY q v) + d.k.cov q 3 * v 3 := by
  rw [← mul_one (d.k.pull q j), ← dotProduct_single, Helm.pull, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, d.J_times h, dot_four]

theorem pull_time :
    d.k.pull q 0 = d.k.cov q 0 / d.k.a - d.k.cov q 1*d.k.b := by
  rw [d.pull h]
  have e : ry (Pi.single (0:Fin 4) (1:K)) = 0 := Prod.ext rfl rfl
  simp only [correction, e, difZ_dir_zero, changeY, Pi.single_apply]
  simp [difZ_dir_zero, div_eq_mul_inv, sub_eq_add_neg]

def surge (q) (x : KV 4) (j : Fin 3) :=
  let v : KV 4 := Pi.single j.succ 1
  x j.succ + (x 0 * (correction q v).1 + x 1 * (correction q v).2 - x 2 * changeY q v)

theorem pull_space (j : Fin 3) :
    d.k.pull q j.succ = surge q (d.k.cov q) j := by
  rw [d.pull h, surge]
  simp only [Pi.single_apply]
  fin_cases j <;> simp <;> karith

theorem cov_t :
    d.k.cov q 0 = (d.k.g q).1 - q.1.west.I*d.k.f (d.k.time q, q.1.c) :=
  by rw [cov, h.out_I, h.out_c]; rfl

omit [Bridge] in
theorem C_price : Price 0 (C q.1) := h.deck.crown.unit.price.neg

theorem sig_formula :
    d.k.sigma q =
      (q.1.I * (d.k.f (d.k.time q, q.1.c)-d.k.f (q.1.1/d.k.a, q.1.c)) -
       C q.1*(d.k.g q).1) / d.k.a + C q.1*(d.k.g q).2.1 0*d.k.b := by
  have e : d.k.cov q 1 = -1+(d.k.g q).2.1 0 :=
    congrArg (· + _) (h.mixed d.kit).west
  have ci : C q.1 * q.1.west.I = q.1.I := by
    rw [h.deck.west_I, mul_inv_cancel_left₀ h.deck.Cpos.ne']
  rw [sigma, d.pull_time h, d.cov_t h, e, freq]
  have c : q.1.c*q.1.I = C q.1 := h.deck.crown.c_mul
  simp only [div_eq_mul_inv] at *
  karith [congrArg (fun y => y*d.k.f (d.k.time q, q.1.c)*d.k.a⁻¹) ci, congrArg (·*d.k.b) c]

theorem sig_cost : Price calm (d.k.sigma q) := by
  rw [d.sig_formula h]
  have i : Price calm (_-C q.1*(d.k.g q).1) :=
    ((h.deck.crown.I_exact.price.mul (d.f_variation (q.1.1/d.k.a)
      (d.k.time q, q.1.c))).mono (by eprice [])).sub
      (((C_price h).mul (d.grad_time h)).mono (by eprice []))
  exact ((i.div d.kit.feeA.low).mono (by karith)).add
    ((((C_price h).mul (d.grad_phi h)).mul d.fee).mono (by eprice []))

omit h in
theorem cov_x : ksp (d.k.cov q) = (d.bearing q).2.2+(d.k.g q).2.1 := by
  rw [cov, ksp_ktx, d.old_mom]

theorem cov_near : Price gain (ksp (d.k.cov q)-q.1.west.2.2) := by
  rw [d.cov_x, add_sub_right_comm]
  exact ((d.slip h).snd.snd.mono (by eprice [])).add (d.grad_x h)

theorem cov_cost : Price 0 (d.k.cov q) := by
  intro i; cases i using Fin.cases
  · rw [d.cov_t h]
    exact ((d.grad_time h).mono (by eprice [])).sub
      ((h.deck.belt.crown.I_exact.price.mul (d.f_price _)).mono (by karith))
  have e := ((d.cov_near h).mono (by eprice [] : 0 ≤ gain)).add (h.deck.box sound).well.mom
  rw [sub_add_cancel] at e
  exact e.apply _

theorem cov_radial : Price T.sVal (d.k.cov q 2) := by
  have t : Price T.sVal (q.1.west.2.2 1) := by
    kgrow [scaleCost, h.deck.west_pr, h.deck.belt.crown.I_exact]
  have e : Price T.sVal (ksp (d.k.cov q) 1-q.1.west.2.2 1) :=
    ((d.cov_near h).apply 1).mono (by eprice [])
  have i := e.add t
  rw [sub_add_cancel] at i
  exact i

theorem cov_gap : Price smooth (d.k.cov q - day.k.cov q) := by
  intro i; cases i using Fin.cases
  · rw [Pi.sub_apply, d.cov_t h, day.cov_t h, sub_sub_sub_comm, ← mul_sub, day_f,
      ← day_clock (day.k.time q) (d.k.time q, q.1.c), ← day_f]
    exact (d.g_gap h).fst.sub
      ((h.deck.belt.crown.I_exact.price.mul
        (d.f_gap (d.k.time q) (d.k.time q, q.1.c))).mono (by eprice []))
  have e : Price smooth (ksp (d.k.cov q) - ksp (day.k.cov q)) := by
    rw [d.cov_x, day.cov_x, add_sub_add_comm]
    exact ((d.slip_gap h).snd.snd.mono (by eprice [])).add (d.g_gap h).snd.fst
  exact e.apply _

omit h [Bridge] in
private theorem unit4 (j : Fin 4) : Price 0 (Pi.single j 1 : KV 4) := by
  intro i
  rw [Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

theorem pull_near : Price gain (ksp (d.k.pull q) - q.1.west.2.2) := by
  apply Price.sub_trans _ (d.cov_near h)
  intro i
  change Price _ (d.k.pull q i.succ - d.k.cov q i.succ)
  rw [d.pull_space h, surge]
  rw [add_sub_cancel_left]
  have t := correction_cost h (unit4 i.succ)
  have p := d.cov_cost h
  exact ((((p.apply 0).mul t.fst).add ((p.apply 1).mul t.snd)).mono (by karith)).sub
    (((d.cov_radial h).mul (changeY_cost (unit4 i.succ))).mono (by eprice []))

theorem pull_gap : Price smooth (ksp (d.k.pull q)-ksp (day.k.pull q)) := by
  intro i
  change Price _ (d.k.pull q i.succ-day.k.pull q i.succ)
  rw [d.pull_space h, day.pull_space h, surge, surge]
  rw [add_sub_add_comm, sub_sub_sub_comm, add_sub_add_comm, ← sub_mul, ← sub_mul, ← sub_mul]
  have t := correction_cost h (unit4 i.succ)
  have p := d.cov_gap h
  exact (p.apply i.succ).add
    (((((p.apply 0).mul t.fst).add ((p.apply 1).mul t.snd)).mono (by eprice [])).sub
      (((p.apply 2).mul (changeY_cost (unit4 i.succ))).mono (by eprice [])))

theorem mom_near : Price gain (d.k.mom q - q.1.2.2) := by
  have t := (C_price h).smul (d.pull_near h)
  have e : C q.1 • q.1.west.2.2 = q.1.2.2 := smul_inv_smul₀ h.deck.Cpos.ne' _
  rw [smul_sub, e, zero_add] at t
  exact t

theorem mom_gap : Price smooth (d.k.mom q - day.k.mom q) := by
  rw [mom, mom, ← smul_sub]
  exact ((C_price h).smul (d.pull_gap h)).mono (by karith)

end

/-! ## The resulting lens -/

theorem mom_cost (hz : standard.Deck z) : Price gain (d.k.lens.mom z - z.2.2) :=
  d.mom_near (d.ships.seat hz)

theorem sigma_cost (hz : standard.Deck z) : Price calm (d.k.lens.sigma z) :=
  d.sig_cost (d.ships.seat hz)

def lead (z : TS K) : TS K := (0, vec3 0 (standard.s*z.c) 0, 0)

theorem position (z) : d.k.lens.x z = z.2.1+(lead z).2.1+d.k.fix z := rfl

theorem soft (hz : standard.Deck z) : Price gain (d.k.lens.shift z-lead z) := by
  refine Price.pair ?_ (Price.pair ?_ ?_)
  · change Price _ (d.k.lens.sigma z-0-0)
    rw [sub_zero, sub_zero]
    exact (d.sigma_cost hz).mono (by eprice [])
  · change Price _ (d.k.lens.x z-_-_)
    rw [d.position, ← sub_add_eq_sub_sub, add_sub_cancel_left]
    exact d.fix_size hz
  · change Price _ (d.k.lens.mom z-z.2.2-0)
    rw [sub_zero]
    exact d.mom_cost hz

theorem base_mom (hz : standard.Deck z) :
    Price smooth (d.k.lens.mom z-day.k.lens.mom z) := by
  have s := d.ships
  have g {x} (m : x ∈ disc standard.w (d.k.fix z)) : standard.Board (z, x) :=
    ⟨hz, s.seat_disc (s.fix_size hz).le m⟩
  have a : Hol (fun x => d.k.mom (z, x)-z.2.2) (disc standard.w (d.k.fix z)) := by
    intro x i m
    have e : standard.Run (fun t => (z, x t)) :=
      ⟨fun _ h => g (m h), ⟨Arc.const _, fun _ => .self⟩, i⟩
    exact (e.cast d.stock).snd.snd.sub (.const _)
  have p := d.fix_gap hz
  have i := a.price_sub_disc (fun _ h => d.mom_near (g h)) mem_disc_self
    (mem_disc.mpr (p.sub_symm.high (by rw [w]; unfold width; eprice []))) p
  simp only [sub_sub_sub_cancel_right] at i
  exact (i.mono (by rw [w]; unfold width; eprice [])).sub_trans (d.mom_gap (day.ships.seat hz))

theorem base_gap (hz : standard.Deck z) : Price smooth (d.k.lens.base z-day.k.lens.base z) := by
  refine (((d.sigma_cost hz).sub (day.sigma_cost hz)).mono (by eprice [])).pair
    (Price.pair ?_ (d.base_mom hz))
  change Price _ (d.k.lens.x z-day.k.lens.x z)
  rw [d.position, day.position, add_sub_add_left_eq_sub]
  exact d.fix_gap hz

theorem shift_gap (hz : standard.Deck z) : Price smooth (d.k.lens.shift z-day.k.lens.shift z) := by
  unfold Lens.shift
  rw [sub_sub_sub_cancel_right]; exact d.base_gap hz

omit [Bridge] in
theorem lead_price (hz : z.Crown) : Price T.sVal (lead z) :=
  have b := Price.one.of_le hz.c_pos.le hz.c_le
  Price.pair .zero (.pair (TS.three .zero ((scaleCost.mul b).mono (by karith)) .zero) .zero)

theorem lead_hol (hz : z.Crown) : Hol lead (disc 0 z) :=
  fun _ a m =>
    have c := TS.fringe_c.hol TS.cozy_daylight hz a m
    Arc.pair (.const _) (.pair (TS.three (.const _) ((Arc.const _).mul c) (.const _)) (.const _))

theorem near (hz : standard.Deck z) : Price T.sVal (d.k.lens.shift z) := by
  have a := ((d.soft hz).mono (show T.sVal ≤ gain by eprice [])).add (lead_price hz.crown)
  rwa [sub_add_cancel] at a

theorem hol_base (hz : standard.Deep z) : Hol d.k.lens.base (disc width z) :=
  by rw [← w]; exact (d.ships.hol_base hz).mono (fun _ => Port.Mist.disc standard_scale)

theorem hol_shift (hz : standard.Deep z) : Hol d.k.lens.shift (disc width z) :=
  (d.hol_base hz).sub ((Hol.const _).pair Hol.id.snd)

omit [Bridge] in
theorem deep_disc (hz : standard.Deep z) {y} (g : y ∈ disc width z) : standard.Deep y :=
  hz.mist (Port.Mist.disc standard_scale (mem_disc.mp (w.symm ▸ g)))

theorem near_dif (hz : standard.Deep z) {v} (hv : Price 0 v) :
    Price (s 293) (difZ d.k.lens.shift z v) := by
  have i := hz.deck.crown
  have a := lead_hol i
  have b := a.price_difZ_disc (fun _ g => lead_price (i.near g)) mem_disc_self hv
  have c := d.hol_shift hz
  have e := (c.sub (a.mono (disc_anti Crest.width_pos.le))).price_difZ_disc
    (fun _ g => d.soft (deep_disc hz g).deck) mem_disc_self hv
  rw [(show HolAt d.k.lens.shift z from ⟨_, c⟩).difZ_sub (g:=lead) ⟨_, a⟩] at e
  rw [← sub_add_cancel (difZ _ z v) (difZ lead z v)]
  exact (e.mono (by unfold width; eprice [])).add (b.mono (by eprice []))

theorem fitsBase (hz : standard.Deep z) : FitsBase standard d.k.lens z := by
  have g := hz.deck
  refine ⟨?_, fun v p => ?_, ?_⟩
  · rw [standard_pow]
    kgrow [Cart.price_size.mpr (d.near g)]
  · rw [standard_pow]
    have q := Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _) p)
    kgrow [Cart.price_size.mpr (d.near_dif hz q)]
  rw [d.position, standard_pow]
  change |z.2.1 1 + standard.s*z.c + _ - _ - _| + _ < _
  rw [← sub_add_eq_sub_sub, add_sub_cancel_left]
  rw [standard_s]
  have p : Price gain (d.k.lens.mom z 1 - z.2.2 1) := (d.mom_cost g).apply 1
  kgrow [(d.fix_size g).apply 1, p]

theorem trim : Trim standard d.k :=
  ⟨fun _ => d.fitsFreq, fun _ h => d.fitsBase (standard_scale.deep h)⟩

theorem fixed_day (hz : standard.Deck z) (t φ) :
    day.k.lens.shift (z+TS.slide t φ)=day.k.lens.shift z :=
  day.ships.shift_slide hz (Helm.calm (day_moves t φ))

theorem variable_base (hz : standard.Deck z) (t φ) :
    Price smooth (d.k.lens.shift (z+TS.slide t φ)-d.k.lens.shift z) := by
  have i := d.shift_gap (hz.slide (TS.slide_drift t φ))
  rw [fixed_day hz] at i
  exact i.sub_trans (d.shift_gap hz).sub_symm

end Trip

/-! ## The two initial lenses -/

namespace Voyage
attribute [local instance] install

open Trip

theorem stationary : Legacy.static.Worthy standard := day.ships.echo.worth day.trim

theorem dawn_carries : Carries standard dawn.k dawn.r := ⟨dawn.ships, rfl⟩

theorem freq (z) (g : z ∈ standard.freqDom) :
    Legacy.static.freq z = Legacy.static.freq (0, z.2) ∧
    Price (0.69*s 800) (standard.lens.freq z-Legacy.static.freq z) := by
  rw [dawn_carries.sound.freq_eq g]
  constructor
  · change day.k.lens.freq _ = day.k.lens.freq _
    rw [day_freq]
    exact day_clock ..
  have i := Trip.sound.belt g
  exact (dawn.freq_gap (by kgrow [i.1, i.2])).mono (by eprice [])

theorem base (z) (g : z ∈ standard.tube) :
    (∀ t φ, Legacy.static.shift (Lens.send z t φ) = Legacy.static.shift z) ∧
    Price (0.69*s 800) (standard.lens.base z-Legacy.static.base z) := by
  rw [dawn_carries.sound.base_eq _ (standard_scale.deep g)]
  have i := standard_scale.deck g
  refine ⟨fun t φ => ?_, (dawn.base_gap i).mono (by eprice [])⟩
  rw [send_eq]
  exact fixed_day i ..

theorem cargo : Across (fun p k => Ships p k (p.atWorld raw)) :=
  ships dawn.ships Future.stowed

theorem trims : Across Trim := trim cargo dawn.trim

end Voyage

/-! ## Persistent quietness -/

open ZoomCalc.Cart
namespace Helm

section
variable [Zoom]
omit [Bridge]

/-- Comparing each frequency to its time-zero value; comparing the map to
the one at zero time and longitude. The last clauses allow use of the
low cutoff (and access to the donor bands above it). -/
def Peace (p : Port) (k : Helm K) : Prop :=
  (∀ q ∈ p.freqDom, |k.freq q-k.freq (0, q.2)| < p.pow (1.9*s 800)) ∧
  ∀ z ∈ p.tube,
    size (k.lens.shift z-k.lens.shift (quiet z)) < p.pow (1.9*s 800)/2 ∧
    |(k.old z).c - z.c| < 0.0001 ∧ |(k.old z).I - z.west.I| < 0.0001

omit [Request] [Design] [Block] in
theorem quiet_slide (z) (a b) : quiet (z+TS.slide a b)=quiet z := by
  have i := TS.slide_drift a b
  unfold quiet
  rw [i.add_r, i.add_y, i.add_p]

theorem quiet_tube {p : Port} {z} (g : z ∈ p.tube) : quiet z ∈ p.tube := g

end

theorem peace_start : Peace standard Voyage.first := by
  change Peace _ Trip.dawn.k
  unfold Peace
  rw [standard_pow]
  constructor
  · intro q _
    exact ((Trip.dawn.variation 0 q).high (by eprice [])).abs_lt_mon
  intro z g
  have a := Trip.dawn.variable_base (standard_scale.deck (quiet_tube g)) z.1 (z.2.1 0)
  rw [← wake, split_wake] at a
  have n := Trip.dawn.mixed_near (Trip.dawn.ships.seat (standard_scale.deck g))
  change High _ ((Trip.dawn.k.old z).c-z.c) ∧ High _ ((Trip.dawn.k.old z).I-z.west.I) at n
  exact ⟨by kgrow [price_size.mpr a], by kgrow [n.1], by kgrow [n.2]⟩

variable [Zoom] {p : Port} {k : Helm K} {r : Hy (Helm ℝ)}
  {z : TS K} {q : K × K}

namespace Ships
variable (H : Ships p k r)
include H

theorem cabin_old (g : p.Deck z) : Cabin (k.old z) := (H.seat g).mixed H.toKit

theorem old_slide (g : p.Deck z) {a b} (l : p.lattice a b) :
    k.old (z+TS.slide a b) = k.old z + k.move a b := by
  rw [old, H.sit_slide g (calm (H.lattice l))]
  exact (calm (H.lattice l)).mixed (H.seat g)

theorem draw_old (d : p.Deep z) :
    DrawsAt k.old (fun y => r.mixedR (r.sitR y)) z :=
  (H.draw_mixed (H.seat d.deck)).comp (H.draw_sit d)

end Ships
end Helm

namespace Voyage
open scoped ZSignal

theorem peace : Across Peace := by
  apply sustain peace_start
  apply cargo.mono
  intro _ p k H
  have hp := H.toScale
  unfold Peace
  apply Flashes.both
  · apply Flashes.freq H.toSound
    · intro q g a b l
      rw [show q+(a, 0)=(q.1+a, q.2) from Prod.ext rfl (add_zero _),
        lull_freq (.inl (H.lattice l)) (H.within g)]
      exact id
    intro q g x r
    have A := (H.draw_freq (H.within g)).reads r
    have B := (H.draw_freq (x:=(0, q.2)) (H.within g)).reads (Reads.zero.pair r.snd)
    zsignal [A, B, H.reads_pow]
  intro _
  apply Flashes.tube H.toSound
  · intro z g a b l
    have d := H.deck g
    have t := TS.slide_drift a b
    have e : (k.move a b).Drift := TS.slide_drift ..
    rw [quiet_slide, H.shift_slide d (calm (H.lattice l)), H.old_slide d l,
      e.c_add, e.I_add, t.c_add, t.west_add, t.I_add]
    exact id
  intro z g x r
  have d := H.deep g
  have b := d.deck.crown
  have e := (H.cabin_old d.deck).chest.crown
  have v := (H.draw_old d).reads r
  have i := (H.draw_shift d).reads r
  have w : Reads (quiet z) (quiet x) :=
    Reads.zero.pair (.pair (TS.three .zero (r.snd.fst 1) (r.snd.fst 2)) r.snd.snd)
  have j := (H.draw_shift (H.deep (quiet_tube g))).reads w
  zsignal [(i.sub j).size, H.reads_pow, (draw_c e).reads v, (draw_c b).reads r,
    (draw_I e).reads v, (draw_I d.deck.belt.crown).reads ((draw_west b).reads r), readsScientific]
  karith

attribute [local instance] install

/-- With a view to the persistent legacy: the underlying donor,
kit realizing its re-reading, and strict bounds between them. -/
structure InTow [Zoom] (p : Port) (k : Helm K) : Prop
    extends Carries p k (p.atWorld raw) where
  trim : Trim p k
  peace : Peace p k

theorem inTow : Across InTow :=
  ((cargo.and trims).and peace).mono (fun _ _ i => ⟨⟨i.1.1, rfl⟩, i.1.2, i.2⟩)

namespace InTow

variable [Zoom] {p : Port} {k : Helm K}
  (H : InTow p k)
include H
variable {z : TS K} {q : K × K}

theorem worthy : p.lens.Worthy p := H.sound.worth H.trim

theorem freq_variation (g : q ∈ p.freqDom) :
    |p.lens.freq q-p.lens.freq (0, q.2)| ≤ p.pow (1.9*s 800) := by
  rw [H.sound.freq_eq g, H.sound.freq_eq (q:=(0, q.2)) g]
  exact (H.peace.1 _ g).le

theorem variation (g : z ∈ p.tube) (t φ) :
    size (p.lens.shift (Lens.send z t φ)-p.lens.shift z) ≤ p.pow (1.9*s 800) := by
  have i := Port.tube_slide g (TS.slide_drift t φ)
  rw [send_eq, H.sound.shift_eq (H.deep i), H.sound.shift_eq (H.deep g)]
  have a := (H.peace.2 _ i).1
  have b := (H.peace.2 _ g).1
  rw [quiet_slide] at a
  rw [← sub_sub_sub_cancel_right _ _ (k.lens.shift (quiet z))]
  rw [sub_eq_add_neg]
  exact (size_add_le _ _).trans (by rw [size_neg]; karith [a, b])

theorem freq_low (g : q ∈ p.freqDom) (c : q.2 ≤ 0.11) :
    p.lens.freq q = p.lens.freq (0, q.2) := by
  rw [H.sound.freq_eq g, H.sound.freq_eq (q:=(0, q.2)) g]
  have i : k.lull (-q.1) 0 q.2 := .inr (by karith [c])
  have e := lull_freq i (H.within g)
  rw [add_neg_cancel] at e
  exact e.symm

theorem low (g : z ∈ p.tube) (c : z.c ≤ 0.11) (t φ) :
    p.lens.shift (Lens.send z t φ)=p.lens.shift z := by
  have i := Port.tube_slide g (TS.slide_drift t φ)
  rw [send_eq, H.sound.shift_eq (H.deep i), H.sound.shift_eq (H.deep g)]
  refine H.shift_slide (H.deck g) ⟨.inr (show z.c ≤ _ by karith [c]), .inr ?_⟩
  have n := (abs_lt.mp (H.peace.2 _ g).2.1).2
  exact show (k.old z).c ≤ _ by karith [c, n]

end InTow
end Voyage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
