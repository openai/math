module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.BoothTrail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Chamber mechanics: effects of a motion on fan tape readings

We want to keep a width and frequency condition while computing,
in particular through motions (ADS demit). This module provides
the `EchoTheory` instance for that part of the calculation.

* Link: motion on an observation cone (root `o`).
  Keeping the same ping, we can look through the whole cone.
  Hop: live short chord.
* Child width control in pocket coordinates, also at the
  tapering depths of the chamber floor.
* Physical frame estimates through a hop; two slope estimates
  (dominant constants from the frame at the root).
* Hop.child_move: through a hop at fixed gap, width control
  also in active clock coordinates.
* Hop.doppler: along small gap changes close to frequency
  scale, very accurate phase increments.
* Passing to colors and the blank frequency.
* Resolving axial oscillation: vanish by nonstationary phase,
  or handle only very small gaps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Encore

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped XPay KArith

open ZoomCalc T.Glide E.Place Pict
open SetUp Geo.Echo
open scoped Matrix

section

variable [Zoom] [Request] [Design] [Forecast]

variable {p : SetUp}

/-! ## A ping on the whole observation cone -/

abbrev fog (p : SetUp) : ℝ := width p.t.y

/-- Fixed pose; x and Y fees exactly as on the cone. -/
def chair (p : SetUp) (q : K4) : Stool :=
  ⟨q 2, q 3, time p.t.y, p.bandFee q + fog p, p.t.db + fog p⟩

theorem chair_self {q} : q ∈ (chair p q).rows := ⟨mem_disc_self, mem_disc_self⟩

variable {o n n' : Spot}

theorem chair_cone (d : n ∈ p.cone o) :
    n.q ∈ (chair p o.q).rows := ⟨d.2.2 2, d.2.2 3⟩

abbrev Chord (p : SetUp) (o : Spot) (m : Ping) (H : ℝ) (e : Move Sky) :=
  m.Short p.t.b.pocketChart (chair p o.q) (fog p) H p.t.db p.t.L
    (Clip.legL p.b.z) (Clip.CheckL p.t.b p.b.z) e

abbrev GlidePath (p : SetUp) (o : Spot) (m : Ping) (H : ℝ) (e : Move Sky) :=
  m.Long p.t.b.pocketChart (chair p o.q) (fog p) H
    (Clip.legA p.t.b p.b.z) (Clip.CheckA p.t.b) e

structure Link (p : SetUp) (o : Spot) (m : Ping) (H : ℝ) (e : Move Sky) : Prop where
  ok : p.OK
  shelf : p.Shelf o.q
  path : Chord p o m H e ∨ GlidePath p o m H e

/-- Live short chord, allowing the whole ride. -/
structure Hop (p : SetUp) (o : Spot) (m : Ping) (H : ℝ) (e : Move Sky) : Prop
    extends Link p o m H e where
  short : Chord p o m H e
  awake : m.Awake (chair p o.q)

variable {m : Ping} {H : ℝ} {e : Move Sky}
variable {q : K4}

/-- Outside the protected aperture. -/
def Out (p : SetUp) (q : K4) : Prop := ¬p.t.d.Ap p.t.b 500 (q 3)

theorem Out.no (k : Out p q) : ¬p.Porch q :=
  fun a => k (a.mono p.t.Δ_pos.le (by norm_num))

theorem within : Frame.within (2*p.t.L) (q 2) ↔ Fuzzy (q 2) (2*p.t.L) :=
  Frame.within_iff (mul_nonneg (by norm_num) p.t.L_pos.le)

section

variable (s : p.OK)
include s

theorem dial : p.b.z.dial = p.t.d := s.lawful.dial

theorem span : Clip.span p.b.z = p.t.db := by
  have d := Clip.ld_price p.b.z
  rw [dial s] at d
  exact mul_left_cancel₀ (by norm_num) (d.uniq p.t.L_exact)

theorem fog_le : Clip.ζ p.b.z ≤ fog p := by
  rw [Clip.ζ, s.lawful.old_page, s.fee]
  change p.t.f / (p.t.y.page.v 244.35 : ℝ) ≤ width p.t.y
  xpay p.t.y.pos []

theorem range (a : p.Shelf q) : Clip.InRange p.b.z (q 2) := by
  refine (s.lawful.inRange_iff _).mpr ⟨((p.scene.wake_iff s.valid).mp a.1).trans_right ?_,
    within.mp a.2⟩
  exact mul_le_mul (by norm_num) (p.scene.floor_bounds s.valid _).2
    (p.scene.floor_pos s.valid _).le (by norm_num)

theorem out_floor (g : Out p q) :
    p.scene.floor p.scene.span (q 3) = p.scene.lip :=
  p.scene.floor_outer s.valid fun a => g (a.mono p.t.Δ_pos.le (by norm_num))

private theorem x_floor (g : Out p q) : Clip.X p.b.z (q 2) ≤ p.bandFee q := by
  apply Price.le _ (s.radius_exact q).low
  have x := (Clip.exact_X p.b.z (q 2)).price
  rw [dial s] at x
  have b := x.of_le p.t.a_pos.le (le_max_right ..)
  rw [SetUp.radius, out_floor s g]
  cases max_choice (q 2) p.scene.lip with
  | inl e => exact e.symm ▸ Clip.price_X _ _
  | inr e =>
    rw [e]
    change Price _ (1e4*p.t.d.a)
    zprice [b]

private theorem chair_r (a : p.Shelf q) :
    (Clip.alcove p.t.b p.b.z (q 2) (q 3)).r ≤ (chair p q).r := by
  dsimp only [Clip.alcove, chair]
  rw [dial s, span s]
  exact add_le_add (by split; exact s.bandFee_lo a; exact x_floor s ‹_›) (fog_le s)

private theorem chair_s :
    (Clip.alcove p.t.b p.b.z (q 2) (q 3)).s ≤ (chair p q).s :=
  add_le_add (span s).le (fog_le s)

private theorem rows (a : p.Shelf q) :
    (chair p q).rows ⊆ (Clip.alcove p.t.b p.b.z (q 2) (q 3)).rows :=
  Stool.rows_subset Stool.center_mem (chair_r s a) (chair_s s)

theorem flat {f} (c : f ∈ p.s.air.cue) (a : p.Shelf o.q) :
    (∀ i, f i (p.t.b.pocketChart o.q) = f 0 (p.t.b.pocketChart o.q)) ∧
    Hol (fun x : Spot => f 0 (p.t.b.pocketChart x.q)) (p.cone o) := by
  have i : Clip.ζ p.b.z ≤ time p.t.y :=
    (fog_le s).trans (show width p.t.y ≤ _ by xpay p.t.y.pos [])
  have v := (s.lawful.arcade.cue c _ _ (range s a)).mono
    (rows s a) (Stool.fee_le i (chair_r s a) (chair_s s))
  exact ⟨fun _ => v.still _ _ chair_self,
    (v.hol 0 chair_self).comp Hol.id.snd.snd (fun _ d => d.2.2)⟩

theorem link (c : e ∈ p.s.air.move) (a : p.Shelf o.q) : ∃ m H, Link p o m H e := by
  have i := range s a
  rcases s.lawful.arcade.move c with ⟨H, -, h⟩|⟨-, H, h⟩
  · obtain ⟨m, b⟩ := h _ (o.q 3) i
    have k := b.mono (Clip.rates_short ..)
      ((rows s a).trans (Clip.alcove_rows_subset i))
      ((Clip.ζL_lt_ζ _).le.trans (fog_le s))
    rw [dial s, span s] at k
    exact ⟨m, H, s, a, .inl k⟩
  · obtain ⟨m, b⟩ := h _ (o.q 3) i
    exact ⟨m, H, s, a, .inr (b.mono (rows s a)
      ((Clip.ζA_lt_ζ _).le.trans (fog_le s)))⟩

end

/-! ## Short chord estimates -/

theorem Link.spec (r : Link p o m H e) :
    m.Spec p.t.b.pocketChart (chair p o.q) (fog p) H (fun _ _ => True) e := by
  rcases r.path with a|a <;> exact a.toSpec.weaken (fun _ _ _ _ => trivial)

theorem Link.rates (r : Link p o m H e) : Rates (chair p o.q) (fog p) p.t.db :=
  ⟨p.width_pos.le, show width p.t.y < _ by xpay p.t.y.pos [],
    add_le_add (r.ok.bandFee_lo r.shelf) le_rfl, le_rfl⟩

theorem Link.sees [ArcTheory] [ElemTheory] (r : Link p o m H e)
    (d : n ∈ p.cone o) : p.Shelf n.q :=
  r.ok.cone_shelf r.shelf d

theorem Link.close [ArcTheory] [ElemTheory] (r : Link p o m H e)
    (d : n ∈ p.cone o) (d' : n' ∈ p.cone o) : n' ∈ p.cone n :=
  (r.ok.cone_move d).symm ▸ d'

variable {h : K}

private theorem shallow_x (s : p.OK) (a : p.Shelf q) : Price (p.bandFee q) (q 2) := by
  have b : p.scene.base (q 3) ≤ p.radius q :=
    (mul_le_of_le_one_left (p.scene.floor_pos s.valid _).le (by norm_num)).trans (le_max_right ..)
  rcases le_total 0 (q 2) with j|j
  · exact (s.radius_exact q).price.of_le j (le_max_left ..)
  · have w := ((p.scene.wake_iff s.valid).mp a.1).trans_right b
    simpa using (w.price (neg_nonneg.mpr j) (s.radius_exact q).price).neg

namespace Hop

variable (r : Hop p o m H e)
include r

theorem ride : m.Ride (chair p o.q) (fog p) p.t.db (Clip.CheckL p.t.b p.b.z) :=
  r.short.ride r.awake

theorem toll (d : n ∈ p.cone o) (w : m.weight n.q h ≠ 0) : Price p.t.db h :=
  (r.toLink.spec.exact_price (chair_cone d) w).price.mono r.short.le_gap

theorem drift (d : n ∈ p.cone o) (ph : Price p.t.db h) :
    Price p.t.db (m.child n.q h - n.q) :=
  r.ride.drift (r.toLink.rates.wide (chair_cone d)) le_rfl ph

private theorem y (d : n ∈ p.cone o) (ph : Price p.t.db h) :
    High p.t.dfee (m.child n.q h 3 - n.q 3) :=
  ((r.drift d ph).apply 3).high (by xpay p.t.y.pos [])

theorem porch (d : n ∈ p.cone o) (ph : Price p.t.db h) :
    p.Porch (m.child n.q h) ↔ p.Porch n.q :=
  ⟨fun a => a.perturb p.t.Δ_pos.le p.t.Δ_exact.low (r.y d ph).sub_symm,
    fun a => a.perturb p.t.Δ_pos.le p.t.Δ_exact.low (r.y d ph)⟩

variable [ArcTheory] [ElemTheory]

theorem depth (d : n ∈ p.cone o) (ph : Price p.t.db h) :
    Price (2*p.t.db) (m.child n.q h 2) := by
  have a := r.ride.x (r.toLink.rates.chord (chair_cone d)) le_rfl ph
  rw [← two_mul] at a
  simpa using a.add (r.ok.depth (r.toLink.sees d))

theorem shelf_child (d : n ∈ p.cone o) (w : m.weight n.q h ≠ 0) :
    p.Shelf (m.child n.q h) := by
  obtain ⟨i, a⟩ := r.short.legal (chair_cone d) w
  refine ⟨(p.scene.wake_iff r.ok.valid).mpr ?_, within.mpr ((r.ok.lawful.inRange_iff _).mp i).2⟩
  rcases le_total 0 (m.child n.q h 2) with j|j
  · exact .of_le ((neg_nonpos.mpr j).trans (p.scene.base_pos r.ok.valid _).le)
  · have b := a (j.trans (mul_nonneg (by norm_num) (Clip.ld_pos _).le))
    exact (((p.scene.wake_iff r.ok.valid).mp (r.toLink.sees d).1).trans_left
      (neg_le_neg b)).trans (p.scene.base_fuzzy r.ok.valid (r.y d (r.toll d w)).sub_symm)

/-- Crucial for x-drift estimates at tapering floors. -/
theorem fees (d : n ∈ p.cone o) (w : m.weight n.q h ≠ 0) :
    p.bandFee (m.child n.q h) ≤ p.bandFee n.q ∧ p.bandFee (m.child n.q h) ≤ H+p.t.db := by
  rcases le_or_gt (p.bandFee (m.child n.q h)) (2*p.t.db) with l|l
  · exact ⟨l.trans (r.ok.bandFee_lo (r.toLink.sees d)),
      l.trans (by rw [two_mul]; exact add_le_add r.short.le_gap le_rfl)⟩
  have x := shallow_x r.ok (r.shelf_child d w)
  have b : Low (2*p.t.db) (1e-8*p.t.L) := by zprice [p.t.L_exact]
  have g := (x.high l).abs_lt b
  rw [abs_of_pos (mul_pos (by norm_num) p.t.L_pos)] at g
  obtain ⟨a, k⟩ := r.short.gap (chair_cone d) w (.inr ((le_abs_self _).trans g.le))
  have i : Fuzzy (p.radius n.q) (p.radius (m.child n.q h)) := by
    unfold SetUp.radius
    rcases max_choice (n.q 2) (p.scene.floor p.scene.span (n.q 3)) with v|v <;> rw [v]
    · exact .of_le (a.le.trans (le_max_left ..))
    · exact (p.scene.floor_fuzzy r.ok.valid
        (r.y d (r.toll d w)).sub_symm).trans_right (le_max_right ..)
  have j := (i.price (r.ok.radius_pos _).le
    (r.ok.radius_exact _).price).le (r.ok.radius_exact _).low
  exact ⟨j, (x.sub ((shallow_x r.ok (r.toLink.sees d)).mono j)).le k.low⟩

end Hop

private theorem x_cone (d : n' ∈ p.cone n) :
    High (p.bandFee n.q + fog p) (n'.q 2 - n.q 2) :=
  d.2.2 2

private theorem y_cone (d : n' ∈ p.cone n) :
    High (p.t.db + fog p) (n'.q 3 - n.q 3) :=
  d.2.2 3

private theorem fog_zero (ph : Price p.t.db h) :
    h ∈ disc (fog p) 0 := by
  rw [mem_disc, sub_zero]
  exact ph.high (show width _ < _ by xpay p.t.y.pos [])

namespace Hop

variable [ArcTheory] [ElemTheory] (r : Hop p o m H e)
include r

private theorem x_drift (d : n ∈ p.cone o) (d' : n' ∈ p.cone o) (ph : Price H h) :
    High (H+p.t.db+fog p) ((m.child n'.q h 2 - n'.q 2) - (m.child n.q h 2 - n.q 2)) := by
  let U := ((chair p o.q).dress (2*p.t.db) p.t.db).rows
  have R := r.toLink.rates
  have sub : U ⊆ ((chair p o.q).dress (fog p) (fog p)).rows :=
    Stool.rows_subset Stool.center_mem (R.lt.le.trans
      (le_mul_of_one_le_left R.pos.le one_le_two)) R.lt.le
  have g : Hol (fun q => m.child q h 2 - q 2) U :=
    ((r.ride.hol.comp (Hol.id.pair (.const _)) (fun _ i => ⟨sub i,
      fog_zero (ph.mono r.short.le_gap)⟩)).apply 2).sub (Hol.id.apply 2)

  have k := r.toLink.close d d'
  obtain ⟨a, da, x⟩ := x_cone k
  obtain ⟨b, db, y⟩ := y_cone k
  let c := min (a - 2*p.t.db) (b - p.t.db)
  have dc : fog p < c :=
    lt_min (lt_sub_iff_add_lt'.mpr ((add_le_add
      (r.ok.bandFee_lo (r.toLink.sees d)) le_rfl).trans_lt da))
        (lt_sub_iff_add_lt'.mpr db)
  have px : Price (2*p.t.db) (mon (-c) * (n'.q 2 - n.q 2)) :=
    ((Price.mon _).mul x).mono (by
      rw [← sub_eq_neg_add]; exact le_sub_comm.mp (min_le_left ..))
  have py : Price p.t.db (mon (-c) * (n'.q 3 - n.q 3)) :=
    ((Price.mon _).mul y).mono (by
      rw [← sub_eq_neg_add]; exact le_sub_comm.mp (min_le_right ..))
  refine (g.price_sub_scaled (q := c) (fun z i => r.ride.x i r.short.le_gap ph)
    (R.chord (chair_cone d')) (R.chord (chair_cone d)) ?_).high (by gcongr)
  intro t ht
  exact ⟨disc_subset (R.chord (chair_cone d)).1 (mapsTo_line_disc _ px ht),
    disc_subset (R.chord (chair_cone d)).2 (mapsTo_line_disc _ py ht)⟩

end Hop

abbrev cabin (p : SetUp) (q : K4) :=
  box ![time p.t.y, time p.t.y, p.bandFee q + fog p, p.t.db + fog p] q

private theorem into {x y : K4} (d : n' ∈ p.cone n)
    (dx : High (p.bandFee x + fog p) (y 2 - x 2))
    (a : x 3 = n.q 3 + h) (b : y 3 = n'.q 3 + h)
    (g : High (time p.t.y) ((y - n'.q) - (x - n.q))) :
    y ∈ cabin p x := by
  rw [sub_sub_sub_comm] at g
  have f i (k : High (time p.t.y) (n'.q i - n.q i)) :
      High (time p.t.y) (y i - x i) := by
    have w := g.apply i
    simp only [Pi.sub_apply] at w
    simpa using w.add k
  intro i
  fin_cases i
  · exact f 0 (d.2.2 0)
  · exact f 1 (d.2.2 1)
  · exact dx
  · change High _ (y 3 - x 3)
    rw [a, b, add_sub_add_right_eq_sub]
    exact y_cone d

theorem Hop.move [ArcTheory] [ElemTheory] (r : Hop p o m H e)
    (d : n ∈ p.cone o) (w : m.weight n.q h ≠ 0) (d' : n' ∈ p.cone o) :
    m.child n'.q h ∈ cabin p (m.child n.q h) := by
  have j := r.toLink.close d d'
  have ph := r.toll d w
  refine into j ?_ (r.ride.y (chair_cone d) ph) (r.ride.y (chair_cone d') ph)
    (((r.drift d' ph).sub (r.drift d ph)).high (by xpay p.t.y.pos []))
  have g := r.x_drift d d' (r.short.exact_price (chair_cone d) w).price
  rw [sub_sub_sub_comm] at g
  have b := r.fees d w
  simpa using (g.mono (add_le_add b.2 le_rfl)).add
    ((x_cone j).mono (add_le_add b.1 le_rfl))

/-! ## Both types of motion -/

namespace Link

variable [ArcTheory] [ElemTheory] (r : Link p o m H e)
include r

/-- For either type of motion, child stays in the chamber and
in the same porch class. Moreover, under a movement of observation
at fixed gap (through the cone anchored at o), the child stays in its
assigned widths, even through points of zero weight. -/
theorem path_child (d : n ∈ p.cone o) (w : m.weight n.q h ≠ 0) :
    p.Shelf (m.child n.q h) ∧
    (p.Porch (m.child n.q h) ↔ p.Porch n.q) ∧
    (p.Porch n.q → Hop p o m H e) ∧
    ∀ n' ∈ p.cone o, m.child n'.q h ∈ cabin p (m.child n.q h) := by
  have i := chair_cone d
  rcases r.path with a|a
  · have k : Hop p o m H e := ⟨r, a, Ping.awake i w⟩
    exact ⟨k.shelf_child d w, k.porch d (k.toll d w), fun _ => k, fun _ => k.move d w⟩
  obtain ⟨b, c, -⟩ := a.legal i w
  rw [dial r.ok] at b c
  change Out p n.q at b
  change Out p (m.child n.q h) at c

  have near : m.Near (chair p o.q) (fog p) H h := Ping.near i w
  have x := a.x i near
  have g := (out_floor r.ok c).trans (out_floor r.ok b).symm
  refine ⟨?_, iff_of_false c.no b.no, fun k => (b.no k).elim, ?_⟩
  · rw [Shelf, x, Frame.wake, Frame.base, g]
    exact r.sees d
  have v : p.bandFee (m.child n.q h) = p.bandFee n.q := by
    change RoadRates.price (p.radius _) = RoadRates.price (p.radius _)
    rw [SetUp.radius, x, g]
  intro n' d'
  have i' := chair_cone d'
  have j := r.close d d'
  have dx : High (p.t.db + fog p) (n'.q 2 - n.q 2) :=
    (x_cone j).mono (add_le_add
      ((le_mul_of_one_le_left p.t.db_pos.le one_le_two).trans
        (r.ok.bandFee_lo (r.sees d))) le_rfl)
  have dy := y_cone j
  have u := a.variation i i' near dx dy
  rw [add_sub_cancel_right] at u
  exact into j (by rw [v, x, a.x i' near]; exact x_cone j)
    (a.y i near) (a.y i' near) (u.mono (by xpay p.t.y.pos []))

omit [ArcTheory] [ElemTheory] r in
private theorem hol_probe (h) :
    Hol (fun t : Spot => (t.q, (h : K))) (p.cone o) :=
  Hol.id.snd.snd.pair (.const _)

omit [ArcTheory] [ElemTheory] in
theorem hol_weight (h) : Hol (fun t : Spot => m.weight t.q h) (p.cone o) :=
  (r.spec.weight_hol h).comp (hol_probe h)
    (fun _ d => ⟨chair_cone d, mem_disc_self⟩)

omit [ArcTheory] [ElemTheory] in
theorem hol_child (d : n ∈ p.cone o) (w : m.weight n.q h ≠ 0) :
    Hol (fun t : Spot => m.child t.q h) (p.cone o) :=
  (r.spec.child_hol (Ping.near (chair_cone d) w)).comp
    (hol_probe h) (fun _ c => ⟨chair_cone c, mem_disc_self⟩)

end Link

/-! ## The local frame -/

abbrev frame (p : SetUp) (q : K4) := Geo.Meridian.ortho (p.t.b.gPocket q)

/-- A triangular frame close to identity. -/
structure Oriented (g F : KMat 4 4) : Prop extends Lamp.Triad g F where
  bound (i j) : |F i j - (1 : KMat 4 4) i j| ≤ 0.01

/-- Unit-Y meridional short-ride direction, in triangular frame
components. The two small components have different statuses. -/
structure Tangent (F : KMat 4 4) (d : ℝ) (u v : K4) : Prop where
  eq : F *ᵥ v = u
  price : Price 0 v
  axial : v 1 = 0
  y : Price d (v 3 - (F 3 3)⁻¹)
  t : Price (2*d) (v 0 - v 3)

section
omit [Request] [Design] [Forecast]

private theorem mink_eq : Geo.Meridian.mink = keta 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

variable {g F : KMat 4 4} {d : ℝ} {u : K4}

private theorem low {x : K} (k : 0.5 ≤ x) : Low 0 x :=
  (show Low 0 (0.5:K) by zprice []).of_abs_le
    (by rw [abs_of_pos (by norm_num : (0:K) < 0.5)]; exact k.trans (le_abs_self _))

private theorem half (i : Fin 4) (k : |F i i - (1 : KMat 4 4) i i| ≤ 0.01) :
    0.5 ≤ F i i := by
  rw [Matrix.one_apply_eq] at k
  karith [(abs_le.mp k).1]

private theorem oriented (k : Geo.Meridian.IsOrtho g) :
    Oriented g (Geo.Meridian.ortho g) where
  gram := k.basis.trans mink_eq
  axial := k.ez _ (by decide)
  fiber₀ := ⟨k.et_x, k.et_y⟩
  fiber₁ := ⟨k.ez _ (by decide), k.ez _ (by decide)⟩
  tangent := k.ey
  positive i := lt_of_lt_of_le (by norm_num) (half i (k.bound i i))
  bound := k.bound

namespace Oriented

variable (f : Oriented g F)
include f

theorem price : Price 0 F := by
  intro i j
  have p : Price 0 ((1 : KMat 4 4) i j) := by
    rw [Matrix.one_apply]
    split <;> zprice []
  have k := (show Price 0 (0.01:K) by zprice []).of_abs_le
    ((f.bound i j).trans (le_abs_self _))
  simpa using k.add p

theorem diag (i) : ExactPrice 0 (F i i) :=
  ⟨f.price.entry _ _, low (half i (f.bound i i))⟩

private theorem solve (u) : ∃ v, F *ᵥ v = u := by
  have k : (Fᵀ*g*F).det ≠ 0 := by
    rw [f.gram, keta, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by split <;> norm_num)
  rw [Matrix.det_mul] at k
  exact ⟨F⁻¹ *ᵥ u, by rw [Matrix.mulVec_mulVec,
    F.mul_nonsing_inv (right_ne_zero_of_mul k).isUnit, Matrix.one_mulVec]⟩

variable {v : K4}

private theorem light (eq : F *ᵥ v = u)
    (z : (g *ᵥ u) 1 = 0) (n : u ⬝ᵥ (g *ᵥ u) = 0) :
    v 1 = 0 ∧ (v 0 + v 3)*(v 0 - v 3) = (v 2)^2 := by
  have b : keta 4 *ᵥ v = Fᵀ *ᵥ (g *ᵥ u) := by
    rw [← eq, Matrix.mulVec_mulVec (F *ᵥ v), Matrix.mulVec_mulVec, f.gram]
  have i : v 1 = 0 := by
    have e := congrFun b 1
    rw [keta, Matrix.mulVec_diagonal] at e
    change _ = Fᵀ 1 ⬝ᵥ (g *ᵥ u) at e
    simpa [dotProduct, Fin.sum_univ_four, f.axial, f.fiber₁, z] using e
  refine ⟨i, ?_⟩
  have e : v ⬝ᵥ (keta 4 *ᵥ v) = 0 := by
    rw [b, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, eq, n]
  simp [keta, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal, i] at e
  linear_combination -e

private theorem future (dpos : 0 < d)
    (t : F 0 0 * v 0 + F 0 2 * v 2 + F 0 3 * v 3 = u 0)
    (tpos : 0.9 ≤ u 0) (x : Price d (v 2)) (y : Price d (v 3 - (F 3 3)⁻¹)) :
    Low 0 (v 0 + v 3) := by
  let a := u 0 + (F 0 0 - F 0 3)*(F 3 3)⁻¹
  have b : Low 0 a := by
    apply low
    have k := (abs_le.mp (f.bound 0 3)).2
    rw [Matrix.one_apply_ne (by decide : (0:Fin 4) ≠ 3)] at k
    exact le_add_of_le_of_nonneg ((by norm_num : (0.5:K) ≤ 0.9).trans tpos)
      (mul_nonneg (by karith [k, half _ (f.bound 0 0)]) (inv_pos.mpr (f.positive 3)).le)
  have e : F 0 0 * (v 0 + v 3) =
      a + ((F 0 0 - F 0 3)*(v 3 - (F 3 3)⁻¹) - F 0 2 * v 2) := by
    dsimp [a]
    rw [← t]
    ring
  have w := (((f.price.entry 0 0).sub (f.price.entry 0 3)).mul y).sub ((f.price.entry 0 2).mul x)
  have g := b.add (w.high (by simpa using dpos))
  rw [← e] at g
  have k := (f.diag 0).low.ne_zero
  simpa [mul_div_cancel_left₀ _ k] using g.div (f.price.entry 0 0) k

theorem direction (dpos : 0 < d) (t : 0.9 ≤ u 0)
    (x : Price d (u 2)) (y : u 3 = 1)
    (z : (g *ᵥ u) 1 = 0) (n : u ⬝ᵥ (g *ᵥ u) = 0) :
    ∃ v, Tangent F d u v := by
  obtain ⟨v, eq⟩ := f.solve u
  obtain ⟨i, j⟩ := f.light eq z n
  have a := congrFun eq 2
  have b := congrFun eq 3
  have c := congrFun eq 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, i, f.fiber₀, f.tangent, y] at a b c
  rw [← a] at x
  have dx := x.div (f.diag 2).low
  rw [mul_div_cancel_left₀ _ (f.positive 2).ne', sub_zero] at dx
  have l : F 3 3 * (v 3 - (F 3 3)⁻¹) = -(F 3 2 * v 2) := by
    rw [mul_sub, mul_inv_cancel₀ (f.positive 3).ne', ← b]; abel
  have dy := ((f.price.entry 3 2).mul dx).neg.div (f.diag 3).low
  rw [← l, mul_div_cancel_left₀ _ (f.positive 3).ne', sub_zero, zero_add] at dy
  have g := f.future dpos c t dx dy
  have h : Price (2*d) (v 0 - v 3) := by
    have q := (dx.pow 2).div g
    rw [← j, mul_div_cancel_left₀ _ g.ne_zero] at q
    simpa using q

  refine ⟨v, eq, ?_, i, dy, h⟩
  have k : Price 0 (v 3) := by
    have r : Price 0 (F 3 3)⁻¹ := by simpa using (f.diag 3).low.inv
    simpa using (dy.mono dpos.le).add r
  intro m
  fin_cases m
  · simpa using (h.mono (mul_nonneg (by norm_num) dpos.le)).add k
  · exact i.symm ▸ Price.zero
  · exact dx.mono dpos.le
  · exact k

end Oriented
end

/-! ## Freezing the frame

Across the cone and along short rides, after using T,Z slides. -/

section

variable (s : p.OK)
include s

private theorem pocket (x : Price (2*p.t.db) (q 2)) : q ∈ p.t.b.pocketBand :=
  s.valid.halo_band (p.t.db_halo₂ x)

private theorem close (a : q ∈ p.t.b.pocketBand) : Geo.Meridian.Close (p.t.b.gPocket q) :=
  ⟨s.regular.pocket_symm a, fun i j => by
    rw [mink_eq]; exact (s.regular.close a i j).trans (by norm_num)⟩

variable [Geo.OrthoTheory]

private theorem orient (a : q ∈ p.t.b.pocketBand) :
    Oriented (p.t.b.gPocket q) (frame p q) :=
  oriented (Geo.OrthoTheory.isOrtho (close s a))

theorem ori (x : Price (2*p.t.db) (q 2)) :
    Oriented (p.t.b.gPocket q) (frame p q) :=
  orient s (pocket s x)

variable [ArcTheory] {q' : K4}

private theorem variation (x : Price (2*p.t.db) (q 2)) (d : Price p.t.db (q'-q)) :
    Price (0.99*p.t.db) (frame p q' - frame p q) := by
  let U := disc (100*p.t.w) q
  have c {u} (k : u ∈ U) : u ∈ p.t.b.pocketBand := by
    apply s.valid.halo_band
    have b := ((mem_disc.mp k).apply 2).add (x.high (by xpay p.t.y.pos []))
    simp only [Pi.sub_apply, sub_add_cancel] at b
    exact b.mono (by xpay p.t.y.pos [])

  have h : Hol p.t.b.gPocket U :=
    (s.regular.pocket_reg.hol _ (pocket s x)).mono (disc_anti (by xpay p.t.y.pos []))
  have hol : Hol (frame p) U := fun _ a m =>
    Geo.OrthoTheory.arc (h a m) fun _ k => close s (c (m k))
  exact (hol.price_sub_disc (fun _ k => (orient s (c k)).price)
    (d.high (by xpay p.t.y.pos [])) mem_disc_self d).mono (by xpay p.t.y.pos [])

private theorem variation_xy [PocketTheory]
    (x : Price (2*p.t.db) (q 2)) (x' : Price (2*p.t.db) (q' 2))
    (y : Price p.t.db (q' 3 - q 3)) :
    Price (0.99*p.t.db) (frame p q' - frame p q) := by
  have e : frame p (slide (q 0-q' 0) (q 1-q' 1) q') = frame p q' := by
    unfold frame
    rw [s.regular.pocket_slide (pocket s x')]
  rw [← e]
  apply variation s x
  intro i
  fin_cases i <;> simp [slide]
  · change Price _ (q' 0 + (q 0 - q' 0) - q 0)
    simp
  · change Price _ (q' 1 + (q 1 - q' 1) - q 1)
    simp
  · change Price p.t.db (q' 2 - q 2)
    exact (x'.sub x).mono (by xpay p.t.y.pos [])
  · exact y

end

/-- What the two slope contracts will see. -/
structure Frost (p : SetUp) (o : Spot) (q u : K4) : Prop where
  ok : p.OK
  reference : Oriented (p.t.b.gPocket o.q) (frame p o.q)
  depth : Price (2*p.t.db) (q 2)
  local_frame : Oriented (p.t.b.gPocket q) (frame p q)
  changes : Price (0.99*p.t.db) (frame p q - frame p o.q)
  along : ∃ v, Tangent (frame p q) p.t.db u v

theorem Hop.frost [ArcTheory] [ElemTheory] [Geo.OrthoTheory] [PocketTheory]
    (r : Hop p o m H e) (d : n ∈ p.cone o) (ph : Price p.t.db h) :
    Frost p o (m.child n.q h) (m.velocity n.q h) := by
  have x := r.ok.depth r.shelf
  have x' := r.depth d ph
  have f := ori r.ok x'
  obtain ⟨y, t, z, N, dx⟩ := r.ride.valid (chair_cone d) ph
  rw [span r.ok] at dx
  refine ⟨r.ok, ori r.ok x, x', f, variation_xy r.ok x x' ?_,
    f.direction p.t.db_pos t.1 dx y z N⟩
  rw [r.ride.y (chair_cone d) ph, add_sub_right_comm]
  exact ((y_cone d).price.mono (le_add_of_nonneg_right p.width_pos.le)).add ph

namespace Frost

variable {u} (f : Frost p o q u)
include f

private theorem shift {q' : K4} (x : q' 2 = q 2)
    (e : p.t.b.gPocket q' = p.t.b.gPocket q) : Frost p o q' u := by
  have b : frame p q' = frame p q := congrArg Geo.Meridian.ortho e
  refine ⟨f.ok, f.reference, by rw [x]; exact f.depth, ?_, ?_, ?_⟩
  · rw [b, e]
    exact f.local_frame
  · rw [b]
    exact f.changes
  · rw [b]
    exact f.along

theorem sliding [PocketTheory] (t z) : Frost p o (slide t z q) u :=
  f.shift (by simp [slide]) (f.ok.regular.pocket_slide (pocket f.ok f.depth) _ _)

theorem deck [PocketTheory] {v} (k : Turn v) :
    Frost p o (q + Pi.single 3 (p.t.b.a*v)) u :=
  f.shift (by simp) (f.ok.regular.pocket_deck (pocket f.ok f.depth) k)

end Frost

/-! ## Two slope estimates

The short gap derivative of the clock has a common approximation
across the whole cone. And for an axial carrier there is a single
fast frequency along these rides. In fact one frequency works to
good accuracy even as we vary letters and sheets. -/

/-- Signal factor at a selected diagonal of the reference frame. -/
def signal (p : SetUp) (o : Spot) (i : Fin 4) (k : K) :=
  frame p o.q i i * ((1-k)*(frame p o.q 3 3)⁻¹)

/-- Axial frequency in the chosen units. -/
def gain (p : SetUp) (j : K) := j*p.t.b.pocketUnit/(p.t.l.h*3)

/-- Angular gap frequency for sound. -/
def rate (p : SetUp) (o : Spot) (j : K) := gain p j * signal p o 1 p.t.l.k

structure Fast (p : SetUp) (j : K) (S : ℝ) : Prop where
  price : ExactPrice (-S-0.8*p.t.db) (gain p j)
  bound : 100*p.t.db ≤ S

section
variable (s : p.OK)
include s

private theorem pitch : ExactPrice (0.4*p.t.db) (p.t.l.h*3) := by
  have k := (s.lamp.price.pow 2).mul (show ExactPrice 0 (3:K) by zprice [])
  unfold Lamp.h
  convert k using 1
  push_cast
  ring

private theorem dips :
    ExactPrice (0.8*p.t.db) (1-p.t.l.k) ∧ ExactPrice (0.8*p.t.db) (1-p.t.l.k⁻¹) := by
  have h : ExactPrice (0.8*p.t.db) (p.t.l.h^2) := by
    unfold Lamp.h
    convert (s.lamp.price.pow 2).pow 2 using 1
    push_cast
    ring
  have hs := h.price.high (show 0 < _ by xpay p.t.y.pos [])
  have pos : 0 ≤ 1 - p.t.l.h^2 :=
    sub_nonneg.mpr (by simpa using (hs.abs_lt ExactPrice.one.low).le)
  have k : ExactPrice 0 p.t.l.k := by
    unfold Lamp.k
    simpa using (ExactPrice.one.sub hs).sqrt pos
  have b : ExactPrice 0 (1+p.t.l.k) :=
    ⟨Price.one.add k.price, ExactPrice.one.low.of_abs_le (by
      rw [abs_one]
      exact (le_add_of_nonneg_right (K.sqrt_nonneg _)).trans (le_abs_self _))⟩
  have e : (1-p.t.l.k)*(1+p.t.l.k) = p.t.l.h^2 := by
    unfold Lamp.k
    linear_combination -K.sq_sqrt pos
  have x := h.div b
  rw [← e, mul_div_cancel_right₀ _ b.low.ne_zero, sub_zero] at x
  have y := x.neg.div k
  rw [neg_sub, sub_div, div_self k.low.ne_zero, one_div, sub_zero] at y
  exact ⟨x, y⟩

theorem fast (c : p.S.Clause) : ∃ S, Fast p (p.S.ax c) S := by
  have b : Low (2*p.t.w) p.t.b.pocketUnit := by
    simpa [mul_div_cancel_left₀ _ s.red_exact.low.ne_zero] using
      s.time_unit.div s.red_exact.price s.red_exact.low.ne_zero
  have k : Low (-101*p.t.db) (gain p (p.S.ax c)) := by
    refine (((s.carrier c).ax_low.mul b).div (pitch s).price (pitch s).low.ne_zero).mono ?_
    unfold Theater.slow
    split <;> xpay p.t.y.pos []
  obtain ⟨v, ev⟩ := exists_exact k.ne_zero
  refine ⟨-(v + 0.8*p.t.db), ?_, ?_⟩
  · simpa using ev
  · karith [p.t.db_pos, ev.price.le k]

end

private theorem signal_exact {g : KMat 4 4} (f : Oriented g (frame p o.q))
    (i) {k} (h : ExactPrice (0.8*p.t.db) (1-k)) :
    ExactPrice (0.8*p.t.db) (signal p o i k) := by
  simpa [signal] using (f.diag i).mul (h.mul (f.diag 3).inv)

variable {j : K} {S : ℝ}

theorem rate_exact [Geo.OrthoTheory] (s : p.OK) (a : p.Shelf o.q)
    (h : Fast p j S) : ExactPrice (-S) (rate p o j) := by
  simpa [rate] using h.price.mul (signal_exact (ori s (s.depth a)) 1 (dips s).1)

namespace Frost

variable {u v : K4} (f : Frost p o q u)
include f

private theorem y (t : Tangent (frame p q) p.t.db u v) :
    Price (0.99*p.t.db) (v 3 - (frame p o.q 3 3)⁻¹) := by
  have a := (f.local_frame.diag 3).low
  have b := (f.reference.diag 3).low
  have k := (f.changes.entry 3 3).neg.div (a.mul b)
  rw [Matrix.sub_apply, neg_sub, ← inv_sub_inv a.ne_zero b.ne_zero,
    add_zero, sub_zero] at k
  simpa using (t.y.mono (show 0.99*p.t.db ≤ _ by xpay p.t.y.pos [])).add k

/-- Unit-Y velocity and small radial component mean that
`v₀ - k v₃` is controlled principally by `1 - k`. -/
private theorem tilt (t : Tangent (frame p q) p.t.db u v) (i)
    {k} (h : ExactPrice (0.8*p.t.db) (1-k)) :
    Price (1.75*p.t.db) (frame p q i i * (v 0 - k*v 3) - signal p o i k) := by
  let b := (1-k)*(frame p o.q 3 3)⁻¹

  have x : Price (1.75*p.t.db) (v 0 - k*v 3 - b) := by
    rw [show v 0 - k*v 3 - b =
      (v 0 - v 3) + (1-k)*(v 3 - (frame p o.q 3 3)⁻¹) by dsimp [b]; ring]
    exact (t.t.mono (by xpay p.t.y.pos [])).add
      ((h.price.mul (f.y t)).mono (by xpay p.t.y.pos []))
  rw [← sub_add_sub_cancel _ (frame p q i i * b), ← mul_sub]
  change Price _ (_ + (frame p q i i * b - frame p o.q i i * b))
  rw [← sub_mul]
  exact ((f.local_frame.diag i).price.mul x |>.mono (zero_add _).symm.le).add
    (((f.changes.entry i i).mul (h.price.mul (f.reference.diag 3).low.inv)).mono
      (by xpay p.t.y.pos []))

/-- Clock slope, before applying M. -/
theorem lamp :
    Price (1.75*p.t.db)
      (difZ p.t.l.C q u - signal p o 0 p.t.l.k⁻¹) := by
  obtain ⟨v, t⟩ := f.along
  have d := f.ok.lamp.slope (f.depth.high (by xpay p.t.y.pos [])) f.depth
    f.local_frame.toTriad t.price
  rw [t.eq, div_eq_mul_inv, mul_comm (v 3)] at d
  have a := f.tilt t 0 (dips f.ok).2
  simpa using (d.mono (show 1.75*p.t.db ≤ _ by
    apply le_min <;> xpay p.t.y.pos [])).add a

/-- The carrier slope uses the axial index; the factor
`mult` depends on the frame. -/
theorem slope {c : p.S.Clause} (l : q ∈ p.t.window (p.S.ray c))
    (k : Fast p (p.S.ax c) S) :
    Price (-S+0.08*p.t.db)
      (difZ (p.t.base c) q u - rate p o (p.S.ax c)) := by
  obtain ⟨v, t⟩ := f.along
  let g := p.t.mult (frame p q) / p.S.ax c * difZ (p.t.base c) q u
  obtain ⟨b, db, err⟩ := (f.ok.carrier c).slope l f.local_frame.toTriad
  have d := err t.price
  rw [t.eq, t.axial, mul_zero, add_zero] at d
  let a := frame p q 1 1
  have da := f.local_frame.diag 1
  let ref := signal p o 1 p.t.l.k
  have dr := (signal_exact f.reference 1 (dips f.ok).1).price
  have pb : Price 0 b := by
    simpa using (db.mono (show 0 ≤ _ by xpay p.t.y.pos [])).add Price.one
  have x : Price (0.89*p.t.db) (a*g - ref) := by
    let x := v 0 - p.t.l.k * v 3
    rw [show a*g - ref = a*(g-b*x) + b*(a*x-ref) + (b-1)*ref by ring]
    exact (((da.price.mul d).mono (zero_add _).symm.le).add
      ((pb.mul (f.tilt t 1 (dips f.ok).1)).mono (by xpay p.t.y.pos []))).add
        ((db.mul dr).mono (by xpay p.t.y.pos []))

  have e : gain p (p.S.ax c) * (a*g) = difZ (p.t.base c) q u := by
    have hn := (f.ok.carrier c).ax_low.ne_zero
    have ha := da.low.ne_zero
    have hu := f.ok.regular.pocketUnit_pos.ne'
    have hh := left_ne_zero_of_mul (pitch f.ok).low.ne_zero
    unfold gain a g Theater.mult
    field_simp
  rw [← e, rate, ← mul_sub]
  exact (k.price.price.mul x).mono (by karith [p.t.db_pos])

end Frost

/-! ## Clock stability

We want the clock estimate for the whole price-`db` gap ball,
even though it's a **closed** ball. But the short ride has some
extra width. Here is a three-circle argument to enable using
the mean-value bound.
-/

variable [ArcTheory]

section
omit [Request] [Design] [Forecast]

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem mean {r p q : ℝ} {c : K} {f : K → A}
    (hf : Hol f (disc r c)) (g : ∀ x ∈ disc r c, Price p (difZ f x 1))
    (d : h ∈ disc r c) (k : Price q (h-c)) :
    Price (p+q) (f h - f c) :=
  hf.price_sub_of_difZ (fun x i v hv => by
      rw [(hf.at_disc i).difZ_eq_smul]; simpa using hv.smul (g x i)) d mem_disc_self k

open Filter Topology

/-- Extend price from a ball to a little larger ball, with arbitrary
loss, given only width on some larger disc. -/
private theorem enlarge {r a s p : ℝ} {f : K → A}
    (hf : Hol f (disc r 0)) (d : r < a) (k : ∀ x, Price a x → Price p (f x))
    (l : s < p) :
    ∃ b, r < b ∧ b < a ∧ ∀ x ∈ disc b (0 : K), Price s (f x) := by
  obtain ⟨c, dc, ca⟩ := exists_between d
  obtain ⟨q, w⟩ := hf.exists_price dc

  let F t := t*q + (1-t)*p
  have ds : ∀ᶠ t in 𝓝[>] (0:ℝ), s < F t :=
    (show Continuous F by unfold F; fun_prop).continuousWithinAt.eventually
      (lt_mem_nhds (by simpa [F] using l))
  have ts : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 :=
    eventually_mem_nhdsWithin.and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos))
  obtain ⟨t, ⟨pos, lt⟩, le⟩ := (ts.and ds).exists
  let b := t*c + (1-t)*a
  have db : r < b := by
    calc
      _ = t*r + (1-t)*r := by ring
      _ < b := add_lt_add (by gcongr) (mul_lt_mul_of_pos_left d (by karith [lt]))
  have ba : b < a := calc
    _ < t*a + (1-t)*a := add_lt_add_left (by gcongr) _
    _ = a := by ring
  refine ⟨b, db, ba, ?_⟩
  have g : Arc (fun t => f (t*mon r)) := by
    simpa [smul_eq_mul] using hf.line (Price.mon r)
  intro x i
  have dx : Price (b-r) (x/mon r) := by
    rw [mem_disc, sub_zero] at i
    exact i.price.div (ExactPrice.mon _).low
  have conv := g.convs_sum_range (dx.high (sub_pos.mpr db))
  rw [div_mul_cancel₀ _ (mon_pos _).ne'] at conv
  refine conv.price (Eventually.of_forall fun _ => Price.sum (fun j _ => ?_))
  -- Use either the inner or the outer estimate on this coefficient.
  let m u v := (u : ℝ) - j*(v-r)

  suffices h : Price (m s b) (coeffZ (fun t => f (t*mon r)) j) from
    ((dx.pow j).smul h).mono (by unfold m; rw [add_sub_cancel])
  by_cases h : m s b ≤ m p a
  · exact (g.price_coeffZ_of_bound (sub_pos.mpr d)
      (fun _ ht => k _ (by simpa using ht.mul (Price.mon r))) j).mono h
  have u : m s b ≤ m q c := by
    by_contra! v
    exact (lt_irrefl _) (calc
      m s b < m (F t) b := sub_lt_sub_right le _
      _ = t*m q c + (1-t)*m p a := by unfold m b F; ring
      _ < t*m s b + (1-t)*m s b :=
        add_lt_add (mul_lt_mul_of_pos_left v pos)
          (mul_lt_mul_of_pos_left (lt_of_not_ge h) (sub_pos.mpr lt))
      _ = _ := by ring)
  exact (g.price_coeffZ_of_bound (sub_pos.mpr dc)
    (fun _ ht => w _ (by simpa using ht.mul (Price.mon r))) j).mono u

private theorem mean_ball {r a s p : ℝ} {f : K → A}
    (hf : Hol f (disc r 0)) (d : r < a)
    (k : ∀ x, Price a x → Price p (difZ f x 1))
    (l : s < p) (i : Price a h) :
    Price (s+a) (f h - f 0) :=
  let ⟨_, m, n, g⟩ := enlarge (hf.hol_difZ_const (.disc ..) 1) d k l
  mean (hf.mono (disc_anti m.le)) g (by rw [mem_disc, sub_zero]; exact i.high n) (by simpa)

end

/-- Point where we will read the tape for the child.
Keeps passive settings unchanged. -/
def child (p : SetUp) (m : Ping) (n : Spot) (h : K) : Spot :=
  p.pose (p.shift n) n.2.1 (m.child n.q h)

omit [ArcTheory] in
theorem passive : p.shift (child p m n h) = p.shift n := pose_shift ..

omit [ArcTheory] in
theorem clock_child (s : p.OK) (m : Ping) (n : Spot) (h : K) :
    (child p m n h).1 = n.1 + (p.clock (m.child n.q h) - p.clock n.q) := by
  unfold child pose shift starPt starPoint
  rw [s.clock_slide, s.clock_slide]
  change n.1 - (_ + _) + (_ + _) = _
  abel

namespace Hop

variable (r : Hop p o m H e)
include r

omit [ArcTheory] in
theorem path_hol (d : n ∈ p.cone o) : Hol (m.child n.q) (disc (fog p) 0) :=
  r.ride.hol.comp ((Hol.const n.q).pair Hol.id)
    (fun _ i => ⟨r.toLink.rates.wide (chair_cone d), i⟩)

theorem deriv (d : n ∈ p.cone o) (ph : Price p.t.db h) :
    HasDifZ (m.child n.q) h 1 (m.velocity n.q h) :=
  ((r.path_hol d).at_disc (fog_zero ph)).hasDifZ _

omit [ArcTheory] in
theorem zero (d : n ∈ p.cone o) : child p m n 0 = n := by
  rw [child, r.ride.start (chair_cone d), pose_eta]

variable [ElemTheory] [Geo.OrthoTheory] [PocketTheory]

private theorem glow (d : n ∈ p.cone o) (ph : Price p.t.db h) :
    Price (0.2*p.t.db)
      ((p.t.l.χ (m.child n.q h)-p.t.l.χ n.q) -
        p.t.l.M * (signal p o 0 p.t.l.k⁻¹*h)) := by
  let a := signal p o 0 p.t.l.k⁻¹
  have g := r.path_hol d
  -- A little extra width through composition.
  obtain ⟨b, w, t, cost⟩ := enlarge (g.sub (.const n.q)) r.toLink.rates.lt
    (fun _ => r.drift d) (show 0.5*p.t.db < p.t.db by xpay p.t.y.pos [])
  have f : Hol (fun x => p.t.l.C (m.child n.q x) - a*x) (disc b 0) :=
    ((r.ok.lamp.hol n.q).comp (g.mono (disc_anti w.le))
      (fun _ i => (cost _ i).high (by xpay p.t.y.pos []))).sub
        ((Hol.const a).mul Hol.id)
  have err := mean_ball f t (fun x px => by
      have e : HasDifZ (fun t => a*t) x 1 a := by
        simpa [smul_eq_mul] using (show HasDifZ (fun t => t) x 1 1 from .id).const_smul a
      rw [(((r.deriv d px).comp ((r.ok.lamp.hol _).at_disc mem_disc_self)).sub e).difZ]
      exact (r.frost d px).lamp)
    (show 1.7*p.t.db < 1.75*p.t.db by xpay p.t.y.pos []) ph
  rw [r.ride.start (chair_cone d), mul_zero, sub_zero, sub_right_comm] at err
  rw [Lamp.χ, Lamp.χ, ← mul_sub, ← mul_sub]
  exact (r.ok.M_price.mul err).mono (by xpay p.t.y.pos [])

omit [ArcTheory] [ElemTheory] [Geo.OrthoTheory] [PocketTheory] in
private theorem beat_eq (d : n ∈ p.cone o) (ph : Price p.t.db h) :
    p.S.ν (m.child n.q h) - p.S.ν n.q =
    p.S.beats * (p.t.l.χ (m.child n.q h) - p.t.l.χ n.q) + p.S.turn*h := by
  rw [Stage.ν, Stage.ν, add_sub_add_comm, ← mul_sub, ← mul_sub,
    r.ride.y (chair_cone d) ph, add_sub_cancel_left]

/-- Given any nonzero weight, when varying through the cone
at the same gap, the reading point stays in its cone. -/
theorem child_move (d : n ∈ p.cone o) (w : m.weight n.q h ≠ 0)
    (d' : n' ∈ p.cone o) :
    child p m n' h ∈ p.cone (child p m n h) := by
  have ph := r.toll d w
  have j := r.toLink.close d d'
  have x := (r.glow d' ph).sub (r.glow d ph)
  rw [sub_sub_sub_cancel_right] at x
  refine ⟨fun i => ?_, j.2.1, r.move d w d'⟩
  rw [clock_child r.ok, clock_child r.ok, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  refine (j.1 i).add ?_
  fin_cases i
  · exact x.high (show width p.t.y < _ by xpay p.t.y.pos [])
  · change High (width₂ p.t.y) ((p.S.ν _ - p.S.ν _) - (p.S.ν _ - p.S.ν _))
    rw [r.beat_eq d ph, r.beat_eq d' ph, add_sub_add_right_eq_sub, ← mul_sub]
    exact (r.ok.beats_price.mul x).high (by xpay p.t.y.pos [])

end Hop

/-! ## Doppler

Through small changes of gap. A deck is allowed because in the
nonstationary argument a letter will turn up on *some* deck.

* Micro-movement seen on porch
* Controlled phase increments on discs wider than a cycle
-/

omit [ArcTheory] in
private theorem star_move (b : n'.2.1 = n.2.1) :
    p.starPt n' - p.starPt n = n'.q - n.q := by
  unfold starPt starPoint Spot.τ slide
  rw [b, add_sub_add_right_eq_sub]

private theorem slow_clock (s : p.OK) (a : p.Shelf n.q)
    (b : High (10*p.t.db) (p.starPt n' - p.starPt n)) :
    High (5*p.t.db) (p.clock (p.starPt n') - p.clock (p.starPt n)) :=
  (s.clock_sub (s.clock_shallow (shelf_star.mpr a)) (by xpay p.t.y.pos []) b).mono
    (by xpay p.t.y.pos [])

private theorem micro (s : p.OK) (a : p.Shelf n.q) (b : p.Porch n.q)
    (x : High (10*p.t.db) (n'.q - n.q)) (y : n'.2.1 = n.2.1)
    (w : p.shift n' = p.shift n) :
    n' ∈ p.cone n := by
  have c : High (5*p.t.db) (n'.1-n.1) := by
    rw [shift, shift, sub_eq_sub_iff_sub_eq_sub] at w
    rw [w]
    exact slow_clock s a (by rw [star_move y]; exact x)
  rw [cone, s.bandFee_full a b]
  refine ⟨fun i => (c.apply i).mono ?_, by rw [y]; exact mem_box_self, fun i => (x.apply i).mono ?_⟩
  all_goals fin_cases i <;> simp <;> xpay p.b.c.y.pos []

variable {i : KV 2} {v : K}

omit [ArcTheory] [Request] [Design] [Forecast] in
private theorem discrete {x : K} (z : IntK x) (d : High 0 x) : x = 0 := by
  have k : |x| < 1 := by simpa using d.abs_lt ExactPrice.one.low
  rcases lt_trichotomy x 0 with l|l|l
  · exact (not_lt_of_ge (z.add_one_le IntK.zero l)
      (by karith [(abs_lt.mp k).1])).elim
  · exact l
  · exact (not_lt_of_ge (IntK.zero.add_one_le z l)
      (by simpa using (abs_lt.mp k).2)).elim

/-- The passive shifts still agree, even after going to this deck. -/
private theorem steady (s : p.OK) (a : p.Shelf n.q)
    (d : n' ∈ p.cone n) (w : p.shift n' = p.shift n)
    (x : High (10*p.t.db) (p.starPt n' - p.starPt n))
    (ei : CartInt i) (ev : Turn v) :
    p.shift (p.deck n' i v) 0 = p.shift (p.deck n i v) 0 := by
  have y : High (10*p.t.db) (p.starPt (p.deck n' i v) - p.starPt (p.deck n i v)) := by
    rwa [deck_star, deck_star, add_sub_add_right_eq_sub]
  have dc := slow_clock s (s.shelf_deck a ev) y
  have k := (s.shift_deck n' ei ev).sub (s.shift_deck n ei ev)
  rw [w, sub_sub_sub_cancel_right] at k
  apply sub_eq_zero.mp
  apply discrete (ints.mp k 0)

  simp only [shift, Pi.sub_apply]
  rw [sub_sub_sub_comm]
  exact (((s.cone_deck (i := i) d ev).1 0).mono p.width_pos.le).sub
    ((dc.apply 0).mono (by xpay p.t.y.pos []))

variable {h' : K}

namespace Hop

variable (r : Hop p o m H e)
include r

omit [ArcTheory] in
theorem near (ph : Price p.t.db h) :
    disc p.t.db h ⊆ disc (fog p) 0 :=
  (disc_anti r.toLink.rates.lt.le).trans (disc_subset (fog_zero ph))

omit r [ArcTheory] in
private theorem still (ph : Price p.t.db h) (k : h' ∈ disc p.t.db h) :
    Price p.t.db h' := by
  simpa using (mem_disc.mp k).price.add ph

private theorem displacement (d : n ∈ p.cone o) (ph : Price p.t.db h)
    (k : h' ∈ disc (10*p.t.db) h) :
    High (10*p.t.db) (m.child n.q h' - m.child n.q h) := by
  have l := ((r.path_hol d).mono (r.near ph)).sub (.const n.q)
  have k' : h' ∈ disc p.t.db h := disc_anti (by xpay p.t.y.pos []) k
  simpa using l.high_sub_disc (fun _ w => r.drift d (still ph w)) k'
    mem_disc_self (mem_disc.mp k)

theorem track (d : n ∈ p.cone o) (ph : Price p.t.db h)
    (a : p.Shelf (m.child n.q h)) (b : p.Porch (m.child n.q h))
    (k : h' ∈ disc (10*p.t.db) h) :
    child p m n h' ∈ p.cone (child p m n h) :=
  micro r.ok a b (r.displacement d ph k) rfl (by rw [passive, passive])

end Hop

variable {c : p.S.Clause}

omit [ArcTheory] in
private theorem local_base (s : p.OK) (l : q ∈ p.t.window (p.S.ray c)) :
    HolAt (p.t.base c) q := by
  refine ⟨2*p.t.db, (s.hol_base c).mono (fun u k => ?_)⟩
  have x := ((mem_disc.mp k).price.apply 2).add l.1
  have y := (((mem_disc.mp k).price.apply 3).mono (show p.t.db ≤ _
    by xpay p.t.y.pos [])).add l.2
  rw [Pi.sub_apply, sub_add_sub_cancel] at y
  exact ⟨by simpa using x, y⟩

abbrev hush (p : SetUp) (S : ℝ) := S - 0.02*p.t.db

omit [ArcTheory] in
theorem Fast.micro (s : Fast p j S) : 10*p.t.db ≤ hush p S := by
  unfold hush; karith [p.t.db_pos, s.bound]

namespace Hop

variable [ElemTheory] [Geo.OrthoTheory] [PocketTheory] (r : Hop p o m H e)
include r

/-- Phase increment law on any participating sheet. Uses carrier
derivative, passive phase rigidity and slow variation for the tail. -/
theorem doppler (d : n ∈ p.cone o) (ph : Price p.t.db h)
    (a : p.Shelf (m.child n.q h)) (ei : CartInt i) (ev : Turn v)
    (l : p.here (p.deck (child p m n h) i v) (.ink c))
    (f : Fast p (p.S.ax c) S)
    (k : h' ∈ disc (hush p S) h) :
    High 0 (2*K.pi*p.sound (.ink c) (p.deck (child p m n h') i v) -
      2*K.pi*p.sound (.ink c) (p.deck (child p m n h) i v) -
      rate p o (p.S.ax c) * (h'-h)) := by

  let N t := child p m n t
  let D t := p.deck (N t) i v
  let Q t := p.starPt (D t)
  let U := disc (hush p S) h
  have u : U ⊆ disc p.t.db h :=
    disc_anti ((show p.t.db ≤ 10*p.t.db by xpay p.t.y.pos []).trans f.micro)
  have al : p.Also (N h) (D h) := .deck ei ev
  have P := al.symm.porch (r.ok.here_porch l)
  have tr {t} (x : t ∈ U) : N t ∈ p.cone (N h) :=
    r.track d ph a P (disc_anti f.micro x)
  have mv {t} (x : t ∈ U) : D t ∈ p.cone (D h) := r.ok.cone_deck (tr x) ev
  have a' := r.ok.shelf_also a al
  have w {t} (x : t ∈ U) : Q t ∈ p.t.window (p.S.ray c) :=
    (here_ink.mp (r.ok.here_move a' l (mv x))).window
  have y : High (10*p.t.db) (p.starPt (N h') - p.starPt (N h)) := by
    rw [star_move (show (N h').2.1 = (N h).2.1 from rfl)]
    exact r.displacement d ph (disc_anti f.micro k)
  have state := steady r.ok a (tr k) (passive.trans passive.symm) y ei ev
  have z : High (10*p.t.db) (Q h' - Q h) := by
    simpa only [Q, D, deck_star, add_sub_add_right_eq_sub] using y
  have tail := r.ok.tail_sub (n' := D h') l (w k)
    ⟨(z.apply 2).mono (by xpay p.t.y.pos []), (z.apply 3).mono (by xpay p.t.y.pos [])⟩
    ((mv k).1 1)

  -- Remaining, fast term. Integrate the derivative estimate.
  have deck : Q = fun t => starPoint p.t.b (m.child n.q t) n.τ + Pi.single 3 (p.t.b.a*v) :=
    funext fun _ => deck_star ..
  have q : Hol Q U := by
    rw [deck]
    exact (((r.path_hol d).mono (u.trans (r.near ph))).add (.const _)).add (.const _)
  let b := rate p o (p.S.ax c)
  have e := mean
    (((r.ok.hol_base c).comp q (fun _ => w)).sub ((Hol.const b).mul Hol.id))
    (fun t xt => by
      have pt := still ph (u xt)
      have q' : HasDifZ Q t 1 (m.velocity n.q t) := by
        rw [deck]
        have X (a b : K4) : HasDifZ (fun t => m.child n.q t + a + b) t 1 (m.velocity n.q t) := by
          simpa using ((r.deriv d pt).add (.const a)).add (.const b)
        exact X _ _
      have linear : HasDifZ (fun t => b*t) t 1 b := by
        simpa [smul_eq_mul] using (show HasDifZ (fun t => t) t 1 1 from .id).const_smul b
      rw [((q'.comp (local_base r.ok (w xt))).sub linear).difZ]
      have ft : Frost p o (Q t) (m.velocity n.q t) := by
        rw [deck]
        exact ((r.frost d pt).sliding _ _).deck ev
      exact ft.slope (w xt) f) k (mem_disc.mp k).price
  rw [sub_sub_sub_comm, ← mul_sub] at e
  have small := e.high (show 0 < _ by unfold hush; karith [p.t.db_pos])

  dsimp only [N] at state
  rw [sound_base, sound_base, state, add_sub_add_comm, ← mul_sub,
    add_sub_add_left_eq_sub, add_sub_right_comm]
  exact small.add (by simpa using (show Price 0 (2*K.pi) by zprice []).mul_high tail)

end Hop

end

section

variable [Zoom] [Request] [Design] [Forecast]

variable {p : SetUp} {A : p.Badge} {f : Thread} {o n : Spot} {m : Ping} {H : ℝ} {e : Move Sky}

/-! ## Passing to colors -/

/-- Color integrand at gap h. -/
def colorant (p : SetUp) (m : Ping) (f : Thread) (j : K) (n : Spot) (h : K) : KC :=
  m.weight n.q h * p.color f j (child p m n h)

omit [Request] [Design] [Forecast] in
private theorem portion (μ : MeasureZ K) (a : KC) (g : K → KC) :
    a * (∫ᶻ t, g t ∂μ) = ∫ᶻ t, a * g t ∂μ :=
  map_integralZ μ g (LinearMap.mul K KC a)

omit [Request] [Design] [Forecast] in
private theorem lifts_slice (u : Lifts f) (k) : Lifts (fun X => f (k, X)) :=
  ((LiftsOn.const k).pair .id).post u

namespace Link

variable (r : Link p o m H e)
include r

private theorem weight_lifts (d : n ∈ p.cone o) : Lifts (m.weight n.q) :=
  r.spec.weight_lifts.comp ((LiftsOn.const _).pair .id)
    (fun _ _ => ⟨chair_cone d, trivial⟩)

theorem weight_support (d : n ∈ p.cone o) : BoundSupportZ (m.weight n.q) :=
  ⟨H, fun _ w => (r.spec.exact_price (chair_cone d) w).price⟩

theorem color [IntegrationTheory] [GenericTheory]
    (d : n ∈ p.cone o) (u : Lifts f) (j) :
    IntegrableZ (colorant p m f j n) volumeZ ∧
    p.color (soundBack e f) j n = ∫ᶻ h, colorant p m f j n h := by
  let W := m.weight n.q
  let read h z := f (p.keyAt n z, p.t.b.pocketChart (m.child n.q h))
  let I h z := waveZ (-j) z * (W h * read h z)

  have rep : colorant p m f j n = fun h => ∫ᶻ z, I h z ∂unitZ := by
    funext h
    rw [colorant, SetUp.color, fourierCoeffZ_apply, portion]
    refine integralZ_congr' fun z _ => ?_
    rw [smul_eq_mul, mul_left_comm, keyAt, passive]
    rfl

  have a := chair_cone d
  have lifts : LiftsOn (Function.uncurry I) (volumeZ.set ×ˢ unitZ.set) := by
    refine LiftsOn.mul ?_ ?_
    · simp only [waveZ, pairZ_k]
      exact ((LiftsOn.const _).mul LiftsOn.id.snd).wave
    by_cases w : m.Awake (chair p o.q)
    · exact .mul (LiftsOn.id.fst.post (r.weight_lifts d))
        ((LiftsOn.pair (lifts_key (.const _) (.pi (by
          intro i
          fin_cases i
          · exact .const _
          · exact (LiftsOn.const _).mul LiftsOn.id.snd
          · exact .const _)))
          ((r.spec.pos_lifts w).comp ((LiftsOn.const _).pair LiftsOn.id.fst)
            (fun _ _ => ⟨a, trivial⟩))).post u)
    · exact (LiftsOn.const 0).congr fun x _ => by
        simp only [W, Ping.weight_eq_zero w a, zero_mul]
  have supp : SupportZ (Function.uncurry I) (volumeZ.set ×ˢ unitZ.set) := by
    obtain ⟨_, c, b, g⟩ := (r.weight_support d).hasCompactSupport
    refine ⟨_, c.prod (MeasureZ.Finite.compact_set (μ := unitZ)),
      Set.prod_mono b (by rfl), fun _ x ne => ⟨g _ x.1 ?_, x.2⟩⟩
    exact left_ne_zero_of_mul (right_ne_zero_of_mul ne)

  rw [rep]
  refine ⟨integrableZ_integralZ lifts supp, ?_⟩
  rw [SetUp.color, fourierCoeffZ_apply, integralZ_swap lifts supp]
  refine integralZ_congr' fun z _ => ?_
  rw [soundBack, r.spec.eq _ (lifts_slice u _) a, smul_eq_mul, portion]
  rfl

end Link

/-! ## Reducing the tape test -/

theorem Link.pick (r : Link p o m H e) [IntegrationTheory] [GenericTheory]
    (u : Lifts f) {j}
    (nz : p.color (soundBack e f) j o ≠ 0) :
    ∃ h, m.weight o.q h ≠ 0 ∧ p.color f j (child p m o h) ≠ 0 := by
  by_contra ne
  apply nz
  rw [(r.color boxAt_self u _).2]
  refine (integralZ_congr' ?_).trans (integralZ_zero _)
  intro h _
  by_contra k
  exact ne ⟨h, mul_ne_zero_iff.mp k⟩

/-- For the width test it suffices to make the change of phase
through the gap, when there is some nonzero weight. (This sufficient
condition isn't needed where the answer entirely vanishes.) -/
theorem Link.read [IntegrationTheory] [GenericTheory]
    (r : Link p o m H e) (u : Lifts f) (a : p.S.Letter)
    (move : ∀ {h n}, n ∈ p.cone o → m.weight n.q h ≠ 0 →
      Hol (fun x => KC.wave (-p.sound a x) * p.color f a.ax (child p m x h)) (p.cone o)) :
    Hol (p.strip (soundBack e f) a) (p.cone o) := by
  let c := colorant p m f a.ax
  let w x := KC.wave (-p.sound a x)
  refine (hol_integralZ (μ := volumeZ) (f := fun x h => w x * c x h) ?_ ?_).congr ?_

  · intro h _
    by_cases z : ∀ x ∈ p.cone o, m.weight x.q h = 0
    · exact (Hol.const 0).congr fun x d => by simp [c, colorant, z x d]
    · push Not at z
      obtain ⟨_, d, v⟩ := z
      exact ((r.hol_weight h).mul (move d v)).congr fun _ _ => mul_left_comm ..
  · intro x d
    obtain ⟨l, _, k, b, g⟩ := (r.color d u a.ax).1
    exact ⟨(LiftsOn.const _).mul l,
      _, k, b, fun _ i nz => g _ i (right_ne_zero_of_mul nz)⟩
  · intro x d
    rw [strip, (r.color d u a.ax).2, portion]

/-- General phase change along a probe. `b` is a phase we
would like to strip; it's now in radians. -/
private theorem patch [ElemTheory] (s : p.OK) (t : p.Trail A f)
    {a : p.S.Letter} (c : p.Shelf n.q) (l : p.here n a)
    {X : Type} [Arcs X] {U : Set X} {y : X → Spot} {b : X → K}
    (hy : Hol y U) (d : Set.MapsTo y U (p.cone n)) (hb : Hol b U)
    (k : K) (cost : ∀ x ∈ U, Price 0 ((2*K.pi*p.sound a (y x) - b x) - k)) :
    Hol (fun x => KC.phase (-b x) * p.color f a.ax (y x)) U := by
  have w := phase_hol (((Hol.const _).mul ((s.hol_sound c l).comp hy d)).sub hb) cost
  exact (w.mul ((t.hol c l).comp hy d)).congr fun _ _ => by
    dsimp only [strip, KC.wave]
    rw [← mul_assoc, ← KC.phase_add, mul_neg, sub_eq_add_neg, add_right_comm]
    simp

variable [ArcTheory] [ElemTheory] [Geo.OrthoTheory] [PocketTheory]

/-! ## Blank frequency -/

omit [ArcTheory] [ElemTheory] [Geo.OrthoTheory] [PocketTheory] in
private theorem blank (t : p.Trail A f) (a : p.Shelf n.q) :
    Hol (p.color f 0) (p.cone n) :=
  (t.hol a (here_zero ..)).congr (fun _ _ => by simp [strip])

private theorem blank_hol [IntegrationTheory] [GenericTheory]
    (r : Link p o m H e) (t : p.Trail A f) :
    Hol (p.strip (soundBack e f) 0) (p.cone o) := by
  refine r.read t.lifts _ ?_
  intro h n d w
  suffices Hol (fun x => p.color f 0 (child p m x h)) (p.cone o) by simpa
  obtain ⟨a, b, k, v⟩ := r.path_child d w
  by_cases c : p.Porch n.q
  · exact (blank t a).comp
      (r.ok.hol_pose a (r.ok.cone_shift_hol r.shelf)
        Hol.id.snd.fst (r.hol_child d w) (fun _ => (k c).child_move d w))
      (fun _ => (k c).child_move d w)

  · -- Outside the porch. We may change passive clocks so as
    -- to read at constant active clocks.
    let y (x : Spot) : Spot := (0, x.2.1, m.child x.q h)
    have g : Hol y (p.cone o) := .pair (.const _) (.pair Hol.id.snd.fst (r.hol_child d w))
    have j : Set.MapsTo y (p.cone o) (p.cone (y n)) :=
      fun _ dx => ⟨mem_box_self, (r.close d dx).2.1, v _ dx⟩
    refine ((blank t a).comp g j).congr ?_
    intro x dx
    have dy := j dx
    have dy' : y n ∈ p.cone (y x) := by rw [r.ok.cone_move dy]; exact boxAt_self
    have ty := t.outer (r.ok.cone_shelf a dy)
      (fun z => c (b.mp (boxAt_porch dy' z)))
    exact congrArg (fun f => fourierCoeffZ f 0) (funext fun _ => ty _ _ _)

/-! ## Resolving an axial oscillation in the gap integral -/

abbrev cut (p : SetUp) (S : ℝ) := S - 0.01*p.t.db
abbrev blur (p : SetUp) (S : ℝ) := S - 0.005*p.t.db

variable {j h : K} {S : ℝ}

omit [ArcTheory] [ElemTheory] [Geo.OrthoTheory] [PocketTheory] in
theorem Fast.nz (k : Fast p j S) : j ≠ 0 := by
  intro q
  exact k.price.low.ne_zero (by simp [gain, q])

omit [Geo.OrthoTheory] [PocketTheory] in
/-- Witness for a nonzero frequency picked up anywhere. -/
theorem Link.heard (r : Link p o m H e) (t : p.Trail A f) (d : n ∈ p.cone o)
    (ij : IntK j) (nz : j ≠ 0) (w : m.weight n.q h ≠ 0)
    (heard : p.color f j (child p m n h) ≠ 0) :
    Hop p o m H e ∧ p.Porch (m.child n.q h) ∧
    ∃ (c : p.S.Clause) (i : KV 2) (v : K), p.S.ax c = j ∧
      CartInt i ∧ Turn v ∧ p.here (p.deck (child p m n h) i v) (.ink c) := by
  obtain ⟨a, b, k, -⟩ := r.path_child d w
  obtain ⟨_ | c, -, g, i, v, ei, ev, l⟩ := t.allowed a ij heard
  · exact (nz g.symm).elim
  have y := (Also.deck ei ev).symm.porch (r.ok.here_porch l)
  exact ⟨k (b.mp y), y, c, i, v, g, ei, ev, l⟩

/-- With a frequency witness, remove the constant-rate gap
oscillation locally, using just one sheet. -/
private theorem anchored (r : Link p o m H e) (t : p.Trail A f)
    (d : n ∈ p.cone o) (ij : IntK j) (k : Fast p j S)
    (w : m.weight n.q h ≠ 0) (heard : p.color f j (child p m n h) ≠ 0) :
    Hol (fun x => KC.phase (-(rate p o j * x)) * p.color f j (child p m n x))
      (disc (hush p S) h) := by
  obtain ⟨g, P, c, i, v, rfl, ei, ev, l⟩ := r.heard t d ij k.nz w heard
  let U := disc (hush p S) h
  let y := child p m n
  let z x := p.deck (y x) i v
  let r₀ := rate p o (p.S.ax c)
  have ph := g.toll d w
  have a : p.Shelf (y h).q := (r.path_child d w).1
  have tr : Set.MapsTo y U (p.cone (y h)) :=
    fun _ x => g.track d ph a P (disc_anti k.micro x)
  have sub : U ⊆ disc p.t.db h := disc_anti ((by
    karith [p.t.db_pos] : p.t.db ≤ 10*p.t.db).trans k.micro)
  have hy : Hol y U :=
    r.ok.hol_pose a (.const _) (.const _) ((g.path_hol d).mono (sub.trans (g.near ph))) tr
  have hz : Hol z U := .pair (hy.fst.add (.const _))
    (.pair hy.snd.fst (hy.snd.snd.add (.const _)))
  have tz : Set.MapsTo z U (p.cone (z h)) :=
    fun _ x => r.ok.cone_deck (tr x) ev

  refine (patch r.ok t (r.ok.shelf_deck a ev) l hz tz
    ((Hol.const r₀).mul Hol.id)
    (2*K.pi*p.sound (.ink c) (z h) - r₀*h) ?_).congr ?_
  · intro x dx
    rw [sub_sub_sub_comm, ← mul_sub r₀]
    exact (g.doppler d ph a ei ev l k dx).price
  · intro x dx
    exact congrArg _ (t.color_also r.ok (r.ok.cone_shelf a (tr dx)) (.deck ei ev) _)

private theorem envelope (r : Link p o m H e) (t : p.Trail A f)
    (d : n ∈ p.cone o) (ij : IntK j) (k : Fast p j S) (x : H < cut p S) (h) :
    Hol (fun y => KC.phase (-(rate p o j * y)) * colorant p m f j n y)
      (disc (blur p S) h) := by
  by_cases z : ∀ y ∈ disc (blur p S) h, colorant p m f j n y = 0
  · exact (Hol.const 0).congr fun y i => by rw [z y i, mul_zero]
  push Not at z
  obtain ⟨y, i, w⟩ := z
  rw [← disc_eq i]
  have P : H + fog p ≤ blur p S := by
    have a : fog p ≤ 0.005*p.t.db := by unfold fog; xpay p.t.y.pos []
    unfold cut at x
    unfold blur
    karith [a, x]
  have b := (r.spec.weight_hol y).comp ((Hol.const n.q).pair Hol.id)
    (fun _ j => ⟨chair_cone d, disc_anti P j⟩)
  have q : hush p S ≤ blur p S := by unfold hush blur; karith [p.t.db_pos]
  obtain ⟨w, nz⟩ := mul_ne_zero_iff.mp w

  exact (b.mul ((anchored r t d ij k w nz).mono (disc_anti q))).congr
    fun _ _ => mul_left_comm ..

omit [ArcTheory] [ElemTheory] [Geo.OrthoTheory] [PocketTheory] [Request] [Design] [Forecast] in
/-- One-dimensional vanishing test. -/
private theorem vanish [IntegrationTheory] [FourierTheory]
    {L : K} {g : K → KC} (i : IntegrableZ g volumeZ) {q}
    (u : ∀ h, Hol (fun x => KC.phase (-(L*x)) * g x) (disc q h))
    (big : ¬Price (-q) L) :
    (∫ᶻ x, g x) = 0 := by
  obtain ⟨a, b, w⟩ := integrableZ_volumeZ.mp i
  have k := (hol_iff_fourierZ
    ((LiftsOn.mul (.const L) .id).neg.phase.mul a)
    ⟨b, fun x nz => w x (right_ne_zero_of_mul nz)⟩).mp u (-L)
  have z := not_ne_iff.mp (mt k (by simpa using big))
  simp only [fourierZ_apply, pairZ_k, neg_mul, neg_neg, smul_eq_mul, ← mul_assoc,
    ← KC.phase_add, add_neg_cancel, KC.phase_zero, one_mul] at z
  exact (smul_eq_zero.mp z).resolve_left (fourierScale_pos K).ne'

/-- Nonstationary range: zero contribution on the whole cone. -/
private theorem nsp [IntegrationTheory] [GenericTheory] [FourierTheory]
    (r : Link p o m H e) (t : p.Trail A f) (ij : IntK j) (k : Fast p j S)
    (x : H < cut p S) (d : n ∈ p.cone o) :
    p.color (soundBack e f) j n = 0 := by
  obtain ⟨i, w⟩ := r.color d t.lifts j
  refine w.trans (vanish i (envelope r t d ij k x) (fun y => ?_))
  have b := y.le (rate_exact r.ok r.shelf k).low
  unfold blur at b
  karith [b, p.t.db_pos]

/-! ## Small-gap regime and conclusion -/

omit [ArcTheory] [ElemTheory] [Geo.OrthoTheory] [PocketTheory] in
private theorem Link.small (r : Link p o m H e) (x : cut p S ≤ H)
    (d : n ∈ p.cone o) (w : m.weight n.q h ≠ 0) :
    h ∈ disc (hush p S) 0 := by
  have i := r.spec.exact_price (chair_cone d) w
  have j : hush p S < cut p S := by unfold hush cut; karith [p.t.db_pos]
  rw [mem_disc, sub_zero]
  exact i.price.high (j.trans_le x)

omit [Geo.OrthoTheory] [PocketTheory] in
private theorem Hop.visit (r : Hop p o m H e) (k : Fast p j S)
    (x : h ∈ disc (hush p S) 0) (d : n ∈ p.cone o) (a : p.Porch n.q) :
    child p m n h ∈ p.cone o := by
  have g := r.track (h' := h) d (show Price p.t.db (0:K) from .zero)
  rw [r.zero d, r.ride.start (chair_cone d), r.ok.cone_move d] at g
  exact g (r.toLink.sees d) a (disc_anti k.micro x)

variable [IntegrationTheory] [GenericTheory] [FourierTheory]

namespace Link

variable (r : Link p o m H e)
include r

theorem allowed (t : p.Trail A f) (ij : IntK j) (ne : p.color (soundBack e f) j o ≠ 0) :
    p.Allowed A o j := by
  obtain ⟨h, w, y⟩ := r.pick t.lifts ne
  obtain ⟨a, b, -⟩ := r.path_child boxAt_self w
  by_cases z : j=0
  · subst j
    obtain ⟨c, g, k, -⟩ := t.allowed a ij y
    exact .zero ((r.ok.book.zero.mp k) ▸ g)
  obtain ⟨u, P, c, _, _, rfl, -⟩ := r.heard t boxAt_self ij z w y
  obtain ⟨S, k⟩ := fast r.ok c
  have x : cut p S ≤ H := le_of_not_gt fun l => ne (nsp r t ij k l boxAt_self)
  exact t.cone_allowed r.ok r.shelf (u.visit k (r.small x boxAt_self w)
    boxAt_self (b.mp P)) ij y

theorem hol (t : p.Trail A f) {a} (l : p.here o a) :
    Hol (p.strip (soundBack e f) a) (p.cone o) := by
  obtain _|c := a
  · exact blank_hol r t
  obtain ⟨S, k⟩ := fast r.ok c
  rcases lt_or_ge H (cut p S) with x|x
  · exact (Hol.const 0).congr fun _ d => by
      rw [strip]
      change 0 = _ * p.color _ (p.S.ax c) _
      rw [nsp r t (r.ok.carrier c).index k x d, mul_zero]

  -- Now only the tiny gaps are used; do the phase change
  -- on the root probe itself, using frequency fixed over the cone.
  refine r.read t.lifts _ ?_
  intro h n d w
  have s := r.small x d w
  have P := r.ok.here_porch l
  have g := (r.path_child d w).2.2.1 (boxAt_porch d P)
  have v : Set.MapsTo (fun t => child p m t h) (p.cone o) (p.cone o) :=
    fun _ dt => g.visit k s dt (boxAt_porch dt P)
  simp only [KC.wave, mul_neg]
  refine patch r.ok t r.shelf l
    (r.ok.hol_pose r.shelf (r.ok.cone_shift_hol r.shelf)
      Hol.id.snd.fst (r.hol_child d w) v) v
    ((Hol.const _).mul (r.ok.hol_sound r.shelf l))
    (rate p o (p.S.ax c) * h) ?_
  intro y dy
  have a : p.Shelf (m.child y.q 0) := by rw [g.ride.start (chair_cone dy)]; exact r.sees dy
  have b := g.doppler dy Price.zero a CartInt.zero turn_zero
    (by rw [deck_zero, g.zero dy]; exact r.ok.here_move r.shelf l dy) k s
  simpa only [deck_zero, g.zero dy, sub_zero] using b.price

end Link

omit [IntegrationTheory] [GenericTheory] [FourierTheory] [Geo.OrthoTheory] [PocketTheory] in
private theorem replay (s : p.OK) (c : e ∈ p.s.air.move) (u : Lifts f)
    {q} (a : p.Shelf q) (x y : Key Feed)
    (w : ∀ q', p.Shelf q' → (p.Porch q' ↔ p.Porch q) →
      f (x, p.t.b.pocketChart q') = f (y, p.t.b.pocketChart q')) :
    soundBack e f (x, p.t.b.pocketChart q) = soundBack e f (y, p.t.b.pocketChart q) := by
  obtain ⟨_, _, r⟩ := link (o := (0,0,q)) s c a
  refine r.spec.congr _ _ chair_self (lifts_slice u x) (lifts_slice u y) (fun h v => ?_)
  obtain ⟨b, d, -⟩ := r.path_child (h := h) boxAt_self v
  exact w _ b d

private theorem recv (s : p.OK) (c : e ∈ p.s.air.move) (t : p.Trail A f)
    (u : Lifts (soundBack e f)) :
    p.Trail A (soundBack e f) where
  lifts := u
  period a _ _ _ i := replay s c t.lifts a _ _ (fun _ b _ => t.period b _ _ i)
  beat a _ i _ _ := replay s c t.lifts a _ _ (fun _ b _ => t.beat b i _ _)
  outer a i _ _ _ := replay s c t.lifts a _ _ (fun _ b d => t.outer b (mt d.mp i) ..)

  allowed {n _} a := let ⟨_, _, r⟩ := link (o := n) s c a; r.allowed t
  hol {n _} a := let ⟨_, _, r⟩ := link (o := n) s c a; r.hol t

end

theorem echo [Request] [Design] [Forecast] [Block]
    [ArcTheory] [ElemTheory] [FourierTheory] [IntegrationTheory] [GenericTheory]
    [Geo.OrthoTheory] [PocketTheory] :
    EchoTheory where
  radio s := ⟨fun c _ => flat s c, recv s⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Fan.Encore.echo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Encore
