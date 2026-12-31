module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerHours
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderFan

/-!
# Annulus fees at all years

Some expense bookkeeping:

* width of the quiet annulus relative to step frequencies
* the ticket (allowable discrepancy from the corresponding fixed field)
* price allowance on the private disk axial order
* **absolute** bounds through order six, first verified using prices,
  then available at all years
* clearance near the ridge and away from it, also at all years.

With this we can provide the low guarantees on entry (`Surf.upon`).
Aside from geometric hypotheses on the finalized annulus, we just need

* `Weather` (raw estimates from `Packed`, specified in `Terms`)
* the fixed venue and common scales (`Climate`).

Conversely, in the setting where we originally finalized our glider,
we **get** a ticket and can verify the through-six test.

See ADS `tglide`, `dann`, `janchor`.

We'll still need to prepare the metric itself, carry some information
beyond order six, check the remaining weather tests and connect to the
stages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Ultra ZoomCalc Stage Silo Glide
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem pos_low [Zoom] {w x} (h : Pos w x) : Low w x := by
  simpa only [neg_neg, inv_inv] using h.inv.inv (inv_pos.mpr h.pos).ne'

/-! ## Year slots -/

section
variable [Request] [Design] [Forecast] [Block]

section Calendar

open Stage.Scenario
open Calendar (slip dw)
attribute [local instance] Scenario.calendar

variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem costNow_eq : costNow = dw * cost lane := by
  unfold costNow
  split
  · rename_i h; rw [Calendar.dw_late h, zero_mul]
  · rename_i h; rw [Calendar.dw_early h, one_mul]

theorem budget [Forecast.Ready] {i} (hi : Calendar.Run i) :
    costNow ≤ fee (Desk.xw i) (Desk.menu i) ∧
    costNow ≤ Desk.xw (i - 1) := by
  rw [costNow_eq]
  rcases Calendar.dw_cases with e|⟨e,he⟩
  · rw [e, zero_mul]
    exact ⟨div_nonneg (Desk.xw_pos _).le (pow_nonneg (Nat.cast_nonneg _) _), (Desk.xw_pos _).le⟩
  have ge : lane.startWt ≤ Desk.xw i := by
    simpa only [e, one_mul, pow_zero, mul_one] using! Calendar.xw_ge 0 hi
  have := Scenario.initial he
  have lag := Calendar.xw_next (i - 1)
  rw [sub_add_cancel, Desk.Initial.all_first] at lag
  rw [e, Desk.Initial.all_first]
  cases hl : lane <;> simp [cost, hl, Lane.startWt] at ge ⊢ <;> eprice [ge, lag]

variable [Bell] [AlmanacTables]

theorem charge_start {i} (hi : Calendar.Run i) (h : (slip i).age = 0) :
    bill lane = 1.71 * (slip i).f * (slip i).page.K := by
  have := Scenario.initial (hi.early (h ▸ by decide))
  have m : (slip i).page = firstMenu := Desk.Initial.all_first i
  have x : (slip i).x = lane.startWt := Calendar.xw_start (hi.start h)
  unfold Slip.f
  rw [m,x]; rfl

theorem gap [Forecast.Ready] (r : ann.Regular costNow) {i} (hi : Calendar.Run i) :
    1e6 * ((slip i).oldX ^ 10)⁻¹ < ann.a * ann.quiet / 3 := by
  have g := (pos_low r.a).mul (pos_low r.quiet)
  have b := g.div (Price.ofNat 3) (by norm_num)
  have p : Price 0 (1e6 : K) := by
    norm_num
    exact Price.ofNat _
  have e : Low (-Desk.xw (i-1)) (slip i).oldX := (ExactPrice.mon _).low
  have t := p.mul (e.pow 10).inv
  apply lt_of_le_of_lt (le_abs_self _)
  have rhs : 0 < ann.a * ann.quiet / 3 :=
    div_pos (mul_pos r.a.pos r.quiet.pos) (by norm_num)
  exact ((t.high (by norm_num; linarith only [(budget hi).2, Desk.xw_pos (i-1)])).abs_lt b).trans_eq
    (abs_of_pos rhs)

theorem slip_pos (i : ℤ) : 0 < (slip i).X := mon_pos _

theorem front_lt [Forecast.Ready] (r : ann.Regular costNow) {i} (hi : Calendar.Run i) :
    Hall.front (slip i).X 0.005 < ann.a * ann.quiet := by
  have p : Low (-Desk.xw i) (slip i).X := (ExactPrice.mon _).low
  have q := ((p.pow (c 63)).inv).pow 2
  have g := (pos_low r.a).mul (pos_low r.quiet)
  have l : costNow + costNow < ((2 : ℕ) : ℝ) * -(c 63 * -Desk.xw i) :=
    lt_of_le_of_lt (add_le_add (budget hi).1 (budget hi).1) (by eprice [Desk.xw_pos i])
  have b : Hall.collar (slip i).X < ann.a * ann.quiet :=
    (le_abs_self _).trans_lt (((q.high l).abs_lt g).trans_eq
      (abs_of_pos (mul_pos r.a.pos r.quiet.pos)))
  have s : 0 ≤ Hall.collar (slip i).X := sq_nonneg _
  unfold Hall.front; linarith only [s,b]

variable [Aperture] [Vista] [Forecast.Ready]

theorem axle {i} (hi : Calendar.Run i) : (slip i).Axle hall.mz := by
  have a : hall.Coins dw := arenaK_coins lane point.env.ann
  refine ⟨a.mz.pos, a.mz_int, a.mz.price.mono ?_⟩
  rw [show hall.lane = lane from rfl]
  dsimp only [J.Params.fy, J.Params.geom, Year.junction, Slip.year, Year.f]
  split
  · eprice [(slip i).pos]
  · rename_i hl
    rcases Calendar.dw_cases with e|⟨e,he⟩
    · rw [e,zero_mul,zero_mul,neg_zero]; eprice [(slip i).pos]
    have := Scenario.initial he
    have ge : lane.startWt ≤ (slip i).x := by
      simpa only [e, one_mul, pow_zero, mul_one] using! Calendar.xw_ge 0 hi
    have pg : (slip i).page = firstMenu := Desk.Initial.all_first i
    cases l : lane with
    | main => contradiction
    | disk =>
      rw [e, pg]
      rw [l, Lane.startWt] at ge
      eprice [ge]

end Calendar

open Calendar (Stamp)

/-! ## Drift estimates -/

omit [Forecast] in
theorem cost_nonneg (l : Lane) : 0 ≤ cost l := by
  unfold cost
  split <;> positivity

omit [Forecast] in
theorem small_level (l : Lane) (n : ℕ) (hn : n ≤ 6) :
    -((s 632 : ℕ) : ℝ) < -cost l + (n : ℝ) * (0 - cost l) := by
  have bound : 8 * cost l < s 632 := by
    unfold cost
    split <;> eprice []
  have le : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right le (cost_nonneg l), cost_nonneg l, bound]

theorem small_drift [Forecast.Ready] (l : Lane) (n : ℕ) (hn : n ≤ 6) :
    (driftFee l : ℝ) < bill l + (n : ℝ) * (0 - 3 * cost l) := by
  have bound : (driftFee l : ℝ) + 18 * cost l < bill l := by
    cases l <;> simp [cost, bill, Lane.startWt, driftFee] <;> eprice []
  have le : (n : ℝ) ≤ 6 := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_right le (cost_nonneg l), bound]

end
open Calendar (Stamp)

section Deriv
variable [Zoom]

theorem abs_lt_stamp {x y : K} {p q : ℝ} (h : Price p x)
    (hy : Stamp q y) (lt : q < p) : |x| < y :=
  ((h.high lt).abs_lt hy.low).trans_eq (abs_of_pos hy.pos)

theorem price_two {n} {v : Fin n → KV 4}
    (h : ∀ j i, |v j i| ≤ 2) : Price 0 v :=
  fun j i => (Price.ofNat 2).of_abs_le ((h j i).trans (le_abs_self _))

variable [ArcTheory] [Request] [Design] [Block]

theorem through_level {a : Ann K} {d : K} {l : Lane} (hd : Stamp 1 d)
    (r : a.Regular (cost l)) {n} (hn : n ≤ 6) {x} (hx : x ∈ a.tube)
    {v : Fin n → KV 4} (hv : Price 0 v) :
    |iterZ n a.level x v| < (d ^ s 632)⁻¹ := by
  have hol : Hol a.level (disc (cost l) x) :=
    .mul (.const _) ((r.pitch_reg.hol x hx).sub (.const _))
  have cp : Price (-cost l) (a.pdag - a.p₀) :=
    r.quiet.val.of_abs_le (r.pdag.trans ((div_le_self r.quiet.pos.le (by norm_num)).trans
      (le_abs_self _)))
  have p : Price (-cost l) a.pdag := by
    simpa only [sub_add_cancel] using cp.add (r.p₀.mono (neg_nonpos.mpr r.width))
  have hp : ∀ y ∈ disc (cost l) x, Price (-cost l) (a.level y) := by
    intro y hy
    have b := (r.pitch_reg.val x hx y hy).sub p
    simpa only [zero_add] using! (Price.one.of_le r.a.pos.le r.a_le).mul b
  refine abs_lt_stamp (hol.price_iterZ_disc' hp mem_disc_self _ hv) (hd.pow _).inv ?_
  rw [one_mul]; exact small_level l n hn

variable [Forecast] [Forecast.Ready]

theorem through_drift [Warden.RepairTheory] {a : Ann K} {d : K} {l : Lane}
    (hd : Stamp 1 d) (r : a.Regular (cost l))
    {v : Cloth K} (h : UniformZ (cost l) v)
    (ticket : ∀ x, a.Quiet (a.pitch x) → Price (bill l) (a.gCart x - v x))
    {n} (hn : n ≤ 6) {x} {w : Fin n → KV 4} (hw : Price 0 w) (i k) :
    |iterZ n (fun y => repairK a v y - v y) x w i k| < d ^ driftFee l := by
  have law := Warden.RepairTheory.law r.toRegular v
  have hol := ((law.width h).hol x).sub ((h.hol x).mono (disc_anti (by linarith only [r.width])))
  refine abs_lt_stamp
    ((hol.price_iterZ_disc' (fun y _ => law.price y (ticket y)) mem_disc_self _ hw) i k)
    (hd.pow _) ?_
  rw [one_mul]; exact small_drift l n hn

end Deriv

/-- For a spectator-independent repair. -/
theorem drift_of_simple [Zoom] {v g : Cloth K} {d : K}
    (h : ∀ n ≤ 6, ∀ x (hs : Fin n → KV 4), (∀ j i, |hs j i| ≤ 1) →
      ∀ i k, |iterZ n (fun y => g y - v y) x hs i k| ≤ d) : Drift v (fun _ => g) d := by
  intro n hn vx hs _ hu
  rw [iterZ_change (P := Prod.snd) (w := fun i => (hs i).2) (fun _ _ _ => rfl)
    (fun y => g y - v y) vx]
  exact h n hn _ _ hu

section Time
variable [Zoom]

/-- Bounded time representative by a period. -/
theorem crown (x : KV 4) :
    ∃ t, IntK (t / (2 * K.pi)) ∧ |AxK.shiftT t x 0| ≤ 8 := by
  obtain ⟨n,i,l,u⟩ := IntK.exists_floor (x 0 / (2 * K.pi))
  have p : 0 < 2 * K.pi := mul_pos (by norm_num) K.pi_pos
  refine ⟨-n * (2 * K.pi), by rw [mul_div_cancel_right₀ _ p.ne']; exact i.neg, ?_⟩
  change |x 0 + _| ≤ _
  have b : K.pi ≤ 4 := by
    simpa only [map_ofNat] using! K.real_strictMono.monotone Real.pi_le_four
  rw [le_div_iff₀ p] at l
  rw [div_lt_iff₀ p] at u
  exact abs_le.mpr ⟨by linarith only [l], by linarith only [u,b]⟩

variable [AxK.Theory]

theorem iter_time {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    {f : KV 4 → A} {t} (e : ∀ x, f (AxK.shiftT t x) = f x) (x) (n) (w) :
    iterZ n f (AxK.shiftT t x) w = iterZ n f x w := by
  simp only [AxK.shiftT_eq_add_smul] at e ⊢
  rw [← iterZ_add_const, funext e]

theorem far_nhds {x : KV 4} (h : 5 ≤ AxK.srad x) :
    ∀ᶠ y in nhdsZ x, 4 ≤ AxK.srad y := by
  filter_upwards [disc_mem_nhdsZ 1] with y hy
  have hp : High 1 (y-x) := hy
  have q := AxK.price_srad_sub hp.price
  have q' := abs_lt_stamp q Calendar.Tag.one (by norm_num)
  linarith only [(abs_lt.mp q').1, h]

/-- Reducing the drift test to a slightly enlarged bounded-time ball.
Useful in transferring **absolute** through-six estimates to steps
where the geometric unit may now be of price zero. -/
theorem drift_of_box [Warden.RepairTheory] {a : Ann K} {w} (r : a.Regular w)
    {v : Cloth K}
    (per : ∀ t, IntK (t / (2 * K.pi)) → ∀ x, v (AxK.shiftT t x) = v x)
    {d : K} (hd : 0 ≤ d)
    (h : ∀ n ≤ 6, ∀ x (hs : Fin n → KV 4),
      AxK.srad x ≤ 5 → |x 0| ≤ 8 → (∀ j i, |hs j i| ≤ 1) →
      ∀ i k, |iterZ n (fun y => repairK a v y - v y) x hs i k| ≤ d) :
    Drift v (fun _ => repairK a v) d := by
  apply drift_of_simple
  intro n hn x hs hsmall i k
  have law := Warden.RepairTheory.law r.toRegular v
  rcases le_total (AxK.srad x) 5 with hx|hx
  · obtain ⟨t,ht,he⟩ := crown x
    have e : ∀ y,
        repairK a v (AxK.shiftT t y) - v (AxK.shiftT t y) = repairK a v y - v y :=
      fun y => congrArg₂ _ (law.time (per t ht y)) (per t ht y)
    rw [← iter_time (f := fun y => repairK a v y - v y) e]
    exact h n hn _ _ (by rwa [AxK.srad_shiftT]) he hsmall i k
  · have e : (fun y => repairK a v y - v y) =ᶠ[nhdsZ x] fun _ => 0 :=
      (far_nhds hx).mono fun y hy => sub_eq_zero.mpr (law.far y hy)
    rw [iterZ_congr e, iterZ_const_zero]
    simpa using hd

end Time

/-! ## Quiet-band helpers -/

section Quiet

variable [Zoom]

theorem tube_near [ArcTheory] {b : Spine K} {w} (r : b.Regular w)
    {x} (h : x ∈ b.tube) : NearZ x b.tube := by
  have gap : 0 < b.wide - |b.pitch x - b.p₀| := sub_pos.mpr h
  obtain ⟨p,hp⟩ := exists_low gap.ne'
  obtain ⟨q,hq⟩ := ((r.pitch_reg.hol x h).at_disc mem_disc_self).contAtZ p
  refine ⟨q, fun y hy => ?_⟩
  have s : High p (b.pitch y - b.pitch x) := hq hy
  exact (abs_sub_le _ (b.pitch x) _).trans_lt
    (lt_sub_iff_add_lt.mp ((s.abs_lt hp).trans_eq (abs_of_pos gap)))

theorem tube_mem {b : Spine K} {w} (r : b.Regular w)
    {x} (h : |b.pitch x - b.p₀| ≤ b.quiet) : x ∈ b.tube :=
  r.near_wide (h.trans_lt (by linarith only [r.quiet_small, r.quiet.pos]))

variable {b : Spine K} {r : Hy (Spine ℝ)} {x : KV 4} {xr : Hy (V 4)}

theorem quiet_ev (l : b.Link r) (h : b.Quiet (b.pitch x)) (hx : Reads x xr) :
    Ev (r.Quiet (r.pitch xr)) :=
  ((l.pitch (Set.mem_univ _) hx).sub l.p₀).abs.ev_lt l.quiet h

theorem quiet_of_ev (l : b.Link r) (hx : Reads x xr) (h : Ev (r.Quiet (r.pitch xr))) :
    |b.pitch x - b.p₀| ≤ b.quiet :=
  ((l.pitch (Set.mem_univ _) hx).sub l.p₀).abs.le l.quiet (h.mono fun h => le_of_lt h)

/-- A little weaker than sharp locus. -/
theorem tube_radius [AxK.Theory] {w} (hb : b.Regular w) (hx : x ∈ b.tube) :
    |AxK.srad x - 3| < 0.02 := by
  obtain ⟨h,hz⟩ := hb.locus hx
  obtain ⟨l,r⟩ := abs_lt.mp h
  refine abs_lt.mpr ⟨by linarith only [l, AxK.cylrad_le x], ?_⟩
  have a := pow_lt_pow_left₀ (show AxK.cylrad x < 3.01 by linarith only [r])
    (AxK.cylrad_nonneg x) (show (2:ℕ) ≠ 0 from by decide)
  have u := pow_lt_pow_left₀ hz (abs_nonneg _) (show (2:ℕ) ≠ 0 from by decide)
  rw [sq_abs] at u
  by_contra! c
  have t := pow_le_pow_left₀ (by norm_num)
    (show 3.02 ≤ AxK.srad x by linarith only [c]) 2
  rw [AxK.srad_sq'] at t
  linarith only [t,a,u]

end Quiet

/-! ## Representatives -/

section Reps

variable [Zoom]

theorem box_ev [AxK.Theory] {x : KV 4} {xr : Hy (V 4)} (hx : Reads x xr)
    (hs : AxK.srad x ≤ 5) (ht : |x 0| ≤ 8) : Ev (Box xr) := by
  filter_upwards [
    (AxK.model_srad (Set.mem_univ _) hx).ev_lt (.ofNat 6) (hs.trans_lt (by norm_num)),
    (hx 0).abs.ev_lt (.ofNat 9) (ht.trans_lt (by norm_num))]
    with u s t
  exact ⟨s.le,t.le⟩

omit [Zoom] in
theorem Box.norm {x} (h : Box x) : ‖x‖ ≤ 9 := by
  rw [← tx_sp x,norm_tx]
  exact max_le h.2 ((norm_le_rad _).trans (h.1.trans (by norm_num)))

theorem moderate_of_ev (c : ℝ) {x : Hy ℝ} (h : Ev (|x| ≤ c)) : Moderate x :=
  (Moderate.const c).of_bound (.of_abs_le (h.mono fun h => h.trans (le_abs_self _)))

theorem box_represent {xr : Hy (V 4)} (h : Ev (Box xr)) : ∃ x : KV 4, Reads x xr :=
  ⟨_, fun i => (moderate_of_ev 9 (h.mono fun h => (norm_le_pi_norm _ i).trans h.norm)).reads⟩

variable {n : ℕ} {v : Fin n → KV 4} {vr : Hy (Fin n → V 4)}

theorem directions_represent (h : Ev (Directions vr)) : ∃ v : Fin n → KV 4, Reads v vr ∧ Price 0 v := by
  let v : Fin n → KV 4 := fun j i => K.of (vr j i)
  have m : Reads v vr := fun j i => (moderate_of_ev 2 (h.mono fun h => h j i)).reads
  exact ⟨v, m, price_two fun j i => (m j i).abs.le (.ofNat 2) (h.mono fun h => h j i)⟩

omit [Zoom] in
theorem ev_fin {ι} [Finite ι] {p : Hy (ι → Prop)} (h : ∀ i, Ev (p i)) : Ev (∀ i, p i) :=
  eventually_all.mpr h

theorem directions_ev (hv : Reads v vr) (h : ∀ j i, |v j i| ≤ 1) :
    Ev (Directions vr) :=
  ev_fin fun j => ev_fin fun i =>
    ((hv j i).abs.ev_lt (.ofNat 2) ((h j i).trans_lt (by norm_num))).mono le_of_lt

omit [Zoom] in
theorem ev_bdd {m : ℕ} {p : Hy (ℕ → Prop)} (h : ∀ i ≤ m, Ev (p i)) :
    Ev (∀ i ≤ m, p i) :=
  have e : Ev (∀ i : Fin (m+1), p i) := ev_fin fun i => h _ (Nat.le_of_lt_succ i.isLt)
  e.mono fun e i hi => e ⟨i,Nat.lt_succ_of_le hi⟩

end Reps

/-! ## The through-six test, in both directions

`Slab`: minimal annulus input (`Echoed` suffices); also a reading of the
reference block scale, whether in early or late years. The venue input
is `Firm`.
-/

section Slab

variable [Zoom]

structure Slab (w : ℝ) (a : Ann K) (r : Hy (Ann ℝ)) (d : K) (dr : Hy ℝ) : Prop where
  reg : a.Regular w
  link : a.Link r
  pitch : TameZ r.pitch a.tube
  metric : TameZ r.gCart a.tube
  reads : Reads d dr
  pos : 0 < d

theorem level_models {a : Ann K} {r : Hy (Ann ℝ)} (l : a.Link r) :
    Models a.level r.level :=
  fun _ hx _ hr => l.a.mul ((l.pitch hx hr).sub l.pdag)

namespace Slab

variable {w : ℝ} {a : Ann K} {r : Hy (Ann ℝ)} {d : K} {dr : Hy ℝ}
  {l : Lane} {z : K} {v : Cloth K} {vr : Hy (Cloth ℝ)}

section Reads
variable [TransferTheory] {n : ℕ} {x : KV 4} {xr : Hy (V 4)} {hs : Fin n → KV 4} {hsr : Hy (Fin n → V 4)}

theorem level_reads [ArcTheory] (p : Slab w a r d dr) (hx : Reads x xr)
    (ht : x ∈ a.tube) (hs' : Reads hs hsr) :
    Reads (iterZ n a.level x hs) (iteratedFDeriv ℝ n r.level xr hsr) :=
  ((level_models p.link).mono (Set.subset_univ _)).reads_iterZ
    (.smul (.const p.link.a.moderate_norm) (p.pitch.sub (.const p.link.pdag.moderate_norm)))
    (tube_near p.reg.toRegular ht) hx hs'

theorem drift_reads [Warden.RepairTheory] (p : Slab w a r d dr) (f : Firm w l z v vr)
    (hx : Reads x xr) (hs' : Reads hs hsr) :
    Reads (iterZ n (fun y => repairK a v y - v y) x hs)
      (iteratedFDeriv ℝ n (repair r vr - vr) xr hsr) :=
  have law := Warden.RepairTheory.law p.reg.toRegular v
  have m : Models (fun y => repairK a v y - v y) (repair r vr - vr) :=
    fun _ h _ hr => (law.models p.link f.models h hr).sub (f.models h hr)
  m.reads_iterZ
    ((Warden.tame_repair p.reg.toRegular p.link p.pitch p.metric f.tame).sub f.tame)
    ⟨0, Set.subset_univ _⟩ hx hs'

end Reads

variable [Request] [Design] [Block] [TransferTheory]

/-- Verifying in the initial block: all representatives satisfy the through-six
test, via strict comparisons (price savings). -/
theorem six_ev [Warden.RepairTheory] [ArcTheory] [Forecast] [Forecast.Ready]
    (p : Slab (cost l) a r d dr) (f : Firm (cost l) l z v vr) (hd : Stamp 1 d)
    (ticket : ∀ x, a.Quiet (a.pitch x) → Price (bill l) (a.gCart x - v x)) :
    Ev (Six l r vr dr) := by
  apply Ev.mp _ (Ev.mp _ (.of_forall (fun d k => Six.mk d k)))
  · apply ev_bdd
    intro n hn
    refine ev_forall.mpr fun xr => ev_imp.mpr fun hb => ev_imp.mpr fun hq =>
      ev_forall.mpr fun hsr => ev_imp.mpr fun hu => ?_
    obtain ⟨x,hx⟩ := box_represent hb
    obtain ⟨hs,hr,hv⟩ := directions_represent hu
    have ht := tube_mem p.reg.toRegular (quiet_of_ev p.link.toLink hx hq)
    exact ((p.level_reads hx ht hr).abs.ev_lt ((p.reads.pow _).inv (pow_ne_zero _ p.pos.ne'))
      (through_level hd p.reg hn ht hv)).mono le_of_lt
  · apply ev_bdd
    intro n hn
    refine ev_forall.mpr fun xr => ev_imp.mpr fun hb =>
      ev_forall.mpr fun hsr => ev_imp.mpr fun hu => ev_fin fun i => ev_fin fun k => ?_
    obtain ⟨x,hx⟩ := box_represent hb
    obtain ⟨hs,hr,hv⟩ := directions_represent hu
    exact (((p.drift_reads f hx hr) i k).abs.ev_lt (p.reads.pow _)
      (through_drift hd p.reg f.width ticket hn hv i k)).mono le_of_lt

variable [AxK.Theory]

/-- Recovering at *any* scale. No slack needed on the test thresholds
themselves. -/
theorem drift [Warden.RepairTheory] (p : Slab w a r d dr) (f : Firm w l z v vr)
    (test : Ev (Six l r vr dr)) :
    Drift v (fun _ => repairK a v) (d ^ driftFee l) := by
  apply drift_of_box p.reg (fun _ h => f.time h) (pow_nonneg p.pos.le _)
  intro n hn x hs hx ht hu i k
  apply ((p.drift_reads f (.rep x) (.rep hs)) i k).abs.le (p.reads.pow _)
  filter_upwards [test, box_ev (.rep x) hx ht, directions_ev (.rep hs) hu] with _ he hb hi
  exact he.drift n hn _ hb _ hi i k

theorem level [ArcTheory] (p : Slab w a r d dr) (test : Ev (Six l r vr dr))
    (n) (hn : n ≤ 6) (x) (hq : a.Quiet (a.pitch x))
    (hs : Fin n → KV 4) (hu : ∀ j i, |hs j i| ≤ 1) :
    |iterZ n a.level x hs| ≤ (d ^ s 632)⁻¹ := by
  obtain ⟨t,_,ht⟩ := crown x
  have e : ∀ y, a.level (AxK.shiftT t y) = a.level y := by
    intro y; rw [Ann.level, p.reg.pitch_time]; rfl
  rw [← iter_time e]
  let z := AxK.shiftT t x
  have hz : a.Quiet (a.pitch z) := by unfold z; rwa [p.reg.pitch_time]
  have h := tube_mem p.reg.toRegular (le_of_lt hz)
  have s : AxK.srad z ≤ 5 := by
    linarith only [(abs_lt.mp (tube_radius p.reg.toRegular h)).2]
  refine (p.level_reads (.rep z) h (.rep hs)).abs.le
    ((p.reads.pow _).inv (pow_ne_zero _ p.pos.ne')) ?_
  filter_upwards [test, box_ev (.rep z) s ht, quiet_ev p.link.toLink hz (.rep z),
    directions_ev (.rep hs) hu] with _ he hb hq hi
  exact he.level n hn _ hb hq _ hi

end Slab
end Slab

open OfScientific in
theorem dec [Zoom] (n e : ℕ) :
    Reads (ofScientific n true e : K) (ofScientific n true e) := by
  have h := Reads.real (ofScientific n true e : ℚ)
  rw [map_ratCast] at h
  simpa only [Rat.cast_ofScientific] using h

/-! ## A little geometry near a lane

`Cove` says we're within a small number of lane units in the meridian
coordinates (and within the prescribed borders in the case of the main lane).
-/

section Cove

open ZoomCalc.Cart

variable [Zoom]

theorem size_length [GenericTheory] (z : KV 2) : size z ≤ length2 z := by
  refine BigZ.size_vector_le_iff.mpr fun i => ?_
  rw [← K.sqrt_sq_eq_abs]
  apply K.sqrt_mono
  rw [sq]
  exact Finset.single_le_sum (f := fun j => z j * z j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

variable [Request] [Design] [Block] [Ridge] [Loop]

structure Cove (b : Belt) (x : KV 4) : Prop where
  size : Cart.size (b.find x) ≤ 2
  here : ∃ t y, b.send t y (b.find x) = x
  corridor : b.lane = .main →
    K.real Loop.xmin < b.find x 0 ∧ b.find x 0 < K.real Loop.xmax

namespace Cove

variable {b : Belt} {x : KV 4} {w : ℝ}

theorem radius (h : Cove b x) (r : b.Regular w) :
    |Hall.radius x - 3| ≤ 0.000001 ∧ |AxK.cylrad x - 3| ≤ 0.000001 := by
  obtain ⟨t,y,e⟩ := h.here
  have p := r.send_near t y (h.size.trans (by norm_num))
  rw [e] at p
  exact ⟨p.1, p.2.1⟩

theorem ridge (h : Cove b x) (r : b.Regular w) (a : Hall K) (e : a.s = b.mag.s) :
    |a.R x - 0.005| ≤ 0.000001 := by
  obtain ⟨t,y,hx⟩ := h.here
  have p := r.ridge t y (h.size.trans (by norm_num))
  rw [hx] at p
  rw [Hall.R, e, show (0.005:K) = 1/200 by norm_num]
  exact p

variable [GenericTheory]

theorem of_pitch {a : Spine K} (p : a.Position b)
    (hx : -(1.25 * a.wide) ≤ a.orient * (a.pitch x - a.p₀)) : Cove b x :=
  let ⟨s,h,c⟩ := p.exterior hx
  ⟨(size_length _).trans (s.le.trans (by norm_num)), h, c⟩

theorem of_near {a : Spine K} (p : a.Position b) (r : a.Regular w)
    (hx : a.Near (a.pitch x)) : Cove b x := by
  obtain ⟨l,u⟩ := abs_lt.mp (r.near_wide hx)
  apply of_pitch p
  rcases r.orient with e|e <;> rw [e] <;> linarith only [l,u]

variable {a : Ann K}

theorem main (p : a.toSpine.Position b) (hl : b.lane = .main)
    (r : a.Regular w) (hx : a.level x ≤ a.a * a.quiet) : Cove b x := by
  unfold Ann.level at hx
  have l := le_of_mul_le_mul_left hx r.a.pos
  apply of_pitch p
  rw [p.orient, ite_eq_left hl]
  linarith only [l, (abs_le.mp r.pdag).2, r.quiet.pos, r.quiet_small, r.near_small]

theorem disk (p : a.toSpine.Position b) (hl : b.lane ≠ .main)
    (r : a.Regular w) (hx : 0 < a.level x) : Cove b x := by
  unfold Ann.level at hx
  have l := pos_of_mul_pos_right hx r.a.pos.le
  apply of_pitch p
  rw [p.orient, ite_eq_right hl]
  linarith only [l, (abs_le.mp r.pdag).1, r.quiet.pos, r.quiet_small, r.near_small]

end Cove
end Cove
/-! ## Climate and magnitude -/

variable [Request] [Design] [Forecast] [Block]

omit [Forecast] in
theorem annWidth_eq (l : Lane) : annWidth l = cost l := by
  cases l <;> simp [annWidth,cost]

omit [Forecast] in
theorem seed_le (l : Lane) : seed l ≤ cost l := by
  cases l <;> simp [seed, cost] <;> eprice []

theorem bill_le [Forecast.Ready] (l) : bill l ≤ charge l 1.722 := by
  cases l <;> simp [bill, charge, firstF, Lane.startWt] <;> eprice []

variable [Table] [Flask] [Vista]

open Room.Station (Backdrop)

theorem base_climate [Ridge] [Loop] [Fleet] [Backdrop] [Ell.Respond] [Ell.Threshold] [Full] :
    Climate dawn .base 1 :=
  ⟨Full.holds, T.mon_reads, zero_le_one, fun t => (by rw [one_mul]; exact ExactPrice.mon t),
    mon_pos, mon_zero, mon_add, mon_strictAnti⟩

section

variable [Zoom]

abbrev field (u : Hy UIdx) (l : Lane) : Hy (Cloth ℝ) := atWorld u (Vista.venue l)
abbrev fieldK (u : Hy UIdx) (l : Lane) := readCloth (field u l)

namespace Climate

variable {u : Hy UIdx} {g : Magnitude} {w : ℝ} (h : Climate u g w)
include h

theorem firm (l : Lane) :
    Firm (w * cost l) l (order u l) (fieldK u l) (field u l) :=
  have p := h.venue l
  have le := mul_le_mul_of_nonneg_left (seed_le l) h.valid.weight
  { p with width := ⟨p.width.lifts, fun _ => (p.width.hol _).mono (disc_anti le)⟩ }

theorem d_read : Reads (g.pow 1) (atWorld u d) :=
  (h.pow 1).congr (.of_forall (Real.rpow_one _))

theorem nat_pow (n : ℕ) : g.pow n = (g.pow 1)^n :=
  (h.pow n).uniq ((h.d_read.pow _).congr (.of_forall (Real.rpow_natCast _ _).symm))

theorem s_read : Reads g.s (atWorld u photonWidth) :=
  (h.pow sVal).congr (.of_forall (Real.rpow_sub (@Block.tiny _ _ _ u).pos hVal εVal))

theorem lambda_read : Reads (lambda g) (atWorld u (-3 * m ^ 2)) :=
  (Reads.ofNat 3).neg.mul ((h.pow _).pow 2)

variable [Aperture] (l : Lane) (r : Hy (Ann ℝ))

theorem hall_d : (arenaK l u r).d = g.pow 1 := h.d_read.of_eq

theorem hall_s : (arenaK l u r).s = g.s := h.s_read.of_eq

theorem hall_lam : (arenaK l u r).lam = lambda g := by
  have e : (arenaK l u r).m = g.pow (s 800) := (h.pow (s 800)).of_eq
  rw [Hall.lam,e]; rfl

theorem hall_firm : Firm (w * cost l) l (arenaK l u r).mz (fieldK u l) (field u l) := by
  have e : (arenaK l u r).mz = order u l := by
    by_cases b : l = .main <;> simp [arenaK, order, arena, b, atWorld]
  exact e.symm ▸ h.firm l

theorem R_read [AxK.Theory] {x} {xr : Hy (V 4)} (hx : Reads x xr) :
    Reads ((arenaK l u r).R x) ((arena l u r).R xr) := by
  rw [Hall.R, h.hall_s]
  exact ((AxK.model_srad (Set.mem_univ _) hx).sub (.ofNat 3)).div h.s_read
    (h.valid.pos _).ne'

theorem off_models [TransferTheory] : Models (arenaK l u r).off (atWorld u Vista.off) :=
  h.off.tame.models_shadowZ

end Climate
end

variable [Ridge] [Loop] [Cap]

omit [Table] [Flask] [Vista] in
theorem pad_sub [Zoom] (b : Belt) : b.areaPad ⊆ b.area :=
  fun _ ⟨z, ⟨x,h,e⟩, a⟩ => ⟨z, ⟨x,h.1,e⟩, a⟩

/-- Bundle for the annulus at a passage. -/
structure Passage [Zoom] (u : Hy UIdx) (g : Magnitude) (w : ℝ) (l : Lane)
    (r : Hy (Ann ℝ)) : Prop extends Climate u g w,
    Echoed ⟨g,l⟩ (Ann.shadow r) r (w * cost l)

def Ticket [Zoom] (u : Hy UIdx) (l : Lane) (r : Hy (Ann ℝ)) : Prop :=
  let a := Ann.shadow r
  ∀ x, a.Quiet (a.pitch x) → Price (bill l) (a.gCart x - fieldK u l x)

theorem Passage.slab [Zoom] {u : Hy UIdx} {g : Magnitude} {w : ℝ} {l : Lane}
    {r : Hy (Ann ℝ)} (h : Passage u g w l r) :
    Slab (w * cost l) (Ann.shadow r) r (g.pow 1) (atWorld u d) :=
  ⟨h.regular, h.link, h.pitch_raw.rate.tame, h.metric_raw.tame, h.d_read, h.valid.pos _⟩

section
variable [Fleet] [Backdrop] [Ell.Respond] [Ell.Threshold] [Full]
  {l : Lane} {r : Hy (Ann ℝ)}

theorem Fed.passage (h : Fed l r) : Passage dawn .base 1 l r :=
  ⟨base_climate, by rw [one_mul, ← annWidth_eq]; exact h.echo⟩

theorem Fed.ticket [Forecast.Ready] (h : Fed l r) : Ticket dawn l r := by
  intro x hq
  have hx := pad_sub _ (h.echo.pad (tube_mem h.echo.regular.toRegular (le_of_lt hq)))
  have p : NearCost l (Ann.shadow r).gCart x := h.meal.fit hx
  have q : NearCost l (fieldK dawn l) x := Full.venue _ _ hx
  unfold NearCost at p q
  simpa only [sub_sub_sub_cancel_right] using (p.sub q).mono (bill_le _)

theorem Fed.six [ArcTheory] [TransferTheory] [Warden.RepairTheory] [Forecast.Ready]
    (h : Fed l r) : Ev (Six l r (Vista.venue l) d) := by
  have f := h.passage.firm l
  have s := h.passage.slab
  rw [one_mul] at f s
  exact s.six_ev f (Calendar.Tag.of_exact (.mon _) (mon_pos _)) h.ticket

end

variable [Ell.Respond] [Ell.Threshold] [Aperture]

def Weather (u : Hy UIdx) (l : Lane) (r : Hy (Ann ℝ)) : Prop :=
  Ev (Packed (u := u) l r)

omit [Ridge] [Loop] [Cap] in
theorem Weather.six {u : Hy UIdx} {l : Lane} {r : Hy (Ann ℝ)} (h : Weather u l r) :
    Ev (Six l r (field u l) (atWorld u d)) := h.mono fun p => Packed.six (u := u) p

namespace Passage

variable [Zoom] {u : Hy UIdx} {g : Magnitude} {w : ℝ} {l : Lane} {r : Hy (Ann ℝ)}
  (p : Passage u g w l r)

include p

omit [Ell.Respond] [Ell.Threshold] in
theorem depth_margin (hl : l = .main) :
    let a := arenaK l u r
    a.d ^ s 630 < a.ann.a * a.ann.quiet := by
  change (arenaK l u r).d ^ s 630 < (Ann.shadow r).a * (Ann.shadow r).quiet
  rw [p.hall_d, ← p.nat_pow, p.position.depth, p.quiet]
  simp only [hl, ↓reduceIte, quiet]
  rw [← p.valid.add]
  exact p.valid.anti (by unfold hVal; eprice [])

variable [AxK.Theory] [TransferTheory]

theorem nudge (h : Weather u l r) (hl : l = .main) (x : KV 4)
    (lo : -0.1 ≤ (arenaK l u r).off x) :
    let a := arenaK l u r
    |Hall.radius x - 3| ≤ 0.01 ∧ a.d ^ s 640 < a.level x ∧
    |a.R x - 0.005| ≤ 0.00001 := by
  have lo' := (dec 11 2).neg.ev_lt (p.off_models l r (Set.mem_univ _) (.rep x))
    (lt_of_lt_of_le (by norm_num) lo)
  have e := (h.and lo').mono fun ⟨k,l⟩ => Packed.nudge (u := u) k hl _ l.le
  refine ⟨?_, ?_, ?_⟩
  · exact ((AxK.model_srad (Set.mem_univ _) (.rep x)).sub (.ofNat 3)).abs.le (dec 1 2) e.left
  · rw [p.hall_d]
    exact (lt_two_mul_self (pow_pos (p.valid.pos _) _)).trans_le
      (((Reads.ofNat 2).mul (p.d_read.pow _)).le
        (level_models p.link (Set.mem_univ _) (.rep x)) e.right.right)
  · exact ((p.R_read l r (.rep x)).sub (dec 5 3)).abs.le (dec 1 5) e.right.left

end Passage

/-! ## Using a prepared environment at any scale -/

structure Surf [Zoom] (u : Hy UIdx) (g : Magnitude) (w : ℝ) (l : Lane)
    (r : Hy (Ann ℝ)) : Prop extends Passage u g w l r where
  geo : (Belt.mk g l).Regular (w * DVal)
  weather : Weather u l r

namespace Surf

variable [Zoom] {u : Hy UIdx} {g : Magnitude} {w : ℝ} {l : Lane} {r : Hy (Ann ℝ)}
  (p : Surf u g w l r)
include p

theorem small_s : (arenaK l u r).s ≤ 0.001 := by
  have h : |g.rad - 3| ≤ 0.000001 := p.geo.rad_near
  rw [Magnitude.rad, ridgeR, map_div₀, map_one, map_ofNat] at h
  rw [p.hall_s]; linarith only [(abs_le.mp h).2]

variable [GenericTheory]

theorem edge (hl : l = .main) (x) (hx : 0.088 ≤ (arenaK l u r).R x) :
    let a := arenaK l u r
    a.ann.a * a.ann.quiet < a.level x := by
  dsimp only
  by_contra! c
  have z := Cove.main p.position hl p.regular c
  have b := z.ridge p.geo _ (p.hall_s l r)
  linarith only [(abs_le.mp b).2, hx]

theorem depth (hl : l = .main) (x) (hx : 0.088 ≤ (arenaK l u r).R x) :
    (arenaK l u r).d ^ s 630 < (arenaK l u r).level x :=
  (p.depth_margin hl).trans (p.edge hl x hx)

variable [AxK.Theory]

theorem disk (hl : l ≠ .main) (x) (hx : 0 < (arenaK l u r).level x) :
    (2 < Hall.radius x ∧ Hall.radius x < 4) ∧ x 1 ^ 2 + x 2 ^ 2 ∈ Set.Icc 4 16 := by
  have z := Cove.disk p.position hl p.regular hx
  obtain ⟨s,c⟩ := z.radius p.geo
  exact ⟨⟨by linarith only [(abs_le.mp s).1], by linarith only [(abs_le.mp s).2]⟩, by
    rw [← AxK.cylrad_sq]
    convert Set.mem_Icc.mpr ⟨pow_le_pow_left₀ (show (0:K) ≤ 2 by norm_num)
      (show 2 ≤ AxK.cylrad x by linarith only [(abs_le.mp c).1]) 2,
      pow_le_pow_left₀ (AxK.cylrad_nonneg _)
        (show AxK.cylrad x ≤ 4 by linarith only [(abs_le.mp c).2]) 2⟩ using 1
    norm_num⟩

variable [TransferTheory]

theorem scan (hl : l = .main) {X} (hX : 0 < X)
    (hf : Hall.front X 0.005 ≤ (arenaK l u r).ann.a * (arenaK l u r).ann.quiet)
    (x) (hx : (arenaK l u r).R x ∈ Set.Icc 0.095 1.01) :
    (arenaK l u r).Scan X 0.005 x := by
  refine ⟨hf.trans (p.edge hl x ((by norm_num : (0.088:K) ≤ 0.095).trans hx.1)).le, fun _ => ?_⟩
  have sp : 0 < (arenaK l u r).s := p.hall_s l r ▸ p.valid.pos _
  obtain ⟨hx,ux⟩ := hx
  refine le_trans ?_ (show (0:K) ≤ Hall.rim X 0.005 from add_nonneg (by norm_num)
    (div_nonneg (by norm_num) hX.le))
  unfold Hall.floor
  rw [max_le_iff]
  constructor
  · rw [Hall.R, le_div_iff₀ sp] at hx
    rw [Hall.R, div_le_iff₀ sp] at ux
    rw [abs_of_nonneg (by linarith only [sp,hx])]
    linarith only [ux,p.small_s]
  · by_contra! high
    have k := (p.nudge p.weather hl x (le_trans (by norm_num) high.le)).2.2
    linarith only [hx,(abs_le.mp k).2]

/-- The low entry guarantees at all passages. -/
theorem upon [Warden.RepairTheory] [ArcTheory] {early : Prop}
    (e : early → Ticket u l r) :
    Upon (w * cost l) early (arenaK l u r) (fieldK u l) (field u l) where
  toFirm := p.hall_firm l r
  regular := p.regular
  vacuum x hx := by rw [p.hall_lam]; exact p.vacuum x hx
  ticket := e
  drift := by
    rw [p.hall_d]
    exact p.slab.drift (p.firm l) p.weather.six
  level n hn x hx hs hu := by
    rw [p.hall_d]
    exact p.slab.level p.weather.six n hn x hx hs hu
  disk hl x hx := (p.disk hl x hx).1
  reef x hx :=
    ((Cove.of_near p.position p.regular.toRegular hx).ridge p.geo _ (p.hall_s l r)).trans
      (by norm_num)
  nudge hl x lo hi := by
    have z := p.nudge p.weather hl x lo
    refine ⟨max_le ?_ hi, z.2⟩
    linarith only [z.1]

end Surf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env
