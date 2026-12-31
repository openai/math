module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Iterate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Drive prices

Estimates at trials and fixed points. Three parts: kinematics,
momentum drive, density drive.

## Small slip between material and travel derivative

This is where the dynamic speed gauge pays off. A conservative
derivative estimate transfers directly to the corresponding
corrected derivative by subtracting the divergence term.

We also prove the stiff bounds and the acceleration estimates.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Ride
open Analysis.AsymptoticField Packet Compact ElasticDrive
open scoped FastPack

variable [Scale]

/-- Multiply by a packet supported on low labels. -/
theorem low_mul {a : ℝ} {C : Cost} {R : Coord → Wt} {S} {f g : Qpkt}
    (hf : WOver f R S (.onlyLow a))
    (hg : WOver g R S C) : WOver (f * g) R S (a • C) := by
  intro x hx hs
  refine ((hf.mul hg) x hx hs).mono ?_
  have ha : 0 ≤ a := (hf x hx hs).nonneg.1
  obtain ⟨hl, hd, hk⟩ : 0 ≤ C.lo ∧ 0 ≤ C.d ∧ 0 ≤ C.k := (hg x hx hs).nonneg
  change max (a * C.lo) (max (0 * C.d) (0 * C.k)) ≤ a * C.lo ∧
    max (max (a * C.d) (0 * C.lo)) (max (0 * C.d) (0 * C.k)) ≤ a * C.d ∧
    max (0 * C.top) (max (max a 0) 0 * C.k) ≤ a * C.k
  simp [ha, mul_nonneg ha hl, mul_nonneg ha hd, mul_nonneg ha hk]

section Sweep

/-- Bounds on conservative derivatives and travel all at
the same cost. On symbols the multiplier on costs from taking
any of these derivatives is bounded by `Rates.sweep`, which
gains even on high labels in the narrow wake. -/
structure Swept (f : Qpkt) (R : Coord → Wt) (S) (C : Cost) : Prop where
  Tz : WOver (Tz f) R S C
  Ta : WOver (Ta f) R S C
  travel : WOver (travel f) R S C

variable {R : Coord → Wt} [Weight R] {f : Qpkt}
  {w : Width} {z q : 𝓡} {C : Cost}

theorem swept (hs : CompactSym w f) (h : WOver f R (QPatch z q) C) :
    Swept f R (QPatch z q) ((rates w z).sweep.had C) := by
  have b := h.bill hs
  have basic : Swept f R (QPatch z q) (zCost.had C) := by
    refine ⟨b.Tz, ?_, b.travel⟩
    intro x hx he
    refine (b.Ta x hx he).mono (Cost.le_of_eval_le fun i => ?_)
    rw [Cost.eval_had]
    exact le_mul_of_one_le_left (Cost.eval_nonneg (h x hx he).nonneg i)
      (one_le_zCost_eval i)
  unfold rates
  split_ifs with _ _ hz
  · exact basic
  · exact basic
  · obtain ⟨rfl, hz⟩ := hz
    exact ⟨b.Tz_right hz, b.Ta_right hz, b.travel_right (hz.mono (by tfast))⟩
  · exact basic

/-- The conservative and corrected derivatives have the same cost bounds. -/
theorem corrected (hs : CompactSym w f) (h : WOver f R (QPatch z q) C) :
    WOver (Qz f) R (QPatch z q) ((rates w z).sweep.had C) ∧
    WOver (Qa f) R (QPatch z q) ((rates w z).sweep.had C) := by
  let G := rates w z
  have gl : Cost.const G.gain ≤ G.sweep := by unfold G; rates_le
  have gh : G.sweep.had 1 ≤ .onlyLow G.gain := by unfold G; rates_le
  have cross {g} (hg : WOver g R (QPatch z q) (G.sweep.had 1)) :
      WOver (g * f) R (QPatch z q) (G.sweep.had C) := by
    intro x hx he
    refine (low_mul (hg.mono gh) h x hx he).mono (Cost.le_of_eval_le fun i => ?_)
    rw [Cost.eval_smul, Cost.eval_had]
    exact mul_le_mul_of_nonneg_right (by simpa using Cost.monotone_eval gl i)
      (Cost.eval_nonneg (h x hx he).nonneg i)
  have t := swept hs h
  have s := swept (R := R) (z := z) (q := q) (w := w) CompactSym.one WOver.one
  rw [Kit.Qz_eq, Kit.Qa_eq]
  exact ⟨t.Tz.sub_same (cross s.Tz), t.Ta.sub_same (cross s.Ta)⟩

end Sweep

namespace Rates

variable (c : Rates)

def advect (C : Cost) := c.ax * (c.sweep.had C)

/-- First derivative price for area. -/
def pull := c.fee (‖A‖ * ‖D‖^505 * c.reserve * c.gain)

/-- Acceleration price. -/
def accel := c.fee (‖K‖ * ‖A‖ * ‖D‖^510 * c.reserve)

end Rates

theorem Free.compact_D {x : Kit Qpkt} {r : Run Qpkt} (h : Free x)
    {w} (hr : r.All (CompactSym w)) {f} (hs : CompactSym w f) :
    CompactSym w (x.D r f) := by
  have u := hr.du
  have v := hr.dv
  have drift := compact_damp.mul (u.add ((compact_speed.mul compact_pitch).mul v))
  rw [Kit.D_expand, h.u_eq, h.v_eq]
  exact ((hs.dt.add ((compact_speed.add u).mul hs.dz)).add (v.mul hs.da)).add (drift.mul hs.dq)

namespace Pilot

variable {μ : Bool} {w : Width} {M : 𝓡 → ℝ} {x : Kit Qpkt} {r : Run Qpkt}
  {f : Qpkt} {C : Cost} {z q : 𝓡} (p : Pilot μ w M x r)
include p

theorem qz : Qz x.Z = dz x.dY := by
  rw [p.free.Z_eq, Qz, Grid.dq_Qpkt, p.ready.dY_q, mul_zero, add_zero, Grid.dz_Qpkt]

theorem qa : Qa x.Z = da x.dY := by
  rw [p.free.Z_eq, Qa, Grid.dq_Qpkt, p.ready.dY_q, mul_zero, add_zero, Grid.da_Qpkt]

theorem adv {w' R} [Weight R] (hs : CompactSym w' f) (h : WOver f R (QPatch z q) C) :
    WOver (x.adv r f) R (QPatch z q) ((rates w' z).advect C) := by
  have u := (p.trial.u z q).changeWeight R
  have v := ((p.trial.a z q).mono ang_le_ax).changeWeight R
  have eq : (rates w z).ax = (rates w' z).ax := by unfold rates; split_ifs <;> rfl
  rw [eq] at u v
  obtain ⟨a, b⟩ := corrected hs h
  exact (u.mul a).add_same (v.mul b)

/-! ## Kinematics -/

theorem spatial (z q) :
    Pays z q (dz x.dY) (rates w z).pull ∧ Pays z q (da x.dY) (rates w z).pull := by
  rw [← p.qz, ← p.qa, p.free.Z_eq]
  obtain ⟨a, b⟩ := corrected p.ready.sym.dY (p.ready.y z q)
  have e : (rates w z).sweep.had (rates w z).area ≤ (rates w z).pull := by rates_le
  exact ⟨a.mono e, b.mono e⟩

theorem H (z q) : Pays z q (x.H r) (rates w z).pull := by
  rw [Kit.H, p.free.Z_eq, p.free.D_eq]
  have h := p.ready.y z q
  have g := p.ready.sym.dY
  exact ((swept g h).travel.add (p.adv g h)).mono (by rates_le)

theorem DY (z q) : Pays z q (x.D r (2 * x.Y)) (rates w z).pull := by
  have h := p.H z q
  rw [Kit.H, p.free.Z_eq] at h
  rw [Kit.Y, two_mul, Kit.D_add, Kit.D_add]
  have y : Pays z q (x.D r x.Y₀) (rates w z).pull := by
    have hu := (over_speed pWeight _).add (p.trial.u z q)
    have o := p.ready.old
    rw [Kit.D_expand, o.Y_t, o.Y_a, o.Y_q, mul_zero, mul_zero, add_zero, add_zero, zero_add,
      p.free.u_eq]
    exact (hu.mul (o.Y_z.univQ z q)).mono (by rates_le)
  exact (y.add_same h).add_same (y.add_same h)

theorem sym_H : CompactSym w (x.H r) := by
  rw [Kit.H, p.free.Z_eq]; exact p.free.compact_D p.trial.sym p.ready.sym.dY

-- The quadratic terms (including v² which needn't decay in the wake).
private abbrev small (c : Rates) := c.fee (Real.exp (-0.57) * c.reserve ^ 2)

private theorem quadratic (z q) :
    Pays z q (x.rr r - x.iY * travel (x.H r)) (small (rates w z)) := by
  have hh := p.H z q
  have i := p.ready.iY z q
  rw [Kit.rr, p.free.v_eq, p.free.D_eq, mul_add, sub_right_comm, sub_right_comm (_ + _),
    ← Kit.iY, add_sub_cancel_left]
  exact (((i.mul (p.adv p.sym_H hh)).sub ((i.mul hh).pow 2)).sub ((p.trial.a z q).pow 2)).mono
    (by rates_le)

private theorem accel_price {C F : Cost}
    (h : Pays z q (travel (x.H r)) C)
    (e : small (rates w z) ⊔ ((rates w z).fine 1 * C) ≤ F) :
    Pays z q (x.rr r) F := by
  rw [← sub_add_cancel (x.rr r) (x.iY * travel (x.H r))]
  exact ((p.quadratic z q).add ((p.ready.iY z q).mul h)).mono e

theorem rr (z q) : Pays z q (x.rr r) (rates w z).accel :=
  p.accel_price (swept p.sym_H (p.H z q)).travel (by rates_le)

/-! ## The better acceleration estimates -/

private theorem tt_up (hz : Up z) (q) :
    Pays z q (travel (travel x.dY)) (.const (Real.exp (-4.999) * zGain z ^ 2)) := by
  rw [travel_apply x.dY, map_add, travel_mul, travel_apply speed, dt_speed, dz_speed,
    mul_zero, add_zero, zero_mul, zero_add, travel_apply, travel_apply]
  have he : dt (dz x.dY) = dz (dt x.dY) := pd_comm _ _ _
  rw [he]
  have hq : Pays z q speed 1 := over_speed _ _
  have ht := (p.ready.area.up_tt z hz).onQ q
  have hm := (p.ready.area.up_zt z hz).onQ q
  have hr := (p.ready.area.up_zz z hz).onQ q
  with_reducible_and_instances exact ((ht.add (hq.mul hm)).add
    (hq.mul (hm.add (hq.mul hr)))).mono (by cost_le)

theorem accel : AccelBounds (x.rr r) where
  bound z := pays_Z fun q => (p.rr z q).mono (by rates_le)
  band z q h := p.accel_price ((p.H z q).travel_tuned p.sym_H h) (by rates_le)
  up z hz := pays_Z fun q => by
    -- Main term is free travel squared on the area perturbation.
    have e : Pays z q (x.H r - travel x.dY) (.const (Real.exp (-8))) := by
      rw [Kit.H, p.free.Z_eq, p.free.D_eq, add_sub_cancel_left]
      exact (p.adv p.ready.sym.dY (p.ready.y z q)).mono (by rw [rates_up w hz]; cost_le)
    have g := p.sym_H.sub p.ready.sym.dY.travel
    have t := ((e.bill g).travel).add (p.tt_up hz q)
    rw [map_sub, sub_add_cancel] at t
    exact p.accel_price t (by rw [rates_up w hz]; cost_le)

end Pilot

/-! ## Stiffness -/

variable {w : Width} {z q : 𝓡}

-- Target for the slip and stiff estimates. This fits the
-- stated budget (for wide test functions: through front
-- and some wake).
private abbrev mark (c : Rates) := Real.exp (-0.146) * c.gain * c.reserve

private theorem mark_le (h : w = .narrow ∨ ¬ ZRight (Real.exp 0.141) z) :
    mark (rates w z) ≤ budget z := by
  rcases z_trichotomy (Real.exp_pos 0.141).le z with l | m | r
  · rw [rates_up w (l.mono (by tfast))]; cost_le
  · unfold rates; split_ifs <;> cost_le [m]
  · have a : ¬ Up z := fun k => r.2.asymm k.2
    have b : ¬ Ahead z := fun k => r.2.asymm k.2
    have c : w = .narrow ∧ ZRight ‖Bw‖ z :=
      ⟨h.resolve_right (not_not.mpr r), r.mono (by tfast)⟩
    rw [rates, ite_eq_right a, ite_eq_right b, ite_eq_left c]; cost_le

variable {f : Qpkt} {μ : Bool} {M : 𝓡 → ℝ} {x : Kit Qpkt} {r : Run Qpkt}

private theorem quiet (hs : CompactSym .narrow f)
    (h : ∀ z q, Pays z q f (.const (mark (rates .narrow z)))) :
    Suppressed f :=
  ⟨hs, fun z =>
    let e := mark_le (z := z) (.inl rfl)
    (pays_Z (h z)).mono ⟨e, e, e⟩⟩

theorem Pilot.slip (p : Pilot μ w M x r)
    {w' R a} [Weight R] (hz : w' = .narrow ∨ ¬ ZRight (Real.exp 0.141) z)
    (hs : CompactSym w' f) (ha : 0 ≤ a)
    (h : WOver f R (QPatch z q) (.const a)) :
    WOver (x.D r f - travel f) R (QPatch z q) (.const (budget z * a)) := by
  have e := mul_le_mul_of_nonneg_right (mark_le hz) ha
  rw [p.free.D_eq, add_sub_cancel_left]
  refine (p.adv hs h).mono (le_trans (b := Cost.const _) ?_ ⟨e, e, e⟩)
  unfold rates; split_ifs <;> cost_le [ha]

private abbrev rect (c : Rates) := Cost.const (Real.exp (-0.287) * c.reserve)

private theorem soft (hs : CompactSym .narrow f)
    (h : ∀ z q, Pays z q f (rect (rates .narrow z))) :
    Soft Suppressed f := by
  have e z : (rates .narrow z).sweep.had (rect (rates .narrow z)) ≤
      .const (mark (rates .narrow z)) := by rates_le
  have cm : CompactSym .narrow crossDamp := compact_damp.mul (compact_speed.mul compact_pitch)
  exact {
    z := quiet (hs.dz.add (compact_damp.mul hs.dq)) fun z q =>
      (corrected hs (h z q)).1.mono (e z)
    a := quiet (hs.da.add (cm.mul hs.dq)) fun z q =>
      (corrected hs (h z q)).2.mono (e z)
  }

namespace Pilot

variable (p : Pilot μ .narrow M x r)
include p

private theorem pull_D (hs : CompactSym .narrow f)
    (h : ∀ z q, Pays z q f (rates .narrow z).pull) : Suppressed (x.D r f) := by
  apply quiet (p.free.compact_D p.trial.sym hs)
  intro z q
  rw [p.free.D_eq]
  exact ((swept hs (h z q)).travel.add (p.adv hs (h z q))).mono (by rates_le)

private theorem divergence : Suppressed (x.divergence r) := by
  rw [p.free.divergence_eq]
  have u := p.trial.sym.du
  have v := p.trial.sym.dv
  exact quiet (u.Tz.add v.Ta) fun z q =>
    ((swept u (p.trial.u z q)).Tz.add (swept v (p.trial.a z q)).Ta).mono (by rates_le)

theorem stiff : Stiff Suppressed x r := by
  have g := p.ready.sym.dY
  have y : CompactSym .narrow (2 * x.Y) := by
    have y := p.ready.sym.Y₀.add g
    rw [two_mul]; exact y.add y
  have s : CompactSym .narrow (x.s r) := by
    rw [Kit.s, p.free.v_eq]; exact y.mul p.trial.sym.dv
  exact {
    q := by rw [p.free.Z_eq]; exact p.ready.dY_q
    div := p.divergence
    b := by
      rw [p.free.u_eq, Grid.speed_Qpkt, add_sub_cancel_left]
      exact soft p.trial.sym.du fun z q => (p.trial.u z q).mono (by rates_le)
    v := by
      rw [p.free.v_eq]
      exact soft p.trial.sym.dv fun z q => (p.trial.a z q).mono (by rates_le)
    s := soft s fun z q => (p.spin z q).mono (by rates_le)
    DY := quiet (p.free.compact_D p.trial.sym y) fun z q => (p.DY z q).mono (by rates_le)
    Z := by rw [p.free.Z_eq]; exact soft g fun z q => (p.ready.y z q).mono (by rates_le)
    H := quiet p.sym_H fun z q => (p.H z q).mono (by rates_le)
    H_soft := soft p.sym_H fun z q => (p.H z q).mono (by rates_le)
    DQz := by rw [p.qz]; exact p.pull_D g.dz fun z q => (p.spatial z q).1
    DQa := by rw [p.qa]; exact p.pull_D g.da fun z q => (p.spatial z q).2
  }

end Pilot
end HarmonicTransfer.Ride

/-!
## Meeting the momentum budget

Estimate each velocity drive on a patch where the mask
can contribute, with the gain needed for the retarded
update. We keep in parallel a low-label improvement
for getting pointwise derivative estimates as well.
-/

namespace HarmonicTransfer.Ride
open Analysis.AsymptoticField Packet Compact ElasticDrive
open scoped FastPack

variable [Scale]

/-- A location where the solver may need estimates.
With mask we stop not too far out. -/
def Need (μ : Bool) (z : 𝓡) := μ = true → ¬ ZRight ‖Bc‖ z

variable {μ : Bool} {w : Width} {z q : 𝓡} {x : Kit Qpkt} {r : Run Qpkt}

theorem Need.narrow (h : Need μ z) (d : Direct μ w) (hz : ZRight ‖Bc‖ z) :
    w = .narrow := by
  cases μ
  · exact d rfl
  · exact (h rfl hz).elim

theorem Need.gain (h : Need μ z) :
    maskGain μ z ≤ ‖D‖ * zGain z := by
  unfold maskGain
  split
  · rename_i he
    have hs : ‖z‖ ≤ ‖Bc‖ := le_of_not_gt fun hz => h he.1 ⟨hz, he.2.2⟩
    cost_le [hs]
  · cost_le

namespace Rates

variable (c : Rates)

/-- Price for axial forcing. At high labels we may lose the
inverse-length factor near the core, hence the two scales. -/
def srcZ (z : 𝓡) :=
  Cost.kr (discount z * (c.tilt * c.v))
    (‖D‖⁻¹ / max ‖B‖ (zSpan z) * c.v)

/-- Angular forcing. -/
def srcA (z : 𝓡) :=
  Cost.kr (discount z * (c.tilt * c.v / (‖K‖ * ‖D‖)))
    (‖D‖⁻¹ / max ‖B‖ (zSpan z) * (c.v / ‖D‖))

end Rates

theorem PressBounds.price {f} (h : PressBounds μ f) (n : Need μ z) (w q) :
    Pays z q f ((rates w z).srcA z) := by
  have cover {k}
      (h : WOver f pWeight (ZPatch z)
        (.kr k (‖A‖ * ‖D‖^200 * maskGain μ z))) :
      Pays z q f (.kr k (‖A‖ * ‖D‖^200 * (‖D‖ * zGain z))) :=
    let e := mul_le_mul_of_nonneg_left n.gain (show 0 ≤ ‖A‖ * ‖D‖^200 by tfast)
    (h.onQ q).mono ⟨e, e, le_rfl⟩
  unfold rates
  split
  · rename_i hz
    exact (((h.up z hz).onQ q).inf (cover (h.out z (hz.mono (by tfast)).1))).mono (by cost_le)
  rcases le_or_gt ‖z‖ (‖B‖ / ‖K‖) with hz | hz
  · rw [ite_eq_right (show ¬ Ahead z from fun h => (not_lt_of_ge hz) h.1)]
    exact (cover (h.bound z)).mono (by split <;> cost_le [hz])
  · exact (cover (h.out z hz)).mono (by split_ifs <;> cost_le)

variable {M : 𝓡 → ℝ}

theorem Ready.prices (h : Ready μ w M x) (n : Need μ z) (q) :
    Pays z q x.fz ((rates w z).srcZ z) ∧ Pays z q x.fa ((rates w z).srcA z) := by
  obtain ⟨_, hs, _, hp, hz, ha⟩ := h.pressure
  have t := hp.price n w q
  rw [hz, ha, gz_eq]
  exact ⟨((t.mean.boost.add_same (t.pane.bill hs.pane).dz).mono (by rates_le)).neg, t.da.neg⟩

private abbrev error (c : Rates) :=
  Real.exp (-0.576) * c.reserve ^ 2 * c.gain

private structure Fits (c : Rates) (z : 𝓡) : Prop where
  ax : c.fee (‖K‖ * error c) ≤ c.srcZ z
  ang : c.fee (error c) ≤ c.srcA z

private theorem rates_far (n : Need μ z) (d : Direct μ w) (h : ZRight ‖Bc‖ z) :
    rates w z = ⟨V, 1, 1, .const (zGain z)⟩ := by
  have a : ¬ Up z := fun k => h.2.asymm k.2
  have b : ¬ Ahead z := fun k => h.2.asymm k.2
  have c : w = .narrow ∧ ZRight ‖Bw‖ z := ⟨n.narrow d h, h.mono (by tfast)⟩
  rw [rates, ite_eq_right a, ite_eq_right b, ite_eq_left c]

-- Through the window and a bit of wake, and for narrow
-- even beyond that, these errors always fit.
private theorem fits (n : Need μ z) (d : Direct μ w) : Fits (rates w z) z := by
  rcases z_trichotomy (norm_nonneg Bc) z with h | h | h
  · rw [rates_up w (h.mono (by tfast))]; constructor <;> cost_le
  · unfold rates; split_ifs <;> constructor <;> cost_le [h]
  · rw [rates_far n d h]; constructor <;> cost_le

namespace Pilot

variable (p : Pilot μ w M x r)
include p

theorem forceZ (n : Need μ z) (q) :
    Pays z q (x.forceZ r) ((rates w z).srcZ z) :=
  (p.ready.prices n q).1.sub_same
    (((p.rr z q).mul (p.spatial z q).1).mono (le_trans (by rates_le) (fits n p.direct).ax))

theorem forceA (n : Need μ z) (q) :
    Pays z q (x.forceA r) ((rates w z).srcA z) := by
  have e := (((p.rr z q).mul (p.spatial z q).2).add
    ((p.DY z q).mul (p.trial.a z q))).mono (le_trans (by rates_le) (fits n p.direct).ang)
  rw [Kit.forceA, sub_sub]
  exact ((p.ready.iY z q).mul ((p.ready.prices n q).2.sub_same e)).mono (by rates_le)

theorem driveZ (n : Need μ z) (q) :
    Pays z q (x.driveZ r) ((rates w z).srcZ z) := by
  have a := (p.adv p.trial.sym.du (p.trial.u z q)).mono
    (le_trans (by rates_le) (fits n p.direct).ax)
  have b := (((over_damp _ z).onQ q).mul ((over_speed _ _).mul (over_pitch _ _))).mul
    (p.trial.a z q)
  exact ((p.forceZ n q).sub_same a).sub_same (b.mono (by rates_le))

theorem driveA (n : Need μ z) (q) :
    Pays z q (x.driveA r) ((rates w z).srcA z) :=
  (p.forceA n q).sub_same ((p.adv p.trial.sym.dv (p.trial.a z q)).mono
    (le_trans (by rates_le) (fits n p.direct).ang))

end Pilot

abbrev forcingCap := Cost.kr V (Real.exp (-0.41))

/-! ## Local consequences of the equations -/

/-- Equations where active, in iteration form. -/
structure Driven (μ w M x r) : Prop extends Pilot μ w M x r where
  axial : Agree (Column (active μ)) (travel r.du + damp * r.du) (x.driveZ r)
  angular : Agree (Column (active μ)) (travel r.dv) (x.driveA r)
  mass : Agree (Column (active μ)) (travel r.dm) (x.driveM r)

/-- The full window, and everything to its left. -/
abbrev Here (z : 𝓡) := ¬ ZRight ‖B‖ z

theorem Here.need (hz : Here z) : Need μ z :=
  fun _ h => hz (h.mono (by tfast))

theorem Here.pay (hz : Here z) {f g c}
    (h : Agree (Column (active μ)) f g) (hg : Pays z q g c) : Pays z q f c := by
  intro y hy hy' i
  have h₀ : y ∈ Column (active μ) :=
    front_active _ fun h =>
      hz ((h.near (by tfast) (mem_qPatch.mp hy').1.symm).mono (by tfast))
  rw [h i y hy h₀]
  exact hg y hy hy' i

theorem here_up (h : Up z) : Here z := fun g => (not_lt_of_ge h.2.le) g.2
theorem here_small (h : ‖z‖ ≤ ‖D‖) : Here z := fun g => (not_lt_of_ge h) (g.mono (by tfast)).1

namespace Driven

variable (p : Driven μ w M x r)
include p

theorem diffZ :
    ZeroOnZ (active μ) (travel r.du + damp * r.du - x.driveZ r) := by
  simpa only [sub_self] using p.axial.sub (.refl _ (x.driveZ r))

theorem diffA : ZeroOnZ (active μ) (travel r.dv - x.driveA r) := by
  simpa only [sub_self] using p.angular.sub (.refl _ (x.driveA r))

theorem equations : (x.residual r).All (ZeroOnZ (active μ)) where
  du := by rw [p.free.axial_drive]; exact p.diffZ
  dv := by
    rw [p.free.angular_drive _ (Ring.mul_inverse_cancel _ (near_unit p.ready.near))]
    simpa only [mul_zero] using p.diffA.mul_left (2 * x.Y)
  dm := by
    rw [p.free.continuity]
    simpa only [sub_self] using p.mass.sub (.refl _ (x.driveM r))

theorem upDu (hz : Up z) (q) :
    Pays z q (x.D r (x.u r)) (.const (Real.exp (-4.8) * zGain z ^ 2)) := by
  have here := here_up hz
  have hf := p.forceZ here.need q
  rw [p.free.Du]
  exact (hf.add (here.pay p.diffZ WOver.zero)).mono
    (by rw [rates_up w hz]; cost_le [hz.1])

theorem upDv (hz : Up z) (q) :
    Pays z q (x.D r (x.v r)) (.const (Real.exp (-4.8) * zGain z ^ 2)) := by
  have here := here_up hz
  have hf := p.forceA here.need q
  rw [p.free.Dv]
  exact (hf.add (here.pay p.diffA WOver.zero)).mono
    (by rw [rates_up w hz]; cost_le [hz.1])

theorem travel_du (hz : Here z) (q) : Pays z q (travel r.du) forcingCap := by
  rw [← add_sub_cancel_right (travel r.du) (damp * r.du)]
  exact ((hz.pay p.axial (p.toPilot.driveZ hz.need q)).sub
    (((over_damp _ z).onQ q).mul (p.trial.u z q))).mono (by rates_le)

theorem travel_dv (hz : Here z) (q) : Pays z q (travel r.dv) forcingCap :=
  (hz.pay p.angular (p.driveA hz.need q)).mono (by rates_le)

omit p in
private theorem dz_of_travel {f} (hf : CompactSym w f) (hv : VelBounds f)
    (h : Pays z q (travel f) forcingCap) :
    Pays z q (dz f) ⟨Real.exp (-0.4), 1, 1⟩ := by
  have ht := (((hv.bound z).onQ q).bill hf).dt
  have he : Pays z q (speed * dz f) ⟨Real.exp (-0.4), 1, 1⟩ := by
    rw [show speed * dz f = travel f - dt f by rw [travel_apply, add_sub_cancel_left]]
    exact (h.sub ht).mono (by cases w <;> cost_le)
  intro y hy hq i
  have hb := he y hy hq i
  rw [speed_mul_at _ _ hy, norm_mul] at hb
  simpa [norm_of_mem_qBand hy.2] using hb

theorem dz_du (hz : Here z) (q) :
    Pays z q (dz r.du) ⟨Real.exp (-0.4), 1, 1⟩ :=
  dz_of_travel p.trial.sym.du p.trial.du (p.travel_du hz q)

theorem dz_dv (hz : Here z) (q) :
    Pays z q (dz r.dv) ⟨Real.exp (-0.4), 1, 1⟩ :=
  dz_of_travel p.trial.sym.dv p.trial.dv (p.travel_dv hz q)

end Driven
end HarmonicTransfer.Ride

/-!
## The density drive

Trial mass prices and their recovery through the retarded
solve; improved high-label estimate in the plate speed range
by detuning (for an actual solution).
-/

namespace HarmonicTransfer.Ride
open Analysis.AsymptoticField Packet Compact ElasticDrive
open scoped FastPack

variable [Scale] {μ : Bool} {w : Width} {M : 𝓡 → ℝ}
  {x : Kit Qpkt} {r : Run Qpkt} {z q : 𝓡}

private abbrev feed := ‖A‖ * ‖D‖^215

/-! ## High labels in the plate range -/

private lemma max_norm_plate {i : Label} (hi : i.isK) (w : Width)
    (hq : ‖q - 2‖ < 1) {p} (hp : QNear q p) :
    ‖w.κ i * p - Label.ω i‖ = ‖K‖ := by
  have h1 : ‖p - 2‖ < 1 := um_trans_lt (hp.bound.trans (by tfast)) hq
  have h2 : ‖p - 1‖ = 1 := by
    rw [show p - 1 = 1 + (p - 2) by ring, um_add_eq_left (by simpa), norm_one]
  have h3 : ‖w.κ i - Label.ω i‖ < ‖K‖ := (w.norm_κ_sub_ω i).trans_lt (by tfast)
  have h4 : ‖w.κ i * (p - 1)‖ = ‖K‖ := by
    rw [norm_mul, h2, mul_one, w.norm_κ_eq hi.not_low, hi.norm_k]
  rw [show w.κ i * p - Label.ω i = w.κ i * (p - 1) + (w.κ i - Label.ω i) by ring,
    um_add_eq_left (h3.trans_eq h4.symm), h4]

-- Gain 1/K on high labels from travel cost to value cost.
private lemma plate_est {f c a b}
    (hq : ‖q - 2‖ < 1) (hf : CompactSym w f)
    (ht : Pays z q (travel f) c)
    (h : Pays z q f (.const b)) (hc : c.k ≤ ‖K‖ * a) :
    Pays z q f (.kr a b) := by
  intro y hy hy' i
  by_cases hi : i.isK
  · rw [Cost.eval_k _ hi]
    apply le_of_mul_le_mul_left _ (show 0 < ‖K‖ by tfast)
    have hk := max_norm_plate hi w hq (mem_qPatch.mp hy').2
    rw [mul_left_comm ‖K‖]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Wt.nonneg_eval _ _))
    rw [← hk]
    rw [← Cost.eval_k c hi]
    exact gain_patch hf ht hy hy' (by rw [hk]; cases w <;> tfast)
  · have hi' : (Label.tl i).1 = 0 := not_not.mp hi
    simpa [Cost.eval, Cost.kr, hi'] using h y hy hy' i

/-! ## The mass flux -/

private abbrev massPrice (a : ℝ) (z) :=
  a • Cost.kr (‖eps‖ * ‖D‖^120) 1 ⊔ a • mPrice z

private def send (a : ℝ) (z) (c : Rates) (velocity : Cost) :=
  c.sweep.had (massPrice a z * velocity)

private abbrev sendAx (a : ℝ) (w z) :=
  send a z (rates w z) (rates w z).ax

-- Velocity price covers mass flux cost after differentiation.
private theorem send_price (n : Need μ z) (d : Direct μ w) {a} (ha : 0 ≤ a) :
    sendAx a w z ≤ discount z • (a • mPrice z) := by
  unfold sendAx send massPrice mPrice
  split
  · rename_i h
    rw [rates_up w h]; cost_le [ha]
  rename_i hup
  rcases z_trichotomy (norm_nonneg D) z with h | h | h
  · have hz : ‖z‖ ≤ ‖B‖ := le_of_not_gt fun e => hup ⟨e, h.2⟩
    have hl : ¬ ZRight ‖D‖ z := fun k => h.2.asymm k.2
    rw [ite_eq_right hl, rates, ite_eq_right hup, ite_eq_left (h.mono (by tfast))]
    cost_le [ha, hz]
  · have hl : ¬ ZRight ‖D‖ z := fun k => (not_lt_of_ge h) k.1
    rw [ite_eq_right hl, rates, ite_eq_right hup]
    split_ifs <;> cost_le [ha, h]
  · rw [ite_eq_left h]
    rcases le_or_gt ‖z‖ ‖Bc‖ with hz | hz
    · rw [rates, ite_eq_right hup]
      split_ifs <;> cost_le [ha, hz]
    · rw [rates_far n d ⟨hz, h.2⟩]; cost_le [ha]

namespace Pilot

variable (p : Pilot μ w M x r)
include p

theorem nonneg (q) : 0 ≤ M q := p.ready.budget.nonneg q

private theorem total (z q) : Pays z q (x.m r) (massPrice (M q) z) :=
  (p.ready.budget.m₀ z q).add (p.trial.m z q)

theorem mass (z q) : Pays z q (x.m r) (.const (M q)) :=
  (p.total z q).mono (by unfold massPrice mPrice; split_ifs <;> cost_le [p.nonneg q])

private theorem core (z q) (hz : ¬ ZRight ‖D‖ z) :
    Pays z q r.dm (M q • Cost.const CoreMass) :=
  (p.trial.m z q).mono (by rw [mPrice, ite_eq_right hz]; split <;> cost_le [p.nonneg q])

private theorem flux {velocity}
    (hu : Pays z q r.du velocity) (hv : Pays z q r.dv velocity) :
    Pays z q (x.driveM r) (send (M q) z (rates w z) velocity) := by
  have g : CompactSym w (x.m r) := p.ready.sym.m₀.add p.trial.sym.dm
  have a := swept (g.mul p.trial.sym.du) ((p.total z q).mul hu)
  have b := swept (g.mul p.trial.sym.dv) ((p.total z q).mul hv)
  exact (a.Tz.add_same b.Ta).neg

private theorem send_ax (z q) :
    Pays z q (x.driveM r) (sendAx (M q) w z) :=
  p.flux (p.trial.u z q) ((p.trial.a z q).mono ang_le_ax)

theorem driveM (n : Need μ z) (q) :
    Pays z q (x.driveM r) (discount z • (M q • mPrice z)) :=
  (p.send_ax z q).mono (send_price n p.direct (p.nonneg q))

end Pilot

private theorem send_travel (w z) {a} (ha : 0 ≤ a) :
    sendAx a w z ≤ a • Cost.kr CoreMass (‖K‖ * ‖A‖ * ‖D‖^220) := by
  unfold sendAx send massPrice mPrice rates; split_ifs <;> cost_le [ha]

private theorem send_plate (w) (hz : ¬ ZRight ‖D‖ z) {a} (ha : 0 ≤ a) :
    (send a z (rates w z) (.kr feed V)).k ≤ ‖K‖ * (a * (‖A‖ * ‖D‖^220)) := by
  rw [send, massPrice, mPrice, ite_eq_right hz, rates]
  split_ifs <;> cost_le [ha]

theorem Driven.massBounds (p : Driven μ w M x r) : MassBounds M r.dm where
  bound z q := (p.trial.m z q).mono (by unfold mPrice; split_ifs <;> cost_le [p.nonneg q])
  core := p.core
  up z q hz := by simpa only [mPrice, ite_eq_left hz] using p.trial.m z q
  travel z q hz :=
    (Here.pay hz p.mass (p.send_ax z q)).mono (send_travel w z (p.nonneg q))
  plate z q hz hq := by
    have hc : ¬ ZRight ‖D‖ z := fun h => (not_lt_of_ge hz) h.1
    have hd := here_small hz
    have hu : Pays z q r.du (.kr feed V) :=
      plate_est hq p.trial.sym.du (p.travel_du hd q) ((p.trial.du.bound z).onQ q) (by cost_le)
    have hv : Pays z q r.dv (.kr feed V) :=
      plate_est hq p.trial.sym.dv (p.travel_dv hd q) ((p.trial.dv.bound z).onQ q) (by cost_le)
    exact plate_est hq p.trial.sym.dm (hd.pay p.mass (p.flux hu hv)) (p.core z q hc)
      (send_plate w hc (p.nonneg q))

end HarmonicTransfer.Ride

end

end OAI.MathematicalPhysics.NavierStokes
