module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gap.Bend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysBookTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Separation at both kinds of station

Parts:

* Emission: Separation at emissions
* Junction: Separation at junctions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gap

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Toll.Pay XPay ZoomCalc.ZMove ZoomCalc.ZMove.Side

/-!
## Emission: Separation at emissions

Our gate enriches the allowed frequencies just by allowing longer words.
Express the resonance condition for action and label as
  `off(t,j,S,h) + q*(w + z*δ*T - c*δ²*U) ≈ 0`
where `T`, `U` are the scaled pitch and detuning parameter of the word;
`t` gives the time-frequency offset, `S` is word spin, `j` measures
angular return offset, `h` labels oscillator harmonic. Here
`δ` has valuation 0.38 (in the local `gy` units) and `w`, `z` are
the intercept and first partial from `Bend`.

Smallness of `off` at price 0.276 forces its arguments all zero by
arithmetic. We use this gap also for differencing two labels: by
arithmetic there is an integer combination cancelling `q` well,
eliminating the biggest term `q*w`. This allows the gap to force
exact alignment of the offset indices. Thus, to get full label
alignment, it suffices by arithmetic to show infinitesimal difference
of scaled pitches.

We distinguish regimes using the first (transverse) component of
the scaled action pair:

* large transverse component: bending is direct; after clearing offsets the
  pair relation implies proximity of the scaled pitches;
* tiny transverse component: the grid forces all offsets to zero, and
  therefore we are in the structured part of the arithmetic hypothesis.
  Here it is crucial to account also for the second action variable in the
  quadratic form. Bending follows from the structural condition on
  `T²`; proximity follows from completing the square together with
  the structural sign choice.

End results `ready`, `enter` also handle entry to the common normalization.
-/

section
namespace AtEmission

open ZoomCalc

open Tour Rotor T.Glide Emission

set_option genSizeOf false
set_option genInjectivity false

variable [Zoom] [Request] [Design] [Forecast] {e : Emission}

local macro "fee " e:term:max : tactic => `(tactic|
  (try simp only [Tour.unit, Tour.radius, Tour.spinCost, Tour.zoomCost,
    Tour.gy, Tour.g, Emission.tour, Bool.false_eq_true, ↓reduceIte]
   xpay ($e:term).weight_pos []))

local notation "η₀" => Emission.eta

structure Band where
  W : ℕ → Set Emission.Word
  σ : K
  C : K
  M : K

abbrev Band.good (p : e.tour.Pilot) (i : e.index) (b : Band) :=
  e.Arithmetic i (p.A i) b.W b.σ b.C b.M

def gate (B : e.index → Band) : e.tour.Gate := fun i k _ f =>
  ∃ n ∈ (B i).W k, f.2 = n.freq.2 ∧
    ∃ t, IntK t ∧ Price (e.gy (-η₀)) t ∧ Price (e.gy 100) (f.1 - n.freq.1 - t / (B i).M)

structure Station (e : Emission) where
  p : e.tour.Pilot
  i : e.index
  B : e.index → Band
  a : Actions
  valid : e.Valid
  ready : e.tour.Ready
  pilot : p.Valid
  ar : (B i).good p i
  zone : e.tour.Zone i 5 a

def δ (e : Emission) := mon (e.gy 0.38)
theorem exact_δ (e : Emission) : ExactPrice (e.gy 0.38) (δ e) := .mon _

variable (s : Station e)

namespace Station

abbrev x := e.tour.pair s.i s.a
abbrev frame := e.tour.frame s.i
abbrev z := z₁ s.p s.i s.x
abbrev w := w₀ s.p s.i s.x
abbrev c := s.frame.c
abbrev b := s.B s.i
abbrev ct := e.tour.scale * s.frame.ct
theorem drift : s.frame.toDrift.Valid e.tour.geo := (s.ready.frame_valid s.i).drift

theorem grid (h : e.Valid) (i : e.index) :
    ∃ g : Grid K,
      g.Gap (e.tour.frame i).τ (e.tour.frame i).Ω (e.gy 0.0005) ∧
      Price (e.gy 0.2749) (g.dx (e.tour.frame i).Φ) ∧
      Low (e.gy 0.2751) (g.dx (e.tour.frame i).Φ) := by
  obtain ⟨z, hz⟩ := h.gap i
  rw [show (e.tour.frame i).Φ = _ from h.scene.flown.phi hz.quiet,
      show (e.tour.frame i).Ω = _ from h.scene.flown.omega hz.quiet]
  refine ⟨z.e, hz.gap, .of_mon hz.hi, (ExactPrice.mon _).low.of_abs_le ?_⟩
  rw [abs_of_pos (mon_pos _)]
  exact hz.lo

omit [Request] [Design] [Forecast] in
theorem int_two : IntK 2 := by simpa using IntK.natCast 2

theorem M_low : Low 0 s.b.M := low_int s.ar.clock_int s.ar.clock_pos.ne'

def τ := s.frame.τ + s.ct * s.z

/-- The offset contributed by grid coordinates, taking into account first derivatives. -/
def off (t j S h : K) :=
  j + s.τ * (t / s.b.M) - S * (s.b.σ * s.frame.Ω + s.frame.Φ / 2) +
    h * (s.frame.Φ + e.tour.scale * z₂ s.p s.i s.x)

theorem ct_price : Price (e.gy 0.499) s.ct := by
  payas (fee e) e.tour.exact_scale.price * s.drift.ct_price

theorem c_price [PlaneTheory] : ExactPrice 0 s.c := c_exact s.ready s.i

variable [PlaneTheory] [ArcTheory]

theorem est : Estimates s.p s.i s.x := estimates s.pilot s.ready s.zone

theorem τ_price : Price (e.gy (-0.001)) s.τ := by
  payas (fee e) s.drift.τ_price + s.ct_price * s.est.first

theorem clear {t j S h}
    (it : IntK t) (ij : IntK j) (iS : IntK S) (ih : IntK h)
    (pt : Price (e.gy (-0.0000001)) t) (pS : Price (e.gy (-0.0000001)) S)
    (ph : Price (e.gy (-0.202)) h)
    (off : Price (e.gy 0.276) (s.off t j S h)) :
    t = 0 ∧ j = 0 ∧ S = 0 ∧ h = 0 := by
  obtain ⟨g, gap, hi, lo⟩ := grid s.valid s.i
  let d := e.tour.scale * z₂ s.p s.i s.x
  let F := s.frame.Φ + d
  have pd : Price (e.gy 0.39) d := by
    payas (fee e) e.tour.exact_scale.price * s.est.second
  have eF : g.dx F = g.dx s.frame.Φ + d := add_sub_right_comm _ _ _
  have hiF : Price (e.gy 0.2749) (g.dx F) := by
    rw [eF]; exact hi.add (pd.mono (by fee e))
  have loF : Low (e.gy 0.2751) (g.dx F) := by
    rw [eF]; exact lo.add (pd.high (by fee e))
  obtain ⟨iσ,pσ,nσ⟩ : IntK s.b.σ ∧ Price 0 s.b.σ ∧ s.b.σ ≠ 0 := by
    rcases s.ar.orientation with hσ|hσ <;> rw [hσ]
    · exact ⟨.one, .one, one_ne_zero⟩
    · exact ⟨.neg .one, .neg .one, neg_ne_zero.mpr one_ne_zero⟩
  have small : High (2.001 * e.gy 0.0005) ((2*h - S)*g.dx F) := by
    payby (fee e) 2 * ph * hiF - pS * hiF
    ring
  have Mn := s.ar.clock_pos.ne'
  have residual : Price (e.gy 0.276) (s.frame.τ * (t / s.b.M) +
      s.frame.Ω * (s.b.σ * -S) + (j + (2*h - S)*F/2)) := by
    payby (fee e) off - s.ct_price * s.est.first * pt / s.M_low - pS*pd/2
    unfold Station.off τ F d
    ring
  have il := (int_two.mul ih).sub iS
  obtain ⟨rfl,rfl⟩ : t = 0 ∧ S = 0 := by
    by_contra hn
    have n : t / s.b.M ≠ 0 ∨ s.b.σ * -S ≠ 0 :=
      (not_and_or.mp hn).imp (div_ne_zero · Mn) (fun h => mul_ne_zero nσ (neg_ne_zero.mpr h))
    exact gap.fast_harmonic Mn s.ar.clock_int (s.ar.clock_price.mono (by fee e))
      (by rw [mul_div_cancel₀ _ Mn]; exact it)
      (s.ar.clock_int.mul (iσ.mul iS.neg)) ij il n (by payas (fee e) pt / s.M_low)
      (by payas (fee e) pσ * -pS) small (residual.high (by fee e))
  simp only [zero_div, neg_zero, mul_zero, zero_add] at residual
  rcases gap.homogeneous ij il (small.mono (by fee e)) with bad | ⟨eq,-⟩
  · exact (bad (residual.high (by fee e))).elim
  have hz : h = 0 := by
    by_contra hn
    have mul : Price (e.gy 0.276) (h * g.dx F) := by
      payby (fee e) residual
      rw [eq]; ring
    exact (mul.le ((low_int ih hn).mul loF)).not_gt (by fee e)
  exact ⟨rfl, by simpa [hz] using eq, rfl, hz⟩

theorem soft {l t}
    (ticket : Ticket s.p (gate s.B) s.i s.a l)
    (ax : l 1 = 0)
    (it : IntK t) (pt : Price (e.gy (-η₀)) t)
    (err : Price (e.gy 100) (l 0 - t/s.b.M)) :
    Price (e.tour.gy (-2)) l ∧ l 2 = 0 ∧ l 3 = 0 := by
  obtain ⟨rfl,j,-,h⟩ := s.clear it ticket.angle (.zero) ticket.rot
    (pt.mono (by fee e)) .zero (ticket.spin.mono (by fee e)) (by
      payby (fee e) ticket.small - s.τ_price * err
      rw [D_eq s.pilot s.ready s.zone, lab_q, lab_ell, lab_b, ax]
      unfold off τ ct
      ring)
  simp only [zero_div, sub_zero] at err
  refine ⟨Plane.byFour (err.mono (by fee e)) ?_ ?_ ?_, j, h⟩ <;> simp [ax,j,h,Price.zero]

end Station

/-! ## A hard label and its arithmetic record -/

structure Stub (s : Station e) where
  l : Actions
  t : K
  n : Emission.Word
  ticket : Ticket s.p (gate s.B) s.i s.a l
  mem : n ∈ s.b.W (e.m.v 242.1)
  nonzero : n ≠ 0
  axial : l 1 = n.freq.2
  it : IntK t
  pt : Price (e.gy (-η₀)) t
  err : Price (e.gy 100) (l 0 - n.freq.1 - t / s.b.M)

variable {s}
namespace Stub
variable (r : Stub s)

theorem solo : e.Solo s.i s.b.σ s.b.C r.n :=
  s.ar.solo r.mem r.nonzero

abbrev q := (e.lab s.i r.n).q
abbrev T := e.T s.i r.n
abbrev U := e.U s.i s.b.σ r.n
abbrev u := Gap.u e.tour s.i s.a r.l
abbrev b := (e.tour.lab s.i r.l).b
abbrev j := r.l 2 - r.n.j
abbrev h := r.l 3
abbrev S := r.n.spin
abbrev off := s.off r.t r.j r.S r.h
abbrev shift := r.l 0 - r.n.freq.1

theorem q_low : Low (e.gy η₀) r.q := r.solo.q_low
theorem q_ne : r.q ≠ 0 := r.q_low.ne_zero
theorem q_price : Price (e.gy (-η₀)) r.q := r.solo.q_price
theorem T_price : Price 0 r.T := r.solo.t_limited.price
theorem U_price : Price 0 r.U := r.solo.u_limited.price
theorem ij : IntK r.j := r.ticket.angle.sub r.solo.j_int

theorem q_eq : (e.tour.lab s.i r.l).q = r.q := by
  rw [lab_q, r.axial]; rfl

theorem hard : r.l 1 ≠ 0 := by
  intro bad
  exact r.q_ne (by rw [← r.q_eq, lab_q, bad, mul_zero])

theorem shift_price : Price (e.gy (-η₀)) r.shift := by
  payby (fee e) r.err + r.pt / s.M_low
  rw [sub_add_cancel]

theorem b_word : (e.lab s.i r.n).b = r.q * δ e * r.T := by
  have neg : mon (e.gy (-0.38)) = (δ e)⁻¹ := by rw [Emission.gy, mul_neg, mon_neg]; rfl
  unfold T Emission.T Label.pitch
  rw [neg]
  change _ = _ * (_ / r.q * _)
  field_simp [r.q_ne, (exact_δ e).ne_zero]

theorem b_eq : r.b = r.q * δ e * r.T + s.ct * r.shift := by
  rw [← r.b_word]
  rw [b, lab_b, r.axial]
  rw [show (e.lab s.i r.n).b = e.tour.scale *
    (s.frame.ct * r.n.freq.1 + s.frame.cz * r.n.freq.2) by rfl]
  unfold Station.ct shift
  ring

theorem b_price : Price (e.gy 0.379) r.b := by
  rw [r.b_eq]
  payas (fee e) r.q_price * (exact_δ e).price * r.T_price + s.ct_price * r.shift_price

theorem lab_q_price : Price (e.tour.gy (-0.001)) (e.tour.lab s.i r.l).q := by
  rw [r.q_eq]; exact r.q_price.mono (by fee e)

theorem u₂ : Price (e.tour.gy 0.29) r.u.2 :=
  r.ticket.u₂ r.lab_q_price

theorem u₁_eq : r.u.1 = r.b - r.q * s.x.1 := by rw [← r.q_eq]; rfl

variable [PlaneTheory]

theorem detune_eq : e.detune s.i s.b.σ r.n = -(r.q * s.c * δ e ^ 2 * r.U) := by
  have neg : mon (e.gy (-0.76)) = ((δ e)^2)⁻¹ := by
    rw [show e.gy (-0.76) = -(e.gy 0.38 + e.gy 0.38) by unfold Emission.gy; ring, mon_neg, mon_add, sq]
    rfl
  rw [U, Emission.U, neg]
  change _ = -(_ * (-_ / s.c / r.q * _))
  field_simp [r.q_ne, (exact_δ e).ne_zero, s.c_price.ne_zero]

theorem ell_eq : (e.tour.lab s.i r.l).ell =
    -(r.q * s.c * δ e ^ 2 * r.U) - r.n.j - r.S * (s.b.σ * s.frame.Ω + s.frame.Φ / 2)
    + s.frame.τ * r.shift := by
  rw [← r.detune_eq, lab_ell, r.axial]
  rw [show e.detune s.i s.b.σ r.n =
    s.frame.τ * r.n.freq.1 + s.frame.dz * r.n.freq.2 + r.n.j +
      r.S * (s.b.σ * s.frame.Ω + s.frame.Φ / 2) by rfl]
  unfold shift; ring

variable [ArcTheory]

theorem price : Price (e.tour.gy (-2)) r.l :=
  r.ticket.price s.pilot s.ready (r.b_price.mono (by fee e)) r.lab_q_price

def value := s.w + s.z * δ e * r.T - s.c * δ e ^ 2 * r.U

/-- The resonance equation with its word contribution identified. -/
theorem residual : Price (e.gy 10) (r.off + r.q * r.value) := by
  payby (fee e) r.ticket.small - s.τ_price * r.err
  rw [D_eq s.pilot s.ready s.zone, r.q_eq, r.ell_eq, ← b, r.b_eq]
  unfold value off Station.off Station.τ shift j h
  ring

theorem clear (ho : Price (e.gy 0.276) r.off) :
    r.t = 0 ∧ r.j = 0 ∧ r.S = 0 ∧ r.h = 0 :=
  s.clear r.it r.ij r.solo.spin_int r.ticket.rot (r.pt.mono (by fee e))
    (r.solo.spin_price.mono (by fee e)) (r.ticket.spin.mono (by fee e)) ho

theorem value_err : Price (e.gy 0.17) (r.value + s.z * s.x.1 / 2) := by
  payby (fee e)
    s.est.base_err + s.est.first * (exact_δ e).price * r.T_price -
    s.c_price.price * (exact_δ e).price ^ 2 * r.U_price + s.est.first_err * s.est.pitch / 2
  unfold value
  ring

end Stub

/-! ## Pairs

Clear the differenced grid coordinates exactly, using that differencing
essentially eliminates even the potentially large term `q*w`. -/

variable {r m : Stub s}

structure Match (r m : Stub s) (a b : K) : Prop where
  ia : IntK a
  ib : IntK b
  na : a ≠ 0
  nb : b ≠ 0
  pa : Price (e.gy (-η₀)) a
  pb : Price (e.gy (-η₀)) b
  pq : Price (e.gy 0.487) (a*r.q - b*m.q)
  clear : Shadows (r.T - m.T) 0 → a • r.n = b • m.n

theorem matching (r m : Stub s) : ∃ a b, Match r m a b := by
  obtain ⟨a,b,ia,ib,na,nb,pa,pb,pq,c⟩ := s.ar.pair r.mem r.nonzero m.mem m.nonzero
  exact ⟨a,b,ia,ib,na,nb,pa,pb,pq,fun h => c.resolve_right (not_not_intro h)⟩

variable [PlaneTheory] [ArcTheory]

namespace Match
variable {a b : K} (M : Match r m a b)
include M

theorem diff : Price (e.gy 0.65) ((a*r.off - b*m.off) +
    s.z * (b*m.q*δ e*(r.T-m.T) - (a*r.q-b*m.q)*s.x.1/2)) := by
  payby (fee e)
    M.pa * r.residual - M.pb * m.residual - M.pq * r.value_err +
    M.pb * m.q_price * s.c_price.price * (exact_δ e).price ^ 2 * (r.U_price.sub m.U_price)
  unfold Stub.value; ring

theorem diff_small : Price (e.gy 0.276) (a*r.off - b*m.off) := by
  payby (fee e)
    M.diff - s.est.first * (M.pb * m.q_price * (exact_δ e).price * (r.T_price.sub m.T_price)) +
    s.est.first * (M.pq * s.est.pitch / 2)
  rw [mul_sub, ← add_sub_assoc, sub_right_comm, add_sub_cancel_right, sub_add_cancel]

theorem offsets :
    a*r.t - b*m.t = 0 ∧ a*r.j - b*m.j = 0 ∧ a*r.h - b*m.h = 0 ∧ a*r.off - b*m.off = 0 := by
  have linear : a*r.off - b*m.off =
      s.off (a*r.t - b*m.t) (a*r.j - b*m.j) (a*r.S - b*m.S) (a*r.h - b*m.h) := by
    unfold Stub.off Station.off; ring
  obtain ⟨t,j,S,h⟩ := s.clear ((M.ia.mul r.it).sub (M.ib.mul m.it))
    ((M.ia.mul r.ij).sub (M.ib.mul m.ij))
    ((M.ia.mul r.solo.spin_int).sub (M.ib.mul m.solo.spin_int))
    ((M.ia.mul r.ticket.rot).sub (M.ib.mul m.ticket.rot))
    (by payas (fee e) M.pa*r.pt - M.pb*m.pt)
    (by payas (fee e) M.pa*r.solo.spin_price - M.pb*m.solo.spin_price)
    (by payas (fee e) M.pa*r.ticket.spin - M.pb*m.ticket.spin)
    (linear ▸ M.diff_small)
  refine ⟨t,j,h,?_⟩
  change a*r.S - b*m.S = 0 at S
  change a*r.h - b*m.h = 0 at h
  rw [linear,t,j,S,h]
  simp [Station.off]

/-- Reduction to proximity of scaled pitches. -/
theorem reduce (proximity : Shadows (r.T - m.T) 0) :
    Price (e.tour.gy 80) (r.l 1 • m.l - m.l 1 • r.l) := by
  have word := M.clear proximity
  have wt : a*r.n.freq.1 = b*m.n.freq.1 := congrArg (fun x => x.1.1) word
  have axial : a*r.l 1 = b*m.l 1 := by
    rw [r.axial,m.axial]; exact congrArg (fun x => x.1.2) word
  have wj : a*r.n.j = b*m.n.j := congrArg (fun x => x.2.2) word
  obtain ⟨t,j,h,-⟩ := M.offsets
  unfold Stub.j at j
  have align : Price (e.gy 99) (a • r.l - b • m.l) := by
    apply Plane.byFour <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    · payby (fee e) M.pa * r.err - M.pb * m.err
      linear_combination wt + (s.b.M)⁻¹ * t
    · rw [axial, sub_self]; exact .zero
    · rw [show a*r.l 2 - b*m.l 2 = 0 by linear_combination j + wj]
      exact .zero
    · unfold Stub.h at h; rw [h]; exact .zero
  payby (fee e) (- m.price.apply 1 / low_int M.ia M.na) • align
  rw [smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ M.na]
  have eq : (-m.l 1) / a * b = -r.l 1 := by
    rw [div_mul_eq_mul_div, neg_mul, mul_comm _ b, ← axial, neg_div, mul_div_cancel_left₀ _ M.na]
  rw [eq, neg_smul, neg_smul]
  abel

end Match

/-! ## The two regimes -/

section Fast

variable (fast : Low (e.gy 0.2) s.x.1)
include fast

theorem bend_fast (r : Stub s) :
    Low (e.tour.gy 2) (difZ (D s.p s.i r.l) s.a r.l) := by
  apply bend_of_fast s.pilot s.ready s.zone _ r.u₂
  change Low _ r.u.1
  rw [r.u₁_eq]
  payby (fee e) -(r.q_low * fast) + r.b_price
  abel

theorem proximity_fast {a b} (M : Match r m a b) : Shadows (r.T - m.T) 0 := by
  have low : Low (e.gy 0.2) s.z := by
    payby (fee e) 2 * s.c_price.low * fast + s.est.first_err
    rw [add_sub_cancel]
  have d := M.diff
  rw [M.offsets.2.2.2, zero_add] at d
  have v : Price (e.gy 0.385) (b*m.q*δ e*(r.T-m.T)) := by
    payby (fee e) d / low + M.pq * s.est.pitch / 2
    rw [mul_div_cancel_left₀ _ low.ne_zero, sub_add_cancel]
  have bnd := ((low_int M.ib M.nb).mul m.q_low).mul (exact_δ e).low
  have high : High 0 (r.T-m.T) := by
    payby (fee e) v / bnd
    rw [mul_div_cancel_left₀ _ bnd.ne_zero]
  exact high.shadows

end Fast

namespace Slow

variable (slow : Price (e.gy 0.2) s.x.1)
include slow

theorem x_price : Price (e.gy 0.2) s.x :=
  slow.pair (s.est.action.mono (by fee e))

theorem intercept_price : Price (e.gy 1.08) (s.w + s.p.quadratic s.i s.x) :=
  (intercept s.pilot (by fee e) (x_price slow)).mono (by fee e)

theorem value_price (r : Stub s) : Price (e.gy 0.39) r.value := by
  have c := s.c_price.price
  have quad : Price (e.gy 0.39) (s.p.quadratic s.i s.x) := by
    payas (fee e) c * slow^2 + 2 * s.pilot.cross s.i * slow * s.est.action +
      s.pilot.last s.i * s.est.action^2
  have z : Price (e.gy 0.2) s.z := by
    payby (fee e) s.est.first_err + 2*c*slow
    rw [sub_add_cancel]
  payby (fee e) intercept_price slow - quad + z * (exact_δ e).price * r.T_price -
    c * (exact_δ e).price^2 * r.U_price
  rw [add_sub_cancel_right]; rfl

theorem offsets (r : Stub s) : r.t = 0 ∧ r.j = 0 ∧ r.S = 0 ∧ r.h = 0 := by
  apply r.clear
  payby (fee e) r.residual - r.q_price * value_price slow r
  rw [add_sub_cancel_right]

theorem structural (r : Stub s) :
    Shadows (r.U - s.b.C) 0 ∧ ¬ Shadows (r.T ^ 2 - s.b.C) 0 :=
  r.solo.structural (offsets slow r).2.2.1

def polynomial (r : Stub s) : K :=
  s.p.quadratic s.i s.x -
    (2*s.c*s.x.1 + 2*(s.p.A s.i).1*s.x.2) * δ e * r.T +
    s.c * δ e ^ 2 * r.U

theorem constraint (r : Stub s) : Price (e.gy 1.08) (polynomial r) := by
  obtain ⟨t,j,S,h⟩ := offsets slow r
  have v : Price (e.gy 9) r.value := by
    payby (fee e) r.residual / r.q_low
    rw [show r.off = 0 by simp [Stub.off,t,j,S,h,Station.off], zero_add,
      mul_div_cancel_left₀ _ r.q_ne]
  payby (fee e) intercept_price slow - v +
    grad₁ s.pilot (i := s.i) (by fee e) (x_price slow) * (exact_δ e).price * r.T_price
  unfold polynomial Stub.value
  ring

/-! ### Bending, using the structured condition `T² ≉ C` -/

omit [PlaneTheory] [ArcTheory] in
theorem u_price (r : Stub s) : Price (e.gy 0.199) r.u := by
  refine Price.pair ?_ (r.u₂.mono (by fee e))
  rw [r.q_eq]
  payas (fee e) r.b_price - r.q_price * slow

theorem quad (r : Stub s) :
    Price (e.gy 1)
      (s.p.quadratic s.i r.u - s.c * r.q ^ 2 * δ e ^ 2 * (r.T^2 - r.U)) := by
  -- Expanding at the ideal vector with shift zero.
  have pu := u_price slow r
  obtain ⟨t,-,-,h⟩ := offsets slow r
  have shift : Price (e.gy 100) r.shift := by
    unfold Stub.shift
    simpa [t] using r.err
  have d := s.ct_price.mul shift
  have u₂ : r.u.2 = -(r.q * s.x.2) := by
    change _ * r.h - _ = _
    rw [h, r.q_eq, mul_zero, zero_sub]
  payby (fee e) r.q_price ^ 2 * constraint slow r +
    2 * s.c_price.price * pu.fst * d - s.c_price.price * d^2 +
    2 * s.pilot.cross s.i * d * pu.snd
  unfold polynomial Pilot.quadratic
  rw [r.u₁_eq, r.b_eq, u₂]
  ring

theorem bend (r : Stub s) : Low (e.tour.gy 2) (difZ (D s.p s.i r.l) s.a r.l) := by
  have low : Low 0 (r.T^2 - r.U) := by
    intro bad
    obtain ⟨su,nt⟩ := structural slow r
    exact nt (by simpa using bad.shadows.add su)
  refine bend_of_quadratic s.pilot s.ready s.zone (by fee e) (x_price slow)
    (u_price slow r) (k := e.gy 0.8) (by fee e) (by fee e) ?_
  payby (fee e)
    s.c_price.low * r.q_low^2 * (exact_δ e).low^2 * low + quad slow r
  rw [add_sub_cancel]

/-! ### Alignment, using the sign test on the complementary square -/

def center (s : Station e) :=
  (s.c * s.x.1 + (s.p.A s.i).1 * s.x.2) / (s.c * δ e)

def complement (s : Station e) :=
  ((s.p.A s.i).2 - (s.p.A s.i).1^2 / s.c) / s.c * (s.x.2 / δ e)^2

theorem complete_square (r : Stub s) :
    Shadows (center s ^ 2 + complement s - 2 * center s * r.T + s.b.C) 0 := by
  have high : High 0 (polynomial r / (s.c * δ e ^ 2)) := by
    payas (fee e) constraint slow r / (s.c_price.low * (exact_δ e).low ^ 2)
  have sh := high.shadows.sub (structural slow r).1
  rw [zero_sub, neg_zero] at sh
  convert sh using 1
  unfold polynomial Pilot.quadratic center complement
  field_simp [s.c_price.ne_zero, (exact_δ e).ne_zero]
  ring

theorem center_nonzero (r : Stub s) : ¬ Shadows (center s) 0 := by
  intro h
  obtain ⟨t,st⟩ : Limited r.T := r.solo.t_limited
  have approx : Shadows (complement s + s.b.C) 0 := by
    have sh := ((complete_square slow r).sub (h.pow 2)).add (((Shadows.ofNat 2).mul h).mul st)
    convert sh using 1
    · abel
    · ring
  have unit : Limited s.b.C ∧ s.b.C * s.b.C = 1 := by
    rcases s.ar.sign with e|e <;> rw [e]
    · exact ⟨.one, by ring⟩
    · exact ⟨.neg .one, by ring⟩
  obtain ⟨⟨c,sc⟩,sq⟩ := unit
  have neg := (sc.mul approx).sub Shadows.one
  rw [mul_zero, mul_add, sq, add_sub_cancel_right] at neg
  have high : High 0 (-mon (e.gy 10) * (s.x.2 / δ e)^2) := by
    payas (fee e) (-Price.mon _) * (s.est.action / (exact_δ e).low)^2
  exact (high.shadows.le neg (by
    rw [complement, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right s.ar.test (sq_nonneg _))).not_gt (by norm_num)

theorem proximity (r m : Stub s) : Shadows (r.T - m.T) 0 := by
  obtain ⟨t,h⟩ : Limited (r.T - m.T) := r.solo.t_limited.sub m.solo.t_limited
  by_cases ht : t = 0
  · exact ht ▸ h
  have diff : Shadows (center s * (2 * (r.T - m.T))) 0 := by
    have sh := (complete_square slow m).sub (complete_square slow r)
    rw [sub_zero] at sh
    convert sh using 1
    ring
  have d := (Shadows.ofNat 2).mul h
  have n := mul_ne_zero two_ne_zero ht
  have bad := diff.div d n
  rw [mul_div_cancel_right₀ _ (d.ne_zero n), zero_div] at bad
  exact (center_nonzero slow r bad).elim

end Slow

/-! ## Separation -/

theorem Stub.bend (r : Stub s) : Low (e.tour.gy 2) (difZ (D s.p s.i r.l) s.a r.l) := by
  by_cases h : Price (e.gy 0.2) s.x.1
  · exact Slow.bend h r
  · exact bend_fast (.of_not h) r

theorem Stub.pair (r m : Stub s) :
    Price (e.tour.gy 80) (r.l 1 • m.l - m.l 1 • r.l) := by
  obtain ⟨_,_,M⟩ := matching r m
  apply M.reduce
  by_cases h : Price (e.gy 0.2) s.x.1
  · exact Slow.proximity h r m
  · exact proximity_fast (.of_not h) M

theorem Station.cases (s : Station e) {l} (t : Ticket s.p (gate s.B) s.i s.a l) :
    (l 1 = 0 ∧ Price (e.tour.gy (-2)) l ∧ l 2 = 0 ∧ l 3 = 0) ∨
    ∃ r : Stub s, r.l = l := by
  obtain ⟨n,mem,ax,_,it,pt,err⟩ := t.gate
  by_cases h : n = 0
  · subst n
    change Price _ (l 0 - 0 - _) at err
    rw [sub_zero] at err
    exact .inl ⟨ax,s.soft t ax it pt err⟩
  · have le : e.tour.cap ≤ e.m.v 242.1 := by
      exact_mod_cast (show (e.m.v 242 : ℝ) ≤ e.m.v 242.1 by xpay [])
    exact .inr ⟨⟨_,_,n,t,s.ar.mono le mem,h,ax,it,pt,err⟩,rfl⟩

theorem Station.hard (s : Station e) {l} (t : Ticket s.p (gate s.B) s.i s.a l)
    (h : l 1 ≠ 0) : ∃ r : Stub s, r.l = l :=
  (s.cases t).resolve_left fun h' => h h'.1

theorem separated (valid : e.Valid) (ready : e.tour.Ready)
    {p : e.tour.Pilot} (hp : p.Valid)
    {B : e.index → Band} (good : ∀ i, (B i).good p i) : Separated p (gate B) := by
  let core {i a} (z : e.tour.Zone i 5 a) : Station e :=
    ⟨p,i,B,a,valid,ready,hp,good i,z⟩
  constructor
  · intro i a l t
    rcases (core t.zone).cases t with h|⟨r,hr⟩
    · exact h.2.1
    · exact hr ▸ r.price
  · intro i a l t h
    rcases (core t.zone).cases t with soft|⟨r,hr⟩
    · exact soft.2.2
    · exact (r.hard (hr.symm ▸ h)).elim
  · intro i a l t h
    obtain ⟨r,hr⟩ := (core t.zone).hard t h
    exact hr ▸ r.bend
  · intro i a l l' t h t' h'
    obtain ⟨r,hr⟩ := (core t.zone).hard t h
    obtain ⟨m,hm⟩ := (core t.zone).hard t' h'
    rw [← hr, ← hm]
    exact r.pair m

/-! ## Entry to the common normalization -/

section
omit [PlaneTheory] [ArcTheory]

theorem ready (v : e.Valid) : e.tour.Ready := by
  obtain ⟨_,link⟩ := v.linked
  have q i : e.b.Quiet (e.p i) := (v.gap i).choose_spec.quiet
  let f (x : e.index × K) := (e.p x.1, x.2)
  have L : Lifts f := by unfold f; zmove [v.lifts]; zside
  have maps : Set.MapsTo f Set.univ e.b.cyl :=
    fun x _ => v.scene.regular.near_wide (v.scene.regular.quiet_near (q x.1))
  refine ⟨v.scene, v.center_price.mono (by fee e), v.center_low.mono (by fee e),
    v.lifts, q, v.close, v.healthy, ?_, ?_,
    link.A.lifts.comp L maps, link.B.lifts.comp L maps, link.C.lifts.comp L maps,
    link.ρ.lifts.comp L maps, link.ξ.lifts.comp L maps⟩
  · intro i j ne bad
    apply v.spaced ne
    rw [Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right]
    apply (v.scene.scale.val.mul_high bad).mono
    unfold Tour.lip; fee e
  · intro i j h ij ih ph nh
    obtain ⟨g,gap,hi,-⟩ := Station.grid v i
    by_cases hn : h = 0
    · have jn := nh.resolve_right (not_not_intro hn)
      rw [hn, zero_mul, add_zero]
      exact (low_int ij jn).mono (by fee e)
    rw [show h * (e.tour.frame i).Φ = 2*h*(e.tour.frame i).Φ/2 by ring]
    exact gap.small_homogeneous ij (Station.int_two.mul ih) (mul_ne_zero two_ne_zero hn)
      (by payas (fee e) 2*ph) (by payas (fee e) 2*ph*hi)

variable {p : e.tour.Pilot} {B : e.index → Band}

theorem closed (good : ∀ i, (B i).good p i) : e.tour.Closed (gate B) where
  zero i y := ⟨0, (good i).zero, rfl, 0, .zero, .zero, by
    change Price _ (0 - 0 - _)
    simp [Price.zero]⟩
  add := by
    rintro i _ _ _ f g ⟨n,pn,e₁,t,it,pt,r⟩ ⟨m,pm,e₂,u,iu,pu,s⟩
    refine ⟨_, (good i).add pn pm, congrArg₂ (· + ·) e₁ e₂,
      _, it.add iu, pt.add pu, ?_⟩
    change Price _ (f.1 + g.1 - (n.freq.1 + m.freq.1) - _)
    rw [add_div, add_sub_add_comm, add_sub_add_comm]
    exact r.add s
  mono := by
    rintro i _ _ _ _ le ⟨n,pn,h⟩
    exact ⟨_, (good i).mono le pn, h⟩
  recenter h _ := h

theorem deep : e.tour.deep ⊆ e.region :=
  fun _ h => by
    simp only [Tour.deep, Emission.region, Set.mem_ofPred_eq] at h ⊢
    exact h.mono (by fee e)

theorem window (x) : e.tour.window x ⊆ e.window x := by
  have costs : ![e.gy 0.0001, e.gy 0.0001, e.gy 0.1002, e.gy 0.2004] ≤
      ![e.tour.zoomCost, e.tour.zoomCost, e.tour.radius 12 + e.tour.zoomCost, e.tour.fare 3] := by
    apply Plane.byFour <;> simp <;> fee e
  rintro y ⟨m,d⟩
  exact ⟨fun i => (m i).mono (costs i), High.mono d (by fee e)⟩

end

theorem enter {p : e.tour.Pilot} {t H} (v : e.Valid) (pv : p.Valid) (input : e.Input p.A t H) :
    ∃ g, e.tour.Course g t H ∧ e.tour.Closed g ∧ Separated p g := by
  choose W σ C M ar spec using input.spectrum
  let B (i) : Band := ⟨W i, σ i, C i, M i⟩
  have good : ∀ i, (B i).good p i := ar
  refine ⟨gate B, ?_, closed good, separated v (ready v) pv good⟩
  exact {
    valid := input.valid
    conic := input.conic
    periodic := input.periodic
    support z on ne hard := by
      obtain ⟨pos,i,h⟩ := input.support z on ne hard
      exact ⟨i,pos, h.fst.mono (by unfold Tour.lip; fee e), h.snd.mono (by unfold Tour.lip; fee e)⟩
    paid i x hx := (input.paid i x (deep hx)).mono (by fee e)
    lifts := input.lifts.mono (Set.prod_mono_right deep)
    hol i x hx := (input.hol i x (deep hx)).mono (window x)
    spectrum i x hx := spec i x (deep hx)
  }

end AtEmission
end

/-!
## Junction: Separation at junctions

Here we start with a gap hypothesis `Wheel` from the arithmetic construction
against a quadratic divisor for each team and for nonzero axial frequency.
We first account for the DC case from the arithmetic grid, then give a robust
form of these gaps (for resonance tickets with a slightly broadened family of
ink sums; this flexibility helps in narrowing the angular aperture).

Bridge the resonant labels to this system using the precision of the quadratic
approximation. The resulting slope lower bound suffices for bending, and the
pair bound gives the remaining separation.

We also supply the tour readiness facts for use with other parts of the
normalization.
-/

open ZoomCalc

open Tour Rotor T.Glide

variable [Zoom] [Request] [Design] [Forecast]

namespace AtJ
open scoped ZoomCalc.KRing

open Junction

variable {s : Junction}

local macro "fee " s:term:max : tactic => `(tactic|
  (try simp only [Tour.unit, Tour.radius, Tour.spinCost, Tour.zoomCost,
    Tour.gy, Tour.g, Junction.tour, Junction.scene, ↓reduceIte]
   xpay ($s:term).weight_pos []))

abbrev toll (s : Junction) := s.fy (-(30 * s.b'))

theorem grid (h : s.Setup) {i j k : K} (ii : IntK i) (ij : IntK j) (ik : IntK k)
    (pi : Price (toll s) i) (pk : Price (s.ny (-s.H₀)) k)
    (m : Price (s.fy 0.0004) (j + k * s.Φ + s.τ * (i*s.fast))) :
    i = 0 ∧ j = 0 ∧ k = 0 := by
  have g := h.stage
  let y := s.Q * j + k * s.P
  have iy : IntK y := (g.int_Q.mul ij).add (ik.mul g.int_P)
  have r : Price (s.fy (4*s.ν)) (y + s.Q * (s.τ * (i*s.fast))) := by
    payby (fee s) g.Q_price*m - g.Q_price*pk*g.detune_price
    dsimp [y, Stage.detune]
    kring [g.Q_pos.ne']
  have iz : i = 0 := by
    by_contra n
    obtain ⟨nz,pt⟩ := g.gap i 0 (-(y+y)) ii .zero (iy.add iy).neg (.inl n)
      (pi.mono (by fee s)) .zero
    have bad : High 0 (1:K) := by
      payby (fee s) 2*r*pt
      unfold Stage.test at *
      kring [nz]
    exact ExactPrice.one.low bad
  subst i
  simp only [zero_mul,mul_zero,add_zero] at r m
  have yz := zero_int iy (r.high (by fee s))
  have kz : k = 0 := by
    apply zero_int ik
    payby (fee s) m*g.detune_inv_price
    unfold Stage.detune at *
    dsimp [y] at yz
    have d := g.detune_ne
    unfold Stage.detune at d
    kring [d, yz, g.Q_pos.ne']
  subst k
  simp only [zero_mul, add_zero] at m
  exact ⟨rfl, zero_int ij (m.high (by fee s)), rfl⟩

theorem ready (h : s.Setup) : s.tour.Ready := by
  have eq (_i) : s.tour.frame _i = s.frame := h.frame_eq.symm
  have p := h.stage.frame.plane
  have pull {f} (r : Plane.Reg f (s.fy s.geom)) :
      Lifts (fun x : s.tour.index × K => f x.2) :=
    r.lifts.comp (.snd .id) fun _ _ => trivial
  refine ⟨h.scene, h.center.price.mono (by fee s), h.center.low.mono (by fee s), .const _,
    fun _ => ?_, fun _ => ?_, fun _ => h.healthy, fun ne => (ne rfl).elim, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact h.interior.trans (half_lt_self
      ((div_pos_iff_of_pos_right zero_lt_two).mp ((abs_nonneg _).trans_lt h.interior)))
  · change |s.scene.center - s.scene.center| ≤ _
    rw [sub_self, abs_zero]
    exact mul_nonneg (by norm_num) h.scene.center_pos.le
  · intro i j k ij ik pk nz
    rw [eq]
    intro d
    obtain ⟨_,a,b⟩ := grid h .zero ij ik .zero (pk.mono (by fee s)) (by
      rw [zero_mul, mul_zero, add_zero]; exact d.price.mono (by fee s))
    exact nz.elim (· a) (· b)
  · simp only [eq]; exact pull p.A_reg
  · simp only [eq]; exact pull p.B_reg
  · simp only [eq]; exact pull p.C_reg
  · simp only [eq]; exact pull p.ρ_reg
  · simp only [eq]; exact pull p.ξ_reg

/-! ## Broadened gates -/

abbrev Text (s : Junction) := Ink s.book.Wave

def diff (s : Junction) (y : K) (w : s.book.Wave) :=
  s.book.pitch s.toStage w - y

def tax (s : Junction) (v : Weight) : K :=
  if v.team = .tanner then 1 else mon (s.ny 6)

def feeAt (s : Junction) (y : K) (w : s.book.Wave) : K :=
  tax s (s.book.weight w) * diff s y w

def Close (s : Junction) (r : ℝ) (y : K) (m : Text s) : Prop :=
  ∀ a ∈ m, Price r (feeAt s y a.2)

def charge (s : Junction) (m : Text s) (i : K) : Freq :=
  s.book.charge m.word + (i * s.fast, 0)

theorem charge₂ {m : Text s} {i : K} :
    (charge s m i).2 = (s.book.charge m.word).2 := add_zero _

structure Match (s : Junction) (r : ℝ) (y : K) (f : Freq) (m : Text s) (i : K) : Prop where
  close : Close s r y m
  int : IntK i
  price : Price (toll s) i
  axial : f.2 = (charge s m i).2
  error : Price (s.fy 100) (f.1 - (charge s m i).1)

def family (s : Junction) (r : ℝ) : s.tour.Gate :=
  fun _ n y f => ∃ m i, m.card ≤ n ∧ Match s r y f m i

variable {r : ℝ} {y i : K} {m : Text s} {f : Freq}

theorem Close.move (c : Close s r y m) {r' : ℝ} {y' : K} (hr : r' ≤ r)
    (d : ∀ a ∈ m, Price r' (tax s (s.book.weight a.2) * (y' - y))) :
    Close s r' y' m := by
  intro a ha
  have e : feeAt s y' a.2 = feeAt s y a.2 - tax s (s.book.weight a.2) * (y'-y) := by
    unfold feeAt diff; kring []
  rw [e]; exact ((c _ ha).mono hr).sub (d _ ha)

theorem tax_price (s : Junction) (v) : Price 0 (tax s v) := by
  unfold tax
  split
  · exact .one
  · exact (Price.mon _).mono (by fee s)

theorem charge_empty (s : Junction) (i) : charge s 0 i = (i * s.fast, 0) := by
  rw [charge, Ink.word_zero, Book.charge, Word.zero_dot, zero_add]

theorem close_empty : Close s r y 0 := by intro a ha; simp at ha

theorem closed (hr : r ≤ 0) : s.tour.Closed (family s r) := by
  constructor
  · intro _ _
    refine ⟨0,0,by simp, close_empty,.zero,.zero,?_,?_⟩
    · rw [charge_empty]; rfl
    · rw [charge_empty,zero_mul,Prod.fst_zero,sub_zero]; exact .zero
  · rintro _ _ _ y l l' ⟨m,i,n,a⟩ ⟨m',i',n',b⟩
    have e : charge s (m+m') (i+i') = charge s m i + charge s m' i' := by
      unfold charge Book.charge
      rw [Ink.word_add, Word.add_dot, add_mul, add_add_add_comm]
      congr 1; rw [Prod.mk_add_mk, add_zero]
    refine ⟨m+m',i+i',Multiset.card_add .. ▸ add_le_add n n', ?_,
      a.int.add b.int, a.price.add b.price, ?_, ?_⟩
    · exact fun w hw => (Multiset.mem_add.mp hw).elim (a.close w) (b.close w)
    · rw [e,Prod.snd_add,a.axial,b.axial]; rfl
    · rw [e,Prod.fst_add,Prod.fst_add,add_sub_add_comm]
      exact a.error.add b.error
  · rintro _ _ _ _ _ h ⟨_,_,n,a⟩; exact ⟨_,_,n.trans h,a⟩
  · rintro _ _ _ _ _ ⟨m,i,n,a⟩ d
    refine ⟨m,i,n,{ a with close := a.close.move le_rfl (fun _ _ => ?_) }⟩
    rw [← neg_sub]
    exact ((tax_price ..).mul d.neg).mono (by rwa [zero_add])

/-! ## Robustness by compactness -/

omit [Request] [Design] [Forecast] in
private theorem loosen [GenericTheory] {A R B S C T : Type} [Reps A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    [AddCommGroup S] [Module ℝ S] [Reps B S] [RepsCart B S]
    [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
    [AddCommGroup T] [Module ℝ T] [Reps C T] [RepsCart C T]
    {a : Set A} (ha : CompactZ a) {b : A → B} {c : A → C} {r q : ℝ}
    (hb : LiftsOn b a) (hc : LiftsOn c a)
    (h : ∀ x ∈ a, Price r (b x) → High q (c x)) :
    ∃ p < r, ∀ x ∈ a, Price p (b x) → Price q (c x) := by
  have bl := Cart.lifts_size.comp hb fun _ _ => trivial
  obtain ⟨t,kt,h₁,h₂⟩ := ha.sandwich (Cart.lifts_size.comp hc fun _ _ => trivial).neg (-mon q)
  simp only [neg_lt_neg_iff, neg_le_neg_iff] at h₁ h₂
  suffices ∃ p < r, ∀ x ∈ t, ¬ Price p (b x) by
    obtain ⟨p,hp,u⟩ := this
    refine ⟨p,hp,fun x hx px => Cart.price_size.mp (Price.of_mon ?_)⟩
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact le_of_not_gt fun hi => u x (h₁ ⟨hx,hi⟩) px
  by_cases n : t.Nonempty
  · obtain ⟨y,hy,min⟩ := kt.exists_isMinOn n (bl.mono fun _ hv => (h₂ hv).1)
    obtain ⟨hy1,hy2⟩ := h₂ hy
    have : ¬ Price r (Cart.size (b y)) := fun p =>
      (Cart.high_size.mpr (h y hy1 (Cart.price_size.mp p))).abs_lt_mon.not_ge
        (hy2.trans (le_abs_self _))
    obtain ⟨v,hv,lv⟩ := not_price_iff.mp this
    obtain ⟨p,vp,pr⟩ := exists_between hv
    exact ⟨p,pr, fun x hx px =>
      lv (((Cart.price_size.mpr px).of_le (Cart.size_nonneg _) (min hx)).high vp)⟩
  obtain ⟨p,hp⟩ := exists_lt r
  exact ⟨p,hp,fun x hx => (n ⟨x,hx⟩).elim⟩

open scoped ZoomCalc.Tablet

abbrev Strip (s : Junction) := Text s × K × K × K

variable (s) in
def span := s.ny (-s.H₀)

def stamp (s : Junction) (x : Strip s) : Actions :=
  let f := charge s x.1 x.2.1
  ![f.1, f.2, x.2.2.1, x.2.2.2]

def slope (s : Junction) (y : K) (f : Freq) :=
  (s.frame.lab f).b - (s.frame.lab f).q * y

def leanOf (s : Junction) (y : K) (x : Strip s) := slope s y (charge s x.1 x.2.1)

def clash (s : Junction) (y : K) (x : Strip s) :=
  divisor s.toStage y (charge s x.1 x.2.1) x.2.2.1 x.2.2.2

def fareSum (s : Junction) (y : K) (m : Text s) :=
  (m.map (fun a => |feeAt s y a.2|)).sum

def burden (s : Junction) (y : K) (x : Strip s) :=
  (mon (-span s)*y, mon (-toll s)*x.2.1, mon (-span s)*x.2.2.2,
   fareSum s y x.1, mon (-s.fy 0.2)*clash s y x)

def cross (s : Junction) (x x' : Strip s) :=
  stamp s x 1 • stamp s x' - stamp s x' 1 • stamp s x

abbrev edge (s : Junction) := mon (s.fy (-3))

abbrev lane (s : Junction) := (boxZ (-edge s) (edge s)).set

abbrev lanes (s : Junction) := (gridBoxZ (-edge s) (edge s)).set

abbrev strips (s : Junction) : Set (Strip s) :=
  {m | m.card ≤ s.tour.cap} ×ˢ (lanes s ×ˢ (lanes s ×ˢ lanes s))

theorem compactStrips [IntegrationTheory] [GenericTheory] :
    CompactZ (strips s) := by
  have c : CompactZ (lanes s) := MeasureZ.Finite.compact_set
  refine .prod ?_ (c.prod (c.prod c))
  generalize s.tour.cap = n
  induction n with
  | zero =>
    rw [show {m : Text s | m.card ≤ 0} = {0} by ext; simp]
    exact .singleton _
  | succ n ih =>
    have e : {m : Text s | m.card ≤ n+1} = insert 0
        ((fun p => p.1 ::ₘ p.2) '' (Set.univ ×ˢ {m | m.card ≤ n})) := by
      apply Set.Subset.antisymm
      · intro m hm
        induction m using Multiset.induction_on with
        | empty => exact .inl rfl
        | cons a m => exact .inr ⟨(a,m), ⟨trivial, by simpa using hm⟩, rfl⟩
      · rintro _ (rfl|⟨⟨a,m⟩,⟨_,hm⟩,rfl⟩)
        · simp
        · simpa using hm
    rw [e]
    exact .insert ((compactZ_tabular.prod ih).image (.ms_cons (.fst .id) (.snd .id))) _

omit [Request] [Design] [Forecast] in
theorem offset {v : K} {q : ℝ} : Price 0 (mon (-q) * v) ↔ Price q v := by
  constructor
  · intro h
    have z := (Price.mon q).mul h
    rwa [add_zero, ← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul] at z
  · intro h
    simpa using (Price.mon (-q)).mul h

theorem fare_nn : 0 ≤ fareSum s y m :=
  Multiset.sum_nonneg (by
    intro u hu
    obtain ⟨_,_,rfl⟩ := Multiset.mem_map.mp hu
    exact abs_nonneg _)

theorem fare_iff : Price r (fareSum s y m) ↔ Close s r y m := by
  induction m using Multiset.induction_on with
  | empty =>
    exact iff_of_true (by simp [fareSum]) close_empty
  | cons a m ih =>
    rw [fareSum, Multiset.map_cons, Multiset.sum_cons, ← fareSum]
    constructor
    · intro h w hw
      rcases Multiset.mem_cons.mp hw with rfl|hw
      · exact price_abs_iff.mp (h.of_le (abs_nonneg _) (le_add_of_nonneg_right fare_nn))
      · exact ih.mp (h.of_le fare_nn (le_add_of_nonneg_left (abs_nonneg _))) w hw
    · intro h
      exact (h a (Multiset.mem_cons_self ..)).abs.add
        (ih.mpr fun w hw => h w (Multiset.mem_cons.mpr (.inr hw)))

section
variable (hb : s.book.Valid s.toStage)

theorem lifts_lab : Lifts s.frame.lab := by unfold Frame.lab; zmove

include hb

theorem lifts_pitch : Lifts (s.book.pitch s.toStage) := by
  have l := (lifts_lab (s := s)).comp hb.lifts_freq (fun _ _ => trivial)
  exact l.fst.fst.div l.fst.snd (fun i _ => (hb.q_pos i).ne')

theorem lifts_fareSum : Lifts (Function.uncurry (fareSum s)) := by
  have t := hb.lifts_weight.standard (tax s)
  unfold Function.uncurry fareSum feeAt diff
  zmove [@LiftsOn.ms_sum, t, hb.lifts_weight, lifts_pitch hb]
  all_goals exact fun _ _ => trivial

theorem lifts_charge : Lifts (Function.uncurry (charge s)) := by
  unfold Function.uncurry charge Book.charge
  zmove [@LiftsOn.word_dot, @LiftsOn.ink_word, hb.lifts_freq]
  all_goals exact fun _ _ => trivial

theorem lifts_stamp : Lifts (stamp s) := by
  unfold stamp
  zmove [lifts_charge hb]
  all_goals exact fun _ _ => trivial

theorem lifts_leanOf : Lifts (Function.uncurry (leanOf s)) := by
  unfold Function.uncurry leanOf slope Label.q Label.b
  zmove [lifts_lab, lifts_charge hb]
  all_goals exact fun _ _ => trivial

theorem lifts_burden : Lifts (Function.uncurry (burden s)) := by
  unfold Function.uncurry burden clash divisor Label.q Label.b Label.ell
  zmove [lifts_fareSum hb, lifts_lab, lifts_charge hb]
  all_goals exact fun _ _ => trivial

theorem lifts_cross : Lifts (Function.uncurry (cross s)) := by
  unfold Function.uncurry cross
  zmove [lifts_stamp hb]
  all_goals exact fun _ _ => trivial
end

structure Light (s : Junction) (r : ℝ) (y : K) (x : Strip s) : Prop where
  yLane : y ∈ lane s
  strip : x ∈ strips s
  price : Price r (burden s y x)

/-- The two raw implications that need to be robust to loosenings. -/
structure Current (s : Junction) (r q : ℝ) : Prop where
  one {y x} : Light s r y x →
    Price (s.fy 0.05) (stamp s x 1) ∨ Price (s.fy 0.05) (leanOf s y x) →
    Price q (stamp s x)
  pair {y x x'} : Light s r y x → Light s r y x' → Price q (cross s x x')

section
attribute [local irreducible] burden stamp charge

theorem robust [IntegrationTheory] [GenericTheory] (hb : s.book.Valid s.toStage)
    (c : Current s 0 (s.fy 99)) : ∃ r < 0, Current s r (s.fy 90) := by
  have dom : CompactZ (lane s ×ˢ strips s) :=
    (MeasureZ.Finite.compact_set (μ := boxZ _ _)).prod compactStrips
  have get {f : K × Strip s → K} (hf : Lifts f) (hyp : ∀ y x, Light s 0 y x →
      Price (s.fy 0.05) (f (y,x)) → Price (s.fy 99) (stamp s x)) :
      ∃ r < 0, ∀ y x, Light s r y x →
        Price (s.fy 0.05) (f (y,x)) → Price (s.fy 90) (stamp s x) := by
    obtain ⟨r,hr,use⟩ := loosen dom (r := 0) (q := s.fy 90)
      (b := fun a => (burden s a.1 a.2, mon (-s.fy 0.05) * f a))
      (c := fun a => stamp s a.2)
      (.pair ((lifts_burden hb).mono (Set.subset_univ _))
        (.mul (.const _) (hf.mono (Set.subset_univ _))))
      ((lifts_stamp hb).comp (.snd .id) (fun _ _ => trivial))
      (fun a h v => (hyp a.1 a.2 ⟨h.1,h.2,v.fst⟩ (offset.mp v.snd)).high (by fee s))
    exact ⟨r,hr,fun y x h p => use (y,x) ⟨h.yLane,h.strip⟩
      (.pair h.price ((offset.mpr p).mono hr.le))⟩
  obtain ⟨u,nu,gu⟩ := get (f := fun a => stamp s a.2 1)
    (((lifts_stamp hb).comp (.snd .id) (fun _ _ => trivial)).apply 1)
    (fun _ _ h p => c.one h (.inl p))
  obtain ⟨v,nv,gv⟩ := get (lifts_leanOf hb) (fun _ _ h p => c.one h (.inr p))
  obtain ⟨w,nw,gw⟩ := loosen (dom.prod (compactStrips (s := s))) (r := 0) (q := s.fy 90)
    (b := fun a => (burden s a.1.1 a.1.2, burden s a.1.1 a.2))
    (c := fun a => cross s a.1.2 a.2)
    (by zmove [lifts_burden hb] <;> zside)
    ((lifts_cross hb).comp (.pair (.snd (.fst .id)) (.snd .id)) (fun _ _ => trivial))
    (fun _ h p => (c.pair ⟨h.1.1,h.1.2,p.fst⟩ ⟨h.1.1,h.2,p.snd⟩).high (by fee s))
  refine ⟨max (max u v) w, max_lt (max_lt nu nv) nw, ?_, ?_⟩
  · rintro y x h (p|p)
    · exact gu y x {h with price := h.price.mono (le_max_of_le_left (le_max_left ..))} p
    · exact gv y x {h with price := h.price.mono (le_max_of_le_left (le_max_right ..))} p
  · intro y x x' h h'
    exact gw ((y,x),x') ⟨⟨h.yLane,h.strip⟩,h'.strip⟩ ((h.price.pair h'.price).mono (le_max_right ..))

end

/-! ## From tickets to the robust system -/

def Bounded (s : Junction) (f : Freq) : Prop :=
  Price (s.fy (-0.001)) (s.frame.lab f).b ∧ Price (s.fy (-0.001)) (s.frame.lab f).q

def Bounds (s : Junction) : Prop :=
  ∀ m i, Price (toll s) i → Bounded s (charge s m i)

structure Cleaved (s : Junction) (a l : Actions) (y : K) (x : Strip s) : Prop where
  axial : l 1 = stamp s x 1
  error : Price (s.fy 100) (l - stamp s x)
  price : Price (s.fy (-2)) l
  rot : Price (s.fy 0.29) (u s.tour () a l).2
  slope : Price (s.fy 20) ((u s.tour () a l).1 - leanOf s y x)

theorem frame_eq (h : s.Setup) : s.tour.frame () = s.frame := h.frame_eq.symm

section

variable {a l : Actions} {p : s.tour.Pilot} (h : s.Setup) (hp : p.Valid)
variable [ArcTheory] [PlaneTheory]
include h hp

attribute [local irreducible] stepR

theorem raw {f : Freq} (t : Ticket p (family s r) () a l)
    (bf : Bounded s f) (ax : l 1 = f.2) (e : Price (s.fy 100) (l 0 - f.1)) :
    let y := (s.tour.pair () a).1
    Price (s.fy (-2)) l ∧
    Price (s.fy 0.29) (u s.tour () a l).2 ∧
    Price (s.fy 20) ((u s.tour () a l).1 - slope s y f) ∧
    Price (s.fy 0.2) (divisor s.toStage y f (l 2) (l 3)) := by
  dsimp only
  have hd := h.stage.frame.drift
  have pa : Price s.tour.unit s.frame.α := Price.mon _
  have db : Price (s.fy 20) ((s.tour.lab () l).b - (s.frame.lab f).b) := by
    payby (fee s) pa * hd.ct_price * e
    simp only [Tour.lab, frame_eq h, Label.b, Frame.lab, ax]
    kring +merge []
  have de : Price (s.fy 20) ((s.tour.lab () l).ell - (s.frame.lab f).ell) := by
    payby (fee s) hd.τ_price * e
    simp only [Tour.lab, frame_eq h, Label.ell, Frame.lab, ax]
    kring +merge []
  have q : (s.tour.lab () l).q = (s.frame.lab f).q := by
    simp only [Tour.lab, frame_eq h, Label.q, Frame.lab, ax]
  have qb : Price (s.fy (-0.001)) (s.tour.lab () l).q := q.symm ▸ bf.2
  refine ⟨t.price hp (ready h) ?_ qb, t.u₂ qb, ?_, ?_⟩
  · payby (fee s) db + bf.1
    kring []
  · simp only [u,q,slope,sub_sub_sub_cancel_right]; exact db
  have z := estimates hp (ready h) t.zone
  payby (fee s) t.small - de - qb*z.base_err - db*z.first - bf.1*z.first_err -
    s.tour.exact_scale.price*t.spin*z.second
  rw [D_eq hp (ready h) t.zone, q, frame_eq h]
  have f1 : s.frame.Φ = s.Φ := rfl
  have f2 : s.frame.c = s.c := rfl
  simp only [divisor, f1, f2]
  kring []

theorem packet (b : Bounds s) (hr : r ≤ 0)
    (t : Ticket p (family s r) () a l) :
    ∃ x, Light s r (s.tour.pair () a).1 x ∧ Cleaved s a l (s.tour.pair () a).1 x := by
  obtain ⟨m,i,cm,c⟩ := t.gate
  obtain ⟨pr,rot,sl,div⟩ := raw h hp t (b _ _ c.price) c.axial c.error
  have py : Price (span s) (s.tour.pair () a).1 :=
    (t.zone.pitch.mono (by unfold span; fee s))
  have spin : Price (span s) (l 3) := t.spin.mono (by unfold span; fee s)
  let x : Strip s := (m,i,l 2,l 3)
  have err : Price (s.fy 100) (l - stamp s x) := by
    intro j; fin_cases j
    · exact c.error
    · change Price _ ((l 0,l 1).2 - (charge s m i).2)
      rw [c.axial, sub_self]; exact .zero
    · change Price _ (l 2 - l 2); rw [sub_self]; exact .zero
    · change Price _ (l 3 - l 3); rw [sub_self]; exact .zero
  refine ⟨x,⟨?_,?_,?_⟩,c.axial,err,pr,rot,sl⟩
  · unfold lane
    rw [boxZ_set_k]
    exact Set.mem_uIcc.mpr (.inl (abs_le.mp
      ((py.high (by unfold span; fee s)).abs_lt_mon.le)))
  · refine ⟨cm,mem_gridBoxZ_set_k.mpr ⟨c.int,abs_le.mp
      ((c.price.high (by fee s)).abs_lt_mon.le)⟩, ?_, ?_⟩
    · exact mem_gridBoxZ_set_k.mpr ⟨t.angle, abs_le.mp
        (((pr.apply 2).high (by fee s)).abs_lt_mon.le)⟩
    · exact mem_gridBoxZ_set_k.mpr ⟨t.rot, abs_le.mp
        (((pr.apply 3).high (by fee s)).abs_lt_mon.le)⟩
  · exact ⟨(offset.mpr py).mono hr, (offset.mpr c.price).mono hr, (offset.mpr spin).mono hr,
      fare_iff.mpr c.close,(offset.mpr div).mono hr⟩

theorem separates (b : Bounds s) (hr : r ≤ 0)
    (cur : Current s r (s.fy 90)) : Separated p (family s r) := by
  constructor
  · intro _ _ _ t
    obtain ⟨_,_,c⟩ := packet h hp b hr t
    exact c.price
  · intro _ a l t e
    obtain ⟨x,lt,c⟩ := packet h hp b hr t
    have d := cur.one lt (.inl (by rw [← c.axial, e]; exact .zero))
    have tiny : Price (s.fy 90) l := by
      payby (fee s) c.error + d
      rw [sub_add_cancel]
    exact ⟨zero_int t.angle ((tiny.apply 2).high (by fee s)),
      zero_int t.rot ((tiny.apply 3).high (by fee s))⟩
  · intro _ a l t n
    obtain ⟨x,lt,c⟩ := packet h hp b hr t
    refine bend_of_fast hp (ready h) t.zone ?_ c.rot
    intro tiny
    have pc : Price (s.fy 0.05) (leanOf s (s.tour.pair () a).1 x) := by
      payby (fee s) tiny.price - c.slope
      rw [sub_sub_cancel]
    have d := (cur.one lt (.inr pc)).apply 1
    rw [← c.axial] at d
    exact low_int t.axial n (d.high (by fee s))
  · intro _ a l l' t _ t' _
    obtain ⟨x,lt,c⟩ := packet h hp b hr t
    obtain ⟨x',lt',c'⟩ := packet h hp b hr t'
    payby (fee s) (c.price.apply 1 • c'.error - c'.price.apply 1 • c.error) + cur.pair lt lt'
    rw [smul_sub,smul_sub,c.axial,c'.axial,cross,sub_sub_sub_comm]
    abel

end

/-! ## Small systems, from book and wheel -/

attribute [local irreducible] stepR

abbrev col (s : Junction) (m : Text s) := s.book.charge m.word

theorem q_same {f g : Freq} (e : f.2 = g.2) :
    (s.frame.lab f).q = (s.frame.lab g).q :=
  by simp only [Label.q,Frame.lab,e]

variable (h : s.Setup) (hb : s.book.Valid s.toStage)
include h hb

theorem bounds [BookTheory] : Bounds s := by
  have law := hb.laws h.stage
  intro m i pi
  refine ⟨?_, ?_⟩
  · have d : (s.frame.lab (charge s m i)).b = (s.frame.lab (s.book.charge m.word)).b +
        s.frame.α*s.frame.ct*(i*s.fast) := by
      simp only [Label.b,Frame.lab,charge,Prod.fst_add,Prod.snd_add]
      kring []
    have pa : Price s.tour.unit s.frame.α := Price.mon _
    rw [d]
    payas (fee s) law.price_charge_b m.word +
      pa*h.stage.frame.drift.ct_price*(pi*h.stage.clk.fast_price)
  · rw [q_same charge₂]
    exact (law.price_charge_q m.word).mono (by fee s)

theorem zax [BookTheory] : IntK (charge s m i).2 := by
  rw [charge₂]
  simpa only [div_mul_cancel₀ _ h.stage.clk.axial_pos.ne'] using
    ((hb.laws h.stage).charge_mesh m.word).2.mul h.axial

section
variable {v w : s.book.Wave}

omit h hb in
theorem tax_tan (t : s.book.team v = .tanner) :
    tax s (s.book.weight v) = 1 := ite_eq_left t

omit h hb in
theorem tax_other (t : s.book.team v ≠ .tanner) :
    tax s (s.book.weight v) = mon (s.ny 6) := ite_eq_right t

omit h hb in
theorem near (pv : Price 0 (feeAt s y v)) : Price (-s.ny 10) (diff s y v) := by
  unfold feeAt at pv
  by_cases t : s.book.team v = .tanner
  · rw [tax_tan t, one_mul] at pv
    exact pv.mono (by fee s)
  · have p : Price (-s.ny 6) (diff s y v) := offset.mp (by rwa [neg_neg, ← tax_other t])
    exact p.mono (by fee s)

omit h in
theorem nearest (pv : Price 0 (feeAt s y v)) (pw : Price 0 (feeAt s y w)) :
    Price 0 (s.book.pitch s.toStage v - s.book.pitch s.toStage w) := by
  by_cases tv : s.book.team v = .tanner
  · by_cases tw : s.book.team w = .tanner
    · rw [feeAt, tax_tan tv, one_mul] at pv
      rw [feeAt, tax_tan tw, one_mul] at pw
      exact pv.sub_trans pw.sub_symm
    · exact (hb.spacing _ _ tw ((near pw).sub_trans (near pv).sub_symm)).sub_symm
  · exact hb.spacing _ _ tv ((near pv).sub_trans (near pw).sub_symm)

theorem team [BookTheory] (p : Price 0 (s.book.pitch s.toStage v - s.book.pitch s.toStage w)) :
    s.book.team v = s.book.team w :=
  (hb.laws h.stage).team_eq (p.high (by fee s))
end

omit h in
theorem pocket (c : Close s 0 y m) : s.book.Local s.toStage m :=
  fun _ a _ b => nearest hb (c _ a) (c _ b)

theorem notTan [BookTheory] (cm : m.card ≤ s.storeCap) (loc : s.book.Local s.toStage m)
    (n : (col s m).2 ≠ 0) (p : Price 0 (s.frame.lab (col s m)).q) {a} (ha : a ∈ m) :
    s.book.team a.2 ≠ .tanner := by
  intro t
  have e := (hb.q_band cm loc n).2 (fun b bb => (team h hb (loc b bb a ha)).trans t)
  exact e.low (p.high (by fee s))

theorem clear (c : Close s 0 y m) (cm : m.card ≤ s.storeCap)
    (ii : IntK i) (pi : Price (toll s) i) (z : (charge s m i).2 = 0) :
    ∃ b, IntK b ∧ Price (toll s) b ∧ Price (s.fy 1000) ((charge s m i).1 - b*s.fast) := by
  rw [charge₂] at z
  have e := hb.charge_of_clear (hb.clear cm (pocket hb c) z)
  have a := hb.allows_cue m
  rw [charge, e, Prod.fst_add]
  refine ⟨(s.book.cue m).pair.1 + i, (s.book.cue m).1.int.add ii,
    (a.2.fst.mono (by fee s)).add pi, ?_⟩
  payby (fee s) a.2.snd*h.stage.clk.slow_price
  simp only [Stage.sound, Clk.tone]
  kring []

section
omit h hb

theorem cap_shelves : s.tour.cap ≤ s.shelves := by
  change s.m.v 241.46 ≤ s.m.v 241.5
  eprice []

theorem shelves_store : s.shelves ≤ s.storeCap :=
  by eprice []

theorem pages_cap : s.tour.pages ≤ s.tour.cap := by
  change s.m.v 241.44 ≤ s.m.v 241.46
  eprice []

end

variable [BookTheory]

theorem allowed [PlaneTheory] {u} (a : s.Allowed u f) :
    family s 0 () (s.m.v 241.42) (u 2 / s.ξ (u 3)) f := by
  unfold Allowed at a
  dsimp only at a
  obtain ⟨m,n,loc,i,ii,pi,ax,e,soft,hard⟩ := a
  refine ⟨m,i,n,?_, ii,pi, ax.trans charge₂.symm, ?_⟩
  · by_cases z : f.2 = 0
    · rw [soft z]; exact close_empty
    have cm := n.trans (show _ ≤ s.storeCap by eprice [])
    have ne : (col s m).2 ≠ 0 := ax ▸ z
    have ξ : Low 0 (s.ξ (u 3)) :=
      (h.stage.frame.plane.bounds.ξ_unit _).exactPrice.low
    intro w hw
    have d := hb.near cm loc ne w hw
    unfold feeAt diff
    by_cases t : s.book.team w.2 = .tanner
    · rw [tax_tan t, one_mul]
      payby (fee s) -d - ((hard z).2 (fun p => notTan h hb cm loc ne p hw t)) / ξ
      kring +merge [ξ.ne_zero]
    rw [tax_other t]
    payby (fee s) -(Price.mon (s.ny 6))*d - Price.mon (s.ny 6)*(hard z).1/ξ
    kring +merge [ξ.ne_zero]
  · rwa [charge, Prod.fst_add, ← sub_sub]

theorem loft [PlaneTheory] (nr : r < 0) :
    ∃ δ, s.Loft δ (family s 0) (family s r) := by
  have pos : 0 < s.ny 1 := by fee s
  let δ := min 1 (-r / s.ny 1)
  have rδ : r ≤ s.ny (-δ) := by
    rw [show s.ny (-δ) = -(δ*s.ny 1) by unfold Params.ny Params.fy; ring, ← neg_le_neg_iff, neg_neg]
    exact (le_div_iff₀ pos).mp (min_le_right ..)
  have pages := (pages_cap (s := s)).trans (cap_shelves.trans shelves_store)
  refine ⟨δ,lt_min zero_lt_one (div_pos (neg_pos.mpr nr) pos), min_le_left ..,
    closed le_rfl, allowed h hb, ?_, ?_⟩
  · rintro y f ⟨m,i,n,c⟩ ne
    have ax := c.axial.trans charge₂
    rw [q_same ax]
    exact (hb.q_band (n.trans pages) (pocket hb c.close) (ax ▸ ne)).1
  · rintro y f ⟨m,i,n,c⟩ y' hy
    have cm := n.trans pages
    by_cases z : f.2 = 0
    · obtain ⟨b,ib,pb,e⟩ := clear h hb c.close cm c.int c.price (c.axial ▸ z)
      refine ⟨0,b,by simp,close_empty,ib,pb,by rw [charge_empty,z],?_⟩
      rw [charge_empty]
      exact c.error.sub_trans (e.mono (by fee s))
    refine ⟨m,i,n,{ c with close := c.close.move nr.le (fun w hw => ?_) }⟩
    specialize hy z
    unfold reach at hy
    split at hy
    · rename_i p
      have ax := c.axial.trans charge₂
      rw [q_same ax] at p
      rw [tax_other (notTan h hb cm (pocket hb c.close) (ax ▸ z) p hw)]
      exact ((Price.mon _).mul hy).mono (nr.le.trans (by fee s))
    · exact ((tax_price ..).mul hy).mono (by rwa [zero_add])

variable [PlaneTheory]

omit hb [BookTheory] in
theorem soft_grid {j k : K} (ii : IntK i) (pi : Price (toll s) i)
    (ij : IntK j) (ik : IntK k) (pk : Price (span s) k) (py : Price (span s) y)
    (z : f.2 = 0) (e : Price (s.fy 1000) (f.1 - i*s.fast))
    (d : Price (s.fy 0.2) (divisor s.toStage y f j k)) :
    j = 0 ∧ k = 0 ∧ Price (s.fy 1000) f.1 := by
  have hd := h.stage.frame.drift
  have pα : Price s.tour.unit s.frame.α := Price.mon _
  have pc : Price 0 s.c := h.stage.frame.plane.bounds.c.exactPrice.price
  have pf : Price (s.fy (-0.01)) f.1 := by
    payby (fee s) e + pi*h.stage.clk.fast_price
    rw [sub_add_cancel]
  have m : Price (s.fy 0.0004) (j + k*s.Φ + s.τ*(i*s.fast)) := by
    unfold span at py
    payby (fee s) d - hd.τ_price*e - 2*pc*pα*hd.ct_price*pf*py
    simp only [divisor, Label.ell, Label.q, Label.b, Frame.lab, z]
    kring [show s.frame.τ = s.τ from rfl]
  obtain ⟨a,b,c⟩ := grid h ii ij ik pi pk m
  exact ⟨b,c,by simpa [a] using e⟩

def freq (s : Junction) (x : Strip s) := charge s x.1 x.2.1

def HardHit (s : Junction) (y : K) (x : Strip s) : Prop :=
  ∃ w, Price 0 (feeAt s y w) ∧
    Hit s.toStage s.book (s.book.team w) y (freq s x) x.2.2.1 x.2.2.2

theorem classify {x} (a : Light s 0 y x) :
    Price (s.fy (-2)) (stamp s x 1) ∧
    ((stamp s x 1 = 0 ∧ Price (s.fy 1000) (stamp s x)) ∨ HardHit s y x) := by
  obtain ⟨m,i,j,k⟩ := x
  obtain ⟨_,⟨cm,ii,ij,ik⟩,py,pi,pk,c,d⟩ := a
  change m.card ≤ _ at cm
  have ii : IntK i := (mem_gridBoxZ_set_k.mp ii).1
  have ij : IntK j := (mem_gridBoxZ_set_k.mp ij).1
  have ik : IntK k := (mem_gridBoxZ_set_k.mp ik).1
  have py := offset.mp py
  have pi : Price (toll s) i := offset.mp pi
  have pk : Price (span s) k := offset.mp pk
  have c : Close s 0 y m := fare_iff.mp c
  have d : Price (s.fy 0.2) (divisor s.toStage y (charge s m i) j k) := offset.mp d
  constructor
  · change Price _ (charge s m i).2
    rw [charge₂]
    exact ((hb.laws h.stage).price_charge _).snd
  have sh := cm.trans cap_shelves
  by_cases z : (charge s m i).2 = 0
  · obtain ⟨b,ib,pb,e⟩ := clear h hb c (sh.trans shelves_store) ii pi z
    obtain ⟨rfl,rfl,p⟩ := soft_grid h ib pb ij ik pk py z e d
    left
    refine ⟨z,fun j => ?_⟩
    fin_cases j
    · exact p
    · change Price _ (charge s m i).2; rw [z]; exact .zero
    · exact .zero
    · exact .zero
  have nz : m ≠ 0 := by
    rintro rfl
    rw [charge_empty] at z; exact z rfl
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero nz
  have loc := pocket hb c
  right
  refine ⟨a.2,c a ha, ?_, z, ij, ik, pk, py, d.mono (by fee s)⟩
  exact ⟨m,sh,loc,(fun u hu => team h hb (loc _ hu _ ha)),
    i,ii,pi.mono (by fee s),rfl⟩

theorem current : Current s 0 (s.fy 99) := by
  constructor
  · intro y x a e
    rcases classify h hb a with ⟨_,⟨_,p⟩|⟨w,_,hit⟩⟩
    · exact p.mono (by fee s)
    exfalso
    rcases e with q|sl
    · exact hit.hard (zero_int (zax h hb) (q.high (by fee s)))
    · exact (h.wheel _).slope hit (sl.high (by fee s))
  · intro y x x' a a'
    obtain ⟨q,c⟩ := classify h hb a
    obtain ⟨q',c'⟩ := classify h hb a'
    unfold cross
    rcases c with ⟨z,p⟩|⟨w,f,j⟩
    · rw [z,zero_smul,zero_sub]; exact ((q'.smul p).mono (by fee s)).neg
    rcases c' with ⟨z,p⟩|⟨w',f',j'⟩
    · rw [z,zero_smul,sub_zero]; exact (q.smul p).mono (by fee s)
    rw [team h hb (nearest hb f f')] at j
    obtain ⟨a1,a2,a3⟩ := (h.wheel _).pair j j'
    intro k
    rw [Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    have aux {x y : K} (e : x = y) : Price (s.fy 99) (x-y) := by rw [e, sub_self]; exact .zero
    fin_cases k
    · exact a3.mono (by fee s)
    · exact aux (mul_comm ..)
    · exact aux a1
    · exact aux a2

end AtJ

/-! ## Common gaps -/

omit [Zoom] [Request] [Design] [Forecast] in
theorem theory [ArcTheory] [PlaneTheory] [GenericTheory] [IntegrationTheory]
    [TransferTheory] [FilterTheory] [BookTheory] : GapTheory where
  junction s h hb ready p hp t _ := by
    obtain ⟨r,nr,c⟩ := AtJ.robust hb (AtJ.current h hb)
    obtain ⟨δ,l⟩ := AtJ.loft h hb nr
    have sep := AtJ.separates h hp (AtJ.bounds h hb) nr.le c
    exact ⟨δ,_,_,l,AtJ.closed nr.le,sep.marks ready hp (AtJ.closed nr.le) t⟩
  emission _ v ready _ hp t _ input := by
    obtain ⟨g,c,cl,sep⟩ := AtEmission.enter v hp input
    exact ⟨g,c,cl,sep.marks ready hp cl t⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Ray.Gap.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gap
