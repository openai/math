module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop.Playback
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTropic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMerge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineEngineAD
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Looking at a secant

Reflecting synthesis; estimating the derivative of the moment
sampler. We can look at a secant with extremely small parameter.
Here we set that up and control the secant of the positions;
near the pole we pay attention to the *relative* estimate
against the scaling change.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.ZRead KArith
open ZoomCalc MomentVec

variable [Request] [Design] [Block] [Loom]

/-! ## Choosing the parameter -/

abbrev loss := (-2 * (c 63 : ℝ))

variable [Loft] [Vapor] [Through]

abbrev tangentMoment (v : Sh) :=
  difZ (fun x : Sh => x.calm.moment) Loft.o v

/-- Data for one sufficiently short secant. -/
structure Cursor (v : Sh) where
  t : K
  T : ℝ
  y : Sh
  val : ExactPrice T t
  short : Price (20*Jj) t
  endpt : y = (Loft.o + t • v).calm
  r : ℝ
  ext : Bool
  ledger : Sh.Ledger ext r y
  ticket : Sh.Ticketed r (-c 63) v
  mass_ok : Price loss (t⁻¹ • (y.σ - Loft.o.σ))
  gap_ok : Price loss (t⁻¹ • (y.gap - Loft.o.gap))
  fine : Price Jj (t⁻¹ • (y.ρ - Loft.o.ρ) - v.dotρ)
  close : Price Jj (t⁻¹ • (y.moment - Loft.o.moment) - tangentMoment v)

variable [HullLaw] [LoftLaws] [RawAD]

section

variable [ArcTheory] {ext : Bool} {r : ℝ} {v : Sh} (hr : r ∈ acres)
  (fit : Sh.Fits ext r v) (pv : Price (-c 63) v)
include hr fit pv

omit [ArcTheory] in
theorem calm_near {t : K} (p : Price Jj t) :
    Sh.Near ext r (Loft.o + t • v).calm :=
  RawAD.calm ⟨hr, (Loft.fits hr).add (fit.smul hr t) hr, by
    rw [add_sub_cancel_left]; exact (p.smul pv).mono (by price [])⟩

theorem has_tangent_moment :
    HasDifZ (fun x : Sh => x.calm.moment) Loft.o v (tangentMoment v) := by
  let w := mon Jj • v
  let y (t : K) := (Loft.o + t • w).calm
  have a : Arc y := by
    obtain ⟨a,b,c',d,_,e⟩ := Sh.arc_iff.mp (Arc.gline Loft.o w)
    exact Sh.arc_iff.mpr ⟨a,b,c',d,Arc.const _,e⟩
  have n {t} (h : t ∈ delta) : Sh.Near ext r (y t) := by
    unfold y w
    rw [smul_smul]
    exact calm_near hr fit pv (by zprice [(mem_delta.mp h).price])
  have b : Engine.ArcBall (Wallet.cash MomentVec) (-c 43) (fun t => (y t).moment) :=
    ⟨(RawAD.travel a (ext := ext) (r := r) (fun _ => n)).moment,
     fun _ h => Wallet.cash_iff.mpr (RawAD.ledger (n h)).moment_price⟩
  have d : HasDifZ (fun x : Sh => x.calm.moment) Loft.o w _ :=
    hasDifZ_line_iff.mp (b.hasDifZ zero_mem_delta)
  have u := d.dir_smul (mon Jj)⁻¹
  rw [show (mon Jj)⁻¹ • w = v from inv_smul_smul₀ (mon_pos _).ne' _] at u
  exact hasDifZ_of_exists ⟨_, u⟩

theorem cursor [VaporAD] : Nonempty (Cursor v) := by
  have B := RawAD.ticket hr fit pv
  obtain ⟨a, ma⟩ := B.mass Jj
  obtain ⟨b, ga⟩ := B.gap Jj
  obtain ⟨d, de⟩ := B.ρ Jj
  obtain ⟨e, mo⟩ := has_tangent_moment hr fit pv Jj
  let T := max (20*Jj) (max (max a b) (max d e))
  let t := mon T
  let y := (Loft.o + t • v).calm
  have val : ExactPrice T t := .mon T
  have nz := val.ne_zero
  have short := val.price.mono (le_max_left ..)
  have eq : Loft.o.calm = Loft.o := by rw [Sh.calm, ← LoftLaws.f]
  refine ⟨⟨t, T, y, val, short, rfl, r, ext,
    RawAD.ledger (calm_near hr fit pv (short.mono (by price []))), B, ?_, ?_,
    de t (val.price.mono (by unfold T; simp)) nz, ?_⟩⟩
  · rw [← sub_add_cancel (t⁻¹ • _) v.dotMass]
    exact ((ma t (val.price.mono (by unfold T; simp)) nz).mono (by price [])).add
      (B.tangent.price.mono (by price []))
  · rw [← sub_add_cancel (t⁻¹ • _) v.dotGap]
    have g := ga t (val.price.mono (by unfold T; simp)) nz
    simp only [eq] at g
    exact Price.add (g.mono (by price []))
      ((VaporAD.variation LoftLaws.margins B.tangent).gap_bound.price.mono (by price []))
  · have g := mo t (val.price.mono (by unfold T; simp)) nz
    simp only [eq] at g
    exact g

end

variable [BaseLaw] [GridLaw] [SiteTheory] [GenericTheory] [IntegrationTheory]

-- Common assumptions on the estimates (internal).

set_option linter.unusedSectionVars false

theorem base_dial : Dial Loft.o.q := base_ledger.output.dial

theorem base_mid {j k : K} (hj : j ∈ copyZ.set) (hk : k ∈ intraZ.set) :
    Price (c 65) (Loft.o.q (cell j k) - midpoint j) := by
  have v := BaseLaw.position _ (GridLaw.cell_ne hj hk)
  rwa [GridLaw.copy_cell hj hk] at v

namespace Cursor

variable {v : Sh} (u : Cursor v)

theorem ne : u.t ≠ 0 := u.val.ne_zero

theorem calm : u.y.f = 0 := by rw [u.endpt]; rfl

theorem dial : Dial u.y.q := u.ledger.output.dial

def rate := (u.t⁻¹ * (u.y.Δ - Loft.o.Δ)) / Loft.o.Δ

def dg (i : Site) := u.t⁻¹ * (u.y.gap i - Loft.o.gap i)

def dq (i : Site) := u.t⁻¹ * (u.y.q i - Loft.o.q i)

theorem lifts_dg : Lifts u.dg :=
  LiftsOn.mul (.const _) (LiftsOn.sub u.ledger.output.gap_lifts lifts_gap)

theorem price_dg : Price loss u.dg := u.gap_ok

theorem q_change (i : Site) : u.y.q i - Loft.o.q i = u.t * u.dq i :=
  (mul_inv_cancel_left₀ u.ne _).symm

theorem rate_times (a b : K) :
    u.t⁻¹ * (u.y.Δ*b - Loft.o.Δ*a) =
      u.rate * (Loft.o.Δ*a) + u.y.Δ * (u.t⁻¹ * (b-a)) := by
  rw [rate, ← mul_assoc _ Loft.o.Δ, div_mul_cancel₀ _ base_ledger.Δ.ne_zero]
  ring

theorem period :
    u.rate*K.pi + u.y.Δ * integralZ siteZ u.dg = 0 := by
  have e := u.rate_times (integralZ siteZ Loft.o.gap) (integralZ siteZ u.y.gap)
  rw [gap_angle base_ledger, gap_angle u.ledger, sub_self, mul_zero] at e
  unfold dg; rw [integralZ_const_mul, integralZ_sub]
  exact e.symm

theorem motion (i : Site) :
    u.dq i = u.rate * Loft.o.q i + u.y.Δ * lead u.dg i := by
  have p : Loft.o.q i = Loft.o.Δ * lead Loft.o.gap i := base_ledger.output.position i
  have q : u.y.q i = u.y.Δ * lead u.y.gap i := u.ledger.output.position i
  rw [dq, p, q, u.rate_times]
  congr 2
  unfold lead
  rw [← integralZ_sub, ← integralZ_const_mul]
  apply integralZ_congr; intro k _; dsimp only
  split; rfl; simp

theorem price_rate : Price loss u.rate := by
  have p : Price (loss - Jj) (integralZ siteZ u.dg) :=
    price_siteZ u.lifts_dg u.price_dg
  have e := eq_neg_of_add_eq_zero_left u.period
  rw [(eq_div_iff K.pi_ne_zero).mpr e]
  zprice [u.ledger.Δ, p]

theorem price_dq (i : Site) : Price loss (u.dq i) := by
  obtain ⟨p, b⟩ := base_dial.range i
  have q : Price 0 (Loft.o.q i) :=
    (show Price 0 K.pi by zprice []).of_abs_le
      ((abs_of_nonneg p).trans_le (b.le.trans (le_abs_self _)))
  have g : Price (loss - Jj) (lead u.dg i) := by
    apply price_siteZ ((lead_patch i).ite (LiftsOn.mono u.lifts_dg (Set.subset_univ _)) (.const _))
    intro k; split; exact u.price_dg k; exact .zero
  rw [u.motion]; zprice [u.price_rate, q, u.ledger.Δ, g]

theorem shift (i : Site) : Price (19*Jj) (u.y.q i - Loft.o.q i) := by
  rw [u.q_change]; zprice [u.short, u.price_dq i]

theorem local_dq {j k : K} (hj : j ∈ copyZ.set) (hk : k ∈ intraZ.set) :
    Price (loss + c 65) (u.dq (cell j k) - u.dq (cell j 0)) := by
  rw [u.motion, u.motion, add_sub_add_comm, ← mul_sub, ← mul_sub,
    lead_split u.lifts_dg hj hk, lead_split u.lifts_dg hj zero_intraZ,
    add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  have q := (base_mid hj hk).sub_trans (base_mid hj zero_intraZ).sub_symm
  zprice [u.price_rate, q, u.ledger.Δ,
    price_part u.lifts_dg u.price_dg hj (mem_intraZ.mp hk).1,
    price_part u.lifts_dg u.price_dg hj IntK.zero]

end Cursor

/-! ## Pole side -/

abbrev depth := (2 * (c 64 : ℝ))

def Guard (v : Sh) : Prop :=
  ∀ i : Site, i = 0 ∨ Rim (copy i) → v.X i = 0 ∧ v.lam i = 0

theorem mid_rim {j} (hj : j ∈ copyZ.set)
    (w : Price depth (K.sin (midpoint j))) : Rim j := by
  by_contra n
  have b := mid_outer hj n
  change Low _ _ at b
  zprice [b, w]

theorem base_rim (i : Site) (w : Price depth (K.sin (Loft.o.q i))) :
    i = 0 ∨ Rim (copy i) := by
  by_cases n : i = 0
  · exact Or.inl n
  · refine Or.inr (mid_rim (GridLaw.copy_mem n) ?_)
    rw [← sub_add_cancel (K.sin _) (K.sin (Loft.o.q i))]
    exact Price.add ((BaseLaw.position _ n).sin_sub.sub_symm.mono (by price [])) w

theorem base_neighbor {i l : Site} (w : Price depth (K.sin (Loft.o.q i)))
    (n : i.steps l ≤ Vapor.radius) :
    Price depth (K.sin (Loft.o.q l)) := by
  have v := (Price.mon _).of_abs_le
    ((abs_of_nonneg (i.steps_nonneg l)).trans_le (n.trans (le_abs_self _)))
  have b := base_dial.sin l i
  rw [Site.steps_comm] at b
  rw [← sub_add_cancel (Loft.o.q l) (Loft.o.q i)]
  refine Price.sin_add (Price.of_abs_le ?_ (b.2.trans (le_abs_self _))) w
  zprice [v, Loom.N_price]

variable [VaporLaw]

namespace Cursor
variable {v : Sh} (u : Cursor v)

theorem quiet (g : Guard v) {i} (h : i = 0 ∨ Rim (copy i)) :
    u.y.σ i = Loft.o.σ i ∧ u.y.ρ i = Loft.o.ρ i := by
  obtain ⟨a,b⟩ := g i h
  have x : u.y.X i = Loft.o.X i := by
    rw [u.endpt]
    change Loft.o.X i + u.t • v.X i = _
    rw [a, smul_zero, add_zero]
  have y : u.y.lam i = Loft.o.lam i := by
    rw [u.endpt]
    change Loft.o.lam i + u.t • v.lam i = _
    rw [b, smul_zero, add_zero]
  unfold Sh.σ Sh.ρ
  rw [x, y]; exact ⟨rfl,rfl⟩

theorem still (g : Guard v) {i} (w : Price depth (K.sin (Loft.o.q i))) :
    Price (0.04 * Jj) (u.dg i) := by
  have p := u.val.price.smul u.mass_ok
  rw [smul_inv_smul₀ u.ne] at p
  have h := (VaporLaw.locality (i := i) u.ledger.input.weights base_ledger.input.weights p
    fun k n => (u.quiet g (base_rim k (base_neighbor w n))).1).1
  unfold dg Sh.gap
  rw [u.calm, LoftLaws.f]
  zprice [u.val, h]

theorem still_side (g : Guard v) (P : Site → Prop) [DecidablePred P]
    (l : Angle.Patch Set.univ P) {a : ℝ}
    (w : ∀ i, P i → Price depth (K.sin (Loft.o.q i)))
    (h : Price (a-Jj) (∫ᶻ i, (if P i then Loft.o.gap i else 0) ∂siteZ)) :
    Price (a + 0.04*Jj) (u.y.Δ * (∫ᶻ i, (if P i then u.dg i else 0) ∂siteZ)) := by
  refine (u.ledger.Δ.price.mul (price_integralZ_weight
    (l.ite (LiftsOn.mono lifts_gap (Set.subset_univ _)) (.const _))
    (fun i _ => ?_) h
    (l.ite (LiftsOn.mono u.lifts_dg (Set.subset_univ _)) (.const _)) (q := 0.04*Jj)
    (fun i _ => ?_))).mono (by price [])
  · split
    · exact le_trans (by karith) (base_ledger.output.gap_bound i).1
    · exact le_rfl
  · split
    next p =>
      exact ⟨u.dg i / Loft.o.gap i, by zprice [u.still g (w i p), base_ledger.gap i],
        (mul_div_cancel₀ _ (base_ledger.gap i).ne_zero).symm⟩
    exact ⟨0, .zero, (smul_zero _).symm⟩

theorem still_left (g : Guard v) (i : Site) {a} (d : depth ≤ a) (v' : Price a (Loft.o.q i)) :
    Price (a + 0.04*Jj) (u.dq i - u.rate * Loft.o.q i) := by
  have p : Loft.o.q i = Loft.o.Δ * lead Loft.o.gap i := base_ledger.output.position i
  rw [u.motion, add_sub_cancel_left]
  refine u.still_side g _ (lead_patch i)
    (fun j n => (Price.of_abs_le (v'.mono d) ((abs_of_nonneg (base_dial.range j).1).trans_le
      ((base_dial.inc n).le.trans (le_abs_self _)))).sin_of) ?_
  rw [p] at v'
  change Price _ (lead _ _)
  zprice [v', base_ledger.Δ]

theorem right_side (f : Site → K) (i : Site) :
    (∫ᶻ j, (if ¬ j < i then f j else 0) ∂siteZ) = integralZ siteZ f - lead f i := by
  unfold lead; rw [← integralZ_sub]
  apply integralZ_congr; intro j _; dsimp only
  rw [ite_not]; split <;> karith

theorem still_right (g : Guard v) (i : Site) {a} (d : depth ≤ a)
    (v' : Price a (K.pi-Loft.o.q i)) :
    Price (a + 0.04*Jj) (u.dq i + u.rate * (K.pi-Loft.o.q i)) := by
  rw [u.motion, mul_sub]
  have e : u.rate * K.pi = -(u.y.Δ * integralZ siteZ u.dg) :=
    eq_neg_of_add_eq_zero_left u.period
  rw [e, add_comm (u.rate * _), ← add_sub_assoc, add_sub_right_comm, add_sub_cancel_right,
    ← sub_eq_add_neg, ← mul_sub, ← neg_sub (integralZ _ _), mul_neg, ← right_side]
  refine (u.still_side g _ (lead_patch i).not (fun j n => ?_) ?_).neg
  · rw [← K.sin_pi_sub]
    have b := base_dial.inc.monotone (le_of_not_gt n)
    exact (Price.of_abs_le (v'.mono d)
      ((abs_of_nonneg (sub_nonneg.mpr (base_dial.range j).2.le)).trans_le
        ((sub_le_sub_left b _).trans (le_abs_self _)))).sin_of
  · have p : Loft.o.q i = Loft.o.Δ * lead Loft.o.gap i := base_ledger.output.position i
    rw [p, ← gap_angle base_ledger, ← mul_sub] at v'
    rw [right_side]
    zprice [v', base_ledger.Δ]

theorem sine_remainder {a} {x : K} (h : Price a x) :
    Price (a+a+a) (x - K.sin x) := by
  have v : Price (a+a+a) (|x|^3 / 6) := by zprice [h]
  exact v.of_abs_le ((K.abs_sub_sin_le x).trans (le_abs_self _))

theorem pitch_correction {a} {x : K} (h : Price a x) :
    Price (a+a+a) (x - K.cos x * K.sin x) := by
  have v := sine_remainder (show Price a (2*x) by zprice [h])
  rw [K.sin_two_mul, mul_right_comm 2, mul_assoc, ← mul_sub] at v
  zprice [v]

/-- Close to either pole, the position movement tracks the scaling. -/
theorem pole_motion (g : Guard v) (i : Site) {a} (d : depth ≤ a)
    (w : Price a (K.sin (Loft.o.q i))) :
    Price (a + c 64)
      (u.dq i - u.rate * (K.cos (Loft.o.q i) * K.sin (Loft.o.q i))) := by
  obtain ⟨p, b⟩ := base_dial.range i
  rcases le_total (Loft.o.q i) (K.pi/2) with l|l
  · have h := w.of_sin ((abs_of_nonneg p).trans_le l)
    rw [← sub_add_sub_cancel _ (u.rate * Loft.o.q i), ← mul_sub]
    zprice [u.still_left g i d h, u.price_rate, pitch_correction h, d]
  rw [← K.sin_pi_sub] at w
  have h := w.of_sin ((abs_of_nonneg (sub_nonneg.mpr b.le)).trans_le (by karith [l]))
  have c' := pitch_correction h
  rw [K.cos_pi_sub, K.sin_pi_sub, neg_mul, sub_neg_eq_add] at c'
  rw [← add_sub_cancel_right (u.dq _) (u.rate * (K.pi - Loft.o.q i)), sub_sub, ← mul_add]
  zprice [u.still_right g i d h, u.price_rate, c', d]

end Cursor

/-! ## Weight changes -/

variable {k : K}

/-- We write a mode as a cosine. -/
def freq (k : K) := if k < 0 then 2 * -k else 2 * k

def arg (k x : K) := freq k * x - if k < 0 then K.pi/2 else 0

theorem Mode.wave (h : Mode k) (x : K) : weight k x = K.cos (arg k x) := by
  rw [h.form, arg, freq]
  split
  · rw [K.cos_sub_pi_div_two]
  · rw [sub_zero]

theorem Mode.freq_price (h : Mode k) : Price (-3) (freq k) := by
  unfold freq; split <;> zprice [h.cost]

def slope (k x : K) :=
  if k = spike then (K.sin x)⁻¹ * (K.sin x)⁻¹ else -K.sin (arg k x) * freq k

def Solid (k x : K) : Prop := k = spike → Low depth (K.sin x)

theorem Solid.rate {x} (s : Solid k x) (h : Allowed k) :
    Price (-depth) (weight k x) ∧ Price (-(depth+depth)) (slope k x) := by
  unfold slope
  split
  · next e =>
      rw [e, spike_weight]
      constructor <;> zprice [s e]
  · next e =>
      have m : Mode k := ⟨h, e⟩
      constructor <;> zprice [m.price x, m.freq_price]

theorem spike_sub (x y : K) (nx : K.sin x ≠ 0) (ny : K.sin y ≠ 0) :
    weight spike x - weight spike y = K.sin (x-y) / (K.sin x * K.sin y) := by
  rw [spike_weight, spike_weight, div_sub_div _ _ nx ny, K.sin_sub]
  congr 1; ring

theorem mul_change (a b c d : K) :
    a*b-c*d = (a-c)*b + c*(b-d) := by ring

theorem Solid.smooth {x y} (s : Solid k y) (h : Allowed k)
    (v : Price (c 65) (x-y)) :
    Price (20*depth) (weight k x - weight k y) ∧
    Price (20*depth) (slope k x - slope k y) := by
  by_cases e : k = spike
  · subst k
    have sy := s rfl
    have sx : Low depth (K.sin x) := by zprice [sy, v.sin_sub]
    constructor
    · rw [spike_sub _ _ sx.ne_zero sy.ne_zero]; zprice [v.sin_of, sx, sy]
    · simp only [slope, ite_true]
      rw [mul_change, inv_sub_inv sx.ne_zero sy.ne_zero]
      zprice [sx, sy, v.sin_sub.sub_symm]
  · have m : Mode k := ⟨h,e⟩
    refine ⟨(m.lip v).mono (by price []), ?_⟩
    have p : Price (-3 + c 65) (arg k x - arg k y) := by
      unfold arg; rw [sub_sub_sub_cancel_right, ← mul_sub]; zprice [m.freq_price, v]
    rw [slope, ite_eq_right e, slope, ite_eq_right e, ← sub_mul, neg_sub_neg]
    zprice [m.freq_price, p.sin_sub.sub_symm]

theorem cos_remainder {p} (hp : 0 ≤ p) {x y : K} (v : Price p (x-y)) :
    Price (p+p) (K.cos x - K.cos y - -K.sin y * (x-y)) := by
  have s := Cursor.sine_remainder v
  have b : Price (p+p) (1-K.cos (x-y)) :=
    (show Price (p+p) ((x-y)^2 / 2) by zprice [v]).of_abs_le
      ((K.abs_one_sub_cos_le _).trans (le_abs_self _))
  have eq : K.cos x = K.cos (x-y) * K.cos y - K.sin (x-y) * K.sin y := by
    rw [← K.cos_add, sub_add_cancel]
  rw [eq]
  suffices h : Price (p+p) (-(1-K.cos (x-y)) * K.cos y + ((x-y)-K.sin (x-y))*K.sin y) by
    convert h using 1; ring
  zprice [s, b, hp]

theorem weight_remainder {p} (hp : 10*Jj ≤ p) (h : Allowed k) {x y : K}
    (nx : Low Jj (K.sin x)) (ny : Low Jj (K.sin y))
    (v : Price p (x-y)) :
    Price (p + 5*Jj) (weight k x - weight k y - slope k y * (x-y)) := by
  rw [slope]
  split
  · next e =>
      rw [e, spike_sub _ _ nx.ne_zero ny.ne_zero,
        div_eq_mul_inv, mul_inv, mul_comm _ (x-y), mul_change,
        ← sub_mul, inv_sub_inv nx.ne_zero ny.ne_zero]
      zprice [v, hp, nx, ny, (Cursor.sine_remainder v).sub_symm, v.sin_sub.sub_symm]
  · have m : Mode k := ⟨h, ‹_›⟩
    have eq : arg k x - arg k y = freq k * (x-y) := by unfold arg; ring
    rw [m.wave, m.wave, mul_assoc, ← eq]
    exact (cos_remainder (p := -3+p) (by price [hp])
      (by rw [eq]; exact m.freq_price.mul v)).mono (by price [hp])

theorem dial_low {q} (d : Dial q) {i} (n : i ≠ 0) :
    Low Jj (K.sin (q i)) := by
  refine Low.of_abs_le ?_ ((abs_of_pos ?_).trans_le (dial_sin d i))
  · zprice [Site.low_steps n, Loom.N_price]
  · exact div_pos (div_pos (Site.steps_pos n) Loom.N_pos) (by karith)

namespace Cursor

variable {v : Sh} (u : Cursor v)

def dw (k : K) (i : Site) :=
  u.t⁻¹ * (weight k (u.y.q i) - weight k (Loft.o.q i)) +
    u.rate * weight k (Loft.o.q i)

/-- The weight change includes a multiple of the base weight; here is
its approximation by the formal derivative. -/
theorem dw_linear (h : Allowed k) {i} (n : i ≠ 0) :
    Price Jj (u.dw k i -
      (slope k (Loft.o.q i) * u.dq i + u.rate * weight k (Loft.o.q i))) := by
  rw [dw, add_sub_add_right_eq_sub, dq, mul_left_comm (slope ..), ← mul_sub]
  have hp : 20*Jj ≤ u.T := by zprice [u.val, u.short]
  have b := weight_remainder (p := u.T + loss) (by price [hp]) h (dial_low u.dial n)
    (dial_low base_dial n)
    (by rw [u.q_change]; exact u.val.price.mul (u.price_dq _))
  zprice [b, u.val]

theorem dw_pole (g : Guard v) {i} (n : i ≠ 0)
    (w : Price depth (K.sin (Loft.o.q i))) :
    Price (c 64) (u.dw spike i * K.sin (Loft.o.q i)) := by
  obtain ⟨a, val⟩ := exists_exact (dial_ne base_dial n)
  have p := u.pole_motion g i (by zprice [val, w]) val.price
  have h := (u.dw_linear spike_allowed n).mul w
  rw [sub_mul, slope, ite_eq_left rfl, spike_weight] at h
  let s := K.sin (Loft.o.q i)
  let x := K.cos (Loft.o.q i)
  have eq : (s⁻¹*s⁻¹*u.dq i + u.rate * (-x/s)) * s =
      (u.dq i - u.rate * (x*s))/s := by
    have : s ≠ 0 := val.ne_zero
    field_simp; ring
  rw [eq] at h
  unfold x s at h
  rw [← sub_add_cancel (u.dw spike i * _) ((u.dq i - u.rate*(K.cos (Loft.o.q i)*s))/s)]
  unfold s; zprice [h, p, val]

def dwMid (k j : K) :=
  slope k (midpoint j) * u.dq (cell j 0) + u.rate * weight k (midpoint j)

variable {j l : K}

theorem dwMid_price (h : Allowed k) (s : Solid k (midpoint j)) :
    Price (-4 * depth) (u.dwMid k j) := by
  obtain ⟨p, q⟩ := s.rate h
  unfold dwMid
  zprice [p, q, u.price_dq (cell j 0), u.price_rate]

theorem dw_copy (h : Allowed k) (s : Solid k (midpoint j))
    (hj : j ∈ copyZ.set) (hl : l ∈ intraZ.set) :
    Price depth (u.dw k (cell j l) - u.dwMid k j) := by
  refine ((u.dw_linear h (GridLaw.cell_ne hj hl)).mono (by price [])).sub_trans ?_
  rw [dwMid, add_sub_add_comm, ← mul_sub u.rate, mul_change]
  obtain ⟨p, q⟩ := s.smooth h (base_mid hj hl)
  zprice [p, q, (s.rate h).2, u.price_dq (cell j l), u.price_rate, u.local_dq hj hl]

end Cursor

/-! ## Harmonic estimate in a copy -/

def rod (k : K) := min (|k-0|+1) (|k-(2*half-1)|+1)

theorem rod_pos (k) : 0 < rod k :=
  lt_min (by positivity) (by positivity)

theorem rod_harmonic : Price 0 (∫ᶻ k, (rod k)⁻¹ ∂intraZ) := by
  have hh := price_gridBoxZ_harmonic_weight .zero (intra_int.sub .one)
    (mem_intraZ.mp zero_intraZ).2.2
  exact price_inv_min_integralZ (by zread) (by zread)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (hh 0) (hh _)

theorem rod_bound {j} (hj : j ∈ copyZ.set) (hk : k ∈ intraZ.set) :
    rod k ≤ 2*half ∧ rod k ≤ (cell j k).steps 0 := by
  obtain ⟨_, a, b⟩ := mem_intraZ.mp hk
  obtain ⟨_, p, q⟩ := mem_copyZ.mp hj
  rw [rod, sub_zero, abs_of_nonneg a, abs_of_nonpos (sub_nonpos.mpr b),
    Site.steps_zero, GridLaw.cell_val hj hk]
  refine ⟨min_le_of_left_le (by karith [b]), le_min (min_le_of_left_le ?_)
    (min_le_of_right_le ?_)⟩
  · karith [mul_nonneg intra_pos.le p]
  · have u := mul_le_mul_of_nonneg_left q intra_pos.le
    rw [mul_sub, half_mul, mul_one] at u
    karith [u]

theorem rod_apply {p x j} (hj : j ∈ copyZ.set) (hk : k ∈ intraZ.set)
    (h : Price p (K.sin (Loft.o.q (cell j k)) * x)) :
    Price (-Jj + c 65 + p) (rod k * (K.sin (midpoint j) * x)) := by
  obtain ⟨b, l⟩ := rod_bound hj hk
  have v := (show Price (-Jj + c 65) (2*half) by zprice [half_exact]).of_abs_le
    ((abs_of_pos (rod_pos _)).trans_le (b.trans (le_abs_self _)))
  have d := dial_sin base_dial (cell j k)
  have w : Price (-Jj+p) (rod k*x) := by
    rw [div_le_iff₀ (by karith), div_le_iff₀ Loom.N_pos] at d
    refine (show Price (-Jj+p) (K.sin (Loft.o.q (cell j k))*20*Loom.N*x) by
      rw [mul_right_comm _ Loom.N, mul_right_comm _ 20]
      zprice [h, Loom.N_price]).of_abs_le ?_
    simp only [abs_mul, abs_of_pos (rod_pos k), abs_of_pos Loom.N_pos,
      abs_of_pos (show (0:K)<20 by karith)]
    exact mul_le_mul_of_nonneg_right (l.trans d) (abs_nonneg _)
  rw [← sub_add_cancel (K.sin (midpoint j)) (K.sin (Loft.o.q (cell j k))),
    add_mul, mul_add, mul_left_comm (rod k) (_ - _)]
  zprice [v, w, h, (base_mid hj hk).sin_sub.sub_symm]

variable {j : K}

theorem copy_scalar (a : K) (f : Site → K) :
    copyMean j (fun i => a * f i) = a * copyMean j f := by
  unfold copyMean; rw [integralZ_const_mul, mul_div_assoc]

theorem copy_sub (f g : Site → K) :
    copyMean j (fun i => f i - g i) = copyMean j f - copyMean j g := by
  unfold copyMean; rw [integralZ_sub, sub_div]

theorem copy_price {p} {f : Site → K} (hj : j ∈ copyZ.set) (l : Lifts f)
    (h : ∀ k ∈ intraZ.set, Price p (f (cell j k))) : Price p (copyMean j f) := by
  have b := price_integralZ_finite
    (show Price (-Jj+c 65) intraZ.mass by rw [intraZ_mass]; zprice [half_exact])
    (lifts_inner l hj) h
  unfold copyMean; zprice [b, half_exact]

theorem copy_harmonic {p} {f : Site → K} (hj : j ∈ copyZ.set) (l : Lifts f)
    (h : ∀ k ∈ intraZ.set, Price p (K.sin (Loft.o.q (cell j k)) * f (cell j k))) :
    Price p (K.sin (midpoint j) * copyMean j f) := by
  have b := price_integralZ_harmonic (by unfold rod; zread) (fun _ _ => rod_pos _)
    rod_harmonic (LiftsOn.mul (.const (K.sin (midpoint j))) (lifts_inner l hj))
    fun k hk => rod_apply hj hk (h k hk)
  rw [← copy_scalar, copyMean]
  zprice [b, half_exact]

/-! ## Packet and baseline estimates -/

variable [Script] [PlayedAD] [KBridgeTheory]

theorem base_waft : Loft.o.Waft :=
  PlayedAD.waft ⟨base_mem_acres, by
    rw [sub_self]
    exact ((Sh.wallet_iff base_mem_acres).mp .zero).1⟩

def bed (x : KS2) (i : Site) := nc (Loft.o.ρ i) x

theorem lifts_bed (x) : Lifts (bed x) :=
  (Signal.muted base_ledger.lifts).right x

theorem price_bed (x) (i : Site) : Price (-c 41) (bed x i) :=
  nc_price_basic (Signal.left base_ledger.lifts i) (base_ledger.density i) x

theorem bed_avg (x) (hj : j ∈ copyZ.set) :
    Price (0.004 * Jj) (copyMean j (bed x)) := by
  have h := BaseLaw.isotropic _ hj
  rw [GridLaw.unfold_axial (base_waft.copy hj)] at h
  exact h x

namespace Cursor
open scoped ZoomCalc.ZMerge
variable {v : Sh} (u : Cursor v)

def flash (i : Site) (x : KS2) := u.t⁻¹ * (u.y.ρ i x - Loft.o.ρ i x)

def glint (x : KS2) (i : Site) := nc (u.flash i) x

theorem signal_flash : Signal u.flash :=
  LiftsOn.mul (.const _) (LiftsOn.sub u.ledger.lifts base_ledger.lifts)

theorem lifts_glint (x) : Lifts (u.glint x) :=
  u.signal_flash.muted.right x

theorem price_glint (x) (i) : Price loss (u.glint x i) :=
  nc_price_basic (u.signal_flash.left i) (by
    rw [← sub_add_cancel (u.flash i) (v.dotρ i)]
    exact ((u.fine i).mono (by price [])).add ((u.ticket.density i).mono (by price []))) x

theorem glint_avg (x) (hj : j ∈ copyZ.set) :
    Price Jj (copyMean j (u.glint x) - intraAvgNC v.dotρ j x) := by
  rw [intraAvgNC, ← copy_sub]
  refine copy_price hj
    (LiftsOn.sub (u.lifts_glint x) ((Signal.muted u.ticket.lifts).right x))
    (fun l _ => GridLaw.price_nc (u.signal_flash.left _) (Signal.left u.ticket.lifts _)
      ⟨0, fun y => ?_⟩ x)
  rw [sub_zero]
  exact u.fine _ y

theorem glint_quiet (g : Guard v) {i} (h : Rim (copy i)) (x : KS2) :
    u.glint x i = 0 := by
  unfold glint nc flash; simp [ (u.quiet g (.inr h)).2]

def packet (k : K) (x : KS2) (i : Site) :=
  weight k (u.y.q i) * u.glint x i + u.dw k i * bed x i

theorem lifts_dw (h : Allowed k) : Lifts (u.dw k) :=
  LiftsOn.add (LiftsOn.mul (.const _)
    (LiftsOn.sub (lifts_weight_q h u.dial) (lifts_weight_q h base_dial)))
    (LiftsOn.mul (.const _) (lifts_weight_q h base_dial))

theorem lifts_packet (h : Allowed k) (x) : Lifts (u.packet k x) :=
  LiftsOn.add (LiftsOn.mul (lifts_weight_q h u.dial) (u.lifts_glint x))
    (LiftsOn.mul (u.lifts_dw h) (lifts_bed _))

theorem packet_first (h : Allowed k) (x : KS2) :
    Price (-depth) (u.packet k x 0) := by
  have p : Price 0 (weight k 0) := by
    by_cases n : k = spike
    · rw [n, spike_weight, K.sin_zero, div_zero]; exact .zero
    exact Mode.price ⟨h,n⟩ 0
  rw [packet, dw, u.dial.zero, base_dial.zero, sub_self, mul_zero, zero_add]
  zprice [p, u.price_rate, price_bed x 0, u.price_glint x 0]

theorem glint_split (x : KS2) (i : Site) :
    u.glint x i = u.t⁻¹ * (nc (u.y.ρ i) x - bed x i) := by
  unfold glint bed nc flash
  rw [integralZ_const_mul, integralZ_sub, ← mul_sub, sub_sub_sub_comm]

theorem sum_packet (k : K) (x : KS2) :
    integralZ siteZ (u.packet k x) / Loom.N =
      u.t⁻¹ * (u.y.moment k x - Loft.o.moment k x) + u.rate * Loft.o.moment k x := by
  unfold Sh.moment sample
  rw [← sub_div, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  zmerge siteZ
  intro i _
  rw [packet, dw, u.glint_split]
  change _ = u.t⁻¹ *
    (weight k (u.y.q i) * nc (u.y.ρ i) x - weight k (Loft.o.q i) * bed x i) +
    u.rate * (weight k (Loft.o.q i) * bed x i)
  ring

/-! ## Copywise estimate -/

theorem solid_packet (h : Allowed k) (hj : j ∈ copyZ.set) (s : Solid k (midpoint j))
    (x : KS2) :
    Price (c 61)
      (copyMean j (u.packet k x) - weight k (midpoint j) * intraAvgNC v.dotρ j x) := by
  let w := weight k (midpoint j)
  have e : Price (c 61) (copyMean j (u.packet k x) - w * copyMean j (u.glint x) -
      u.dwMid k j * copyMean j (bed x)) := by
    rw [← copy_scalar, ← copy_scalar, ← copy_sub, ← copy_sub]
    refine copy_price hj (LiftsOn.sub
      (LiftsOn.sub (u.lifts_packet h x) (LiftsOn.mul (.const w) (u.lifts_glint x)))
      (LiftsOn.mul (.const _) (lifts_bed x))) (fun l hl => ?_)
    rw [packet, add_sub_right_comm, add_sub_assoc, ← sub_mul, ← sub_mul]
    unfold w
    have q := (s.smooth h
      (((u.shift (cell j l)).mono (by price [])).sub_trans (base_mid hj hl))).1
    zprice [q, u.dw_copy h s hj hl, u.price_glint x (cell j l), price_bed x (cell j l)]
  unfold w at e
  rw [← sub_add_sub_cancel _ (weight k (midpoint j) * copyMean j (u.glint x)), ← mul_sub]
  apply Price.add
  · rw [← sub_add_cancel (copyMean _ _ - _) (u.dwMid k j * copyMean j (bed x))]
    exact e.add (by zprice [u.dwMid_price h s, bed_avg x hj])
  zprice [(s.rate h).1, u.glint_avg x hj]

theorem pole_packet (g : Guard v) (hj : j ∈ copyZ.set)
    (w : Price depth (K.sin (midpoint j))) (x : KS2) :
    Price (c 61) (K.sin (midpoint j) * copyMean j (u.packet spike x)) := by
  refine copy_harmonic hj (u.lifts_packet spike_allowed x) (fun l hl => ?_)
  have rim : Rim (copy (cell j l)) := by
    rw [GridLaw.copy_cell hj hl]; exact mid_rim hj w
  have wx : Price depth (K.sin (Loft.o.q (cell j l))) := by
    rw [← sub_add_cancel (K.sin _) (K.sin (midpoint j))]
    exact ((base_mid hj hl).sin_sub.mono (by price [])).add w
  rw [packet, u.glint_quiet g rim, mul_zero, zero_add, ← mul_assoc, mul_comm (K.sin _)]
  zprice [u.dw_pole g (GridLaw.cell_ne hj hl) wx, price_bed x (cell j l)]

variable {r : ℝ} {M : MomentVec} {Y : Chorus}
  (ok : OK r M) (B : Album r M Y)
  (good : ∀ j ∈ copyZ.set, Price (c 61) (intraAvgNC v.dotρ j - Y j))
include B good

theorem copy_reply (h : Allowed k) (guard : k = spike → Guard v)
    (x : KS2) (hj : j ∈ copyZ.set) :
    Price (c 61)
      (K.sin (midpoint j) * (copyMean j (u.packet k x) - weight k (midpoint j) * Y j x)) := by
  have v0 : Price 0 (K.sin (midpoint j) * weight k (midpoint j)) := by
    by_cases e : k = spike
    · rw [e, spike_weight, mul_div_cancel₀ _ (mid_ne hj)]
      zprice []
    zprice [Mode.price ⟨h,e⟩ (midpoint j)]
  by_cases s : Solid k (midpoint j)
  · rw [← sub_add_sub_cancel _ (weight k (midpoint j) * intraAvgNC v.dotρ j x),
      ← mul_sub, mul_add, ← mul_assoc]
    exact Price.add (((Price.sin _).mul (u.solid_packet h hj s x)).mono (by price []))
      ((v0.mul (good j hj x)).mono (by price []))
  unfold Solid at s
  obtain ⟨rfl, n⟩ := Classical.not_imp.mp s
  have w : Price depth (K.sin (midpoint j)) := by zprice [n]
  rw [B.rim hj (mid_rim hj w), Pi.zero_apply, mul_zero, sub_zero]
  exact u.pole_packet (guard rfl) hj w x

theorem reply (h : Allowed k) (guard : k = spike → Guard v) (x : KS2) :
    Price (c 61)
      (integralZ siteZ (u.packet k x) / Loom.N - midRead Y k x) := by
  let f := u.packet k x
  have l : LiftsOn (fun j => copyMean j f) copyZ.set := by
    change LiftsOn (fun j => pile f j / (2*half)) copyZ.set
    zread [lifts_pile (u.lifts_packet h x)]; exact intra_pos.ne'
  have ok' := harmonic_copy
    (l.sub ((lifts_mid_weight h).mul (B.lifts.at_x x)))
    (fun _ => u.copy_reply B good h guard x)
  have eq : integralZ siteZ f / Loom.N = f 0 / Loom.N +
      (∫ᶻ j, copyMean j f ∂copyZ) / Loom.R := by
    rw [GridLaw.site_sum (show Lifts f from u.lifts_packet h x), add_div]
    unfold copyMean
    simp only [div_eq_mul_inv, integralZ_mul_const, mul_assoc, ← mul_inv, ← half_mul]
  rw [eq, add_sub_assoc, midRead, ← sub_div, ← integralZ_sub]
  refine Price.add ?_ ok'
  unfold f
  zprice [u.packet_first h x, Loom.N_price]

include ok u

theorem hit_entry (guard : k = spike → Guard v) (x : KS2) :
    Price (2 * (c 60 : ℝ)) ((tangentMoment v - M) k x) := by
  have z := u.close k x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at z
  refine (z.sub_symm.mono (by price [])).sub_trans ?_
  by_cases h : Allowed k
  · have p := u.reply B good h guard x
    rw [u.sum_packet] at p
    refine Price.sub_trans ?_ ((B.moments h x).mono (by price []))
    rw [add_sub_right_comm] at p
    have d := u.price_rate.mul (BaseLaw.moment base_waft.moment k x)
    rw [← add_sub_cancel_right (_ - _) (u.rate*Loft.o.moment k x)]
    exact Price.sub (p.mono (by price [])) (d.mono (by price []))
  · rw [ok.supp k h, base_ledger.moments.supp k h, u.ledger.moments.supp k h]
    simp

end Cursor

/-! ## Assembling the law -/

set_option linter.unusedSectionVars true

theorem gather_law [VaporAD] [ArcTheory] : GatherLaw where
  gather {r M} _ ok p := by
    have B := playback ok p
    refine ⟨finalSong M,
      LiftsOn.mono B.lifts (fun _ h => ⟨h, trivial⟩), B.price, B.evenZ, B.axial, B.rim, ?_⟩
    intro r' ext v hr fit pv good
    obtain ⟨u⟩ := cursor hr fit pv
    constructor
    · intro k
      rw [trig]
      split
      · exact .zero
      · next n => exact fun x => u.hit_entry ok B good (fun e => (n e).elim) x
    · exact fun g k x => u.hit_entry ok B good (fun _ => g) x

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Motif.Workshop.gather_law

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Motif.Workshop
