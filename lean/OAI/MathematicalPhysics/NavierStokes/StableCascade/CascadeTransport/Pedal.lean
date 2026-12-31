module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketTravel.Cradle
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.Rising
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ParabolicEvolution.Decay
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Gauge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Raw.CoefficientOperator
import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.SequenceGrowth.GrowthTac
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Pedal: from motor to ride

Take the coefficients for one passenger's equation as **inputs**.
Here we raise this operator of real payloads to a game stage. The direct
raw prices suffice even for the tangent: thanks to the Taylor estimate
we can read it off *any* representatives.

This file prepares two uses of the real parabolic results.
If a motor has even one representative with good conditions (including
ellipticity and small spatial oscillation) at almost every scale, *all*
representatives retain slightly weakened conditions. This holds on an
adequate neighborhood of the motor. We collect estimates for such
shots, including their cost and variation through trimming.

* This lets us make a stage from the raw PDE map.
* In particular we can also reason with representatives with the
  exact coefficient formulas, and get good shot conditions for these.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.CascadeTransport

open Analysis.AsymptoticField RegularStages CapsuleExposure ParabolicEvolution Set
open scoped FastCol FastVector FastMatOrder

open scoped FastWire

variable [Scale] [p : Params]

/-- Surcharge exponent for derivative costs. This includes the cradle pitch:
important when varying the coefficients via ambient velocity. -/
abbrev surcharge := Expo.visc + 11 * (Expo.visc * p.S 981) + PacketTravel.pitchExp
abbrev premium := Real.exp surcharge

omit [Scale] p in
lemma span (l : Leg) : Span l.start l.stop := by
  cases l <;> constructor <;> norm_num [Leg.start, Leg.stop]

namespace Raw

abbrev blurWidth := scalePower (-surcharge)
abbrev reserve := PhysicalCascade.vpow (-0.25)
abbrev hush := PhysicalCascade.vpow (-0.5)

/-- Quantitative hypotheses serving the shot calculations. -/
structure Cleared (l : Leg) (i : ℕ) (w : Wire) : Prop where
  ok : Elliptic l.start l.stop w (blurWidth i)
  bound : ‖w‖ ≤ reserve i
  hush (t) : ‖Sm.swing (w.1 t)‖ ≤ hush i
  wide : 2 ≤ radius (lands l) i
  cut : radius (embarks l) i ≤ radius (lands l) i / 2 - 2
  slack : ∀ k ≤ grade, 4 * driftFactor k * Raw.hush i ≤ blurWidth i

/-- Stronger conditions, so `Cleared` survives small perturbations. -/
structure Brisk (l : Leg) (i : ℕ) (w : Wire) : Prop where
  cushion (t) : t ∈ Ico l.start l.stop → cushion i ^ 2 • 1 ≤ G w t
  bound : ‖w‖ ≤ PhysicalCascade.vpow (-0.255) i
  hush (t) : ‖Sm.swing (w.1 t)‖ ≤ PhysicalCascade.vpow (-0.505) i

end Raw

def Primed (l : Leg) (w : Motor) : Prop :=
  ∀ v, ‖v - w‖ ≤ Real.exp (-2 * Expo.visc) → ∀ v₀, Represents v₀ v →
    Ev i, Raw.Cleared l i (v₀ i)

namespace Raw

variable {l : Leg}

section
omit [Scale] p

lemma scalar_mono {a b : ℝ} (h : a ≤ b) :
    a • (1 : Mat3) ≤ b • (1 : Mat3) :=
  smul_le_smul_of_nonneg_right h KernelOperators.psd_one

lemma G_lower (w : Wire) (t) : -‖w‖ • 1 ≤ G w t := by
  have b : ‖G w t‖ ≤ ‖w‖ := (norm_G_le w t).trans (le_max_right ..)
  refine (scalar_mono (neg_le_neg b)).trans (KernelOperators.neg_norm_le_symm ?_)
  intro x y
  let f z := (2:ℝ)⁻¹ • (w.2 t z + transp (w.2 t) z)
  change inner ℝ (f x) y = inner ℝ x (f y)
  simp only [f, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    ← dot_eq_inner, dot_transp]
  rw [dot_comm x (transp _ _), dot_transp, dot_comm (w.2 t x), add_comm]

end

variable [HarmonicTransfer.FarApart]

lemma brisk_move (l) : Ev i, ∀ w, Brisk l i w → ∀ v, ‖v -
    w‖ ≤ PhysicalCascade.vpow (-1) i → Cleared l i v := by
  have d : Ev i, blurWidth i ^ 2 + PhysicalCascade.vpow (-1) i ≤ cushion i ^ 2 := by
    change Ev i, _ ≤
      (scalePower Expo.visc i * scalePower (Expo.visc * p.S 981) i ^ 10 *
        (scalePower Expo.visc i ^ (-2/3:ℝ) * scalePower (Expo.memOrd - 2 * 1e100) i))⁻¹ ^ 2
    growth
  have b : Ev i, PhysicalCascade.vpow (-1) i +
    PhysicalCascade.vpow (-0.255) i ≤ reserve i := by growth
  have o : Ev i, 2 * PhysicalCascade.vpow (-1) i +
    PhysicalCascade.vpow (-0.505) i ≤ hush i := by growth
  have rad : Ev i, radius (embarks l) i + 2 ≤ radius (lands l) i / 2 := by
    cases l <;> simp only [radius, Dock.power] <;> growth
  have s : Ev i, ∀ k ≤ grade, 4 * driftFactor k * hush i ≤ blurWidth i :=
    (finite_Iic grade).eventually_all.mpr fun _ _ => by growth
  filter_upwards [d, b, o, rad, s] with i hd hb ho hr slack
  intro w hw v hv
  refine ⟨⟨span l, scalePower_pos .., fun t ht => ?_⟩, (norm_le_norm_sub_add ..).trans
    ((add_le_add hv hw.bound).trans hb), fun t => ?_,
    ?_, le_sub_iff_add_le.mpr hr, slack⟩
  · rw [← sub_add_cancel (G v t) (G w t), ← G_sub]
    refine le_trans ?_ (add_le_add (G_lower ..) (hw.cushion t ht))
    rw [← add_smul, neg_add_eq_sub]
    exact scalar_mono (le_sub_iff_add_le.mpr ((add_le_add le_rfl hv).trans hd))
  · rw [← sub_add_cancel (v.1 t) (w.1 t), map_add Sm.swing]
    have e : ‖v.1 t - w.1 t‖ ≤ PhysicalCascade.vpow (-1) i :=
      ((v - w).1.norm_apply_le t).trans ((le_max_left ..).trans hv)
    exact (norm_add_le ..).trans ((add_le_add ((Sm.swing_norm _).trans
      (mul_le_mul_of_nonneg_left e zero_le_two)) (hw.hush t)).trans ho)
  · have r : 0 ≤ radius (embarks l) i := Real.rpow_nonneg (scalePower_pos ..).le _
    linarith only [r, hr]

end Raw

namespace Primed

variable {l : Leg} {w : Motor}

lemma move (h : Primed l w) {v} (hv : ‖v - w‖ ≤ Real.exp (-2 * Expo.visc)) : Primed l v := by
  intro u hu
  exact h u (um_trans hu hv)

lemma cleared (h : Primed l w) {w₀} (hw : Represents w₀ w) : Ev i, Raw.Cleared l i (w₀ i) :=
  h _ (by rw [sub_self, norm_zero]; positivity) _ hw

variable [HarmonicTransfer.FarApart]

lemma roomy (h : Primed l w) : Roomy l w := by
  intro w₀ hw
  have s : Ev i, scalePower (-0.35 * Expo.visc) i ^ 2 ≤ Raw.blurWidth i ^ 2 := by growth
  filter_upwards [h.cleared hw, s] with i e b
  exact ⟨⟨e.ok.span, scalePower_pos .., fun t ht => (Raw.scalar_mono b).trans (e.ok.lower t ht)⟩,
    fun s => (e.hush s).trans_eq (by unfold Raw.hush PhysicalCascade.vpow; rw [mul_comm])⟩

lemma of_brisk {w₀} (hw : Represents w₀ w) (hb : Ev i, Raw.Brisk l i (w₀ i)) : Primed l w := by
  intro v h v₀ hv
  have d : ‖v - w‖ < Real.exp (Expo.visc * -1) := h.trans_lt (by trop)
  filter_upwards [hb, Raw.brisk_move l, (hv.sub hw).eventually_lt d] with i b c hi using c _ b _ hi.le

end Primed

namespace Raw

abbrev Press (l : Leg) (i) := Wire × Parcel (embarks l) i

lemma packet {d i} (z : Parcel d i) : ParabolicEvolution.Sol z.toSm := z.divg_eq_zero

def pump (l i) (x : Press l i) := shoot l i x.1 x.2
def delta (l i) (x dx : Press l i) : Stream l i :=
  cut _ (tangent l.start l.stop x.1 x.2.toSm dx.1 dx.2.toSm)

/-! ## Pricing the raw response, including trimming -/

namespace Cleared
variable {l : Leg} {i} {w : Wire}
  (h : Cleared l i w) (z : Parcel (embarks l) i)
include h

lemma ready {k} (e : k ≤ grade) : Ready k l.start l.stop (blurWidth i) w :=
  h.ok.ready (h.slack k e) fun t _ =>
    (mass_mono (Sm.swing (w.1 t)) e).trans (h.hush t)

lemma solves : Solves l.start l.stop w z.toSm (flow l.start l.stop w z.toSm) :=
  h.ok.solve (packet z)

lemma base : Breeze.incl (pump l i (w, z)) =
    Trim.breeze h.wide (flow l.start l.stop w z.toSm) :=
  Trim.output _ (h.solves z).closed

lemma at_time (t) : shoot l i w z t =
    Trim.op h.wide (flow l.start l.stop w z.toSm t) :=
  Trim.cut_at _ (h.solves z).closed t

lemma dot (x) : Breeze.incl (delta l i (w, z) x) =
    Trim.breeze h.wide (tangent l.start l.stop w z.toSm x.1 x.2.toSm) :=
  Trim.output _ (h.ok.linearized (packet z) _ (packet x.2)).closed

lemma away (u) (hu : radius (lands l) i / 2 - 2 < ‖u‖) : z.toSm u = 0 :=
  z.vanishes (h.cut.trans_lt hu)

lemma start : shoot l i w z l.start = z.toSm := by
  rw [h.at_time, (h.solves z).start]
  exact Trim.identity h.wide (fun u hu => h.away z u (by linarith))

lemma vertical (p) : delta l i (w, z) (0, p) = pump l i (w, p) := by
  apply Breeze.incl.injective
  rw [h.dot, h.base, h.ok.vertical (packet z) (packet p)]

lemma linear : IsLinearMap ℝ (delta l i (w, z)) := by
  refine ⟨fun x y => ?_, fun r x => ?_⟩
  · apply Breeze.incl.injective
    simp only [h.dot, Prod.fst_add, Prod.snd_add, Sm.toSm_add,
      h.ok.tangent_add (packet z) _ _ (packet x.2) (packet y.2), map_add]
  · apply Breeze.incl.injective
    simp only [h.dot, Prod.smul_fst, Prod.smul_snd, Sm.toSm_smul,
      h.ok.tangent_smul (packet z) _ _ (packet x.2), map_smul]

lemma weight_le {k} (r : Ready k l.start l.stop (blurWidth i) w) :
    weight k (Breeze.incl (pump l i (w, z))) ≤ Trim.factor k * (2 * mass k z.toSm) := by
  rw [h.base]
  exact (Trim.price ..).trans (mul_le_mul_of_nonneg_left (r.bound (packet z))
    (Trim.factor_pos _).le)

lemma price : ‖pump l i (w, z)‖ ≤ Trim.factor grade * (2 * ‖z‖) :=
  h.weight_le z (h.ready le_rfl)

lemma low_price (t) :
    mass 0 (pump l i (w, z) t) ≤ Trim.factor 0 * (2 * mass 0 z.toSm) :=
  (weight_at 0 (Breeze.incl (pump l i (w, z))) t).trans (h.weight_le z (h.ready (Nat.zero_le _)))

lemma variation_weight {k} (r : Ready k l.start l.stop (blurWidth i) w) (x) :
    weight k (Breeze.incl (delta l i (w, z) x)) ≤ Trim.factor k *
      firstBill (bill k (blurWidth i) x.1) (mass k z.toSm) (mass k x.2.toSm) := by
  rw [h.dot]
  exact (Trim.price ..).trans (mul_le_mul_of_nonneg_left
    (r.variation (packet z) _ (packet x.2)) (Trim.factor_pos _).le)

lemma variation (x) :
    ‖delta l i (w, z) x‖ ≤ Trim.factor grade *
      firstBill (bill grade (blurWidth i) x.1) ‖z‖ ‖x.2‖ :=
  h.variation_weight z (h.ready le_rfl) x

lemma taylor (x) (g : Cleared l i (w + x.1))
    {k} (r : Ready k l.start l.stop (blurWidth i) w)
    (s : Ready k l.start l.stop (blurWidth i) (w + x.1)) :
    let b := bill k (blurWidth i) x.1
    weight k (Breeze.incl
      (pump l i (w + x.1, z + x.2) - pump l i (w, z) - delta l i (w, z) x)) ≤
      Trim.factor k * (6 * b * firstBill b (mass k z.toSm) (mass k x.2.toSm)) := by
  rw [map_sub, map_sub,
    h.dot, g.base, h.base, Sm.toSm_add, ← map_sub, ← map_sub]
  exact (Trim.price ..).trans (mul_le_mul_of_nonneg_left
    (r.taylor (packet z) s (packet x.2)) (Trim.factor_pos _).le)

def d (h : Cleared l i w) (z : Parcel (embarks l) i) (t) :=
  Trim.op h.wide (gen t w (flow l.start l.stop w z.toSm t))

lemma moves : Moves l.start l.stop (shoot l i w z) (h.d z) := by
  rw [funext (h.at_time z)]
  exact (h.solves z).motion.map (Trim.bounded _)

lemma speed {k} (hk : k ≤ 2) (t) :
    mass k (h.d z t) ≤ Trim.factor k * (200 * reserve i * (2 * ‖z‖)) :=
  (Trim.op_mass ..).trans (mul_le_mul_of_nonneg_left ((h.ready le_rfl).force (packet z) hk h.bound t)
    (Trim.factor_pos _).le)

lemma close :
    mass 2 (shoot l i w z l.stop - z.toSm) ≤ Trim.factor 2 * (200 * reserve i * (2 * ‖z‖)) := by
  rw [← h.start z]
  exact ((h.moves z).linear (span l).le (fun t _ => h.speed z le_rfl t)).trans
    (mul_le_of_le_one_right ((mass_nonneg ..).trans (h.speed z le_rfl 0)) (span l).length)

/- Changing wire but not the packet. Pay for the forcing at grade
zero directly (no derivative gain; no premium!). -/
lemma renew {v} (g : Cleared l i v) (t) :
    mass 0 (shoot l i w z t - shoot l i v z t) ≤ Trim.factor 0 * (1600 * ‖w - v‖ * ‖z‖) := by
  rw [h.at_time, g.at_time, ← map_sub]
  exact (Trim.op_mass ..).trans (mul_le_mul_of_nonneg_left
    ((weight_at 0 (flow l.start l.stop w z.toSm - flow l.start l.stop v z.toSm) t).trans
      ((h.ready (Nat.zero_le _)).renew (by decide) (g.ready le_rfl) (packet z)))
    (Trim.factor_pos _).le)

end Cleared
end Raw

/-! ## The pedal stage -/

abbrev Press (l) := VS.of (Motor × Parcel (embarks l))

def pedal (l) : Press l ⇝ VS.of (Stream l) :=
  Arrow.rising _ _ (fun x => Primed l x.1 ∧ ‖x.2‖ ≤ cap) (Raw.pump l)

variable [HarmonicTransfer.FarApart] {l : Leg}

namespace Pedal

/-! ### Stage cost

We should be able to transport *any* passenger through the representative
interface. Thus we also view this operation as a stage on arbitrarily
large balls of issued packets. -/

abbrev domain (l) (b : ℝ) (x : (Press l).X) :=
  Primed l x.1 ∧ ‖x.2‖ ≤ Real.exp b

abbrev cost (b : ℝ) := b + 2 * Expo.visc

lemma safe {b} (hb : 0 ≤ b) {x y} (hx : domain l b x)
    (hy : ‖y - x‖ ≤ (Real.exp (cost b))⁻¹) : domain l b y := by
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hy
  exact ⟨hx.1.move (h₁.trans (by trop [lin% hb])), um_transfer hx.2 h₂ (by trop [lin% hb])⟩

abbrev due (i) (x : Raw.Press l i) := bill grade (Raw.blurWidth i) x.1
abbrev allowance (i) (x d : Raw.Press l i) := firstBill (due i d) ‖x.2‖ ‖d.2‖

lemma pay {b} (hb : 0 ≤ b) {x X} (hx : domain l b x) (r : Represents X x)
    (d : ∀ i, Raw.Press l i) :
    ((fun i => due i (d i)) ≼ scalePower Expo.visc * mag d) ∧
      ((fun i => allowance i (X i) (d i)) ≼ scalePower (b + Expo.visc) * mag d) := by
  have e : (fun i => due i (d i)) ≼ scalePower Expo.visc * mag d := by
    change (fun i => _ * (‖(d i).1.1‖ / Raw.blurWidth i +
      ‖(d i).1.2‖ / Raw.blurWidth i ^ 2)) ≼ _
    growth
  refine ⟨e, ?_⟩
  unfold allowance firstBill
  growth [lin% hb, e, r.2.norm_le_exp_iff.mp hx.2]

theorem quality {b} (hb : 0 ≤ b) (l) : Arrow.SlopeOK (Press l) (VS.of (Stream l)) (domain l b)
    (Raw.pump l) (Raw.delta l) (cost b) where
  nonneg := by have := p.B_pos 1000; unfold cost Expo.visc; positivity
  safe := safe hb
  poly {x X} h hx := by
    have e : Ev i, ‖Raw.pump l i (X i)‖ ≤ Trim.factor grade * (2 * ‖(X i).2‖) := by
      filter_upwards [h.1.cleared hx.1] with i hi using hi.price _
    growth [e, hx.2.poly]
  slope {x X} h hx ε he := by
    have c := h.1.cleared hx.1
    have e : Ev i, ∀ d, ‖Raw.delta l i (X i) d‖ ≤ scalePower (cost b + ε) i * ‖d‖ := by
      refine holds_all_dep.mpr fun d => ?_
      have t : Ev i, ‖Raw.delta l i (X i) (d i)‖ ≤
          Trim.factor grade * allowance i (X i) (d i) := by
        filter_upwards [c] with i hi using hi.variation _ _
      growth [t, (pay hb h hx d).2, lin% he]
    filter_upwards [e, c] with i hi ci
    exact ⟨_, rfl, ((ci.linear _).mk' _).mkContinuous_norm_le (scalePower_pos ..).le hi⟩
  taylor {x y X Y} h g hx hy := by
    let d := Y - X
    have t : Ev i, ‖Raw.pump l i (Y i) - Raw.pump l i (X i) - Raw.delta l i (X i) (d i)‖ ≤
        Trim.factor grade * (6 * due i (d i) * allowance i (X i) (d i)) := by
      filter_upwards [h.1.cleared hx.1, (safe hb h g).1.cleared hy.1] with i u v
      have e : X i + d i = Y i := add_sub_cancel ..
      rw [← e] at v ⊢
      exact u.taylor _ (d i) v (u.ready le_rfl) (v.ready le_rfl)
    growth [t, pay hb h hx d, lin% hb]

theorem reg (l) : (pedal l).Reg (Real.exp (3 * Expo.visc)) := by
  let b := (100 : ℕ) * (Expo.visc * p.S 981)
  have hb : 0 ≤ b := mul_nonneg (by positivity)
    (mul_pos (p.B_pos _) (p.S_pos _)).le
  have e : cap = Real.exp b := (Real.exp_nat_mul ..).symm
  unfold pedal
  rw [e]
  exact ((quality hb l).reg).mono (by trop)

omit [HarmonicTransfer.FarApart] in
lemma paid {x : (Press l).X} (h : Primed l x.1) : domain l ‖x.2‖ x :=
  ⟨h, le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)⟩

variable {w : Motor} (h : Primed l w) {w₀} (rw : Represents w₀ w)
include h

abbrev post (l : Leg) := PktStream.trace (m := grade) (R := radius (lands l)) (Hyper.std l.stop)

section
include rw

theorem shots {z z₀} (rz : Represents z₀ z) :
    Represents (fun i => Raw.pump l i (w₀ i, z₀ i)) ((pedal l).out (w, z)) :=
  (quality (norm_nonneg _) l).rep (paid h) (rw.prod rz)

theorem endpoint {k} (hk : k ≤ grade) {z z₀} (rz : Represents z₀ z) :
    Represents (fun i => (Raw.shoot l i (w₀ i) (z₀ i) l.stop).atOrder k)
      (Pkt.view k (post l ((pedal l).out (w, z)))) :=
  without_expected_type (Pkt.tracks_view hk).rep (PktStream.trace_represents (shots h rw rz)
    (show Represents (fun _ => l.stop) (Hyper.std l.stop) from rfl))

theorem vary {v v₀ z z₀ dz dz₀} (rv : Represents v₀ v)
    (rz : Represents z₀ z) (rd : Represents dz₀ dz) :
    Represents (fun i => Raw.delta l i (w₀ i, z₀ i) (v₀ i, dz₀ i)) ((pedal l).push (w, z) (v, dz)) :=
  (quality (norm_nonneg _) l).represents_push (paid h) (rw.prod rz) (rv.prod rd)

end

omit h in
theorem stamp (w : Dot Motor) (z) (h : Primed l w.val) : Stamp l w z ((pedal l).run ⦗w, z⦘) := by
  intro w₀ z₀ rw rz
  exact Represents.prod (shots h rw.1 rz.1) (vary h rw.1 rw.2 rz.1 rz.2)

/-! ### Linearity

At fixed motor, we need exact linear action on passengers, even
in the tangents. We can deduce this from the *vertical*
derivative identity alone (on a motor neighborhood). -/

omit h p [HarmonicTransfer.FarApart] in
open scoped FastNormed in
open Filter Topology in
lemma vertical_linear {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]
    {f : X × Y → Z} {g : X × Y → X × Y → Z} {x : X}
    (hf : ∀ᶠ u in 𝓝 x, ∀ y,
      (∃ D : X × Y →L[𝓡] Z, HasFDerivAt f D (u, y) ∧ g (u, y) = D) ∧
      ∀ z, g (u, y) (0, z) = f (u, z)) (v) :
    ∃ a : Action Y Z, ∀ y : Dot Y, (f (x, y.val), g (x, y.val) (v, y.vel)) = a.run y := by
  have lin : ∀ᶠ u in 𝓝 x, IsLinearMap 𝓡 (fun y => f (u, y)) := by
    filter_upwards [hf] with u h
    obtain ⟨⟨D, -, d⟩, e⟩ := h 0
    simp_rw [← e, d]
    exact (D.comp (.inr 𝓡 X Y)).isLinear
  choose D h g' using fun y => (hf.self_of_nhds y).1
  have p y := (h y).comp x (f := fun u => (u, y)) (hasFDerivAt_prodMk_left x y)
  refine ⟨⟨⟨(fun y => (f (x, y), D y (v, 0))), ?_⟩, ?_⟩, ?_⟩
  · exact fun y z => Prod.ext (lin.self_of_nhds.map_add ..)
      (DFunLike.congr_fun ((p (y + z)).unique (((p y).add (p z)).congr_of_eventuallyEq
        (lin.mono fun _ e => e.map_add ..))) v)
  · exact fun c y => Prod.ext (lin.self_of_nhds.map_smul ..)
      (DFunLike.congr_fun ((p (c • y)).unique (((p y).const_smul c).congr_of_eventuallyEq
        (lin.mono fun _ e => e.map_smul ..))) v)
  · intro y
    refine Prod.ext rfl ?_
    change g (x, y.val) (v, y.vel) = f (x, y.vel) + D y.val (v, 0)
    rw [← (hf.self_of_nhds y.val).2, g', ← map_add]
    simp

theorem linear (v : Motor) :
    ∃ a : Action _ _, ∀ z, (pedal l).run ⦗((w, v) : Dot Motor), z⦘ = a.run z := by
  apply vertical_linear _ v
  filter_upwards [Metric.closedBall_mem_nhds w (Real.exp_pos (-2 * Expo.visc))] with u hu y
  have q := h.move (v := u) (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hu)
  have p := paid (x := (u, y)) q
  have r := (quality (norm_nonneg y) l).reg
  refine ⟨⟨_, r.hasFDerivAt p, r.push p⟩, fun z => ?_⟩
  obtain ⟨_, ru⟩ := exists_represents u
  obtain ⟨_, ry⟩ := exists_represents y
  obtain ⟨_, rz⟩ := exists_represents z
  exact ((vary q ru .zero ry rz).congr ((q.cleared ru).mono fun _ k => k.vertical ..)).eq
    (shots q ru rz)

/-! ### Through prices -/

attribute [local trop_rule] norm_cmag

omit h p [HarmonicTransfer.FarApart] in
private lemma times {x : RepresentativeSequence ℝ} {a : 𝓡} (c : ℝ) (h : Represents x a) :
    Represents (fun i => c * x i) (fixed c * a) :=
  (represents_fixed c).mul h

theorem price (x) : ‖(pedal l).out (w, x)‖ ≤ ‖x‖ := by
  obtain ⟨_, rw⟩ := exists_represents w
  obtain ⟨_, rx⟩ := exists_represents x
  exact ((shots h rw rx).norm_le_of_ev (times (Trim.factor grade) (times 2 rx.cmag))
    ((h.cleared rw).mono fun _ k => k.price _)).trans (by trop)

theorem low (x) :
    ‖Pkt.view 0 (post l ((pedal l).out (w, x)))‖ ≤ ‖Pkt.view 0 x‖ := by
  obtain ⟨_, rw⟩ := exists_represents w
  obtain ⟨_, rx⟩ := exists_represents x
  have t := (Pkt.tracks_view (Nat.zero_le _)).rep rx
  exact ((endpoint h rw (Nat.zero_le _) rx).norm_le_of_ev (times (Trim.factor 0) (times 2 t.cmag))
    ((h.cleared rw).mono fun _ k => k.low_price _ _)).trans (by trop)

theorem close (x) :
    ‖Pkt.view 2 (post l ((pedal l).out (w, x))) - Pkt.view 2 x‖ ≤ accuracy * ‖x‖ := by
  obtain ⟨_, rw⟩ := exists_represents w
  obtain ⟨_, rx⟩ := exists_represents x
  have d : 2 ≤ grade := by decide
  have t := (Pkt.tracks_view d).rep rx
  have c := (times 200 (represents_cpowN (Expo.visc * -0.25))).mul (times 2 rx.cmag)
  exact (((endpoint h rw d rx).sub t).norm_le_of_ev (times (Trim.factor 2) c)
    ((h.cleared rw).mono fun _ k => k.close _)).trans (by trop)

theorem renew {v} (g : Primed l v) (x) :
    ‖Pkt.view 0 (post l ((pedal l).out (w, x))) -
      Pkt.view 0 (post l ((pedal l).out (v, x)))‖ ≤ ‖w - v‖ * ‖x‖ := by
  obtain ⟨_, rw⟩ := exists_represents w
  obtain ⟨_, rv⟩ := exists_represents v
  obtain ⟨_, rx⟩ := exists_represents x
  have c := (times 1600 (rw.sub rv).cmag).mul rx.cmag
  have t := (endpoint h rw (Nat.zero_le _) rx).sub (endpoint g rv (Nat.zero_le _) rx)
  refine (t.norm_le_of_ev (times (Trim.factor 0) c) ?_).trans (by trop)
  filter_upwards [h.cleared rw, g.cleared rv] with i u t using u.renew _ t _

theorem slope (v x y) :
    ‖(pedal l).push (w, x) (v, y)‖ ≤
      max ‖y‖ (max (‖v.1‖ * premium) (‖v.2‖ * (premium * premium)) * ‖x‖) := by
  obtain ⟨_, rw⟩ := exists_represents w
  obtain ⟨_, rv⟩ := exists_represents v
  obtain ⟨_, rx⟩ := exists_represents x
  obtain ⟨_, ry⟩ := exists_represents y
  have p := represents_cpowN surcharge
  have q := times (overhead grade) ((rv.1.cmag.mul p).add (rv.2.cmag.mul (p.mul p)))
  have c := (times 2 ry.cmag).add ((times 12 q).mul rx.cmag)
  refine ((vary h rw rv rx ry).norm_le_of_ev (times (Trim.factor grade) c) ?_).trans (by trop)
  filter_upwards [h.cleared rw] with i t
  refine (t.variation _ _).trans_eq ?_
  simp only [firstBill, bill, fee, Raw.blurWidth, scalePower_neg, Pi.inv_apply, div_inv_eq_mul,
    ← mul_inv_rev, pow_two, Breeze.atOrder_self, mag]

end Pedal

end StableCascade.CascadeTransport

end

end OAI.MathematicalPhysics.NavierStokes
