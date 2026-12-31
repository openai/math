module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicMessage
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI

/-!
# Route semantics

The pass through a relay. Compile the central multiplier
(`mask`), pulling through corresponding frames without
distortion and with calibration one. Prove signal rules
for (normalized) pass; we need these only for narrow
signals (already at the current smoothing width or finer).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.Route

set_option autoImplicit false

open Scale
open Ep (K RefTime)
open Relay (topCap Light)
open scoped Relay

variable [Epoch]

variable {A : Audience} {E : Mode} {x y : ℋ Profile}
variable {T : Trail E} {P : Pairing E} {k k' : ℋ ℤ} {a : ℋ ℂ}
variable {R : Performance E A}

/-! ## Routed relay: mask and calibration -/

/-- Normalized (remove any extra gain at end of relay). -/
def pass [Cur] (r : Route) (f : LF) (k : ℤ) (x : Profile) : Profile :=
  K.val ^ (-r.extra) • r.line.transfer f k x

def mask [Cur] (r : Route) (y : X 3) : ℂ :=
  r.line.weight (r.dst.frame.mv y) .pos .pos

namespace Armed
open scoped EvRW Price
variable [Ladder] [Shop] {r : ℋ Route} (H : Armed A r)
include H

omit [Shop] in
private theorem cfg_fixed (i : ℕ) : Fixed (r.line.cfg i) :=
  H.fixed_w.map fun w => config (w i)

open Relay (model Config Hop)

omit H [Ladder] [Shop] in
private theorem weight_eq [Cur] (r : Route) (i : ℕ) (y : X 3) :
    (r.line.hop i).weight y .pos .pos =
      screenGain model (linear (r.w i)) *
        (r.line.hop i).goal false (((r.line.cfg i).pullSlot 1).mv y) *
        star ((r.line.hop i).goal true (((r.line.cfg i).pullSlot 2).mv y)) := by
  simp only [Hop.weight, Config.weight, ite_self, screenGain, hue]
  rw [mul_right_comm _ ((r.line.hop i).cfg.P.out.screenCoeff _)]
  rfl

private theorem hop_peak {i : ℕ} (hi : Ev (i < r.line.count)) :
    Peak 1 (fun y => (r.line.hop i).weight y .pos .pos) := by
  let g : ℋ ℂ := screenGain model (linear (r.w i))
  have fg : Fixed g := H.fixed_w.map fun w => screenGain model (linear (w i))
  have e : Ev (g * g⁻¹ = 1) := H.joins.mono fun h =>
    mul_inv_cancel₀ (screen_ne model_ok (h.1 i))
  have p : Peak g⁻¹ ((r.line.hop i).goal false) :=
    (pump_cal (fg.map Inv.inv) ((H.active.hop hi).pump false)).peak
  have q : Peak 1 ((r.line.hop i).goal true) :=
    gauss_peak.change ((H.active.hop hi).pump true).approx
  have F (j : Fin 3) := (H.cfg_fixed i).map (fun c => c.pullSlot j)
  have t := (fg.peak.mul (p.mv (F 1))).mul (q.mv (F 2)).conj
  simp only [star_one, mul_one] at t
  simp only [weight_eq]
  evrw [e] at t
  exact t

/-- Since each hop matrix is triangular, its (+,+) acts multiplicatively. -/
private theorem peak_aux {i : ℕ} (hi : Relay.Index r.line i) :
    Peak 1 (fun y => r.line.weights i y .pos .pos) := by
  induction i with
  | zero =>
    exact (Fixed.const 1).peak
  | succ i ih =>
    have t := (H.hop_peak hi.lt).mul ((ih hi.pred).mv ((H.cfg_fixed i).map Config.pull))
    simp only [one_mul] at t
    apply t.change
    intro y
    apply cv_const.congr_ev
    evt [H.stock.triangular hi.pred] with m
    rw [Relay.Line.weights, Relay.hel_sum, m, mul_zero, add_zero, Pi.mul_apply, sub_self]

theorem cal : Cal 1 r.mask := by
  have h : Cal 1 (fun y => r.line.weight y .pos .pos) := by
    refine ⟨?_, H.active.mask.rapid _ _⟩
    obtain ⟨i, e, hi⟩ := H.stock.last
    unfold Relay.Line.weight
    evrw [e]
    exact H.peak_aux hi
  exact h.mv H.dst.frame

omit [Shop] in
theorem pulls : Ev (∀ y, r.line.pull.mv (r.dst.frame.mv y) = r.src.frame.mv y) := by
  evt [H.joins] with h
  have e (n : ℕ) : r.line.pulls n = pullPath r.w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Relay.Line.pulls, pullPath, ih, modelFrame, spotFrame, Mat.mm_assoc]
      rfl
  intro y
  rw [← Mat.mm_mv, Relay.Line.pull, e, h.2]

omit [Ladder] [Shop] in
theorem factor : K.Bd 0 (K.val ^ (-r.extra)) := by
  intro c hc
  evt [H.extra] with he
  rw [Real.norm_of_nonneg (Real.rpow_nonneg K.pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le ((neg_nonpos.mpr he.1).trans hc.le)

/-! ## Route rules -/

variable {f : ℋ LF}

theorem ball (hf : GoodLF E f) (k : ℋ ℤ)
    (hx : Ball E E.d r.src.socket x) :
    Ball E E.d r.dst.socket (r.pass f k x) :=
  ((H.active.propagate k).sharp E.shift E.slow hf.slow hx).1

theorem pure (hf : GoodLF E f) (k : ℋ ℤ)
    {φ : ℋ Scalar} (hx : Pure E E.d r.src x φ) :
    Pure E E.d r.dst (r.pass f k x) (r.mask * φ) := by
  have rough (o i : Hel) (z : ℋ (X 3)) : K.Bd 0 (r.line.weight z o i) :=
    (H.active.mask.rapid o i).pays z |>.mono (neg_zero (G := ℝ)).le
  have bad (o : Hel) (z : ℋ (X 3)) :
      K.Bd (-(bonus+E.sh))
        (r.line.weight z o .neg * r.src.socket.neg x (r.line.pull.mv z)) := by
    simpa only [zero_add] using (rough o .neg z).mul (hx.neg (r.line.pull.mv z))
  refine Pure.via (H.ball hf k hx.ball)
    (r.line.pointwise (r.src.socket.read x)) ?_ ?_ ?_
  · exact ((H.active.propagate k).sharp E.shift E.slow hf.slow hx.ball).2.toSplit.mono_cost
      (by price)
  · intro z
    apply (bad .neg z).congr
    evt [H.active.mask.triangular] with h
    rw [Relay.Line.pointwise, Relay.hel_sum, h, zero_mul, zero_add]
    rfl
  · intro y
    let z : ℋ (X 3) := r.dst.frame.mv y
    have p := ((Echo.same (rough .pos .pos z)).mul (hx.echo y)).err
    apply (p.add ((bad .pos z).mono
      (neg_le_neg (le_add_of_nonneg_right E.shift.1)))).congr
    evt [H.pulls] with h
    rw [Relay.Line.pointwise, Relay.hel_sum, sub_add_eq_add_sub]
    unfold z
    rw [h]
    rfl

theorem flying {z : ℋ (X 3)} (hz : Velocity T.kind E.v z)
    (k : ℋ ℤ) {c : ℋ (ℝ → Profile)}
    (hx : Flying T E.d r.src z c) :
    Flying T E.d r.dst z (fun t => r.pass (T.f t) k (c t)) := by
  refine ⟨fun t ht => H.ball (T.good t ht) k (hx.ball t ht), ?_⟩
  have b := hx.travels
  have d : Travels T.kind (r.line.pull.mv (r.dst.frame.mv z)) c := by
    evrw [H.pulls.mono fun h => h z]
    exact b
  have e := hz.mv H.dst.frame.fixed.bd
  have u : Travels T.kind (r.dst.frame.mv z)
      (fun t => r.line.transfer (T.f t) k (c t)) := by
    by_cases hm : T.kind = .arc
    · have hx := hx.ball
      have g := T.good
      have p := T.plot
      rw [hm] at hx g p d ⊢
      exact (H.active.propagate k).translate E.vlo E.vtop
        (fun t ht => (g t ht).light) p
        (fun t ht => (hx t ht).top E.dtop) e.fine d
    · refine (travels_zero (e.stop hm)).mpr ?_
      exact (H.active.propagate k).plot (fun t ht => (T.good t ht).top) T.plot
        (fun t ht => (hx.ball t ht).top E.dtop)
        ((travels_zero ((hz.mv H.src.frame.fixed.bd).stop hm)).mp b)
  exact Plots.smul u (Plot.const H.factor.modt)

theorem twins (hs : Shift P k k') (hx : Twins P E.d r.src k a x y) :
    Twins P E.d r.dst (k+r.ticks) a (r.pass P.f k x) (r.pass P.g k' y) := by
  refine ⟨H.ball P.left _ hx.left, H.ball P.right _ hx.right, hx.bd, ?_⟩
  intro hk z hz
  have time : P.τ.has (Ep.mark k) := by
    apply hk.epoch
    evt [H.ticks, clock] with h c
    exact le_add_of_nonneg_right ((sub_nonneg.mpr c.large.le).trans h.1)
  let L := H.active.propagate k
  have ha : Ball E E.d r.src.socket (a • y) := hx.right.smul_zero hx.bd
  have d : Ball E E.d r.src.socket (x - a • y) := hx.left.sub ha
  have v := L.screen P.left.screen ((d.mono E.screen le_rfl).rapid) (x := z)
  -- The difference at the source vanishes on the cell, so by screen
  -- localization it also passes to zero throughout the output cell.
  have hv : K.Negl (r.line.transfer P.f k (x - a • y) z) := by
    refine v (fun b hb => hx.touch time b ?_)
    apply ((hb.mono (neg_le_neg (E.le.trans (by price)))).add
      (H.active.mask.pull.mv₀ hz)).congr
    evt [H.pulls] with he
    rw [Mat.mv_sub, he, sub_add_sub_cancel]
  -- Convert this using linearity and time agreement of transfer.
  have hs₁ := L.smul P.left.top (hx.right.top E.dtop) hx.bd.modt
  have hs₂ := L.sync P.left.top P.right.top P.agrees hk
    (hx.right.top E.dtop) (hx.right.top E.dtop) .refl
  unfold Shift at hs
  evrw [← hs] at hs₂
  have e := (Relay.via_diff (T := r.line.transfer P.f k)
    (L.add P.left.top (d.top E.dtop) (ha.top E.dtop))).trans
      (Similar.refl.sub (hs₁.trans (hs₂.smul hx.bd.modt)))
  have hv' := hv.sub (e z)
  simp only [Pi.sub_apply, Pi.smul_apply, sub_sub_cancel] at hv'
  intro b
  have h := H.factor.smul (hv' b)
  rw [zero_add] at h
  apply h.congr
  evt []
  rw [smul_sub, smul_comm _ a]
  rfl

theorem restore (hx : Given R E.d r.src.socket k x) :
    Sent R.r r.dst.socket (k+r.ticks) (K.val ^ r.extra • r.pass R.r.lf k x) := by
  have he [Cur] : K.val ^ r.extra * K.val ^ (-r.extra) = 1 := by
    rw [← Real.rpow_add K.pos, add_neg_cancel, Real.rpow_zero]
  simp only [pass, smul_smul, he, one_smul]
  exact H.send R.plays (hx.ball.top E.dtop) hx.input

theorem deliver (hx : Given R E.d r.src.socket k x)
    (he : Ev (r.extra = 0) := by exact Ev.all rfl) :
    Delivered R E.d r.dst.socket (k+r.ticks) (r.pass R.r.lf k x) := by
  refine ⟨H.ball R.good _ hx.ball, ?_⟩
  have s := H.restore hx
  evrw [he] at s
  simpa only [Real.rpow_zero, one_smul] using s

end Armed

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.Route
