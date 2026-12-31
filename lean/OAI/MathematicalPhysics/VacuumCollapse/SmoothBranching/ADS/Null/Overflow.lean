module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.SlotsWave

/-!
# Filter estimates above a temporal ceiling

ADS Xflat and Xray. Slot estimates in the breach regime (above a time
frequency ceiling), including the overflow filter.

* A temporal ceiling for the pair transfers to the field (we allow a
  little enlargement). Split off the tail above the ceiling; use
  interpolation there, and shift bounds at all temporal orders on
  the part below the ceiling.
* Above this range in **full** frequency, there is no appreciable
  direct wave input. We get elliptic size — even for the overflow
  filter — using the frequency gap estimates. This again includes
  a discounted version.
* If there is also a conormal bandwidth, we show that well in the
  interior (away from the wall) we have pointwise negligibility,
  using interpolation between full positive and negative orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Overflow

set_option autoImplicit false

noncomputable section
section
open scoped Ultra.Auction

open Micro Ultra RM Years Action Front Ledger
open scoped Real

variable {I J : Type}

/-! ## Weighted estimates -/

theorem mid {w u v : Wt I} (h : w * w = u * v)
    {x : Arr I} {a b : ℝ} (ha : Ball u x a) (hb : Ball v x b) :
    Ball w x √(a * b) := by
  refine ⟨Real.sqrt_nonneg _, fun s => ?_⟩
  rw [Real.sq_sqrt (mul_nonneg ha.nonneg hb.nonneg)]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
    ((Real.sum_mul_le_sqrt_mul_sqrt s (fun i => u i * ‖x i‖) (fun i => v i * ‖x i‖)).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha.nonneg, ha.bound s⟩)
        (Real.sqrt_le_iff.mpr ⟨hb.nonneg, hb.bound s⟩) (Real.sqrt_nonneg _) ha.nonneg))
  intro i _
  rw [mul_pow, sq, ← Wt.mul_apply, h, Wt.mul_apply]
  ring

section
variable [Period]

def low (q : ℝ) : COp I I :=
  MatOp.diag fun i => if q < |tau i.1.1| then 0 else 1
def high (q : ℝ) : COp I I :=
  MatOp.diag fun i => if q < |tau i.1.1| then 1 else 0

theorem sum (q) (x : CField I) : low q x + high q x = x := by
  funext i
  rw [Pi.add_apply, low, high, MatOp.diag_ap, MatOp.diag_ap]
  split <;> simp

theorem mbd_high (w) (q) :
    MBd w w (high (I := I) q) 1 :=
  .diag zero_le_one fun i => by
    split
    · simp
    · simpa using (w.pos i).le

theorem low_order {q} (hq : 1 ≤ q) (s : ℝ) (hs : 0 ≤ s) :
    MBd 1 (temp s) (low (I := I) q) ((2 * q) ^ s) :=
  .diag (by positivity) fun i => by
    rw [Wt.one_apply, mul_one]
    split
    · rw [norm_zero, mul_zero]; positivity
    next h =>
      rw [norm_one, mul_one, temp_apply]
      apply Real.rpow_le_rpow (tlam_pos _).le _ hs
      apply le_of_sq_le_sq _ (by positivity)
      rw [tlam_sq, ← sq_abs]
      nlinarith only [abs_nonneg (tau i.1.1), not_lt.mp h, hq]

theorem high_order {q} (hq : 0 < q) (s : ℝ) (hs : 0 ≤ s) :
    MBd (temp s) 1 (high (I := I) q) ((q ^ s)⁻¹) :=
  .diag (by positivity) fun i => by
    rw [Wt.one_apply, one_mul, temp_apply, ← div_eq_inv_mul]
    split
    next h =>
      rw [norm_one, one_le_div (Real.rpow_pos_of_pos hq s)]
      exact Real.rpow_le_rpow hq.le (h.le.trans (abs_tau_le _)) hs
    rw [norm_zero]
    have := tlam_pos i.1.1
    positivity

end

variable [Request] [Design] [Scene]

open scoped Front.Epoch.Rates Years.TimePrice

section
variable {x : Hy (CField I)} {q : Hy ℝ}

theorem confined : TimeConfined q x ↔ Moot (high q x) := by
  simp only [TimeConfined, Confined, high]
  congr! 2
  funext i
  rw [MatOp.diag_ap]
  split <;> simp

theorem middle {w : Hy (SobWt (CIdx × I))} (h : Moot x)
    (hx : OBall coarse (w 2) x 1) :
    RBall coarse.Little (w 1) x 1 := by
  obtain ⟨a, ha, c⟩ := h
  obtain ⟨b, hb, d⟩ := hx
  refine ⟨_, (ha.and hb).mono (fun ⟨aa, bb⟩ => mid ?_ aa bb), ?_⟩
  · rw [← SobWt.add, one_mul]; norm_num
  · aprice [c, d]

theorem time_tail (h : TimeConfined q x) (hx : OBall coarse (temp 2) x 1) :
    RBall coarse.Little (temp 1) (high q x) 1 :=
  middle (confined.mp h) ((RMB.of_mbd (.of_forall (mbd_high ..))).ap₁ hx)

theorem breach_price [TimeAPI] {Q Z : Hy ℝ} (hQ : Ev (1 ≤ Q))
    (hz : 1 ≲[coarse] Q * Z)
    (hx : OBall coarse (temp 2) x 1)
    (h : TimeConfined Q x)
    (h₀ : OBall faint 1 x Z) :
    BreachPrice Q Z x := by
  have l := ((RMB.of_mbd (hQ.mono fun h => low_order h 1 zero_le_one)).ap h₀)
  have h₁ : OBall faint (temp 1) x (Q * Z) :=
    ((l.trans (by aprice [hQ])).add (erase _ (time_tail h hx) hz)).congr (.of_forall (sum ..))
  refine ⟨h₀, h₁, fun t => ?_⟩
  obtain ⟨a, ha, c⟩ := h₀
  obtain ⟨b, hb, d⟩ := h₁

  refine ⟨4*√Q * max a (b / Q), ?_, by aprice [c, d, hQ]⟩
  filter_upwards [hQ, ha, hb] with _ hp u v
  apply ball_atTime_scaled hp
  · simpa using u.mono (le_max_left a (b / Q))
  · simpa using v.mono ((div_le_iff₀' (by positivity : 0 < Q)).mp (le_max_right a (b / Q)))

end

theorem soften {w z : Hy (Wt I)} {x : Hy (Arr I)}
    (hx : RBall coarse.Little w x 1) (h : Ev (z ≤ w)) :
    RBall coarse.Little z x 1 := by
  obtain ⟨a, u, v⟩ := hx
  exact ⟨a, (u.and h).mono (fun ⟨b, c⟩ => Ball.wmono b c), v⟩

theorem discard {w : Hy (Wt I)} {z : Hy (Wt J)} {T : Hy (MatOp I J)}
    (h : OMB .base w z T 1) {x : Hy (Arr I)} (hx : RBall coarse.Little w x 1) :
    RBall coarse.Little z (T x) 1 := by
  simpa only [one_mul] using RBd.ap_right (h.mono (Budget.base_le _)) hx

/-! ## Temporal ceiling for the fields -/

section
variable [Kit] {x : Hy RunField} {Q q r : Hy ℝ}
section
variable [RunAPI] [RoughAPI] [KitCost] [ConAPI]

theorem through (hx : Modest x) (hxq : TimeConfined q x)
    (hq : Ev (1 ≤ q)) (hq' : q ≲[coarse] 1)
    (hr : Ev (0 < r)) (c : q ≺[faint] r)
    (w : Turn) : TimeConfined r (w.field x) := by
  simp only [Turn.field_eq]
  have t : Moot (injectPair (high q x)) := by
    have h : OMB .base (temp 0.5) 1 injectPair 1 := by
      simpa using rough_injectPair.shift.bound 0
    have tx := time_tail hxq (by simpa using (hx.motif.lower (by decide : 2 ≤ 8)).temp)
    exact discard h (soften tx (.of_forall (temp.mono (by norm_num))))
  have pass : OMB .base 1 1 w.pass 1 := by simpa using w.mb_time 0
  suffices TimeConfined r (w.pass (injectPair (low q x))) from
    Confined.congr (Confined.add this (.of_moot (discard pass t))) (.of_forall (by
      intro; rw [← map_add, ← map_add, sum]))

  obtain ⟨A, hA, hc⟩ := hx.motif.ball
  let y : Hy RawField := high r (w.pass (injectPair (low q x)))
  have est (n : ℕ) :
      OBall faint 1 y ((2 * q/r) ^ n * ((2 * q) ^ (0.5 : ℝ) * A)) := by
    have l := (RMB.of_mbd (hq.mono fun h =>
      low_order h ((n : ℝ) + 0.5) (by positivity))).ap (RBall.of_ball (b := faint) hA)
    have k := use_one (w.mb_time n) (use_one (rough_injectPair.shift.bound n) l)
    have k' := (RMB.of_mbd (hr.mono fun h => high_order h n (by positivity))).ap k
    exact k'.trans (.of_ev_eq (hq.mono fun hp => by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast, Real.rpow_natCast, div_pow]
      ring))
  apply confined.mpr
  refine RBall.iff.mpr ⟨(est 0).fits, ?_⟩
  have g := Epoch.tiny_of_steps (by aprice [hq, hr]) (by aprice [hq, hr, c])
    (by aprice [hq, hq', hc]) (fun n => (est n).norm)
  change coarse.Little (wnorm 1 y) 1
  aprice [g]

end

/-! ## Leakage above the temporal ceiling -/

omit [Kit] in
theorem low_fork {l d : Hy ℝ} (h : Ev (2 * l ≤ d)) (z : Hy (CField I)) :
    Ev (Fork l 1 (Set.Ici d) (lamSlice (Set.Iic l) z)) :=
  h.mono fun e => ⟨fun _ hz => e.trans hz, fun _ hi => Or.inl (slice_support hi).2⟩

variable [RunAPI] [RoughAPI] [KitCost]

section
variable [Stage] [KitSym] [RawKit] [ThroughAPI] [JointAPI] [ConAPI]
variable {d : Hy ℝ}

omit [RunAPI] in
theorem wave_leak (hx : Modest x) (hQ : Ev (1 ≤ Q)) (poly : Q ≲[coarse] 1)
    (hxq : TimeConfined q x) (lo : q ≺[faint] Q)
    (hd : Ev (0 < d)) (hi : Q ≲[faint] d) :
    OBall faint 1 (lamSlice (Set.Ici d) (injectU (wavePart x))) (Q ^ (-0.5 : ℝ)) := by
  have z := TimeConfined.lam_bound (Confined.fst hxq) (by norm_num) hx.cone
  let W : Hy (Set ℝ) := Set.Iic (7 * q)
  have t : Moot (injectU (lamSlice Wᶜ (wavePart x))) := by
    have u : OMB .base (full 0.5) 1 injectU 1 := by simpa using KitCost.u.shift.bound 0
    have hfull : OBall coarse (full 2) (wavePart x) 1 := by
      simpa using hx.toAcceptable.wave_full 2 (by decide)
    exact discard u (soften (middle (moot_tail z) ((slice coarse Wᶜ).ap₁ hfull))
      (.of_forall (full.mono (by norm_num))))
  have b := u_leak hQ hd hi (S := Set.Ici d) (.of_forall (fun t=>t))
    (low_fork (by aprice [lo, hd, hi]) _) ((slice faint W).ap₁ hx.wave_l2)
  exact (b.add ((slice faint _).ap₁ (erase _ t (by aprice [hQ, poly])))).congr
    (.of_forall (by intro; rw [← map_add, ← map_add, slice_parts]))

variable {Z : Hy ℝ}

theorem inject_tail (hx : Modest x) (hQ : Ev (1 ≤ Q)) (poly : Q ≲[coarse] 1)
    (hxq : TimeConfined q x) (lo : q ≺[faint] Q)
    (hz : Q ^ (-0.5 : ℝ) ≲[faint] Z) (hc : 1 ≲[faint] Z ∨ Discount Q x)
    (hd : Ev (0 < d)) (hi : Q ≲[faint] d) :
    OBall faint 1 (lamSlice (Set.Ici d) (injectPair x)) Z := by
  have e : OBall faint 1 (lamSlice (Set.Ici d) (ellLift (ellPart x))) Z := by
    rcases hc with h|h
    · exact ((slice faint _).ap₁ hx.ell_l2).trans h
    · exact (discounted_lift hx h hQ poly hd hi (S := Set.Ici d) (.of_forall (fun t=>t))).trans hz
  have u := (wave_leak hx hQ poly hxq lo hd hi).trans hz
  apply (u.add e).congr
  filter_upwards [inject_formula hx.motif.conorm] with _ h
  rw [h, map_add]

theorem field_tail (hx : Modest x) (hQ : Ev (1 ≤ Q)) (poly : Q ≲[coarse] 1)
    (hxq : TimeConfined q x) (lo : q ≺[faint] Q)
    (hz : Q ^ (-0.5 : ℝ) ≲[faint] Z) (hc : 1 ≲[faint] Z ∨ Discount Q x)
    (w : Turn) (hd : Ev (0 < d)) (hi : Q ≲[faint] d) :
    OBall faint 1 (lamSlice (Set.Ici d) (w.field x)) Z := by
  let W : Hy (Set ℝ) := Set.Ici (d / 2)
  have a : OBall faint 1 (lamSlice W (injectPair x)) Z :=
    inject_tail hx hQ poly hxq lo hz hc (by aprice [hd]) (by aprice [hi])
  have pass : OMB .base 1 1 w.pass 1 := by simpa using w.mb_time 0
  have a' := (slice faint (Set.Ici d)).ap₁ (use_one pass a)
  have hf : Ev (Fork (d / 2) 1 (Set.Ici d) (lamSlice Wᶜ (injectPair x))) :=
    .of_forall ⟨fun _ e => by rw [show 2 * (d/2)=d by ring]; exact e,
      fun _ hj => Or.inl (le_of_not_ge (slice_support hj).2)⟩
  have b := turn_gap w hf ((slice faint Wᶜ).ap₁ (hx.field_neg .plain))
  have b' := (charge_deriv hQ hd hi (S := Set.Ici d) (.of_forall (fun t=>t))).ap b
  exact (a'.add (b'.trans (by aprice [hQ, hz]))).congr (.of_forall (by
    intro; rw [slice_idem, ← map_add, ← map_add, slice_parts, Turn.field_eq]))

end

end

/-! ## Interior -/

open scoped Topology ContDiff

section
omit [Request] [Design] [Scene]

def curtain (y : ESU) : ℂ :=
  Real.smoothTransition (400 * ESU.z y ^ 2 - 1)

theorem curtain_closed (y : ESU) (h : ESU.z y = 0) :
    ∀ᶠ s in 𝓝 y, curtain s = 0 := by
  have cz : Continuous ESU.z := (S3.cm_z (k := ∞)).continuous.comp continuous_snd
  have c : Continuous fun s => 400 * ESU.z s ^ 2 := by fun_prop
  filter_upwards [c.continuousAt (x := y) (gt_mem_nhds (a := 1) (by simp [h]))] with s hs
  rw [curtain, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs.le), Complex.ofReal_zero]

theorem curtain_open (y : ESU) (h : 0.1 ≤ |ESU.z y|) :
    ∀ᶠ s in 𝓝 y, curtain s = 1 := by
  have cz : Continuous ESU.z := (S3.cm_z (k := ∞)).continuous.comp continuous_snd
  have c : Continuous fun s => 400 * ESU.z s ^ 2 - 1 := by fun_prop
  have t : 1 < 400 * ESU.z y ^ 2 - 1 := by
    rw [← sq_abs]; nlinarith only [h]
  filter_upwards [c.continuousAt (x := y) (lt_mem_nhds t)] with s hs
  rw [curtain, Real.smoothTransition.one_of_one_le hs.le, Complex.ofReal_one]

variable [Fintype I]

theorem visible [Period] [BaseAPI] {x : CField I} (hx : Fits 1 x)
    (per : Per curtain) (cont : Continuous curtain)
    (y : ESU) (hy : 0.1 ≤ |ESU.z y|) :
    toFn x y = toFn (scalarOp curtain x) y := by
  have r := CRep.to_fn hx
  have d := r.sub (r.scalar per (memLp_cylVol cont))
  have e : toFn (x - scalarOp curtain x) y = 0 := by
    obtain ⟨U, hU, ho, hy⟩ := mem_nhds_iff.mp (curtain_open y hy)
    exact d.toFn_local ho hy (.of_forall (fun z hz => by
      have : curtain z = 1 := hU hz
      simp [this])) (g := fun _ => 0) continuousAt_const
  simpa only [map_sub, Pi.sub_apply, sub_eq_zero] using e

end

variable [RoughAPI]

theorem coeff : Coeff faint 1 curtain := by
  let g := fun x : ℝ => (Real.smoothTransition (400 * x ^ 2 - 1) : ℂ)
  refine coeff_z.postcomp (g := g) (fun p => ?_)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hi := isCompact_range (S3.cm_z (k := ∞)).continuous
  exact AllJetAt.of_compact hi (fun _ _ => hg.contDiffAt) (.of_forall ⟨p.2, rfl⟩)

variable [BaseAPI] [ConAPI] [Leak.BandAPI]

/-- Combine interior regularity at a low scale and negative regularity at
a high scale to get arbitrarily many powers of a small ratio. -/
theorem interior_price [Fintype I] {q Q l : Hy ℝ} {x : Hy (CField I)}
    (hQ : Ev (0 < Q)) (lo : q ≺[faint] Q)
    (hw : Leak.Bw l q x) (h : OBall faint 1 x 1)
    (neg : ∀ n : ℕ, OBall faint (full (-2 * n-1)) x ((Q ^ n)⁻¹ ^ 2))
    (y : Hy ESU) (hy : Ev (0.1 ≤ |ESU.z y|)) :
    coarse.Little ‖toFn x y‖ 1 := by
  have e : Ev (toFn x y = toFn (scalarOp curtain x) y) := by
    filter_upwards [h.fits, coeff.per, coeff.cm 0, hy] with _ a b c d
    exact visible a b c.continuous y d
  have hn := hw.axes.p_ne
  have est (n : ℕ) : ‖toFn x y‖ ≲[faint] (|q|/Q) ^ n * √(|q| ^ 7) := by
    have low : OMB faint (full (-2 * n-1)) (full (-2 * n-1)) (scalarOp (I := I) curtain) 1 := by
      simpa using (coeff.smooth_scalarOp (I := I)).shift.bound (-2 * n-1)

    obtain ⟨a, ha, ca⟩ := low.ap₁ (neg n)
    obtain ⟨b, hb, cb⟩ := (hw.motif_amp h .rfl (n * 2+7)).full_interior coeff
      (.of_forall curtain_closed)
    have bound : Ev (‖toFn x y‖ ≤ 16 * √(a * b)) := by
      filter_upwards [ha, hb, e] with _ a₀ b₀ e₀
      have k := mid (w := full 3) (by
        rw [← SobWt.add, ← SobWt.add]; push_cast; ring_nf) a₀ b₀
      rw [e₀]
      exact (norm_toFn_le k.fits y).trans (by gcongr; exact k.wnorm_le)
    simp only [pow_add, pow_mul] at cb
    simp only [div_pow, ← abs_pow]
    aprice [bound, ca, cb, hQ, show Ev (0 < Q ^ n) from hQ.mono (fun h => pow_pos h _)]
  have t := Epoch.tiny_of_steps (by aprice [hn, hQ]) (by aprice [lo, hQ, hn])
    (by aprice [hw.axes.p_hi]) est
  aprice [t]

variable [Kit] [RunAPI] [KitCost] {x : Hy RunField} {Q p : Hy ℝ}

theorem interior [Fintype I] (hx : Modest x) (hQ : Ev (1 ≤ Q)) (w : Turn)
    {O : Hy (COp RawIx I)} (sel : Topper p O) (hi : Q ≲[faint] p)
    (h : OBall faint 1 (O (w.field x)) 1)
    (hw : ∃ l q : Hy ℝ, (q ≺[faint] Q) ∧ Leak.Bw l q x)
    (y : Hy ESU) (hy : Ev (0.1 ≤ |ESU.z y|)) :
    coarse.Little ‖toFn (O (w.field x)) y‖ 1 := by
  obtain ⟨l, q, lo, b⟩ := hw
  have bw : Leak.Bw l q (O (w.field x)) := by
    have f := Budget.base_le faint
    simp only [Turn.field_eq]
    exact ((b.rough₁ (rough_injectPair.mono_budget f)).rough₁
      (w.rough.mono_budget f)).rough₁ (sel.rough.mono_budget f)
  refine interior_price (by aprice [hQ]) lo bw h (fun n => ?_) y hy
  have k := (sel.regular (2 * n) (by positivity)).shift.bound (-2 * n-1)
  rw [show (-2 * n-1 + 2 * n : ℝ) = -1 by ring] at k
  refine (use_unit k (hx.field_neg w)).trans ?_
  have hn := hi.pow n
  have pos (r : Hy ℝ) (hr : Ev (1 ≤ r)) : Ev (0 < r ^ n) :=
    hr.mono fun h => pow_pos (by positivity) n
  have e : Ev (p ^ (-(2 * n) : ℝ) = (p ^ n)⁻¹ ^ 2) :=
    sel.one_le.mono fun h => by
      rw [Real.rpow_neg (by positivity), mul_comm, Real.rpow_mul (by positivity),
        Real.rpow_natCast, Real.rpow_two, inv_pow]
  aprice [e, hn, pos p sel.one_le, pos Q hQ]

/-! ## Breach theorem -/

variable [CutAPI] [JointAPI] [TimeAPI] [Stage] [KitSym] [RawKit] [ThroughAPI]

theorem breach (hx : Modest x) (hQ : Ev (1 ≤ Q)) (big : 1 ≺[faint] Q)
    (poly : Q ≲[coarse] 1) {q : Hy ℝ}
    (lo : q ≺[faint] Q) (hxq : TimeConfined q x)
    (w : Turn) : Breach Q x w := by
  let r : Hy ℝ := √(max 1 q * Q)
  have hr : Ev (0 < r) := by unfold r; aprice [hQ]
  have rlo : r ≺[faint] Q := by unfold r; aprice [hQ, big, lo]
  have t : TimeConfined r (w.field x) :=
    through hx (Confined.mono hxq (.of_forall (le_max_right 1 q))) (by aprice [])
      (by aprice [lo, hQ, poly]) hr (by unfold r; aprice [hQ, big, lo]) w

  have price {I : Type} [Fintype I] {p : Hy ℝ} {O : Hy (COp RawIx I)}
      (sel : Topper p O) (hi : Q ≲[faint] p)
      {Z : Hy ℝ} (hz : Q ^ (-0.5 : ℝ) ≲[faint] Z)
      (hc : 1 ≲[faint] Z ∨ Discount Q x) :
      BreachPrice Q Z (O (w.field x)) := by
    have mb : OMB .base 1 1 O 1 := by simpa using sel.rough.shift.bound 0
    have m := (hx.field_motif w).rough₁ (sel.rough.mono_budget (Budget.base_le _))
    apply breach_price hQ (by aprice [hQ, hz])
      (by simpa using (m.lower (by decide : 2 ≤ 7)).temp)

    · apply Confined.map t (mb.mono (Budget.base_le _))
      have e : Ev (r < Q) := by aprice [hQ, rlo]
      filter_upwards [e, sel.time] with _ er same j i hint ht
      rw [same j i hint] at ht
      exact er.trans ht
    · have a := field_tail hx hQ poly hxq lo hz hc w (d := p / 16)
        (by aprice [sel.one_le]) (by aprice [hi])
      apply (use_one mb a).congr
      filter_upwards [sel.column] with _ col
      exact ap_eq_of_entry (fun j i h => by rw [lamSlice_ap, ite_eq_left]; exact col _ _ h)

  exact {
    through := ⟨_, hr, rlo, t⟩
    price sel hi := price sel hi (by aprice [hQ]) (.inl .rfl)
    discounted sel hi dsc := price sel hi .rfl (.inr dsc)
    interior sel hi := interior hx hQ w sel hi
      (price sel hi (by aprice [hQ]) (.inl .rfl)).l2
    cutT {p} hp hi := by
      have mb : OMB .base 1 1 (cutT p) 1 := RMB.of_mbd (hp.mono fun h => (cutT_laws h).mbd)
      have e : Ev (r < p / 64) := by aprice [hp, rlo, hi]
      apply (discard mb (confined.mp t)).congr
      filter_upwards [hp, e] with _ h er
      apply ap_eq_of_entry
      intro j i hint
      rw [high, MatOp.diag_ap, ite_eq_left (er.trans_le (cutT_time h hint)), one_mul]
  }

public theorem provideBreach [Sparse] [Pace] [Timing] : BreachAPI where
  breach := by
    intro _ _ i x hx w
    obtain ⟨q, _, lo, t⟩ := hx.through
    have lb := Timing.P_lower (mark i)
    exact breach hx.toPlayer.modest (by price [lb]) (by price [lb])
      (Epoch.P_coarse _).1 lo t w

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Overflow.provideBreach

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Overflow
