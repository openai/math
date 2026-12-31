module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch.EpochDaylight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootFormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIXbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICargo

/-!
# From the gradient to a balance law for the pair

Work at windows that matter to the weighted estimates. In the
nonlinear terms the representative suffices; it is here that we use
the floor, to bring the critical estimates into play.

Compare ADS `yearly`.

* Exact pair equation (including the full gradient).
* Replace nonlinear terms. Suppress the error via critical
  estimates; use the density model for the soft term.
  Result: `Climate.balance`. Separate force terms.
* Leading wave equation. Its taper residual is cheap in the
  weights.
* Subtracting, we obtain a balance equation for `pairY`, the
  remainder. See `Climate.ceiling`. The terms:
  - `loss` is (Π plus potential) applied to the wave slot of
    `pairY`, minus `kindling`, the soft part of the wave driver.
  - `rell` is the elliptic slot with its coordinates flipped by
    the Hessian symmetry, minus the elliptic incoming term.
  - `echo` is the soft response predicted by the ray model.
  - We pay (after window weighting) a small error, subject to a
    `Quota`. We can request a smaller error if the test is
    guaranteed not to see the soft response.
* At this stage still require tests with limited temporal width,
  as needed in the critical estimates. But in the wave slot we
  give an argument to remove this limitation.
  Result: `Climate.wave`, `Climate.visit`.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Keep shared context of infrastructure/estimates across internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

namespace Front.Epoch
open scoped Ultra.Auction
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Rates

theorem pair_le {I : Type} {x y : Hy (Arr I)}
    (hx : Ev (Fits 1 x)) (hy : Ev (Fits 1 y)) :
    Ev (‖pair x y‖ ≤ wnorm 1 x * wnorm 1 y) := by
  filter_upwards [hx,hy] with _ h g
  exact Ball.pair_le (by rw [inv_one]; exact h.self) g.self

theorem pair_tiny [Request] [Design] [Scene] {I : Type} {x y : Hy (CField I)}
    (hx : OBall coarse 1 x 1) (hy : Moot y) :
    ‖pair x y‖ ≺[coarse] 1 := by
  price [pair_le hx.fits hy.fits,hx.norm,hy.norm]

section
variable [Request] [Design] [Scene] [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky]
  {I J : Type} [Fintype I] [Fintype J]
  {x y : Hy (CField I)} {T : Hy (COp I J)} {r : ℝ} {i : HPane}

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Rough.temporal (h : Rough .base 1 r .T .T T) :
    OMB coarse (Lane.T.wt r) 1 T 1 := by
  simpa using (h.mono_budget coarse.base_le).shift.omb (s := r) (t := 0) (by simp)

theorem motif4 (ht : Rough .base 1 r .T .T T) (hr : r ≤ 4) (hx : Motif 8 x) :
    Motif 4 (T x) :=
  (hx.rough_order (n := 4) (ht.mono_budget coarse.base_le)
    (by simpa using hr)).mono (by price [])

theorem near8 (h : RM.Near x i) (hd : Deep T)
    (ht : Rough .base 1 r .T .T T) (hr : r < 8) (hx : Motif 8 x) :
    RM.Near (T x) i :=
  h.op_high hd ht.temporal hx.temp (by norm_num) (by simpa)

theorem agree8 (h : Agree x y i) (hd : Deep T)
    (ht : Rough .base 1 r .T .T T) (hr : r < 8)
    (hx : Motif 8 x) (hy : Motif 8 y) :
    Agree (T x) (T y) i :=
  h.op_high hd ht.temporal (hx.sub hy).temp (by norm_num) (by simpa)

end

section
open Force

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Dial] [Fleet]
  [JointAPI] [BaseAPI] [TimeAPI] [GalaxyAPI] [RoughAPI] [ConAPI] [SplitAPI]
  [BrightSky]
  [Vessel] [Bench] [Cargo] [Tow] [Kit] [GraphAPI]
  [RawKit] [Stage] [Strip.Seed] [Tie] [RakeData]
  [Press] [Potentials] [Lamp] [Cups] [Soft.Aux] [Program] [Aurora] [WGeo.Yard]
  [Worthy] [Lit] [Ready] [ProgramOK] [PotentialOK]
  [FloorAPI] [FlameAPI] [LampSimple] [Dawn]

variable [AlignedAPI] [SplitDeepAPI] [BenchOK] [Leak.BandAPI] [SpectralAPI] [FlashGate]

variable [Shine] [PotentialAlgebra] [PrincipalBounds]
variable [TieSym] [Mosaic] [ImageOK]

variable [Channel] [Critical] [BlindAPI] [CargoOK] [FormAPI] [RunAPI]

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning] [Sealed]

variable {i : HPane} {z t : Hy RunField}

def Significant (i : HPane) : Prop :=
  1 ≲[coarse] W (mark i)

theorem represent (hi : Significant i) : ∃ z : Hy RunField, Representative i z :=
  FloorAPI.representative i hi

theorem represented (hz : Representative i z) : Agree pairX z i :=
  ((Agree.of_moot hz.moot).trans (agree_Wide i pair_motif.ball)).symm

theorem exact_weak (ht : Conorm t) :
    Ev (cbra (wavePart t) (opPi (wavePart pairX)) +
      cbra (ellPart t) (ellFlip (ellPart pairX)) +
      gForce rawF pairX t = 0) := by
  refine FormAPI.weak CargoOn.f.conorm FloorAPI.manifest.motifU.conorm ?_
    FloorAPI.manifest.x ht
  intro s hs
  filter_upwards [FloorAPI.manifest.v, CargoOn.var, hs.l2] with _ h g w
  rw [← h]
  exact g _ w

theorem force_represented (hi : Significant i)
    (hz : Representative i z) (ht : Motif 8 t) (nt : RM.Near t i) :
    ‖gForce rawF pairX t - gForce incoming z t‖ ≺[coarse] 1 := by
  have mz := (candidate hz).motif
  unfold gForce
  exact FormAPI.gGrad_agree
    (CargoOn.f.lower (by decide)) (Worthy.good.motif.lower (by decide))
    (motif4 rough_injectPair (by norm_num) pair_motif)
    (motif4 rough_injectPair (by norm_num) mz)
    (motif4 rough_injectPair (by norm_num) ht)
    (near8 nt deep_injectPair rough_injectPair (by norm_num) ht)
    (CargoOn.agree hi)
    (agree8 (represented hz) deep_injectPair rough_injectPair (by norm_num) pair_motif mz)

variable {era : Hy Era} {r : Hy ℝ}

theorem collapse {a : Hy ℝ} (h : a ≺₀[coarse] 1) : a ≺[coarse] 1 := by price [h]

theorem Paid.tiny {x : Hy ℂ} (h : ‖x‖ ≺[coarse] 1) (lo : 1 ≲[coarse] r) :
    Paid i x r := by
  unfold Paid
  price [h,lo,Timing.W_amp (mark i),amp_low (mark i)]

structure Quota (r : Hy ℝ) : Prop where
  lo : N ^ (-1.95 * eps) ≲[faint] r

def Speed (i : HPane) (t : Hy RunField) (r : Hy ℝ) : Prop :=
  (N ^ (-1.4 * eps) ≲[faint] r) ∨
    (NarrowBlind i t ∧ HighBand (N ^ (zed / 50)) t)

theorem Quota.low (h : Quota r) : 1 ≲[coarse] r := by price [h.lo]

theorem Climate.soft_speed (he : Climate era) (hz : Representative i z)
    (ht : Player i t) (nt : RM.Near t i) (q : Quota r) (s : Speed i t r) :
    Paid i (echo era t - softTerm z z t) r := by
  rcases s with h | ⟨b,f⟩
  · exact (he.soft hz ht nt).symm.mono h
  · have n := (candidate hz).toSized.native_allowance
    exact (he.echo_high ht f (by price [q.lo])).sub (.tiny (soft_blind n n ht b) q.low)

theorem Climate.balance (he : Climate era) (hi : Significant i)
    (ht : Tested i t) (nt : RM.Near t i) (q : Quota r) (s : Speed i t r) :
    Paid i
      (cbra (wavePart t) (opPi (wavePart pairX)) +
      cbra (ellPart t) (ellFlip (ellPart pairX)) -
      cbra (injectPair t) incoming +
      potentialTerm incoming pairX pairX t + echo era t) r := by
  obtain ⟨z,hz⟩ := represent hi
  have crit : Paid i (Null.residual incoming z t) r := Paid.mono (residual_small hz ht) q.lo
  have a := represented hz
  have p := pair_acceptable
  have b := (candidate hz).toAcceptable
  refine (((he.soft_speed hz ht.toPlayer nt q s).sub crit).add (.tiny
    (collapse (PrincipalBounds.potential_agree Worthy.good.motif p b a p b a ht.toAcceptable nt))
    q.low) |>.sub (.tiny (force_represented hi hz ht.motif nt) q.low)).congr ?_
  refine (exact_weak ht.motif.conorm).mono fun h => ?_
  unfold Null.residual
  exact (add_eq_zero_iff_eq_neg.mp h) ▸ by abel

/-! ## Separating the forcing in the two slots -/

variable [KitCost]

theorem force_slots (ht : Motif 8 t) :
    Ev (cbra (injectPair t) incoming =
      cbra (wavePart t) (injectU† incoming) + cbra (ellPart t) (ellLift† incoming)) := by
  have f := Worthy.good.motif.conorm
  filter_upwards [inject_bar ht.conorm, inject_formula ht.cbar.conorm,
    KitCost.u.source.ready.law (wave_pass.motif ht).cbar.conorm f,
    rough_ellLift.ready.law (ell_pass.motif ht).cbar.conorm f] with _ h g u l
  unfold cbra
  rw [← h, g, sumLeft_cbar, sumRight_cbar, pair_add_left, u, l]

def rwave [UIdx] (x : Wave) : Wave := opPi x + phase.op x

def rell [UIdx] : CField EllIx := ellFlip (ellPart pairY) - ellLift† incoming

theorem Climate.balance_slots (he : Climate era) (hi : Significant i)
    (ht : Tested i t) (nt : RM.Near t i) (q : Quota r) (s : Speed i t r) :
    Paid i
      (cbra (wavePart t) (rwave (wavePart pairX) - injectU† incoming) +
      cbra (ellPart t) rell + echo era t) r := by
  refine (he.balance hi ht nt q s).congr ?_
  refine (force_slots ht.motif).mono fun h => ?_
  rw [h]
  unfold potentialTerm rwave rell phase
  rw [show ellPart pairY = ellPart pairX by
    rw [pairY_def, MatOp.ap_sub, ell_waveIn, sub_zero]]
  simp only [cbra, pair_add_right, pair_sub_right]
  abel

end

/-! ## The taper residual

In the leading-wave statement we allow, besides a dual path error,
an L² taper error on a prescribed interval. This error is effectively
small when measured with our weights.
-/

open MeasureTheory

section
open RM.Period
variable [TimeAPI] [BaseAPI] [GalaxyAPI]
  [Request] [Design] [Moment] [Tempo]
  {k : Bool} {f : ℝ → SField WaveIx}

theorem taper_loop (pos : 0 < Lamp.noon) (room : 2 * Lamp.noon < len / 2)
    (hf : Lamp.TaperTerm k f) :
    Lamp.loop f = byTime f := by
  apply byTime_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change f (fold t) = _
  rcases lt_or_ge t (len / 2) with h|h
  · rw [fold_self (by rwa [abs_of_pos ht.1])]
  have lp := len_pos
  have e : fold t = t - len := by
    rw [← fold_periodic.sub_eq t, fold, toIcoMod_eq_self]
    exact ⟨by linarith only [h], by linarith only [ht.2,lp]⟩
  rw [e]
  have a : f t = 0 := by
    by_contra g; linarith only [(hf.supp g).2,h,room]
  rw [a]
  by_contra g; linarith only [(hf.supp g).1,pos,ht.2]

theorem taper_tl (hf : Lamp.TaperTerm k f) : TL2 1 f := by
  refine .of_finite (.cont (continuous_pi hf.cont)) ?_
  obtain ⟨b,hb⟩ : BddAbove (Lamp.band k) := by cases k <;> exact bddAbove_Icc
  refine ((finite_slam_le b).prod Set.finite_univ).subset ?_
  rintro i ⟨t,h⟩
  exact ⟨hb (hf.spectrum t i h), trivial⟩

theorem taper_ball (pos : 0 < Lamp.noon) (room : 2 * Lamp.noon < len / 2)
    (hf : Lamp.TaperTerm k f) :
    Ball 1 (Lamp.loop f) (Lamp.timeSize f) := by
  have tl := taper_tl hf
  rw [taper_loop pos room hf]
  have eq := wnorm_byTime_sq tl
  rw [Lamp.timeSize]
  rw [timeVol, setIntegral_eq_integral_of_forall_compl_eq_zero] at eq
  · rw [← eq, Real.sqrt_sq (wnorm_nonneg _ _)]
    exact (fits_byTime tl).self
  · intro t ht
    have hz : f t = 0 := by
      by_contra g; exact ht ⟨pos.trans_le (hf.supp g).1, by linarith only [(hf.supp g).2,room,pos]⟩
    simp [hz]

theorem taper_tile (pos : 0 < Lamp.noon) (room : 2 * Lamp.noon < len / 2)
    (hf : Lamp.TaperTerm k f) {j : Pane}
    (far : ∀ t ∈ Set.Icc Lamp.noon (2 * Lamp.noon), 3 / 4 ≤ arc t (mark j)) :
    RM.tile j (Lamp.loop f) = 0 := by
  have s := tile_shutter j
  rw [taper_loop pos room hf, s.eq_scalar, scalarOp_time_byTime
    (a := fun t => tileFn j t) (s.periodic.comp Complex.ofReal)
    (Complex.continuous_ofReal.comp s.smooth.continuous) (taper_tl hf).each]
  refine (congrArg byTime (funext fun t => ?_)).trans (map_zero _)
  change (tileFn j t : ℂ) • f t = 0
  by_cases h : f t = 0
  · rw [h, smul_zero]
  rw [tileFn_zero (far t (hf.supp h)),Complex.ofReal_zero,zero_smul]

end

section
open Force

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Dial] [Fleet]
  [JointAPI] [BaseAPI] [TimeAPI] [GalaxyAPI] [RoughAPI] [ConAPI] [SplitAPI]
  [BrightSky]
  [Vessel] [Bench] [Cargo] [Tow] [Kit] [GraphAPI]
  [RawKit] [Stage] [Strip.Seed] [Tie] [RakeData]
  [Press] [Potentials] [Lamp] [Cups] [Soft.Aux] [Program] [Aurora] [WGeo.Yard]
  [Worthy] [Lit] [Ready] [ProgramOK] [PotentialOK]
  [FloorAPI] [FlameAPI] [LampSimple] [Dawn]

variable [AlignedAPI] [SplitDeepAPI] [BenchOK] [Leak.BandAPI] [SpectralAPI] [FlashGate]

variable [Shine] [PotentialAlgebra] [PrincipalBounds]
variable [TieSym] [Mosaic] [ImageOK]

variable [Channel] [Critical] [BlindAPI] [CargoOK] [FormAPI] [RunAPI]

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning] [Sealed] [KitCost]

variable {i : HPane}

theorem noon_pos : Ev (0 < Lamp.noon) := by
  have h : Ev (1 < N ∧ 0 < sigma) := by price [Timing.rates]
  exact h.mono fun g => div_pos (mul_pos chi_pos (Real.log_pos g.1)) g.2

theorem noon_half (full : Ev (tT = fullT)) :
    Ev (2 * Lamp.noon < Period.len / 2) := by
  filter_upwards [noon_room,full,Timing.room] with _ h eq g
  change _ < Yperiod / 2
  linarith only [g.1,g.2,L_pos,h,eq]

theorem taper_mu (full : Ev (tT = fullT)) (s : Hy ℝ)
    (hs : Ev (s ∈ Set.Icc Lamp.noon (2 * Lamp.noon))) :
    Ev (m * N ^ (0.89 * chi) ≤ mu s) := by
  have h : Ev (1 < N ∧ 0 < sigma ∧ 0.89 ≤ g) := by price [Timing.rates]
  filter_upwards [Timing.room,noon_pos,noon_room,full,hs,h] with u room pos le eq st ok
  have st' : s ∈ hearth :=
    ⟨by linarith only [pos,st.1,L_pos], by linarith only [st.2,pos,eq,le,L_pos]⟩
  rw [mu,room.slow_eq st',Real.rpow_def_of_pos N_pos]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) m_pos.le
  rw [mul_comm (Real.log N),mul_assoc]
  apply mul_le_mul ok.2.2 _ (mul_pos chi_pos (Real.log_pos ok.1)).le
    (le_trans (by norm_num) ok.2.2)
  exact (div_le_iff₀' ok.2.1).mp st.1

theorem taper_far (full : Ev (tT = fullT))
    (hi : ¬ W (mark i) * m ≲[faint] N ^ (-2 * eps))
    (j : HPane) (hj : Galaxy i j) :
    Ev (∀ t ∈ Set.Icc Lamp.noon (2 * Lamp.noon), 3 / 4 ≤ arc t (mark j)) := by
  by_contra h
  have g := ev_not.mpr h
  push Not at g
  obtain ⟨s,hs⟩ := ev_exists.mp g
  have a := Timing.drift (mark i) (mark j) (show Ev (arc _ _ ≤ _) by
    unfold Galaxy at hj
    price [hj])
  have b := Timing.drift (mark j) s (show Ev (arc _ _ ≤ _) by
    have e := hs.mono fun h => (arc_comm _ _).trans_lt h.2
    price [e])
  apply hi
  price [a,b,taper_mu full s (hs.mono fun x => x.1),Timing.envelope s]

theorem taper_paid (full : Ev (tT = fullT)) {k : Bool}
    {f : Hy (ℝ → SField WaveIx)} (hf : Ev (Lamp.TaperTerm k f))
    (hs : Lamp.timeSize f ≲[faint] 1) {x : Hy Wave}
    (hx : OBall faint 1 x 1) (nx : RM.Near x i) :
    Paid i ((m : ℂ) * pair x (Lamp.loop f)) (N ^ (-2 * eps)) := by
  have hy : OBall faint 1 (Lamp.loop f) 1 := by
    refine (RBall.of_ball ?_).trans hs
    filter_upwards [noon_pos,noon_half full,hf] with _ a b c using taper_ball a b c
  unfold Paid
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases hi : W (mark i) * m ≲[faint] N ^ (-2 * eps)
  · price [pair_le hx.fits hy.fits,hx.norm,hy.norm,hi]
  have bd : OBall coarse 1 (Lamp.loop f - 0) 1 := by
    simp only [sub_zero]; exact hy.mono (by price [])
  have a : Agree (Lamp.loop f) 0 i := by
    refine .of_tile bd fun j hj => .congr .zero ?_
    filter_upwards [noon_pos,noon_half full,hf,taper_far full hi j hj] with _ p r h g
    rw [sub_zero,taper_tile p r h g]
  have t := a.pair nx bd (hx.mono (by price []))
  simp only [sub_zero] at t
  price [t, Timing.envelope (mark i)]

structure Look (i : HPane) (x : Hy Wave) : Prop where
  fits : Ev (Fits (full 1) x)
  ball : OBall faint 1 x 1
  path : X opPath x ≲[faint] 1
  near : RM.Near x i

variable {x : Hy Wave}

theorem dual_paid (hx : Look i x) {y : Hy Wave} {k : Bool} (hy : Lamp.SmallDual k y) :
    Paid i ((m : ℂ) * pair x y) (N ^ (-2 * eps)) := by
  have p : Ev (‖pair x y‖ ≤ X opPath x * Lamp.error k) := by
    filter_upwards [hx.fits,hy] with _ h g using ((XdualG_iff _ _ g.1).mpr g.2).2 _ h
  unfold Paid
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  unfold Lamp.error at p
  cases k <;> simp only [Bool.false_eq_true, ↓reduceIte] at p <;>
    price [p,hx.path,Timing.envelope (mark i)]

theorem beam_paid (hx : Look i x) (k : Bool) :
    Paid i ((m : ℂ) * pair x (rwave (beam k) - Lamp.loop (drive k))) (N ^ (-2 * eps)) := by
  by_cases full : Ev (tT = fullT)
  · obtain ⟨w,h,s,e⟩ := (flame k).residual
    refine ((dual_paid hx e).add (taper_paid full h s hx.ball hx.near)).congr ?_
    refine .of_forall (by intro; rw [← mul_add, ← pair_add_right, sub_add_cancel]; rfl)
  · have short := ev_not.mpr full
    refine Paid.zero.congr ?_
    filter_upwards [beam_zero short k,drive_zero short k] with _ h g
    rw [h,g,loop_zero,rwave,map_zero,map_zero,sub_zero,add_zero,pair_zero_right,mul_zero]

theorem front_paid (hx : Look i x) :
    Paid i (pair x (rwave frontA - injectU† incoming + kindling)) (N ^ (-2 * eps)) := by
  refine (((beam_paid hx false).add (beam_paid hx true)).sub
    (Paid.tiny (pair_tiny (hx.ball.mono (by price [])) ProgramOK.pieces.split)
      (by price []))).congr ?_
  refine front_eq.mono fun h => ?_
  rw [h, ← pair_rsmul_right, ← pair_rsmul_right, ← pair_add_right, ← pair_sub_right]
  refine congrArg (pair _) ?_
  simp only [rwave, MatOp.ap_smul, MatOp.ap_add, smul_add, smul_sub]
  abel

def loss [UIdx] : Wave :=
  rwave (wavePart pairY) - kindling

theorem Climate.law_paid {era : Hy Era} (he : Climate era)
    {t : Hy RunField} (hi : Significant i)
    (ht : Tested i t) (nt : RM.Near t i) (hx : Look i (cbar (wavePart t)))
    {r : Hy ℝ} (q : Quota r) (s : Speed i t r) :
    Paid i (cbra (wavePart t) loss + cbra (ellPart t) rell + echo era t) r := by
  refine ((he.balance_slots hi ht nt q s).sub
    ((front_paid hx).mono (by price [q.lo]))).congr ?_
  refine .of_forall ?_
  intro
  unfold cbra loss
  rw [pairY_def, MatOp.ap_sub, wave_waveIn]
  simp only [rwave, MatOp.ap_sub, pair_add_right, pair_sub_right]
  abel

end

/-! ## Recovering tests with arbitrary frequencies

For the balance law we needed tests with temporal confinement.
To apply to arbitrary wave tests we will split them; the (very)
high tail doesn't require a critical gradient estimate. In fact on
the relevant window the retained terms have limited frequency width.
Here are helpers about frequency confinement.
-/

section
variable {I : Type}

def above [Period] (p : ℝ) (x : CField I) : CField I :=
  fun i => if p < lam i.1 then x i else 0

theorem midpoint [Period] {x : CField I} {a b r : ℝ}
    (hx : Ball 1 x a) (hy : Ball (full (r + r)) x b) :
    Ball (full r) x (Real.sqrt (a*b)) := by
  have nn := mul_nonneg hx.nonneg hy.nonneg
  refine ⟨Real.sqrt_nonneg _, fun s => ?_⟩
  rw [Real.sq_sqrt nn]
  apply le_of_sq_le_sq _ nn
  simp_rw [show ∀ i, ((full r) i * ‖x i‖)^2 =
      (1 : Wt (CIdx × I)) i * ‖x i‖ * ((full (r+r)) i * ‖x i‖)
      from fun i => by rw [Wt.one_apply,full_apply,full_apply,Real.rpow_add (lam_pos _)]; ring]
  rw [mul_pow]
  exact (s.sum_mul_sq_le_sq_mul_sq ..).trans
    (mul_le_mul (hx.2 _) (hy.2 _) (by positivity) (sq_nonneg a))

variable [Request] [Design] [Scene] {p q A : Hy ℝ} {x : Hy (CField I)}

theorem moot_full {r : ℝ} (hx : Moot x) (hf : OBall coarse (full (r+r)) x 1) :
    RBall coarse.Little (full r) x 1 := by
  have h := (hx.fits.and hf.fits).mono fun h => midpoint h.1.self h.2.self
  refine RBall.iff.mpr ⟨h.mono fun h => h.fits, ?_⟩
  aprice [h.mono (fun h => h.wnorm_le),hx.norm,hf.norm,
    show Ev (0 ≤ wnorm (full r) x ∧ 0 ≤ wnorm 1 x ∧ 0 ≤ wnorm (full (r+r)) x)
      from .of_forall ⟨wnorm_nonneg ..,wnorm_nonneg ..,wnorm_nonneg ..⟩]

theorem moot_above {r : ℝ} (hx : Confined lam p x)
    (hf : OBall coarse (full (r+r)) x 1) :
    RBall coarse.Little (full r) (above p x) 1 := by
  refine moot_full hx (hf.dom fun i => ?_)
  have e : Ev (‖above p x i‖ ≤ ‖x i‖) :=
    .of_forall (by intro; unfold above; split <;> simp)
  aprice [e]

theorem below_full {r : ℝ} {b : Budget} (hx : OBall b 1 x A)
    (hp : Ev (0 < p)) (hr : 0 ≤ r) :
    OBall b (full r) (x - above p x) (p ^ r * A) := by
  apply hx.dom_mul
  intro i
  simp only [full_apply,Wt.one_apply,one_mul,Pi.sub_apply]
  by_cases h : Ev (p < lam i.1)
  · have e : Ev (above p x i = x i) := h.mono fun g => ite_eq_left g
    have z : Ev (‖x i - above p x i‖ = 0) := e.mono fun g => by simp [g]
    aprice [z]
  · have e := ev_not.mpr h
    have z : Ev (‖x i - above p x i‖ = ‖x i‖) := e.mono fun g => by rw [above, ite_eq_right g, sub_zero]
    aprice [e,z,hp,hr,show Ev (0 < lam i.1) from .of_forall (lam_pos _)]

theorem above_full {r : ℝ} {b : Budget} (hx : OBall b (full r) x A)
    (hp : Ev (0 < p)) (hr : 0 ≤ r) :
    OBall b 1 (above p x) (p ^ (-r) * A) := by
  apply hx.dom_mul
  intro i
  simp only [full_apply,Wt.one_apply,one_mul]
  by_cases h : Ev (p < lam i.1)
  · have z : Ev (‖above p x i‖ = ‖x i‖) := h.mono fun g => by rw [above, ite_eq_left g]
    aprice [z,h,hp,hr]
  · have z : Ev (‖above p x i‖ = 0) := (ev_not.mpr h).mono fun g =>
      by rw [above, ite_eq_right g, norm_zero]
    aprice [z]

theorem confined_of_full (hp : Ev (0 < p)) (hq : Ev (0 < q)) (gap : p ≺[faint] q)
    (a : A ≲[coarse] 1)
    (step : ∀ n : ℕ, OBall faint (full n) x (p ^ n * A)) :
    Confined lam q x := by
  have h (n : ℕ) : OBall faint 1 (above q x) ((p/q)^n * A) :=
    (above_full (step n) hq (by positivity)).trans (by aprice [hq])
  have s : wnorm 1 (above q x) ≺[coarse] 1 :=
    tiny_of_steps (by aprice [hp,hq]) (by aprice [gap,hq]) a (fun n => (h n).norm)
  change Moot (above q x)
  exact RBall.iff.mpr ⟨(h 0).fits,by aprice [s]⟩

theorem shifted_confined [Fintype I] [RoughAPI] {T : Hy (COp I I)}
    (ht : Shift .base 1 1 .F .F T)
    (hx : Confined lam p x) (hb : OBall coarse 1 x 1) (hf : OBall coarse (full 2) x 1)
    (hp : Ev (0 < p)) (hq : Ev (0 < q)) (size : p ≲[coarse] 1)
    (gap : p ≺[faint] q) :
    Confined lam q (T x) := by
  have bd : OMB coarse (full 1) 1 T 1 := by
    simpa using (ht.mono_budget coarse.base_le).omb (s := 1) (t := 0) (by norm_num)
  have m : Moot (T (above p x)) := by
    have h := moot_above (r := 1) hx (by norm_num; exact hf)
    exact (bd.ap_right h).trans (by aprice [])
  have c : Confined lam q (T (x - above p x)) := by
    refine confined_of_full hp hq gap (A := p * wnorm 1 x) (by aprice [size,hb.norm]) ?_
    intro n
    have low := below_full (b := faint) (RBall.of_ball (hb.fits.mono fun h => h.self)) hp
      (r := n + 1) (by positivity)
    exact (((ht.mono_budget faint.base_le).omb (t := n) le_rfl).ap_right low).trans
      (by aprice [hp])
  exact (c.add (.of_moot m)).congr
    (.of_forall (by intro; rw [MatOp.ap_sub,sub_add_cancel]))

theorem oppose {f : Hy (CIdx → ℝ)} {y : Hy (CField I)} (hb : OBall coarse 1 x 1)
    (supp : Ev (∀ j, x j ≠ 0 → p < f j.1))
    (hy : Confined f p y) :
    ‖pair x y‖ ≺[coarse] 1 := by
  let z : Hy (CField I) := fun j => if p < f j.1 then y j else 0
  have a : Ev (‖pair x y‖ = ‖pair x z‖) := by
    refine supp.mono fun h => ?_
    unfold pair
    congr 2
    funext j
    by_cases n : x j = 0
    · simp [n]
    · simp [z,h _ n]
  price [a,pair_tiny hb (show Moot z from hy)]

end

section
variable [Request] [Design] [Scene] {I : Type}
  {p q : Hy ℝ} {x : Hy (CField I)}

/-- Exact lower frequency threshold. -/
def High (p : Hy ℝ) (x : Hy (CField I)) : Prop :=
  Ev (∀ j, lam j.1 < p → x j = 0)

theorem High.slower (hx : High p x) (pq : Ev (q ≤ p)) : High q x :=
  (hx.and pq).mono fun h _ hj => h.1 _ (hj.trans_le h.2)

theorem High.band (hx : High p x) : HighBand p x :=
  Confined.of_supp (hx.mono fun h _ hj => h _ (neg_lt_neg_iff.mp hj))

variable [Swap I]

theorem High.bar (hx : High p x) : High p (cbar x) := by
  refine hx.mono fun h j hj => ?_
  have e := BarEven.full 1 j
  simp only [full_apply, Real.rpow_one] at e
  have z := h _ (e.trans_lt hj)
  change cbar x j = 0
  rw [cbar_apply,barOp_apply]
  change _ * (starRingEnd ℂ) (x (cbarSigned.idx j)) = _
  change x _ = _ at z
  rw [z,map_zero,mul_zero]

open scoped Matrix.Norms.Elementwise

theorem near_bar [Fintype I] [ConAPI] [RoughAPI] [BaseAPI] [GalaxyAPI] [BrightSky]
    {i : HPane} (hx : Motif 8 x) (hn : RM.Near x i) :
    RM.Near (cbar x) i := by
  have c := Coeff.const_std (b := .base) (Swap.matrix (I := I))
  have p := Pass.smooth c.smooth_matrixOp (deep_matrixOp c.memLp)
  exact (p.near hx.bar hn.bar).congr
    (.of_forall (by intro; rw [cbar_eq,swapOp_eq]))

end
section
variable [Request] [Design] [Scene] [Sparse] [Press] [PressAPI] [RoughAPI]

theorem jump [UIdx] (small : N ^ (-0.8 : ℝ) ≤ 1/64)
    {v : PartVeil} {j i} (h : Press.CShiftOK v j i) :
    lam j.1 ≤ 4 * lam i.1 := by
  have vp : 0 ≤ v.p := (Real.rpow_pos_of_pos N_pos _).le.trans h.high
  have size := mul_le_mul_of_nonneg_left small vp
  have a := (abs_sub_abs_le_abs_sub _ _).trans h.djump
  have b := (abs_le.mp h.jump).2
  have l : lam j.1 ≤ |tau j.1.1| + slam j.1.2 := by
    have s := slam_pos j.1.2
    apply le_of_sq_le_sq _ (by positivity)
    rw [lam_sq, add_sq, sq_abs]
    linarith only [show 0 ≤ 2 * |tau j.1.1| * slam j.1.2 by positivity]
  linarith only [a,b,l,h.band_in.1,size,slam_le_lam i.1,
    (abs_tau_le _).trans (tlam_le_lam i.1),lam_pos i.1]

theorem press_confined {p : Hy ℝ} {x : Hy Wave} (hx : Confined lam p x)
    {v : Hy Veil} (hv : Veil.Basic v) :
    Confined lam (4 * p) (v.op x) := by
  refine hx.map (PressAPI.shift hv).l2 ?_
  have s : Ev (N ^ (-0.8 : ℝ) ≤ 1/64) := by price []
  filter_upwards [PressAPI.rules,s] with u r small j i n gt
  obtain ⟨_,_,h⟩ := r.veil_op v n
  linarith only [jump small h,gt]

end

open Force

variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [Dial] [Fleet]
  [JointAPI] [BaseAPI] [TimeAPI] [GalaxyAPI] [RoughAPI] [ConAPI] [SplitAPI]
  [BrightSky]
  [Vessel] [Bench] [Cargo] [Tow] [Kit] [GraphAPI]
  [RawKit] [Stage] [Strip.Seed] [Tie] [RakeData]
  [Press] [Potentials] [Lamp] [Cups] [Soft.Aux] [Program] [Aurora] [WGeo.Yard]
  [Worthy] [Lit] [Ready] [ProgramOK] [PotentialOK]
  [FloorAPI] [FlameAPI] [LampSimple] [Dawn]

variable [AlignedAPI] [SplitDeepAPI] [BenchOK] [Leak.BandAPI] [SpectralAPI] [FlashGate]

variable [Shine] [PotentialAlgebra] [PrincipalBounds]
variable [TieSym] [Mosaic] [ImageOK]

variable [Channel] [Critical] [BlindAPI] [CargoOK] [FormAPI] [RunAPI]

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning] [Sealed] [KitCost] [KitBasic] [PressAPI]

/-! ## Ceilings and local replacement for the residual wave -/

variable {i : HPane}

def ledge [UIdx] (i : Pane) (δ : ℝ) : ℝ :=
  P (mark i) * N ^ (-δ * b)

attribute [scoped price_def] ledge

theorem pair_ceiling (hi : Significant i) :
    TimeConfined (ledge i 0.19) (Wide i pairX) := by
  obtain ⟨z,h⟩ := represent hi
  have t : TimeConfined (ledge i 0.19) z :=
    h.bw.timeConfined (by unfold Leak.bootP; price []) (by price [])
  exact (t.sub (.of_moot h.moot)).congr (.of_forall (by intro; rw [sub_sub_cancel]))

theorem y_ceiling (hi : Significant i) :
    TimeConfined (ledge i 0.19) (Wide i pairY) :=
  ((pair_ceiling hi).sub ((spark_confined i).time.mono (by price []))).congr
    (.of_forall (wide_y i).symm)

theorem full8 {x : Hy RunField} (hx : Acceptable x) {r : ℝ} (hr : r ≤ 8) :
    OBall coarse (full r) (wavePart x) 1 := by
  have hi := oball_full_of_cone (by norm_num) hx.cone (wave_pass.motif hx.motif).temp
  norm_num at hi
  refine hi.wmono fun j => ?_
  simp only [full_apply]
  aprice [hr,show Ev (1 ≤ lam j.1) from .of_forall (one_le_lam _)]

theorem y_ceiling_wave (hi : Significant i) :
    Confined lam (ledge i 0.18) (wavePart (Wide i pairY)) :=
  (TimeConfined.lam_bound (y_ceiling hi).fst (by norm_num) (y_size i).cone).mono (by price [])

theorem y_image (hi : Significant i) :
    Confined lam (ledge i 0.16) (rwave (wavePart (Wide i pairY))) :=
  let a := (y_size i).toAcceptable
  (shifted_confined KitCost.pi.shift (y_ceiling_wave hi) (wave_pass.motif a.motif).ball
    (full8 a (by norm_num)) (by price []) (by price [])
    (by price [P_coarse (mark i)]) (by price [])).add
    ((press_confined (y_ceiling_wave hi) pilot.1).mono (by price []))

theorem y_agree (i : HPane) : Agree pairY (Wide i pairY) i :=
  (agree_Wide i y_motif.ball).symm

theorem pi_bound : OMB coarse (Lane.F.wt 1) 1 opPi 1 := by
  simpa using (KitCost.pi.shift.mono_budget coarse.base_le).omb (s := 1) (t := 0) (by norm_num)

variable {x y t : Hy RunField}

theorem pi_coarse (hx : Acceptable x) :
    OBall coarse 1 (opPi (wavePart x)) 1 :=
  (pi_bound.ap_right (full8 hx (by norm_num))).trans (by price [])

theorem rwave_coarse (hx : Acceptable x) :
    OBall coarse 1 (rwave (wavePart x)) 1 :=
  (pi_coarse hx).add (((PressAPI.shift pilot.1).l2.ap_right (wave_pass.motif hx.motif).ball).trans
    (by price []))

theorem pi_agree (hx : Acceptable x) (hy : Acceptable y) (a : Agree x y i) :
    Agree (opPi (wavePart x)) (opPi (wavePart y)) i :=
  (wave_pass.agree hx.motif hy.motif a).op_high KitCost.pi_deep pi_bound
    ((full8 (r := 2) hx (by norm_num)).sub (full8 hy (by norm_num))) (by norm_num) (by norm_num)

variable {r : Hy ℝ}

theorem rwave_change (hx : Acceptable x) (hy : Acceptable y) (a : Agree x y i)
    (ht : Acceptable t) (nt : RM.Near t i) (lo : 1 ≲[coarse] r) :
    Paid i (cbra (wavePart t) (rwave (wavePart x)) - cbra (wavePart t) (rwave (wavePart y))) r := by
  have m := wave_pass.motif ht.motif
  have p := (pi_agree hx hy a).pair (near_bar m (wave_pass.near ht.motif nt))
    ((pi_coarse hx).sub (pi_coarse hy)) m.cbar.ball
  have v := PrincipalBounds.potential_agree Worthy.good.motif pair_acceptable pair_acceptable
    (.refl _ _) hx hy a ht nt
  refine ((Paid.tiny p lo).add (.tiny (collapse v) lo)).congr (.of_forall ?_)
  intro
  simp only [potentialTerm,cbra,rwave,phase,pair_add_right,pair_sub_right]
  abel

theorem cheap (hi : ¬ Significant i) {x : Hy ℂ} (h : ‖x‖ ≲[coarse] 1) (lo : 1 ≲[coarse] r) :
    Paid i x r := by
  unfold Paid
  unfold Significant at hi
  price [hi,h,lo]

theorem pair_cost {I : Type} {x y : Hy (CField I)} {b : Budget} {A B : Hy ℝ}
    (hx : OBall b 1 x A) (hy : OBall b 1 y B) : ‖pair x y‖ ≲[b] A * B := by
  aprice [pair_le hx.fits hy.fits,hx.norm,hy.norm]

theorem cbra_cost {I : Type} [Swap I] {x y : Hy (CField I)}
    (hx : OBall coarse 1 (cbar x) 1) (hy : OBall coarse 1 y 1) :
    ‖cbra x y‖ ≲[coarse] 1 := by simpa [cbra] using pair_cost hx hy

theorem cbra_high {I : Type} [Swap I] {x y : Hy (CField I)} {p q : Hy ℝ}
    (hx : OBall coarse 1 (cbar x) 1)
    (high : High q x) (hy : Confined lam p y) (gap : Ev (p < q)) :
    ‖cbra x y‖ ≺[coarse] 1 :=
  oppose hx ((gap.and high.bar).mono fun h _ n =>
    lt_of_not_ge fun l => n (h.2 _ (l.trans_lt h.1))) hy

theorem Paid.launch {x y : Hy ℂ} (h : Paid i (x - y) r) (g : Paid i y r) :
    Paid i x r :=
  (h.add g).congr (.of_forall (sub_add_cancel ..))

theorem rwave_high (ht : Acceptable t) (nt : RM.Near t i)
    (hi : High (ledge i 0.15) (wavePart t)) (lo : 1 ≲[coarse] r) :
    Paid i (cbra (wavePart t) (rwave (wavePart pairY))) r := by
  have b := (wave_pass.motif ht.motif).cbar.ball
  by_cases sig : Significant i
  · have a := rwave_change y_acceptable (y_size i).toAcceptable (y_agree i) ht nt lo
    exact a.launch (.tiny (cbra_high b hi (y_image sig) (by price [])) lo)
  · exact cheap sig (cbra_cost b (rwave_coarse y_acceptable)) lo

theorem full_lower {I : Type} {x : Hy (CField I)} {A : Hy ℝ} {b : Budget} {r s : ℝ}
    (hx : OBall b (full r) x A) (le : s ≤ r) :
    OBall b (full s) x A := by
  refine hx.wmono fun j => ?_
  simp only [full_apply]
  aprice [le,show Ev (1 ≤ lam j.1) from .of_forall (one_le_lam _)]

theorem kindling_low : Confined lam (N ^ (zed / 40)) kindling :=
  .of_supp (ProgramOK.pieces.low_freq.mono fun h _ g => h _ g.le)

theorem kindling_coarse : OBall coarse 1 kindling 1 := by
  simpa using full_lower ProgramOK.pieces.low_score.bound (s := 0) (by norm_num)

theorem loss_coarse : OBall coarse 1 loss 1 :=
  (rwave_coarse y_acceptable).sub kindling_coarse

theorem flip_pass : Pass ellFlip := .smooth smooth_ellFlip deep_ellFlip

theorem ell_force : Motif 8 (ellLift† incoming) :=
  Worthy.good.motif.rough₁ (rough_ellLift.dag.mono_budget coarse.base_le)

theorem rell_motif : Motif 8 rell :=
  (flip_pass.motif (ell_pass.motif y_motif)).sub ell_force

variable {era : Hy Era}

theorem Climate.echo_coarse (he : Climate era) (ht : Player i t) :
    ‖echo era t‖ ≲[coarse] 1 := by
  simp only [echo, norm_smul, Real.norm_eq_abs]
  price [ImageOK.low_era ht he.cheap,he.cheap.cost]

theorem look_of_player (ht : Player i t) (nt : RM.Near t i) :
    Look i (cbar (wavePart t)) := by
  have m := wave_pass.motif ht.motif
  have n := wave_pass.near ht.motif nt
  have f := (full8 ht.toAcceptable (r := 1) (by norm_num)).fits
  have g := f.mono fun h => h.cbar (.full _)
  have eq := (Xr_cbar.and f).mono fun h => h.1 1 _ h.2
  have h : X opPath (cbar (wavePart t)) ≲[faint] 1 := by
    have u := (Sized.of_player ht).wave
    unfold X at u ⊢
    price [u,eq]
  refine ⟨g,RBall.iff.mpr ⟨m.cbar.ball.fits,?_⟩,h,near_bar m n⟩
  unfold X at h
  price [g.mono (fun h => wnorm_le_Xr opPath 1 h),h,
    show Ev (0 ≤ wnorm 1 (cbar (wavePart t))) from .of_forall (wnorm_nonneg ..)]

/-- Balance for any admissible, near test with a temporal ceiling. -/
theorem Climate.ceiling (he : Climate era) (ht : Tested i t) (nt : RM.Near t i)
    (q : Quota r) (s : Speed i t r) :
    Paid i (cbra (wavePart t) loss + cbra (ellPart t) rell + echo era t) r := by
  by_cases hi : Significant i
  · exact he.law_paid hi ht nt (look_of_player ht.toPlayer nt) q s
  refine Paid.add (Paid.add ?_ ?_) (Epoch.cheap hi (he.echo_coarse ht.toPlayer) q.low)
  · exact Epoch.cheap hi (cbra_cost (wave_pass.motif ht.motif).cbar.ball loss_coarse) q.low
  · exact Epoch.cheap hi (cbra_cost (ell_pass.motif ht.motif).cbar.ball rell_motif.ball) q.low

/-! ## Faster balance on hard waves -/

def Pure (t : Hy RunField) : Prop := Ev (ellPart t = 0)

theorem Pure.high (pt : Pure t) (h : High r (wavePart t)) : High r t := by
  refine (pt.and h).mono fun g => ?_
  rintro ⟨j,k|k⟩ hj
  · exact (sumLeft_ap t (j,k)).symm.trans (g.2 _ hj)
  · exact (sumRight_ap t (j,k)).symm.trans (congrFun g.1 (j,k))

theorem cone_bar [UIdx] {w : ℝ} {z : Wave} (h : InCone w z) :
    InCone w (cbar z) := by
  have e := cbarMat_ap_cbar (x := z) (.of_rowFin (rowFin_coneCut w))
  rwa [cbarMat_coneCut,h] at e

theorem wave_support [UIdx] {t : RunField} {j : CIdx × RunIx}
    (c : InCone 0.3 (wavePart t)) (pt : ellPart t = 0) (n : cbar t j ≠ 0) :
    lam j.1 ≤ 7 * |tau j.1.1| := by
  rcases j with ⟨j,k|k⟩
  · have n' : sumLeft (cbar t) (j,k) ≠ 0 := by rwa [sumLeft_ap]
    rw [sumLeft_cbar] at n'
    exact ((cone_bar c).support_lam (by norm_num) n').1
  · exfalso
    apply n
    rw [← sumRight_ap (cbar t) (j,k),sumRight_cbar,pt,map_zero]
    rfl

/-- Beyond this frequency in the wave tests, even the balance term
with soft test slot is negligible. -/
def fast [UIdx] : ℝ := m⁻¹ * N ^ (-0.5 : ℝ)

attribute [scoped price_def] fast

theorem wave_blind (i : HPane) (pt : Pure t) (ht : Acceptable t) (h : High fast (wavePart t)) :
    NarrowBlind i t := by
  intro y byy
  have c : TimeConfined (fast/8) y :=
    byy.timeConfined (by price [Timing.P_upper (mark i)]) (by price [])
  have p : Ev (0 < fast) := by price []
  refine Or.inr (oppose ht.motif.cbar.ball ?_ c)
  filter_upwards [p,pt,ht.cone,(pt.high h).bar] with u pos e cone hi j n
  have f : fast ≤ lam j.1 := le_of_not_gt fun l => n (hi _ l)
  linarith only [wave_support cone e n,f,pos]

theorem wave_speed (pt : Pure t) (ht : Acceptable t)
    (s : (N ^ (-1.4 * eps) ≲[faint] r) ∨ High fast (wavePart t)) :
    Speed i t r :=
  s.imp_right fun h =>
    ⟨wave_blind i pt ht h, ((pt.high h).slower (by price [])).band⟩

theorem Climate.wave_ceiling (he : Climate era) (ht : Tested i t) (pt : Pure t)
    (nt : RM.Near t i) (q : Quota r)
    (s : (N ^ (-1.4 * eps) ≲[faint] r) ∨ High fast (wavePart t)) :
    Paid i (cbra (wavePart t) loss + echo era t) r :=
  (he.ceiling ht nt q (wave_speed pt ht.toAcceptable s)).congr
    (pt.mono fun h => by rw [h]; simp only [cbra,map_zero,pair_zero_left,add_zero])

theorem Climate.wave_high (he : Climate era) (ht : Player i t) (pt : Pure t)
    (nt : RM.Near t i) (q : Quota r) (hi : High (ledge i 0.15) (wavePart t)) :
    Paid i (cbra (wavePart t) loss + echo era t) r := by
  have p := Timing.P_lower (mark i)
  have a := rwave_high ht.toAcceptable nt hi q.low
  have b := cbra_high (wave_pass.motif ht.motif).cbar.ball hi kindling_low (by price [p])
  have c : HighBand (N ^ (zed / 50)) t := ((pt.high hi).slower (by price [p])).band
  exact ((a.sub (.tiny b q.low)).congr
    (.of_forall (by intro; rw [loss,cbra,cbra,cbra,pair_sub_right]))).add
    (he.echo_high ht c (by price [q.lo]))

/-! ## Wave frequency split -/

variable {p : Hy ℝ}

theorem high_cut {I : Type} (x : Hy (CField I)) (hp : Ev (0 < p)) :
    High p (hicut p x) :=
  hp.mono fun h _ hj => hicut_zero h x hj.le

theorem cut_pass {I : Type} [Fintype I] (hp : Ev (1 ≤ p)) :
    Pass (hicut (I := I) p) := by
  classical
  exact .smooth (principal_hicut (by price [hp])).smooth (deep_hicut hp)

theorem Pure.cut (pt : Pure t) (p : Hy ℝ) : Pure (hicut p t) :=
  pt.mono fun h => by rw [sumRight_hicut,h,map_zero]

theorem Pure.sub (px : Pure x) (py : Pure y) : Pure (x - y) :=
  (px.and py).mono fun h => by rw [MatOp.ap_sub,h.1,h.2,sub_zero]

theorem High.cut_low (hi : High r (wavePart t)) (p : Hy ℝ) :
    High r (wavePart (t - hicut p t)) :=
  hi.mono fun h j e => by
    beta_reduce at *
    rw [MatOp.ap_sub,Pi.sub_apply,sumLeft_hicut,hicut_apply,h j e,mul_zero,sub_zero]

theorem cut_wave (hp : Ev (0 < p)) (t : Hy RunField) :
    High p (wavePart (hicut p t)) :=
  (high_cut (wavePart t) hp).mono fun h => by beta_reduce at *; rwa [sumLeft_hicut]

variable [WGeo.YardOptics] [WGeo.Ray.FlowTheory]

/-- Weighted wave equation for tests with **no** ceiling assumption.
The echo is the low-slot response measured from the leading ray density.
We have a gain even for medium frequencies; for hard frequencies we can
use a better quota as the low slot is blind to the test. -/
theorem Climate.wave (he : Climate era) (ht : Player i t) (pt : Pure t)
    (nt : RM.Near t i) (q : Quota r)
    (s : (N ^ (-1.4 * eps) ≲[faint] r) ∨ High fast (wavePart t)) :
    Paid i (cbra (wavePart t) loss + echo era t) r := by
  have h : Ev (1 ≤ ledge i 0.15) := by price [Timing.P_lower (mark i)]
  have e := Sized.of_player ht
  have f := e.high h
  have g := (e.sub f).tested (.of_freq (by price [h]) (by price []) (low_band h t))
  have n := (cut_pass h).near ht.motif nt
  have w := pt.cut (ledge i 0.15)
  have a := he.wave_ceiling g (pt.sub w) (nt.sub n) q
    (s.imp_right fun h => h.cut_low _)
  have b := he.wave_high f.player w n q (cut_wave (by price [h]) t)
  refine (a.add b).congr ((he.echo_add g.toPlayer f.player).mono fun eq => ?_)
  rw [add_add_add_comm, ← eq,sub_add_cancel,MatOp.ap_sub]
  unfold cbra
  rw [map_sub,pair_sub_left,sub_add_cancel]

/-! ## Wave visitors -/

structure Visit (i : HPane) (z : Hy Wave) : Prop where
  motif : Motif 8 z
  cone : Ev (InCone 0.3 z)
  tt : Ev (IsTT z)
  near : RM.Near z i
  bound : X opPath z ≲[faint] 1

variable {z : Hy Wave}

theorem Visit.player (h : Visit i z) : Player i (waveIn z) :=
  (wave_sized h.motif h.cone h.tt h.near.around h.bound).player

theorem Visit.near_in (h : Visit i z) : RM.Near (waveIn z) i :=
  waveIn_pass.near h.motif h.near

theorem pure_waveIn (z : Hy Wave) : Pure (waveIn z) :=
  .of_forall (ell_waveIn z)

theorem High.round (h : High r z) : High r (wavePart (waveIn z)) :=
  h.mono fun g => by beta_reduce; rwa [wave_waveIn]

theorem Climate.visit (he : Climate era) (h : Visit i z) (q : Quota r)
    (s : (N ^ (-1.4 * eps) ≲[faint] r) ∨ High fast z) :
    Paid i (cbra z loss + echo era (waveIn z)) r :=
  (he.wave h.player (pure_waveIn z) h.near_in q (s.imp_right High.round)).congr
    (.of_forall (by intro; rw [wave_waveIn]))

end Front.Epoch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
