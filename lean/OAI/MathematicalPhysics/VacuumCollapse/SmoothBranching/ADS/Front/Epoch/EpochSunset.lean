module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastFrontEpochBalance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenProtocol
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIDispersionBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsRainLink
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPICalibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIConeDeep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRecovery

/-!
# Attenuation, restoration of front approximation and closure

Use high-frequency wave tests in the balance law. At high
test frequencies the echoed soft term is small; in the hardest band
the error quota itself is smaller. This feeds into the yearly attenuation
estimate. For the elliptic slot we give a direct argument.

Compare ADS `yearly`. As for the balance law we allow either bootstrap
or the starting edge. This gives strict recovery of the approximation
score; no hypothesis about vanishing of the terminal readout is needed
at this stage.

* Result for the score: `makeRestoreApprox`.
* Also, with this attenuation we can drop the potential acting on
  the remainder in the weak equation (`Climate.soft_balance`).
* And at the screen we have sufficient accuracy of the leading
  wave in physical variables; this feeds the density protocol
  (`Climate.report`).
* For assembly we also pass in the dispersion estimate (`makeShine`).

After this we have calibration (`makeReadingOK`) and closure (`makeRestoreX`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Keep shared context of infrastructure/estimates across internal lemmas.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped Ultra.Auction
open Ultra RM Years Micro Action Null
open scoped FastInstances FastInstances.Normed
open scoped Years.TimePrice Rates

/-! ## Collecting estimates over a wide set -/

section
variable [Request] [Design] [Scene] [Sparse] [Pace] [Timing] [GalaxyAPI]
  [Span] [GoodSpan] {i j : HPane}

def Attends (i j : HPane) : Prop := Ev (j ∈ wideSet i)

theorem Attends.transfer (h : Attends i j) :
    Ev (P (mark i) ≤ 2 * P (mark j) ∧ W (mark i) ≤ 2 * W (mark j)) := by
  have g := (show Ev _ from h).mono fun hj => (mem_wideSet _ _).mp hj
  price [Timing.drift (mark i) (mark j) (show Ev (arc _ _ ≤ _) by price [g])]

theorem crowd (i : HPane) : Nat.cast (wideSet i).card ≲[faint] 1 := by
  have e : Ev (Nat.cast (wideSet i).card ≤ Yperiod + 1) := by
    refine .of_forall ?_
    intro
    have n : (wideSet i).card ≤ paneCount :=
      (wideSet i).card_le_univ.trans (by rw [Fintype.card_fin])
    exact (Nat.cast_le.mpr n).trans (Nat.ceil_lt_add_one Period.len_pos.le).le
  price [e,Yperiod_bounds,M_faint,show Ev ((0:ℝ) ≤ Nat.cast (wideSet i).card)
    from .of_forall (Nat.cast_nonneg _)]

theorem wide_bill (part : [UIdx] → Pane → ℝ) {cost r : Hy ℝ}
    (sum : Ev (0 ≤ cost ∧ cost ≤ ∑ j ∈ wideSet i, part j))
    (one : ∀ j : HPane, Attends i j → W (mark j) * part j ≲[faint] r) :
    W (mark i) * cost ≲[faint] r := by
  have h [UIdx] : (wideSet i).Nonempty :=
    ⟨i,(mem_wideSet i i).mpr (by rw [arc_self]; exact (inv_pos_of_pos d_pos).le)⟩
  let j : HPane := ((wideSet i).exists_max_image part h).choose
  have hj : Attends i j := .of_forall ((wideSet i).exists_max_image part h).choose_spec.1
  have cap : Ev ((∑ k ∈ wideSet i, part k) ≤ Nat.cast (wideSet i).card * part j) :=
    .of_forall (by
      intro
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ ((wideSet i).exists_max_image part h).choose_spec.2)
  price [sum,cap,crowd i,hj.transfer,one j hj]

variable {I : Type} [Fintype I] {x y : Hy (CField I)}

theorem wide_pair (hx : Ev (Fits 1 x)) (hy : Ev (Fits 1 y)) {r : Hy ℝ}
    (one : ∀ j : HPane, Attends i j → Paid j (pair (pane j x) y) r) :
    Paid i (pair x (Wide i y)) r := by
  refine wide_bill (fun j => ‖pair (pane j x) y‖) ?_ one
  filter_upwards [hx,hy] with _ hx hy
  have h := (Wide_narrow i).toShutter
  rw [h.mbd.maps.law' hy (by simpa using hx),h.dag,Wide_sum,MatOp.sum_ap,pair_sum_left]
  exact ⟨norm_nonneg _,norm_sum_le ..⟩

end

/-! ## Frequency geometry for elliptic tests -/

section
variable [Request] [Design] [Scene] {I : Type} {x : Hy (CField I)}
  {p q : Hy ℝ}

theorem ball_bar [Swap I] {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [GRel R b]
    (h : RBall R 1 x p) : RBall R 1 (cbar x) p := by
  obtain ⟨u,hu,hb⟩ := h
  exact ⟨u,hu.mono (fun h => h.cbar .one),hb⟩

theorem time_bar [Swap I] (h : TimeConfined p x) : TimeConfined p (cbar x) := by
  refine RBall.congr (ball_bar h) (.of_forall ?_)
  intro
  funext j
  rw [cbar_apply,barOp_apply]
  simp only [tau_neg, abs_neg]
  split
  · rw [cbar_apply,barOp_apply]
  · simp

theorem time_flip {z : Hy (CField EllIx)} (h : TimeConfined p z) :
    TimeConfined p (ellFlip z) :=
  (h.snd.left.add h.fst.right).congr (.of_forall (ellFlip_ap z).symm)

theorem High.flip {z : Hy (CField EllIx)} (h : High p z) :
    High p (ellFlip z) := by
  refine h.mono fun g => ?_
  beta_reduce
  rintro ⟨j,k|k⟩ hj
  · rw [← sumLeft_ap (ellFlip z) (j,k),ellFlip_ap,sumLeft_sumPair,sumRight_ap]
    exact g _ hj
  · rw [← sumRight_ap (ellFlip z) (j,k),ellFlip_ap,sumRight_sumPair,sumLeft_ap]
    exact g _ hj

variable [Fintype I] [GalaxyAPI]

theorem time_pane (h : TimeConfined p x) (j : HPane) (gap : Ev (p + 1 ≤ q)) :
    TimeConfined q (pane j x) :=
  h.map (RBd.of_ball (.of_forall (pane_narrow j).mbd))
    (gap.mono fun g _ _ n gt => by
      have t := (abs_sub_abs_le_abs_sub _ _).trans ((pane_narrow j).band n).1
      linarith only [g,t,gt])

omit [Request] [Design] [Scene] [GalaxyAPI] in
theorem matrix_zero {I J : Type} (T : MatOp I J) (x : Arr I) (j : J)
    (h : ∀ k, T.get j k ≠ 0 → x k = 0) :
    T x j = 0 := by
  suffices T x j = T 0 j from this.trans (by simp)
  rw [T.ap_eq,T.ap_eq,pair,pair]
  congr 1
  funext k
  by_cases n : T.get j k = 0
  · simp [MatOp.col,MatOp.dag,n]
  · rw [h k n]; rfl

theorem High.pane_low (h : High p x) (j : HPane) (gap : Ev (3*q ≤ p)) :
    High q (pane j x) := by
  refine (h.and gap).mono fun ⟨hi,g⟩ k hk => matrix_zero _ _ _ fun l n => hi l ?_
  obtain ⟨a,b,_⟩ := (pane_narrow j).band n
  rw [abs_sub_comm] at a
  have t := (abs_sub_abs_le_abs_sub _ _).trans a
  have s : slam l.1.2 ≤ lam k.1 := b ▸ slam_le_lam _
  have z : lam l.1 ≤ |tau l.1.1| + slam l.1.2 := by
    have pos := slam_pos l.1.2
    apply le_of_sq_le_sq _ (by positivity)
    rw [lam_sq,add_sq,sq_abs]
    linarith only [show 0 ≤ 2 * |tau l.1.1| * slam l.1.2 by positivity]
  linarith only [t,s,z,g,hk,(abs_tau_le _).trans (tlam_le_lam k.1), one_le_lam k.1]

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

/-- Supplying the dispersion input to `Daylight`. -/
theorem makeShine [DispersalAPI] : Shine where
  disp _ := shine_transfer _ (fun h => DispersalAPI.disperse h _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Epoch.makeShine

variable [Shine] [PotentialAlgebra] [PrincipalBounds]
variable [TieSym] [Mosaic] [ImageOK]

variable [Channel] [Critical] [BlindAPI] [CargoOK] [FormAPI] [RunAPI]

variable [KitCost] [KitBasic] [PressAPI] [GlowAPI] [Leak.YearAPI]
variable [WGeo.YardOptics] [WGeo.Ray.FlowTheory]

section

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning] [Sealed]

variable {era : Hy Era}

open Leak (Season YearTest)

/-! ## Wave bands -/

def target [UIdx] : Season → ℝ
  | .medium => N ^ (-1.4 * eps)
  | .hard => N ^ (-1.9 * eps)

theorem quota (s : Season) : Quota (target s) := by
  constructor
  cases s <;> simp only [target] <;> price []

theorem residualYear (he : Climate era) (s : Season) {i : HPane} {t : Hy Wave}
    (ht : YearTest s i t) :
    Paid i (cbra t ((opPi + phase.op) (wavePart pairY))) (target s) := by
  have v : Visit i t :=
    ⟨ht.motif, ht.cone.mono (fun h => h.mono (by norm_num)), ht.tt, ht.near, ht.size⟩
  have high : High s.low t := ht.support
  have law := he.visit v (quota s) (by cases s; exact .inl .rfl; exact .inr high)
  have echo := he.echo_high v.player
    (((pure_waveIn t).high high.round).slower (by cases s <;> simp only [Season.low] <;> price [])).band
    (r := target s) (by price [(quota s).lo])
  have k := cbra_high v.motif.cbar.ball high kindling_low
    (by cases s <;> simp only [Season.low] <;> price [])
  refine ((law.sub echo).add (.tiny k (quota s).low)).congr (.of_forall ?_)
  intro
  rw [loss,rwave,add_sub_cancel_right,cbra,cbra,cbra,pair_sub_right,sub_add_cancel,MatOp.add_ap]

theorem yearPhase : Leak.YearVeil phase where
  basic := pilot.1
  placed := pilot.2.1
  scalar := phase_scalar
  light := by
    intro u hu s t q hq f hf hs
    apply (pilot.2.2 u hu s t q hq f hf hs).trans
    change _ ≲[faint] _
    price []

theorem yearInactive {i : HPane} (hi : ¬ Leak.Active i) :
    Moot (Wide i (wavePart pairY)) := by
  have h := y_inactive (i := i) (by
    refine (ev_not.mpr hi).mono fun h g => h ?_
    exact ⟨by linarith only [g.1,L_pos], by linarith only [g.2,L_pos]⟩)
  have hw : Moot (wavePart (Wide i pairY)) :=
    (wave_pass.omb.ap_right h).trans (by price [])
  exact RBall.congr hw (.of_forall (sumLeft_Wide i pairY))

theorem year (s : Season) (i : HPane) :
    W (mark i) * X opPath (hicut s.high (wavePart (Wide i pairY))) ≲[faint]
      N ^ (eps / 100) * target s := by
  obtain ⟨era,he⟩ := climate
  have yr := Leak.YearAPI.attenuate s phase yearPhase (target s)
    (by cases s <;> simp only [target] <;> price [])
    (quota s).low (by cases s <;> simp only [target] <;> price [])
    (wavePart pairY) (wave_pass.motif y_motif)
    (y_geom.mono fun h => h.cone.mono (by norm_num)) y_acceptable.tt
    (fun _ _ => yearInactive)
    (fun _ _ ht => (residualYear he s ht).bound)
    i
  simpa only [sumLeft_Wide] using yr

theorem year_nested (s : Season) (i : HPane) (p : Hy ℝ) (hi : Ev (2 * s.high ≤ p)) :
    W (mark i) * X opPath (wavePart (hicut p (Wide i pairY))) ≲[faint]
      N ^ (eps / 100) * target s := by
  have g : Ev (0 < s.high) := by cases s <;> simp only [Season.high] <;> price []
  have f : Ev (Fits (full 1) (hicut s.high (wavePart (Wide i pairY)))) :=
    (full8 (y_size i).toAcceptable (by norm_num)).fits.mono
      fun h => (mbd_hicut _ _).maps.ap h
  have b := (steady_hicut (show Ev (0 < p) by price [g,hi])).bound 1 f
  have e : Ev (X opPath (hicut p (hicut s.high (wavePart (Wide i pairY)))) =
      X opPath (wavePart (hicut p (Wide i pairY)))) :=
    (g.and hi).mono fun h => by rw [sumLeft_hicut,hicut_nested h.1 h.2]
  have yr := year s i
  unfold X at yr e ⊢
  price [b,e,yr]

theorem wave_hard (i : HPane) :
    W (mark i) * X opPath (wavePart (hicut hard (Wide i pairY))) ≲[faint]
      N ^ (-1.8 * eps) :=
  (year_nested .hard i hard (by simp only [Season.high]; price [])).trans
    (by simp only [target]; price [])

theorem wave_medium (i : HPane) :
    W (mark i) * X opPath (wavePart (hicut medium (Wide i pairY))) ≲[faint]
      N ^ (-1.3 * eps) :=
  (year_nested .medium i medium (by simp only [Season.high]; price [])).trans
    (by simp only [target]; price [])

end

/-! ## The elliptic balance

The elliptic residual can already be estimated strongly in L²
at this stage. We explain the duality argument in detail because
the temporal ceiling restriction applies and we need the estimate
on wide windows.
-/

section
variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning] [Sealed]

variable {i : HPane} {z : Hy (CField EllIx)}

def allowanceEll [UIdx] (hard : Bool) : ℝ :=
  N ^ (if hard then -1.4 * eps else 100 * b)

def fastEll [UIdx] : ℝ := N ^ (zed / 2)

attribute [scoped price_def] fastEll

theorem ell_ok (k : Bool) : N ^ (-1.4 * eps) ≲[faint] allowanceEll k := by
  cases k <;> simp only [allowanceEll,Bool.false_eq_true,↓reduceIte] <;> price []

theorem ell_force_ball : OBall faint 1 (ellLift† incoming) m := by
  have a : OBall faint 1 incoming m := Lit.holds.temp_cost.wmono (by
    intro j
    simp only [Wt.one_apply,temp_apply]
    aprice [show Ev (1 ≤ tlam j.1.1) from .of_forall (one_le_tlam _)])
  exact ((rough_ellLift.dag.shift.mono_budget faint.base_le).l2.ap_right a).trans (by price [])

theorem flip_one : OMB faint 1 1 ellFlip 1 :=
  ((smooth_ellFlip.rough.tt le_rfl).shift.mono_budget faint.base_le).l2

theorem flip_ball (hz : OBall faint 1 z 1) :
    OBall faint 1 (ellFlip z) 1 :=
  (flip_one.ap_right hz).trans (by price [])

theorem ell_force_pair (hz : OBall faint 1 z 1) (k : Bool)
    (high : k = true → High fastEll z) :
    Paid i (pair z (ellLift† incoming)) (allowanceEll k) := by
  have e := Timing.envelope (mark i)
  cases k
  · simp only [Paid,allowanceEll,Bool.false_eq_true,↓reduceIte]
    price [pair_cost hz ell_force_ball,e]
  · have a := pair_cost hz ProgramOK.pieces.ell_high
    have h : Ev (0 < N ^ (zed / 40) ∧ 2 * N ^ (zed / 40) ≤ fastEll) := by price []
    suffices Paid i (pair z (hicut (N ^ (zed / 40)) (ellLift† incoming))) (allowanceEll true) by
      refine this.congr (((high rfl).and h).mono fun g => ?_)
      beta_reduce at *
      unfold pair
      congr 1
      funext j
      rcases lt_or_ge (lam j.1) fastEll with l|l
      · simp [g.1 j l]
      rw [hicut_one g.2.1 _ (g.2.2.trans l)]
    simp only [Paid,allowanceEll,↓reduceIte]
    price [a,e]

theorem ell_echo (k : Bool) {era : Hy Era} (he : Climate era) (hz : Player i (ellIn z))
    (high : k = true → High fastEll z) :
    Paid i (echo era (ellIn z)) (allowanceEll k) := by
  cases k
  · exact he.echo_bound hz
  · have f := ((high rfl).slower (show Ev (N ^ (zed / 50) ≤ fastEll) by price [])).band
    exact he.echo_high hz (Confined.right f) (by price [ell_ok true])

theorem ell_pair (k : Bool) (hz : Motif 8 z) (nz : RM.Near z i)
    (tz : Thin i z) (bz : OBall faint 1 z 1) (high : k = true → High fastEll z) :
    Paid i (pair z (ellPart pairY)) (allowanceEll k) := by
  obtain ⟨era,he⟩ := climate
  obtain ⟨p,pos,gap,tz⟩ := tz
  have hf := flip_pass.motif hz
  have b := flip_ball bz
  have ny := near_bar hf (flip_pass.near hz nz)
  have test := (ell_sized hf.cbar ny.around (ball_bar b).norm).tested
    ⟨p,pos,gap,(time_bar (time_flip tz)).right⟩
  have echo := ell_echo k he test.toPlayer (fun h => (high h).flip.bar)
  have force := ell_force_pair (i := i) b k (fun h => (high h).flip)
  have law := he.ceiling test (ellIn_pass.near hf.cbar ny)
    (r := allowanceEll k) ⟨by price [ell_ok k]⟩ (.inl (ell_ok k))
  refine ((law.sub echo).add force).congr ?_
  have my := flip_pass.motif (ell_pass.motif y_motif)
  filter_upwards [flip_one.maps,bz.fits,my.ball.fits] with u hf hz hm
  rw [add_sub_cancel_right,wave_ellIn,cbra,map_zero,pair_zero_left,zero_add,
    ell_ellIn,cbra,cbar_cbar,rell,pair_sub_right,sub_add_cancel,
    hf.law hz (by simpa using hm), dag_ellFlip, ellFlip_ellFlip]

theorem ell_pair_wide (k : Bool) (hz : Motif 8 z)
    (tz : TimeConfined (ledge i 0.19) z)
    (bz : OBall faint 1 z 1) (high : k = true → High medium z) :
    Paid i (pair z (ellPart (Wide i pairY))) (allowanceEll k) := by
  suffices Paid i (pair z (Wide i (ellPart pairY))) (allowanceEll k) from
    this.congr (.of_forall (by intro; rw [sumRight_Wide]))
  refine wide_pair bz.fits (ell_pass.motif y_motif).ball.fits fun j hj => ?_
  have pass : Pass (pane (I := EllIx) j) := .smooth (smooth_pane _ j) (deep_pane j)
  have bound : OMB faint 1 1 (pane (I := EllIx) j) 1 :=
    RBd.of_ball (.of_forall (pane_narrow j).mbd)
  refine ell_pair k (pass.motif hz) (near_pane j hz.ball)
    ⟨ledge j 0.18, by price [], by price [], time_pane tz j ?_⟩
    ((bound.ap_right bz).trans (by price [])) (fun h => (high h).pane_low _ (by price []))
  price [hj.transfer,Timing.P_lower (mark j)]

def gate [UIdx] (k : Bool) : COp EllIx EllIx :=
  if k then hicut medium else 1

theorem gate_one [UIdx] (k : Bool) : MBd 1 1 (gate k) 1 := by
  cases k
  · exact .one
  · exact mbd_hicut _ _

theorem gate_adj [UIdx] (k : Bool) : (gate k)† = gate k := by
  cases k
  · exact MatOp.dag_one
  · exact dag_hicut _

theorem gate_motif (k : Bool) (hz : Motif 8 z) : Motif 8 (gate k z) := by
  cases k
  · simpa [gate] using hz
  · exact (cut_pass (by price [])).motif hz

theorem gate_time (k : Bool) {p : Hy ℝ} (tz : TimeConfined p z) :
    TimeConfined p (gate k z) := by
  cases k
  · simpa [gate] using tz
  · change TimeConfined p (hicut medium z)
    refine tz.dom (.of_forall fun j g _ => ⟨g,?_⟩)
    rw [hicut_apply,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)

def ell [UIdx] (k : Bool) (i : Pane) : CField EllIx :=
  gate k (ellPart (Wide i pairY))

theorem ell_test (k : Bool) (hz : Motif 8 z)
    (tz : TimeConfined (ledge i 0.19) z) (bz : OBall faint 1 z 1) :
    Paid i (pair z (ell k i)) (allowanceEll k) := by
  have o : OMB faint 1 1 (gate k) 1 := RBd.of_ball (.of_forall (gate_one k))
  refine (ell_pair_wide k (gate_motif k hz) (gate_time k tz)
    ((o.ap_right bz).trans (by price [])) ?_).congr ?_
  · rintro rfl
    exact high_cut z (by price [])
  · filter_upwards [bz.fits,(ell_pass.motif (y_size i).motif).ball.fits] with u h g
    rw [(gate_one k).maps.law h (by simpa using g),gate_adj,ell]

theorem ell_bound (i : HPane) (k : Bool) :
    W (mark i) * wnorm 1 (ell k i) ≲[faint] allowanceEll k := by
  let z : Hy (CField EllIx) := ell k i
  let c : Hy ℝ := wnorm 1 z
  have hz : Motif 8 z := gate_motif k (ell_pass.motif (y_size i).motif)
  change W (mark i) * c ≲[faint] allowanceEll k
  by_cases hi : Significant i
  swap
  · unfold Significant at hi
    have h : c ≲[coarse] 1 := hz.ball.norm
    price [hi,h,ell_ok k]
  by_cases lo : 1 ≲[coarse] c
  swap
  · price [lo,W_high (mark i),ell_ok k]
  have inv : c⁻¹ ≲[coarse] 1 := by price [lo]
  have bz : OBall faint 1 z c := .of_ball (hz.ball.fits.mono fun h => h.self)
  have b : OBall faint 1 (c⁻¹ • z) 1 := (bz.rsmul .rfl).trans (by price [lo])
  have tz : TimeConfined (ledge i 0.19) z := gate_time k (y_ceiling hi).snd
  have h : Paid i (Complex.ofReal c) (allowanceEll k) := by
    refine (ell_test k ((hz.rsmul inv).mono (by price [])) (tz.rsmul inv) b).congr ?_
    refine hz.ball.fits.mono fun g => ?_
    change pair (c⁻¹ • z) z = (c : ℂ)
    rw [pair_rsmul_left,g.pair_self,← Complex.ofReal_mul]
    refine congrArg Complex.ofReal (show c⁻¹ * c^2 = c by
      rw [sq,← mul_assoc,mul_comm c⁻¹, mul_inv_mul_cancel])
  have hh := h.bound
  simp only [Complex.norm_real, Real.norm_eq_abs] at hh
  price [hh]

theorem ell_decay (i : HPane) :
    W (mark i) * wnorm 1 (ellPart (Wide i pairY)) ≲[faint]
      N ^ (100 * b) := by
  simpa [ell,gate,allowanceEll] using ell_bound i false

/-- At medium frequencies both parts enjoy the improved bound. -/
theorem medium_decay (i : HPane) :
    W (mark i) * DNorm (hicut medium (Wide i pairY)) ≲[faint]
      N ^ (-1.3 * eps) := by
  have e := ell_bound i true
  simp only [ell,gate,allowanceEll,↓reduceIte] at e
  simp only [DNorm,mul_add,sumRight_hicut]
  price [e,wave_medium i]

theorem restored : Ev (approxScore < 1) :=
  BenchOK.strictApprox (fun i => by price [medium_decay i]) (fun i => by price [wave_hard i])

end

theorem makeRestoreApprox : RestoreApprox where
  improve := by
    intros
    let := morning_sharp
    exact restored
  short := by
    intros
    let := morning_start
    exact restored

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Epoch.makeRestoreApprox

/-! ## Returning to the soft equation

At this point the potential term on the remainder can be dropped:
the medium tail is now cheap, and lower frequencies are not seen by
the potential.
-/

section
variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning] [Sealed]

variable {i : HPane} {x y t : Hy RunField}

theorem potential_medium (x y t : Hy RunField) :
    Ev (potentialTerm incoming x (hicut medium y) t = potentialTerm incoming x y t) := by
  have s : Ev (0 < medium ∧ 2 * medium ≤ N ^ (0.9 : ℝ) / 32) := by price []
  filter_upwards [PressAPI.rules,s] with u r h
  have eq (v : Veil) : v.op (wavePart (hicut medium y) - wavePart y) = 0 := by
    funext j
    refine matrix_zero _ _ j fun k n => ?_
    obtain ⟨_,_,p⟩ := r.veil_op v n
    have f : 2 * medium ≤ lam k.1 := by
      linarith only [p.high,p.band_in.1,h.2,slam_le_lam k.1]
    rw [Pi.sub_apply,sumLeft_hicut,hicut_one h.1 _ f, sub_self]
  simp only [MatOp.ap_sub,sub_eq_zero] at eq
  rw [potentialTerm,potentialTerm,eq]

theorem potential_scale (x y t : Hy RunField) (c : Hy ℝ) :
    Ev (‖potentialTerm incoming x (c • y) t‖ = |c| * ‖potentialTerm incoming x y t‖) :=
  .of_forall (by
    intro; unfold potentialTerm cbra
    rw [MatOp.ap_smul, MatOp.ap_smul, pair_rsmul_right,
      norm_mul, Complex.norm_real,Real.norm_eq_abs])

theorem potential_small (ht : Player i t) (nt : RM.Near t i) :
    Paid i (potentialTerm incoming pairX pairY t) (N ^ (-1.2 * eps)) := by
  have x := pair_wide i
  have y := y_size i
  have agree := PrincipalBounds.potential_agree Worthy.good.motif
    pair_acceptable x.toAcceptable (agree_Wide i pair_motif.ball).symm
    y_acceptable y.toAcceptable (y_agree i) ht.toAcceptable nt
  refine (Paid.tiny (collapse agree) (by price [])).launch ?_
  refine Paid.congr ?_ (potential_medium _ _ _)
  let z : Hy RunField := hicut medium (Wide i pairY)
  have high : Sized i z (DNorm z) :=
    { y.high (show Ev (1 ≤ medium) by price []) with bound := .rfl }
  have d : W (mark i) * DNorm z ≲[faint] N ^ (-1.3 * eps) := medium_decay i
  have sm : Player i ((W (mark i) * N ^ (1.3 * eps)) • z) :=
    ((high.rsmul (by price [W_high (mark i)])).mono (by price [d])).player
  have b := PrincipalBounds.potential Worthy.good x.native_allowance sm ht
  have e := potential_scale (Wide i pairX) z t (W (mark i) * N ^ (1.3 * eps))
  change Paid i (potentialTerm incoming (Wide i pairX) z t) _
  unfold Paid
  price [b,e,Timing.daylight (mark i),amp_low (mark i)]

theorem Climate.soft_balance {era : Hy Era} (he : Climate era) {z : Hy Wave} (h : Visit i z) :
    Paid i (cbra z (opPi (wavePart pairY) - kindling) + echo era (waveIn z))
      (N ^ (-1.2 * eps)) := by
  refine ((he.visit h ⟨by price []⟩ (.inl (by price []))).sub
    (potential_small h.player h.near_in)).congr (.of_forall ?_)
  intro
  simp only [loss,rwave,potentialTerm,wave_waveIn,phase,cbra,pair_sub_right,pair_add_right]
  abel

/-! ## Preparing to read the ray density on a strip

We need to recover the leading wave even after returning to
physical fields. In L² at frequency near `1/m` the wave
front has physical size at most `sqrt m` with losses; we have
an error gain given the above decay. We only need this recovery
very early. Here the weight is `1/m`.
-/

theorem first_weight :
    Ev (W (mark 0) = m⁻¹ ∧ amp (mark 0) = m) := by
  have e : Ev (mu (mark 0) = m ∧ W (mark 0) = m⁻¹) := by
    filter_upwards [Timing.room] with _ h
    have g : (0:ℝ) ∈ hearth :=
      ⟨by linarith only [L_pos], by linarith only [L_pos,h.1]⟩
    rw [mark_zero,h.W_eq g h.1.le,mu,h.slow_eq g,mul_zero,mul_zero,Real.exp_zero,mul_one]
    exact ⟨rfl,rfl⟩
  have w := Timing.main (mark 0) (e.mono fun h => by
    rw [h.2,h.1,inv_mul_cancel₀ m_pos.ne'])
  exact (e.and w).mono fun h => ⟨h.1.2,h.2.trans h.1.1⟩

theorem first_significant : Significant 0 := by
  unfold Significant
  price [first_weight]

def targetStrip [UIdx] : ℝ := Real.sqrt m * N ^ (-1.3 * eps)

attribute [scoped price_def] targetStrip

theorem first_ell :
    OBall faint 1 (ellLift (ellPart (Wide 0 pairY))) targetStrip := by
  refine ((rough_ellLift.shift.mono_budget faint.base_le).l2.ap_right
    (RBall.of_ball ((ell_pass.motif (y_size 0).motif).ball.fits.mono fun h => h.self))).trans ?_
  price [ell_decay 0,first_weight]

theorem target_tiny {I : Type} {w : Hy (Wt I)} {x : Hy (Arr I)}
    (h : RBall coarse.Little w x 1) :
    OBall faint w x targetStrip :=
  RBall.iff.mpr ⟨h.fits, by price [h.norm]⟩

theorem strip_wave {p a : Hy ℝ} (hx : Acceptable x) (ha : X opPath (wavePart x) ≲[faint] a)
    (hp : Ev (0 < p)) (hf : Confined lam p (wavePart x))
    (cost : p ^ (0.5 : ℝ) * a ≲[faint] targetStrip) :
    OBall faint (full 0.5) (wavePart x) targetStrip := by
  have hi := full8 hx (r := 1) (by norm_num)
  have le : Ev (0 ≤ wnorm 1 (wavePart x) ∧ wnorm 1 (wavePart x) ≤ X opPath (wavePart x)) :=
    hi.fits.mono fun h => ⟨wnorm_nonneg ..,wnorm_le_Xr _ _ h⟩
  have b : OBall faint 1 (wavePart x) a := RBall.iff.mpr
    ⟨(wave_pass.motif hx.motif).ball.fits, by price [ha,le]⟩
  exact RBall.congr (((below_full b hp (by norm_num)).trans cost).add
    (target_tiny (moot_above hf (by norm_num; exact hi)))) (.of_forall (sub_add_cancel ..))

theorem first_wave : OBall faint (full 0.5) (wavePart (Wide 0 pairY)) targetStrip := by
  have one : Ev (1 ≤ hard) := by price []
  have all := y_size 0
  have hi := all.high one
  have lo := all.sub hi
  have hb := (low_band one (Wide 0 pairY)).fst
  have lb := strip_wave lo.toAcceptable lo.wave (by price []) hb (by price [first_weight])
  have cb : Confined lam (N ^ (2 * b) / m) (wavePart (hicut hard (Wide 0 pairY))) :=
    ((y_ceiling_wave first_significant).mono (by price [Timing.P_upper (mark 0)]) |>.sub
      (hb.mono (by price []))).congr
      (.of_forall (by intro; rw [MatOp.ap_sub,sub_sub_cancel]))
  have h := strip_wave hi.toAcceptable
    (a := m * N ^ (-1.8 * eps)) (by price [wave_hard 0,first_weight])
    (by price []) cb (by price [])
  exact (lb.add h).congr (.of_forall (by intro; rw [MatOp.ap_sub,sub_add_cancel]))

theorem first_remainder : OBall faint 1 (injectPair (Wide 0 pairY)) targetStrip := by
  have k : OMB faint (full 0.5) 1 injectU 1 := by
    simpa using (KitCost.u.shift.mono_budget faint.base_le).omb (t := 0) le_rfl
  have u := k.ap_right first_wave
  simp only [one_mul] at u
  exact (u.add first_ell).congr ((inject_formula (y_size 0).motif.conorm).mono fun h => h.symm)

def sentinel [UIdx] : Wave := wavePart (spark 0)

theorem first_predict :
    OBall faint 1 (injectPair (Wide 0 pairX) - injectU sentinel) targetStrip := by
  refine first_remainder.congr ((inject_formula (spark_wide 0).motif.conorm).mono fun h => ?_)
  rw [wide_y,MatOp.ap_sub,h,sentinel,spark,ell_waveIn,map_zero,add_zero]

theorem moot_inject (hx : Acceptable x) (h : Moot x) : Moot (injectPair x) := by
  have w := wave_pass.omb.ap_right h
  have e := ell_pass.omb.ap_right h
  simp only [mul_one] at w e
  have wf := moot_full (r := 0.5) w (full8 hx (by norm_num))
  have k : OMB coarse (full 0.5) 1 injectU 1 := by
    simpa using (KitCost.u.shift.mono_budget coarse.base_le).omb (t := 0) le_rfl
  exact ((k.ap_right wf).add
    ((rough_ellLift.shift.mono_budget coarse.base_le).l2.ap_right e)
    |>.trans (by price [])).congr ((inject_formula hx.motif.conorm).mono fun g => g.symm)

theorem first_representative (h : Representative 0 x) :
    OBall faint 1 (injectPair x - injectU sentinel) targetStrip := by
  have diff := moot_inject (acceptable_sub (candidate h).toAcceptable
    (pair_wide 0).toAcceptable) h.moot
  exact ((target_tiny diff).add first_predict).congr
    (.of_forall (by intro; rw [MatOp.ap_sub,sub_add_sub_cancel]))

def tiedPart [UIdx] (x : RunField) : RawField := tie (injectPair x) (injectPair x)

theorem tie_sq [UIdx] (x : RunField) (a : ℝ) : tiedPart (a • x) = a^2 • tiedPart x := by
  unfold tiedPart
  rw [MatOp.ap_smul,LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower,LinearMap.smul_apply,smul_smul,sq]

theorem first_tie (h : Representative 0 x) :
    OBall faint 1 (tiedPart x) targetStrip := by
  have c := candidate h
  have f := motif4 rough_injectPair (by norm_num) c.motif
  let a : Hy ℝ := allowance (mark 0)
  have p : Ev (0 < a) := by unfold a; price []
  have u : OBall faint 1 (tiedPart (a⁻¹ • x)) (P (mark 0) ^ (1.5 : ℝ) * N ^ (-nullGain)) := by
    refine RBall.iff.mpr ⟨?_, Critical.tie_small c.tested c.reflected⟩
    filter_upwards [f.ball.fits, (h.tied_bound 0 (Nat.zero_le _)).ball.fits] with _ g b
    rw [tie_sq]
    suffices h : Fits 1 (tiedPart x) from h.rsmul _
    simpa only [tied,tiedPart,add_sub_cancel_left] using b.sub g
  have b := u.rsmul (a := a ^ 2) .rfl
  refine (b.trans ?_).congr (p.mono fun pos => ?_)
  · unfold a nullGain
    price [Timing.P_upper (mark 0), first_weight]
  · rw [← tie_sq,smul_smul,mul_inv_cancel₀ pos.ne',one_smul]

variable [PaneAPI]

theorem tile_ready : Ev (∀ t ∈ Set.Icc (Strip.time (-20)) (Strip.time 4),
    -L ≤ t ∧ tileFn 0 t = 1) := by
  have u : Ev (-L ≤ -0.1 ∧ -0.1 ≤ Strip.time (-20) ∧ Strip.time 4 ≤ 0.1) := by
    have a : Ev (1 ≤ L ∧ 0 < r0 ∧ r0 ≤ 0.001 ∧ 0 < r2 ∧ r2 ≤ 0.001) := by
      unfold L r0 r2
      price []
    unfold Strip.time
    exact a.mono fun ⟨h,s,t,y,z⟩ => ⟨by linarith, by linarith, by linarith⟩
  have len : Ev (10 ≤ Period.len) := by
    change Ev (10 ≤ Yperiod)
    price [Yperiod_bounds]
  filter_upwards [u,len] with _ h n t ht
  have s : 0.9 ≤ paneStep := by
    rw [paneStep,le_div_iff₀ paneCount_pos,paneCount]
    linarith only [Nat.ceil_lt_add_one Period.len_pos.le,n]
  have a : arc (mark 0) t ≤ 0.1 := (arc_le _ _).trans (by
    rw [mark_zero,zero_sub,abs_neg]
    exact abs_le.mpr ⟨h.2.1.trans ht.1,ht.2.trans h.2.2⟩)
  refine ⟨h.1.trans (h.2.1.trans ht.1),?_⟩
  rw [← sum_tileFn t, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  intro j _ hj
  exact tileFn_zero (by linarith only [mark_sep (Ne.symm hj),arc_triangle (mark 0) t (mark j),a,s])

theorem patch {v : Hy RawField} (hv : Ev (Fits 1 v)) :
    Ev (Plate.OnStrip (v - RM.tile 0 (v - rawV))) := by
  filter_upwards [hv, CargoOn.rep,CargoOn.strip,tile_ready] with u g rep sp plate
  have s := tile_shutter 0
  have f := CRep.to_fn g
  rw [s.eq_scalar]
  refine ⟨_, f.sub ((f.sub rep).scalar s.per s.memLp), ?_⟩
  intro p hp
  obtain ⟨l,e⟩ := plate p.1 hp
  rw [Pi.sub_apply,e,Complex.ofReal_one,one_smul,Pi.sub_apply,sub_sub_cancel]
  exact congrArg (Pack.enc Pack.state) (sp (show p ∈ _ from ⟨l,hp.2⟩))

theorem clear : Plate.Clear sentinel := by
  obtain ⟨z,h⟩ := represent first_significant
  have b := (h.tied_bound 0 (Nat.zero_le _)).ball
  refine ⟨_,patch b.fits,?_⟩
  have v : OBall faint 1 (tied (injectPair z) - injectU sentinel) targetStrip :=
    ((first_representative h).add (first_tie h)).congr
      (.of_forall (by intro; unfold tied tiedPart; abel))
  have t := h.agree.moot_tile
    ((b.fits.and FloorAPI.manifest.motifV.ball.fits).mono fun g => g.1.sub g.2)
  exact (v.sub (target_tiny t)).congr (.of_forall (sub_right_comm ..))

theorem sentinel_eq [UIdx] : waveIn sentinel = spark 0 := by
  rw [sentinel,spark,wave_waveIn]

theorem sentinel_real : Ev (cbar sentinel = sentinel) := by
  refine front_geom.mono fun h => ?_
  have w := (h.aligned_Wide 0).real
  rw [Wide_waveIn] at w
  rw [sentinel,spark,← sumLeft_cbar,w]

theorem Climate.report [Wave.WStable.Paint] [Soft.Indicator] [Plate.Protocol]
    {era : Hy Era} (he : Climate era) (long : Ev (tT = fullT)) :
    ∃ γ ρ, Plate.Report era γ ρ :=
  Plate.Protocol.predict long (a := allowance (mark 0)) (by price []) (by price [first_weight])
    (by
      simp only [← show waveIn = wavePart† from rfl, sentinel_eq]
      exact mod_unit (spark_wide 0) (by price [allowance_coarse (mark 0)]) (spark_thin 0))
    sentinel_real (he.law 0) he.cheap (he.frozen long) clear

end

/-!
# The soft trajectory and calibration

Following ADS `ysoft` and `ydegree`. After restoration of the approximation,
our comparison with the angular radiation on radial rays goes through.
Here we pass to the soft estimates and the calibration for degree.

See `wind`, `makeReadingOK`.
-/

open Soft Wave.WStable

variable [Paint] [Indicator] [Rain] [RainOK] [RainLink] [Needle] [NeedleID] [MaskOK]
  [Plate.Protocol] [PaneAPI] [Harness.Path] [ConeDeep]

section
variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning] [Sealed]

theorem y_wave_motif : Motif 8 (wavePart pairY) :=
  wave_pass.motif y_motif

theorem y_score : Soft.Score 0.2 (wavePart pairY) where
  musical := y_geom.mono fun h =>
    ⟨h.cone.mono (by norm_num),h.tt,
     by conv_rhs => rw [← h.mirror, reflectRun_ap, sumLeft_sumPair],
     by rw [← sumLeft_cbar,h.real]⟩
  full s := by
    obtain ⟨k,hk⟩ := exists_nat_gt s
    obtain ⟨A,hA⟩ := y_wave_motif.conorm.exists_motif k coarse
    have h := oball_full_of_cone (by norm_num) y_acceptable.cone hA.temp
    apply RBall.fits
    refine h.wmono fun j => ?_
    simp only [full_apply]
    aprice [hk.le,show Ev (1 ≤ lam j.1) from .of_forall (one_le_lam _)]
  bound := full8 y_acceptable le_rfl

theorem y_boot : Bootstrap (wavePart pairY) where
  bound i := by
    simp only [← sumLeft_Wide,wgt]
    price [(y_size i).wave, Timing.W_amp (mark i)]
  tails i hi := by
    have h := y_inactive (i := i) <| hi.mono fun o hm => o (by
      rw [show foldTime = fold from rfl,fold_mark]
      have p : 0 ≤ L := L_pos.le
      exact ⟨by linarith only [p,hm.1], by linarith only [p,hm.2]⟩)
    have hw : Moot (Wide i (wavePart pairY)) := by
      simp only [← sumLeft_Wide]
      exact (wave_pass.omb.ap_right h).trans (by price [])
    have a := (agree_Wide i y_wave_motif.ball).symm.trans
      (Agree.of_moot (by simpa using hw) (y := 0))
    have b := a.moot_pane
    simp only [sub_zero] at b
    exact (b.rsmul (show wgt i ≲[coarse] 1 by unfold wgt; price [W_high (mark i)])).trans (by price [])

private theorem mask_off [UIdx] {x : Wave} (hx : reflectWave .wall x = x)
    (hi : ∀ i, x i ≠ 0 → mid ^ 2 + 2 < slam i.1.2) :
    mask x = 0 := by
  rw [mask,spectralCut,csp_eq,(rowFin_cjoint _).mul_ap,wallPart,
    MatOp.smul_ap,MatOp.add_ap,hx,MatOp.one_ap,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]
  funext q
  rw [MatOp.ap_eq,Pi.zero_apply]
  rw [pair_def]
  refine Eq.trans (congrArg _ ?_) (map_zero _)
  funext p
  rw [MatOp.col,MatOp.dag_get,starRingEnd_self_apply,Pi.zero_apply,mul_eq_zero]
  by_contra! hh
  obtain ⟨nz,nx⟩ := hh
  obtain ⟨_,_,_,k,hk,m⟩ := cjoint_support _ nz
  have := (degreeOK_waveFreq hk).2.2
  have h := hi p nx
  rw [slam] at h
  split at m
  · rename_i a
    have e := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at e
    linarith only [h,a.2,e]
  · exact m rfl

theorem beam_mask (k) : Ev (mask (beam k) = 0) := by
  have g : Ev (mid ^ 2 + 2 < m⁻¹ * N ^ (-0.2 : ℝ) ∧ mid ^ 2 + 2 < N ^ (zed / 200)) := by
    unfold mid; price [M_faint]
  filter_upwards [beam_cond k, g] with u hc g
  refine mask_off hc.mirror fun i hi => ?_
  have h := hc.spectrum i hi
  cases k
  · exact lt_of_lt_of_le g.2 h.1
  · exact lt_of_lt_of_le g.1 h.1

theorem terminal : Ev (dialRead tT (wavePart pairX) = dialRead tT (wavePart pairY)) := by
  filter_upwards [front_eq, MaskOK.eq, beam_mask false, beam_mask true] with u e H v w
  apply H
  rw [pairY_def,map_sub,wave_waveIn,map_sub,e,MatOp.ap_smul,map_add,v,w,add_zero,
    smul_zero,sub_zero]

/-! ## Soft pulses -/

structure Shower (γ : Hy (ℝ → Dens)) (ρ : Hy Dens) : Prop where
  data : ∃ era, Climate era ∧ Plate.Report era γ ρ
  dry : Ev (tT ≠ fullT) → Ev (ρ = 0)

theorem shower : ∃ γ ρ, Shower γ ρ := by
  obtain ⟨era,h⟩ := climate
  by_cases long : Ev (tT = fullT)
  · obtain ⟨γ,ρ,r⟩ := h.report long
    exact ⟨γ,ρ,⟨era,h,r⟩,fun n => (ev_not.mp n long).elim⟩
  refine ⟨0,0,⟨era,h,⟨.of_forall fun _ _ => rfl,fun _ _ => .zero⟩,⟨fun _ => .zero⟩,
    fun _ e => (long ?_).elim,?_⟩,fun _ => .of_forall rfl⟩
  · filter_upwards [e,GoodShot.course] with u e g
    rw [g.2,duration,e,min_eq_left (by norm_num),one_mul,add_sub_cancel]
  · intro i x hx
    have e : Ev (Era.integral era (lowKern x) - Plate.weather 0 0 x = 0) := by
      filter_upwards [h.short (ev_not.mpr long)] with u he
      simp [he,Era.integral,Plate.weather,pulse,markIntegral]
    price [show Ev (‖Era.integral era (lowKern x) - Plate.weather 0 0 x‖ = 0) from
      e.mono fun he => by rw [he,norm_zero]]

def pulses [UIdx] (ρ : Dens) : Wave := ∑ j ∈ Finset.Ico 10 pulseDay, rain j ρ

def initial [UIdx] (γ : ℝ → Dens) : Wave := kindling + rainfall γ

def residue [UIdx] (γ : ℝ → Dens) (ρ : Dens) : Wave :=
  opPi (wavePart pairY) - initial γ - pulses ρ

variable {γ : Hy (ℝ → Dens)} {ρ : Hy Dens}

theorem Shower.launch (h : Shower γ ρ) : RainCost 0 (rainfall γ) := by
  obtain ⟨_,_,r⟩ := h.data
  exact RainOK.drip r.drip

theorem Shower.day (h : Shower γ ρ) {j : Hy ℕ} (m : Ev (j ∈ Finset.Ico 10 pulseDay)) :
    RainDay j ρ := by
  obtain ⟨_,_,r⟩ := h.data
  exact ⟨m,r.spray,h.dry⟩

theorem Shower.heard (h : Shower γ ρ) {x : Hy Wave} (hx : Full x) :
    Ev (cbra x (residue γ ρ) = cbra x (opPi (wavePart pairY) - kindling) +
      m • Plate.weather γ ρ (waveIn x)) := by
  obtain ⟨_,_,r⟩ := h.data
  have d : Ev (∀ j ∈ Finset.Ico 10 pulseDay, cbra x (rain j ρ) =
      -m • markIntegral (pulse j ρ) (lowKern (sumPair x 0))) :=
    ev_forall.mpr fun j => ev_imp.mpr fun hj => RainLink.day (h.day hj) hx
  filter_upwards [d,RainLink.drip r.drip hx] with u d a
  rw [residue,initial,← sub_sub,pulses]
  unfold cbra at d a ⊢
  rw [pair_sub_right,pair_sub_right,a,pair_sum_right,Finset.sum_congr rfl d,
    sumPair,map_zero,add_zero,← Finset.smul_sum,Plate.weather,smul_add,
    neg_smul,neg_smul,sub_neg_eq_add,sub_neg_eq_add,add_assoc]

theorem Shower.agreement (h : Shower γ ρ) {i : HPane} {x : Hy Wave}
    (hx : Visit i x) (fx : Full x) :
    Paid i (cbra x (residue γ ρ)) (N ^ (-eps / 10)) := by
  obtain ⟨era,he,r⟩ := h.data
  have a := he.soft_balance hx
  have z : Paid i (m • (Era.integral era (lowKern (waveIn x)) -
      Plate.weather γ ρ (waveIn x))) (N ^ (-eps / 10)) := by
    simp only [Paid,norm_smul]
    price [r.matches_now hx.player, Timing.W_amp (mark i), amp_low (mark i)]
  refine ((a.mono ?_).sub z).congr ?_
  · price []
  filter_upwards [h.heard fx] with u e
  rw [e,echo,smul_sub,sub_sub_eq_add_sub,add_sub_right_comm,add_sub_cancel_right]

theorem mist_faint : mist ≤ faint := by
  by_cases h : Huge 0 M⁻¹
  · exact (h.poly_le_iff (Budget.subpow_powers ..)).mpr (by price [M_faint])
  · exact Budget.poly_le_of_not_huge h (Budget.subpow_powers ..)

theorem puff_mist : puff ≤ mist := Budget.subpow_le_poly ..

theorem days : Nat.cast (Finset.Ico 10 pulseDay).card ≲[faint] 1 := by
  have s : Ev (0 ≤ chi * Real.log N / (2 * Real.pi * sigma)) := by
    price [Timing.rates,Real.pi_pos,show Ev (0 ≤ Real.log N) from
      ((show Ev (1 ≤ N) by price []).mono fun h => Real.log_nonneg h)]
  have n : Ev (0 ≤ Nat.cast (Finset.Ico 10 pulseDay).card ∧
      Nat.cast (Finset.Ico 10 pulseDay).card ≤ chi * Real.log N / (2 * Real.pi * sigma) + 1) :=
    s.mono fun h => ⟨Nat.cast_nonneg _,by
      rw [Nat.card_Ico]
      exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans (Nat.ceil_lt_add_one h).le⟩
  have mhuge : Huge 0 m⁻¹ := by
    intro x hx
    obtain ⟨a,ha⟩ := std_zero_iff.mp hx
    price [ha]
  price [n,Timing.rates,M_faint,Real.pi_pos,mhuge.log_subpow,
    show Ev (Real.log N = alpha * Real.log (m⁻¹)) from
      .of_forall (by intro; rw [N,Real.log_rpow m_pos,Real.log_inv,mul_neg,neg_mul])]

private theorem overDays (f : Hy (ℕ → Wave))
    (h : ∀ j : Hy ℕ, Ev (j ∈ Finset.Ico 10 pulseDay) → OBall faint 1 (f j) m) :
    OBall faint 1 (∑ j ∈ Finset.Ico 10 pulseDay, f j) m := by
  by_cases ne : Ev (Finset.Ico 10 pulseDay).Nonempty
  swap
  · refine RBall.zero.congr ((ev_not.mpr ne).mono fun e => ?_)
    rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty]
  have fits : Ev (∀ j ∈ Finset.Ico 10 pulseDay, Fits 1 (f j)) :=
    ev_forall.mpr fun j => ev_imp.mpr fun m => (h j m).fits
  have max : Ev (∃ k ∈ Finset.Ico 10 pulseDay, ∀ j ∈ Finset.Ico 10 pulseDay,
      wnorm 1 (f j) ≤ wnorm 1 (f k)) :=
    ne.mono fun n => Finset.exists_max_image _ _ n
  obtain ⟨k,e⟩ := ev_exists.mp max
  refine ⟨Nat.cast (Finset.Ico 10 pulseDay).card * wnorm 1 (f k),?_,?_⟩
  · filter_upwards [fits,e] with u fits e
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Ball.sum fun j m => (fits j m).ball_iff.mpr (e.2 j m)
  · price [days,(h _ (e.mono fun h => h.1)).norm]

private theorem light {x : Hy Wave} {i : HPane} (h : RainCost i x) :
    OBall puff 1 x m :=
  h.price.wmono fun j => by
    simp only [full_apply]
    change 1 ≲[puff] _
    aprice [show Ev (1 ≤ lam j.1) from .of_forall (one_le_lam _)]

theorem Shower.start (h : Shower γ ρ) : OBall mist 1 (initial γ) m :=
  ProgramOK.pieces.low_cost.add ((light h.launch).mono puff_mist)

theorem Shower.cost (h : Shower γ ρ) : OBall faint 1 (pulses ρ) m :=
  overDays _ fun _ m => (light (RainOK.day (h.day m))).mono (puff_mist.trans mist_faint)

theorem Shower.start_score (h : Shower γ ρ) : Soft.Score 0.2 (initial γ) := by
  have f := ProgramOK.pieces.low_score
  have r := h.launch.score
  refine ⟨?_, f.full.add r.full, f.bound.add r.bound⟩
  filter_upwards [f.musical,r.musical] with u x y
  exact ⟨(x.cone.mono (by norm_num)).add (y.cone.mono (by norm_num)),
    x.tt.add y.tt,by rw [initial,map_add,x.mirror,y.mirror],by rw [initial,map_add,x.real,y.real]⟩

theorem Shower.start_odd (h : Shower γ ρ) :
    ∃ q : ℝ, 0 < q ∧
    OBall puff 1 (oddPart (initial γ - aux (Launch.amp Years.control)))
      (m + M ^ q * ‖Launch.amp Years.control‖) := by
  obtain ⟨q,v,x⟩ := ProgramOK.pieces.low_odd
  refine ⟨q,v,?_⟩
  simp only [initial, add_sub_right_comm, MatOp.ap_add]
  refine x.add ?_
  have b := light h.launch
  simp only [oddPart,MatOp.smul_ap,MatOp.sub_ap,MatOp.one_ap]
  have r : OMB puff 1 1 (reflectWave .inversion) 1 :=
    ⟨1,.of_forall (mbd_reflectWave _ zero_le_one (by simp)),by price []⟩
  exact ((b.sub ((r.ap b).trans (by price []))).smul
    (show ‖(2:ℂ)⁻¹‖ ≲[puff] 1 from by price [])).trans (by price [])

theorem Shower.train (h : Shower γ ρ) :
    Ev (InCone 0.2 (pulses ρ) ∧ IsTT (pulses ρ)) := by
  have d : Ev (∀ j ∈ Finset.Ico 10 pulseDay, Musical 0.1 (rain j ρ)) :=
    ev_forall.mpr fun j => ev_imp.mpr fun hj => (RainOK.day (h.day hj)).score.musical
  refine d.mono fun m => ⟨?_,?_⟩
  · rw [InCone,pulses,map_sum]
    exact Finset.sum_congr rfl fun j hj => (m j hj).cone.mono (by norm_num)
  · rw [IsTT,pulses,map_sum]
    exact Finset.sum_congr rfl fun j hj => (m j hj).tt

/-! ## Weak equation

Test on the conic sector; the dressed wave only broadens the cone a little.
-/

private theorem gate_ready (w : ℝ) : RM.Ready Full Full (coneCut w) := by
  refine Shift.ready (b := .base) (A := 1) (m := 0) ⟨fun s => ?_⟩
  simp only [add_zero]
  exact ⟨1,.of_forall (mbd_coneCut_full ..),by price []⟩

theorem pi_signal {x : Hy Wave} (fx : Full x) (hx : Ev (InCone 0.8 x)) :
    Ev (opPi x = opPath x + opB x) := by
  have k := gate_ready 0.8
  filter_upwards [hx,KitBasic.pi_cone,KitCost.pi.ready.mul_ap k fx,
    KitCost.b.ready.mul_ap k fx,Harness.Path.tension.shift.ready.mul_ap k fx]
    with u hx cone pi b h
  have row : senseTau.RowFin := by joint_norm; apply rowFin_cjoint
  rw [hx.fixed] at pi
  rw [← pi,cone,MatOp.add_mul,MatOp.add_ap,b,hx.fixed,opPath,MatOp.sub_mul,
    MatOp.sub_ap,row.mul_ap,h,hx.fixed,MatOp.sub_ap]

theorem b_cone (x : Hy Wave) : Ev (InCone 0.02 (opB x)) := by
  filter_upwards [KitBasic.b_dag,KitBasic.b_cone] with u h e
  have d := congrArg (·†) e
  rw [MatOp.dag_mul,h,dag_coneCut] at d
  rw [InCone,← (rowFin_coneCut _).mul_ap,d]

theorem pi_cone {x : Hy Wave} (fx : Full x) (hx : Ev (InCone 0.02 x)) :
    Ev (InCone 0.2 (opPi x)) := by
  filter_upwards [hx,pi_signal fx (hx.mono fun h => h.mono (by norm_num)),b_cone x,
    Harness.Path.tension.regular,
    Harness.Path.tension.shift.ready.mul_ap (gate_ready 0.02) fx]
    with u hx eq b reg h
  rw [eq,opPath,MatOp.sub_ap]
  refine InCone.add (.sub ?_ ?_) (b.mono (by norm_num))
  · have row : senseTau.RowFin := by joint_norm; apply rowFin_cjoint
    have commute : coneCut 0.2 ⊚ senseTau = senseTau ⊚ coneCut 0.2 := by
      joint_norm
      exact cjoint_congr fun _ _ _ _ _ => mul_comm ..
    rw [InCone,← (rowFin_coneCut _).mul_ap,commute,row.mul_ap,
      (hx.mono (show (0.02:ℝ) ≤ 0.2 by norm_num)).fixed]
  · rw [hx.fixed] at h
    rw [← h,InCone,← (rowFin_coneCut _).mul_ap,
      reg.narrow.widen _ _ (by norm_num) (by norm_num) (by norm_num)]

theorem pi_tt {x : Hy Wave} (fx : Full x) (hx : Ev (IsTT x)) :
    Ev (IsTT (opPi x)) := by
  filter_upwards [hx,KitBasic.pi_tt,KitCost.pi.ready.mul_ap steady_projectTT.shift.ready fx]
    with u hx e h
  rw [IsTT,← rowFin_projectTT.mul_ap,← e,h,hx]

theorem Shower.pattern (h : Shower γ ρ) :
    Ev (InCone 0.2 (residue γ ρ) ∧ IsTT (residue γ ρ) ∧ Fits 1 (residue γ ρ)) := by
  have p : Full (opPi (wavePart pairY)) := KitCost.pi.ready.ap y_score.full
  have f : Ev (Fits 1 (opPi (wavePart pairY))) := by simpa using p 0
  filter_upwards [pi_cone y_score.full (y_geom.mono fun h => h.cone),
    pi_tt y_score.full y_acceptable.tt,h.start_score.musical,h.train,
    f,h.start.fits,h.cost.fits] with u c t s r fp fs fr
  exact ⟨(c.sub s.cone).sub r.1,(t.sub s.tt).sub r.2,(fp.sub fs).sub fr⟩

/-- A test costing one error quota. -/
structure Feather (i : HPane) (x : Hy Wave) : Prop where
  full : Full x
  bound : OBall coarse (RM.full 8) x 1
  near : RM.Near x i
  price : X opPath x ≲[faint] 1

def filterWave [Period] : COp WaveIx WaveIx := projectTT ⊚ coneBump 0.2 0.3

theorem stable_filter : Steady .base 1 filterWave := by
  simpa [filterWave] using steady_projectTT.mul (steady_cone (a := 0.2) (d := 0.3)
    (by norm_num) (by norm_num) (by norm_num))

variable {i : HPane} {x : Hy Wave}

theorem Feather.motif (h : Feather i x) : Motif 8 x :=
  .of_full h.full.conorm (by norm_num; exact h.bound)

theorem Feather.filter (h : Feather i x) : Feather i (filterWave x) := by
  have b {s : ℝ} : OMB coarse (RM.full s) (RM.full s) filterWave 1 := by
    simpa using (stable_filter.shift.bound s).mono (Budget.base_le coarse)
  refine ⟨stable_filter.shift.ready.ap h.full, by simpa using b.ap h.bound,
    h.near.op (deep_ttCone ?_ ?_ ?_) ?_ h.motif.ball, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · simpa using b (s := 0)
  · have hx := h.price
    unfold X at hx ⊢
    price [hx,stable_filter.bound 1 (h.full 1)]

theorem filtered [Period] (x : Wave) :
    InCone 0.3 (cbar (filterWave x)) ∧ IsTT (cbar (filterWave x)) := by
  let y := filterWave x
  have eq : y = projectTT (coneBump 0.2 0.3 x) := rowFin_projectTT.mul_ap ..
  have c : InCone 0.3 y := by
    have e : projectTT ⊚ coneBump 0.2 0.3 = coneBump 0.2 0.3 ⊚ projectTT := by
      unfold coneBump
      joint_norm
      exact cjoint_congr fun _ _ _ _ _ => mul_comm ..
    unfold y
    rw [filterWave,e,(rowFin_coneBump _ _).mul_ap]
    exact inCone_coneBump (by norm_num) _
  have t : IsTT y := eq.symm ▸ isTT_projectTT _
  constructor
  · rw [InCone,← cbarMat_coneCut,cbarMat_ap_cbar (.of_rowFin (rowFin_coneCut _))]
    rw [show coneCut 0.3 (filterWave x) = _ from c]
  · rw [IsTT,← cbarMat_projectTT,cbarMat_ap_cbar (.of_rowFin rowFin_projectTT)]
    rw [show projectTT (filterWave x) = _ from t]

theorem Feather.visit (h : Feather i x) : Visit i (cbar (filterWave x)) := by
  have f := h.filter
  refine ⟨f.motif.cbar,.of_forall (filtered x).1,.of_forall (filtered x).2,
    near_bar f.motif f.near,?_⟩
  have p := f.price
  unfold X at p ⊢
  price [p,(Xr_cbar.and (f.full 1)).mono (fun h => h.1 1 _ h.2)]

theorem Shower.signal (h : Shower γ ρ) (f : Feather i x) :
    Paid i (pair x (residue γ ρ)) (N ^ (-eps / 10)) := by
  have p := h.agreement f.visit (fun s => (f.filter.full s).mono fun a => a.cbar (.full _))
  have m : Ev (MMaps 1 1 filterWave) := by simpa using (stable_filter.shift.bound 0).maps
  have u : Ev (Fits 1 x) := by simpa using f.full 0
  apply p.congr
  filter_upwards [m,u,h.pattern] with _ m u g
  rw [cbra,cbar_cbar,m.law u (by simpa using g.2.2),filterWave,MatOp.dag_mul,
    dag_projectTT,dag_coneBump,(rowFin_coneBump _ _).mul_ap,g.2.1.fixed,
    coneBump_fixed (by norm_num) g.1]

theorem wind : SoftWind (wavePart pairX) (wavePart pairY) := by
  obtain ⟨γ,ρ,h⟩ := shower
  obtain ⟨_,_,r⟩ := h.data
  refine ⟨initial γ,ρ,y_score,y_boot,terminal,h.start_score,
    ProgramOK.pieces.low_near.add h.launch.near,h.start,h.start_odd,
    r.spray,h.dry,fun t e => r.probe t (e.mono fun h => h.1),?_⟩
  change Soft.Weak (residue γ ρ)
  intro i x fx b n a
  have f : Feather i x := ⟨fx,b,n,by
    price [a, show Ev (0 ≤ X opPath x) from .of_forall (Xr_nonneg ..)]⟩
  unfold wgt
  price [(h.signal f).bound]

theorem dial_zero [AtZero] : Ev (dialRead tT (wavePart pairX) = 0) := by
  filter_upwards [AtZero.ev,NeedleID.eq] with _ z e
  rw [e,smul_eq_zero] at z
  exact z.resolve_left (inv_ne_zero (div_ne_zero m_pos.ne' M_pos.ne'))

end

/-- Calibration and parameter-face test for degree. -/
theorem makeReadingOK [Key] [KeyOK] [WindAPI] : ReadingOK where
  short := by
    intros
    have := morning_sharp
    filter_upwards [WindAPI.short wind AtStart.ev,NeedleID.eq] with _ h e
    rwa [e]
  knob := by
    intros
    have := morning_sharp
    exact WindAPI.knob wind dial_zero
  cap flag := by
    refine ⟨aimKey,KeyOK.injective,?_⟩
    intro _ _ _ _ _ _ _ x y
    have := morning_sharp
    exact WindAPI.cap wind dial_zero flag (x.and y)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Epoch.makeReadingOK

/-!
# Closing the X bootstrap

Following ADS `ysoft`. Once we have run the soft argument and improved
the energy, return to the path estimates: we have good weak bounds
for the dressed equation and can recover path bounds for the soft field.
To recover the whole field there is one more step: improve the estimates
for the potential so that we have the better path bound on the hard wave.

See `makeRestoreX`.
-/

variable [EnergyAPI] [RecoveryAPI] [Key] [WindAPI]

section
variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Morning] [Sealed] [AtZero]

def smallWave [UIdx] : Wave := wavePart pairY

def wider [UIdx] (i : Pane) : Wave := wavePart (Wide i pairY)

theorem wider_eq [UIdx] (i : Pane) : wider i = Wide i smallWave := sumLeft_Wide ..

variable {i : HPane} {x : Hy Wave}

theorem pane_energy (i : HPane) :
    W (mark i) * wnorm 1 (pane i smallWave) ≲[faint] 1 := by
  have v := (WindAPI.improve wind dial_zero i).mono mist_faint
  unfold wgt at v
  unfold smallWave
  price [v]

theorem wide_energy (i : HPane) :
    OBall faint 1 (wider i) (W (mark i))⁻¹ := by
  have f := (wave_pass.motif (y_size i).motif).ball.fits
  have e : W (mark i) * wnorm 1 (wider i) ≲[faint] 1 := by
    refine wide_bill (fun j => wnorm 1 (pane j smallWave)) ?_ (fun j _ => pane_energy j)
    filter_upwards [y_wave_motif.ball.fits] with _ f
    rw [wider_eq,Wide_sum,MatOp.sum_ap]
    exact ⟨wnorm_nonneg ..,(Ball.sum fun j _ => ((pane_narrow j).mbd.maps.ap f).self).wnorm_le⟩
  exact RBall.iff.mpr ⟨f,by price [e]⟩

theorem cheap_box (fx : Full x) (px : X opPath x ≲[faint] 1) : OBall faint 1 x 1 := by
  apply RBall.iff.mpr
  refine ⟨by simpa using fx 0,?_⟩
  price [px,(fx 1).mono (fun h =>
    show 0 ≤ wnorm 1 x ∧ wnorm 1 x ≤ X opPath x from
      ⟨wnorm_nonneg ..,wnorm_le_Xr _ _ h⟩)]

theorem Paid.cost {y : Hy Wave} (x : Hy Wave) (hx : OBall faint 1 x 1)
    (hy : OBall faint 1 y (W (mark i))⁻¹) : Paid i (pair x y) 1 := by
  unfold Paid
  price [pair_le hx.fits hy.fits,hx.norm,hy.norm]

theorem soft_pi (f : Feather i x) : Paid i (pair x (opPi smallWave)) 1 := by
  obtain ⟨γ,ρ,h⟩ := shower
  have e := (h.start.mono mist_faint).add h.cost
  have b : m ≲[faint] (W (mark i))⁻¹ := by
    price [Timing.W_amp (mark i),amp_low (mark i)]
  refine (((h.signal f).mono ?_).add (.cost _ (cheap_box f.full f.price)
    (e.trans b))).congr (.of_forall ?_)
  · price []
  intro
  rw [← pair_add_right,residue,sub_sub,sub_add_cancel]
  rfl

theorem wide_pi (f : Feather i x) : Paid i (pair x (opPi (wider i))) 1 := by
  have a := (y_size i).toAcceptable
  have e := (pi_agree a y_acceptable (y_agree i).symm).pair f.near
    ((pi_coarse a).sub (pi_coarse y_acceptable)) f.motif.ball
  refine .launch (.tiny ?_ (by price [])) (soft_pi f)
  simp only [← pair_sub_right]
  exact e

/-! ## Local X recovery -/

def leaf [UIdx] (i : Pane) := pane i (wider i)

theorem wide_full (i : HPane) : Full (wider i) := by
  simp only [wider_eq]
  exact (steady_Wide i).shift.ready.ap y_score.full

theorem leaf_energy (i : HPane) :
    OBall faint 1 (leaf i) (W (mark i))⁻¹ := by
  have b : OMB faint 1 1 (pane (I := WaveIx) i) 1 :=
    RBd.of_ball (.of_forall (pane_narrow i).mbd)
  simpa [leaf] using b.ap (wide_energy i)

theorem leaf_full (i : HPane) : Full (leaf i) :=
  (steady_pane i).shift.ready.ap (wide_full i)

theorem leaf_cone (i : HPane) : Ev (InCone 0.8 (leaf i)) :=
  (y_size i).cone.mono fun h => (h.map_pane _).mono (by norm_num)

theorem leaf_coarse (i : HPane) {s : ℝ} (hs : s ≤ 8) :
    OBall coarse (full s) (leaf i) 1 := by
  have b : OMB coarse (full s) (full s) (pane (I := WaveIx) i) 1 := by
    simpa using ((steady_pane i).shift.bound s).mono coarse.base_le
  have y : OBall coarse (full s) (wider i) 1 :=
    full8 (y_size i).toAcceptable hs
  simpa [leaf] using b.ap y

def spill [UIdx] (i : Pane) : Wave :=
  (opPi ⊚ pane i - pane i ⊚ opPi) (wider i) - opB (leaf i)

theorem leaf_spill (i : HPane) :
    OBall faint 1 (spill i) (W (mark i))⁻¹ := by
  have p : OMB faint 1 1 (opPi ⊚ pane i - pane i ⊚ opPi) 1 := by
    simpa using ((steady_pane i).comm.bound 0).mono faint.base_le
  have b : OMB faint 1 1 opB kitSize := by
    simpa using (KitCost.b.shift.bound 0).mono faint.base_le
  refine ((p.ap (wide_energy i)).trans (by price [])).sub
    ((b.ap (leaf_energy i)).trans ?_)
  unfold kitSize
  price []

theorem leaf_test (i : HPane) (fx : Full x) (cx : OBall coarse (full 8) x 1)
    (px : X opPath x ≲[faint] 1) : Paid i (pair x (opPath (leaf i))) 1 := by
  have p := steady_pane i
  have m := p.shift.ready
  have cheap := cheap_box fx px
  have f : Feather i (pane i x) := by
    have b : OMB coarse (full 8) (full 8) (pane (I := WaveIx) i) 1 := by
      simpa using (p.shift.bound 8).mono coarse.base_le
    refine ⟨m.ap fx,by simpa using b.ap cx,near_pane _ (cheap.mono (by price [])),?_⟩
    unfold X at px ⊢
    price [p.bound 1 (fx 1),px]
  have z := KitCost.pi.ready
  have w := wide_full i
  refine ((wide_pi f).add (.cost _ cheap (leaf_spill i))).congr ?_
  filter_upwards [m.law fx (z.ap w),z.mul_ap m w,m.mul_ap z w,
    pi_signal (leaf_full i) (leaf_cone i)] with _ law a b s
  rw [law,(pane_narrow i).dag,← pair_add_right,spill,MatOp.sub_ap,a,b,
    ← add_sub_assoc,add_sub_cancel,← leaf,s,add_sub_cancel_right]

theorem leaf_x (i : HPane) : W (mark i) * X opPath (leaf i) ≲[faint] 1 := by
  have du : Xdual opPath (opPath (leaf i)) ≲[faint] (W (mark i))⁻¹ := by
    have b : OMB coarse (full 2) (full 1) opPath 1 :=
      (shift_path.omb (by norm_num)).mono coarse.base_le
    refine EnergyAPI.dual_test ?_ (by price [W_high (mark i)]) ?_
    · simpa using b.ap (leaf_coarse i (by norm_num))
    · intro x c e
      have v : X opPath x ≲[faint] 1 := by
        price [e,show Ev (0 ≤ X opPath x) from .of_forall (Xr_nonneg ..)]
      price [(leaf_test i (fun s => (c s).fits) (c 8) v).bound]
  have p := RecoveryAPI.free (leaf_coarse i (by norm_num)) 1
  price [p,du,(leaf_energy i).norm,Timing.W_amp (mark i),amp_low (mark i)]

theorem pane_coarse (i : HPane) : OBall coarse (full 1) (pane i smallWave) 1 := by
  have b : OMB coarse (full 1) (full 1) (pane (I := WaveIx) i) 1 := by
    simpa using ((steady_pane i).shift.bound 1).mono coarse.base_le
  exact (b.ap (full8 y_acceptable (by norm_num))).trans (by price [])

theorem pane_x (i : HPane) : W (mark i) * X opPath (pane i smallWave) ≲[faint] 1 := by
  have e : Moot (pane i smallWave - leaf i) := by
    simp only [leaf,wider_eq,← MatOp.ap_sub]
    exact (agree_Wide i y_wave_motif.ball).symm.moot_pane
  have b := (pane_coarse i).sub (leaf_coarse i (by norm_num))
  have t : Ev (0 ≤ X opPath (pane i smallWave) ∧ X opPath (pane i smallWave) ≤
      X opPath (pane i smallWave - leaf i) + X opPath (leaf i)) := by
    filter_upwards [b.fits,leaf_full i 1] with _ f g
    exact ⟨Xr_nonneg ..,by simpa using Xr_add_le opPath 1 f g⟩
  price [t,X_small b (by price [e.norm]),W_high (mark i),leaf_x i]

theorem wide_x (i : HPane) : W (mark i) * X opPath (wider i) ≲[faint] 1 := by
  refine wide_bill (fun j => X opPath (pane j smallWave)) ?_ (fun j _ => pane_x j)
  have f : Ev (∀ j, Fits (full 1) (pane j smallWave)) :=
    ev_forall'.mpr fun j => (pane_coarse j).fits
  refine f.mono fun h => ⟨Xr_nonneg ..,?_⟩
  rw [wider_eq,Wide_sum,MatOp.sum_ap]
  exact Xr_sum_le _ _ fun j _ => h j

theorem wide_small (i : HPane) :
    W (mark i) * DNorm (Wide i pairY) ≲[faint] N ^ (100 * b) := by
  have x := wide_x i
  unfold wider at x
  unfold DNorm
  price [x,ell_decay i]

/-! ## Sharpening the phase budget -/

def cooler [UIdx] (i : Pane) : RunField :=
  Wide i pairY + m • waveIn (Wide i (beam false))

theorem cooler_energy (hi : Hot i) :
    Sized i (cooler i) (N ^ (10 ^ 30 * b) / P (mark i)) := by
  have a := beam_wide_bound i false beam_medium
  refine ((y_size i).refine ?_).add ((a.rsmul (by price [])).mono ?_)
  · price [hi.main,wide_small i,Timing.daylight (mark i)]
  · price [amp_low (mark i),Timing.daylight (mark i)]

theorem cooler_high (i : HPane) :
    High (P (mark i) * N ^ (-0.7 : ℝ)) (wavePart (Wide i pairX - cooler i)) ∧
    Moot (ellPart (Wide i pairX - cooler i)) := by
  have e : Ev (Wide i pairX - cooler i = m • waveIn (Wide i (beam true))) :=
    (spark_eq i).mono fun h => by rw [cooler,wide_y,h,smul_add]; abel
  refine ⟨?_,RBall.zero.congr (e.mono fun g => by rw [g,MatOp.ap_smul,ell_waveIn,smul_zero])⟩
  have gap : Ev (P (mark i) * N ^ (-0.7 : ℝ) ≤ m⁻¹ * N ^ (-0.2 : ℝ)) := by
    price [Timing.P_upper (mark i)]
  unfold High
  filter_upwards [e,gap,beam_cond true] with _ e g c
  rw [e,MatOp.ap_smul,wave_waveIn]
  intro k hk
  rw [Pi.smul_apply,matrix_zero,smul_zero]
  intro l n
  have s := ((Wide_narrow i).band n).2.1
  exact by_contra fun nz =>
    hk.not_ge ((g.trans (c.spectrum l nz).1).trans (s ▸ slam_le_lam _))

theorem to_native {x : Hy RunField} (hx : Sized i x (allowance (mark i))) :
    Native i x (N ^ (1000 * Years.eta) / P (mark i)) :=
  (hx.mono (by price [Timing.daylight (mark i)])).native
    (by price []) (by price [P_coarse (mark i)])

theorem sharpen (hi : Hot i) : Sharpen i (Wide i pairX) where
  low := ⟨_,(cooler_energy hi).native (by price []) (by price [P_coarse (mark i)]),
    (cooler_high i).1.band,(cooler_high i).2⟩
  model := by
    obtain ⟨era,e⟩ := climate
    obtain ⟨sf,t,x,s,r,l⟩ := finer_split hi (pair_wide i) (by
      simp only [sub_self,DNorm_zero]; price [])
    exact ⟨_,_,_,_,x,to_native (spark_wide i),to_native s,
      (r.mono (by price [Timing.daylight (mark i)])).native
        (by price []) (by price [P_coarse (mark i)]),
      l,e.law i,e.cheap⟩

theorem low_price :
    Veil.LightOn phase (WGeo.Ray.flow WGeo.Yard.dome) (N ^ (10 ^ 40 * b)) := by
  refine PotentialOK.sharp Worthy.good pair_acceptable (fun i => to_native (pair_wide i)) ?_
  intro i
  by_cases hi : Hot i
  · exact .inr (sharpen hi)
  · exact .inl (((pair_cap i).mono (by price [cool hi])).native
      (by price []) (by price [P_coarse (mark i)]))

theorem bright (i : HPane) (k) :
    Sized i (waveIn (Wide i (beam k))) (N ^ (0.5 * Years.eta)) := by
  apply beam_wide_bound
  apply (flame_at (by price []) low_price k).path.trans
  split <;> price []

theorem recovery (i : HPane) :
    Ev (W (mark i) * DNorm (Wide i pairX) < N ^ Years.eta) := by
  have s : Sized i (spark i) (m * N ^ (0.5 * Years.eta)) :=
    (((bright i false).add (bright i true)).rsmul (by price [])).congr
      ((spark_eq i).mono fun e => e.symm)
  have x : Sized i (Wide i pairX) (N ^ (0.5 * Years.eta) / W (mark i)) := by
    refine (((y_size i).refine ?_).add (s.mono ?_)).congr (.of_forall ?_)
    · price [wide_small i]
    · price [Timing.W_amp (mark i),amp_low (mark i)]
    · intro; rw [wide_y,sub_add_cancel]
  price [x.bound]

end

/-- Recovery of the X score. -/
theorem makeRestoreX : RestoreX where
  improve := by
    intros
    have := morning_sharp
    exact BenchOK.strictX recovery

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Epoch.makeRestoreX

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Epoch
