module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsBra

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root.Higher

/-!
# Separating interactions with a tie

Our decomposition leads to interactions with tokens (rescaled
quadratic corrections) at individual events. See ADS Xray for
exchanges through the Hessian and discard of terms outside the
principal masks.

Here we give tools for **separating** events:

* time separation (using deep locality);
* space separation (when the scale of separation contains many
  wavelengths);
* frequency separation (through the Hessian).

And an estimate for coupling to a force at tiny core tiles.

### Outputs

`Slate` packages the geometry and band hypotheses for a block. For
the block not already to have a cheap bound, there are necessary
conditions on e.g. tile locations: see `neededA`, `neededB`,
`neededC`, `neededF` at the end of the file. Also `wallA`, `wallB`,
`wallC` allow us to reflect both tile locations simultaneously
(with parity assumed on the players).

### Idea in the C interaction

We test two tokens against each other through the Hessian. These
must be live: so we have active source tiles, for example. See
`Signal` for abstract properties of live tokens that suffice.

* `signal_time`: we can assume time proximity of the two source
  tiles, by deep locality.
* `signal_gap`: exchanges k and k' must be comparable unless both
  low. If frequencies are far apart, in this test the Hessian
  effectively gains an order of smoothing on both sides.
* `signal_distant`: now we have comparable k, k'. If sources were
  spatially separated with k large in tile units, we could use
  kernel tail decay for this part of the Hessian (localized at k).
  Thus we can assume proximity, in particular when we would like
  to estimate both tokens in the same cell in the core regime.

`pair_matched`: for comparable k, the first and last constraints
alone already give the geometric classification (joint core case,
or joint ray estimate case with mask geometry). This works for B
as well, with the same constraints coming from the participation
criteria for the cubic vertex and token tail decay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root

set_option autoImplicit false

public section
noncomputable section
open scoped Ultra.Auction
section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

variable [Request] [Design] [Scene]
variable {I J : Type} [Fintype I] [Fintype J]

/-! ## Tight time localization -/

/-- Like `Near`, but with errors already tiny at the smaller
`FarArc` separations used for truncating the exchanges. -/
structure Tight (t : Hy ℝ) (x : Hy (CField I)) : Prop where
  ball : OBall coarse 1 x 1
  tile (i : HPane) : FarArc (mark i) t → Moot (RM.tile i x)

variable [GalaxyAPI] {s t : Hy ℝ} {x : Hy (CField I)}

lemma tile_count : Nat.cast (Finset.univ (α := Pane)).card ≲[coarse] 1 := by
  simpa using paneCount_coarse

lemma tile_bound (i : HPane) : OMB coarse 1 1 (RM.tile (I := I) i) 1 :=
  ⟨1, .of_forall (tile_shutter i).mbd, .rfl⟩

lemma Tight.op (h : Tight t x) {T : Hy (COp I J)}
    (m : OMB coarse 1 1 T 1) (d : Deep T) : Tight t (T x) := by
  refine ⟨by simpa only [one_mul] using m.ap h.ball, fun i far => ?_⟩
  have eq : Ev (∑ j : Pane, RM.tile i (T (RM.tile j x)) = RM.tile i (T x)) := by
    apply Ev.of_forall
    intro
    rw [← map_sum, ← map_sum, ← MatOp.sum_ap, sum_tile, MatOp.one_ap]
  refine RBall.congr (RBall.hsum_card tile_count ?_) eq
  intro j _
  rcases far.split (mark j) with g|g
  · have n := (d i j g).ap h.ball
    rw [show (fun [UIdx] => (1:ℝ)*1) = (fun [UIdx] => 1) by simp] at n
    refine n.congr ?_
    filter_upwards [h.ball.fits, m.maps, (tile_bound (I := J) i).maps, (tile_bound (I := I) j).maps]
      with _ hx hm hi hj
    rw [hi.mul_ap (hm.mul hj) hx, hm.mul_ap hj hx]
  · simpa only [one_mul] using RBd.ap_right (T := (RM.tile (I := J) i).run) (tile_bound i)
      (RBd.ap_right (T := T.run) m (h.tile j g))

end

section
open Ultra Micro RM Years Action MeasureTheory

lemma raw_bar (T : COp RawIx RawIx) : cbarMat T = barMat T := by
  ext; rw [cbarMat_get]; rfl

lemma bar_fits {I : Type} [Swap I] {x : CField I} (h : Fits 1 x) :
    Fits 1⁻¹ (cbar x) := by
  obtain ⟨_, h⟩ := h
  rw [inv_one, cbar]
  exact ⟨_, Signed.bar_ball _ (fun _ => rfl) h⟩

lemma pay_cbra {I : Type} [Swap I] {x y : Hy (CField I)}
    {b : Budget} {A B : Hy ℝ}
    (hx : OBall b 1 x A) (hy : OBall b 1 y B) :
    ‖cbra x y‖ ≲[b] A*B := by
  obtain ⟨a, h, c⟩ := hx
  obtain ⟨d, k, f⟩ := hy
  price [(h.and k).mono fun p => p.1.cbra_le_one p.2, c, f]

variable [Request] [Design] [Scene]

lemma moot_cbra_l {x y : Hy RawField} (hx : Moot x) (hy : OBall coarse 1 y 1) :
    ‖cbra x y‖ ≺[coarse] 1 := by
  obtain ⟨a, h, c⟩ := hx
  obtain ⟨d, k, f⟩ := hy
  aprice [(h.and k).mono fun p => p.1.cbra_le_one p.2, c, f]

lemma moot_cbra_r {x y : Hy RawField} (hx : OBall coarse 1 x 1) (hy : Moot y) :
    ‖cbra x y‖ ≺[coarse] 1 := by
  obtain ⟨a, h, c⟩ := hx
  obtain ⟨d, k, f⟩ := hy
  aprice [(h.and k).mono fun p => p.1.cbra_le_one p.2, c, f]

variable [BaseAPI] [GalaxyAPI]

lemma Tight.separate {x y : Hy RawField} {s t : Hy ℝ}
    (hx : Tight s x) (hy : Tight t y) (g : FarArc s t) :
    ‖cbra x y‖ ≺[coarse] 1 := by
  have small (i : HPane) : ‖cbra (RM.tile i x) y‖ ≺[coarse] 1 := by
    rcases g.split (mark i) with f|f
    · exact moot_cbra_l (hx.tile i f.symm) hy.ball
    have eq : Ev (cbra (RM.tile i x) y = cbra x (RM.tile i y)) := by
      filter_upwards [hx.ball.fits, hy.ball.fits] with _ hx hy
      have t := tile_shutter i
      rw [t.mbd.maps.cbraLaw hx (bar_fits hy), t.dag, raw_bar, t.barMat_eq]
    aprice [eq.mono (congrArg norm), moot_cbra_r hx.ball (hy.tile i f)]
  have a : ∑ i, ‖cbra (RM.tile i x) y‖ ≺₀[coarse] 1 :=
    GRel.hsum_card (R := coarse.Little) tile_count fun _ _ => .inr (small _)
  have b : Ev (‖cbra x y‖ ≤ ∑ i, ‖cbra (RM.tile i x) y‖) := by
    refine .of_forall ?_
    intro
    refine le_trans (le_of_eq ?_) (norm_sum_le _ _)
    rw [← cbra_sum_left, ← MatOp.sum_ap, sum_tile, MatOp.one_ap]
  aprice [a, b]

open scoped Real FastInstances FastInstances.Normed
variable {I : Type} [Fintype I]

lemma tight {x : Hy (CField I)} {t : Hy ℝ} (hx : OBall coarse 1 x 1)
    (far : ∀ i : HPane, FarArc (mark i) t → Moot (pane i x)) :
    Tight t x := by
  refine ⟨hx, fun i f => ?_⟩
  obtain ⟨c, hc, lo⟩ := paneFn_lower
  have p : Ev (|c| * wnorm 1 (RM.tile i x) ≤ √(Fintype.card I) * wnorm 1 (pane i x)) := by
    filter_upwards [hx.fits] with _ h
    have u : CRep (RM.tile i x) _ :=
      (CRep.to_fn h).scalar (tile_shutter i).per (tile_shutter i).memLp
    have v : CRep (pane i x) _ :=
      (CRep.to_fn h).scalar (pane_narrow i).per (pane_narrow i).memLp
    rw [← u.coeff_eq, ← v.coeff_eq]
    refine (mul_le_mul_of_nonneg_left (wnorm_coeff_le u.memLp) (abs_nonneg _)).trans ?_
    rw [mul_left_comm, ← ltwo_smul]
    gcongr
    refine (ltwo_mono v.memLp ?_).trans (lpNorm_le_wnorm_coeff v.memLp)
    filter_upwards with z
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, ← mul_assoc, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hc.le]
    gcongr
    by_cases a : 3 / 4 ≤ arc z.1 (mark i)
    · simp [tileFn_zero a]
    refine (mul_le_of_le_one_right hc.le ((tile_shutter i).bound _)).trans ?_
    exact (lo ((le_of_not_ge a).trans (by norm_num))).trans (le_abs_self _)
  refine RBall.iff.mpr ⟨((tile_bound i).ap hx).fits, ?_⟩
  aprice [(far i f).norm, p, hc, Ev.of_forall (wnorm_nonneg 1 (RM.tile i x))]

omit [GalaxyAPI] in
lemma moot_high {x : Hy (CField I)} (h : Moot x) (k : OBall coarse (full 6) x 1)
    (z : Hy ESU) : ‖toFn x z‖ ≺[coarse] 1 := by
  have r : RBall coarse.Little (full 3) x 1 := by
    obtain ⟨a, ha, ca⟩ := h
    obtain ⟨b, hb, cb⟩ := k
    have pa : Ev (0 ≤ a) := ha.mono fun r => Ball.nonneg r
    have pb : Ev (0 ≤ b) := hb.mono fun r => Ball.nonneg r
    refine ⟨a ^ (1-(0.5:ℝ)) * b ^ (0.5:ℝ), ?_, by aprice [ca, cb, pa, pb]⟩
    filter_upwards [ha, hb] with _ ha hb
    have w : Wt.mix 1 (full 6 : Wt (CIdx × I)) 0.5 = full 3 := by
      ext
      simp [Wt.mix]
      change (_ ^ (6:ℝ)) ^ (0.5:ℝ) = _ ^ (3:ℝ)
      rw [← Real.rpow_mul (full.freq_pos _).le]; norm_num
    rw [← w]
    exact ha.interp hb (by norm_num)
  aprice [r.norm, r.fits.mono fun hy => norm_toFn_le hy z]

lemma Tight.point [RoughAPI] {x : Hy (CField I)} {t : Hy ℝ}
    (h : Tight t x) (hi : OBall coarse (full 6) x 1) {z : Hy ESU} (g : FarArc z.1 t) :
    ‖toFn x z‖ ≺[coarse] 1 := by
  have p : ∑ i, ‖toFn (RM.tile i x) z‖ ≺₀[coarse] 1 := by
    refine GRel.hsum_card tile_count (fun i _ => ?_)
    rcases g.split (mark i) with f|f
    · left
      filter_upwards [f.large (3/4), hi.fits, h.ball.fits] with _ far hix hx
      have t := tile_shutter i
      have r : CRep (RM.tile i x) _ := (CRep.to_fn hx).scalar t.per t.memLp
      rw [r.toFn_eq]
      · simp [tileFn_zero far.le]
      · exact (Complex.continuous_ofReal.comp (t.smooth.continuous.comp continuous_fst)).smul
          (continuous_toFn (hix.wmono (full.mono (by norm_num))))
    · refine .inr (moot_high (h.tile i f) ?_ z)
      simpa only [one_mul] using!
        ((smooth_tile coarse i).shift.omb (show (6:ℝ) + 0 ≤ 6 by norm_num)).ap hi
  have b : Ev (‖toFn x z‖ ≤ ∑ i, ‖toFn (RM.tile i x) z‖) := by
    refine .of_forall ?_
    intro
    refine le_trans (le_of_eq ?_) (norm_sum_le _ _)
    rw [← Finset.sum_apply, ← map_sum, ← MatOp.sum_ap, sum_tile, MatOp.one_ap]
  aprice [p, b]

end

/-! ## Live tokens -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

variable [Request] [Design] [Scene]

lemma Tight.congr {u v : Hy RawField} {t : Hy ℝ} (h : Tight t u) (eq : Ev (u = v)) : Tight t v :=
  ⟨h.ball.congr eq, fun i g => (h.tile i g).congr (eq.mono fun e => by rw [e])⟩

lemma Tight.undo [BaseAPI] [GalaxyAPI] [MirrorOK] {e : Hy Event} {u : Hy RawField} {t : Hy ℝ}
    (h : Tight t (e.turnRaw u)) : Tight t u := by
  by_cases n : Ev (e.flip = true)
  · refine (h.op ⟨_, .of_forall (MirrorOK.state.mbd .wall), .rfl⟩ (MirrorOK.state.deep _)).congr ?_
    exact n.mono fun a => by rw [Event.turnRaw, ite_eq_left a]; exact MirrorOK.state.inv _ _
  exact h.congr ((ev_not.mpr n).mono fun a => ite_eq_right a)

lemma Tight.scale {u : Hy RawField} {t : Hy ℝ} (h : Tight t u) {c : Hy ℝ} (hc : c ≲[coarse] 1) :
    Tight t (c • u) := by
  refine ⟨by simpa only [one_mul] using h.ball.rsmul hc, fun i f => ?_⟩
  simp only [LinearMap.map_smul_of_tower]
  simpa only [one_mul] using (h.tile i f).rsmul hc

variable [Pace] [Span] [Mosaic] [RawKit]

/-- Packaging token estimates in the live case (before exploiting any lively input). -/
structure Signal (i : HPane) (e : Hy Event) (u : Hy RawField) : Prop extends Score i e u where
  play : Playing i e
  tight : Tight e.center.1 u
  band : Ev (∃ v, cut e.k v = u)
  l2 : OBall faint 1 u √e.k

variable {i : HPane} {e f : Hy Event} {u v : Hy RawField}

-- We use a common context of geometric and analytic hypotheses.

set_option linter.unusedSectionVars false
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [BaseAPI] [GalaxyAPI] [RoughAPI]

lemma Signal.shell (h : Signal i e u) :
    Ev (FinSupp u ∧ ∀ j, u j ≠ 0 → lam j.1 ≤ 16 * e.k ∧ lam j.1 ∈ bandShell e.k) := by
  filter_upwards [h.band, (dims h.play)] with _ ⟨v, d⟩ a
  rw [← d]
  have k := cut_laws a.2.2.2.1
  refine ⟨k.finite.ap _, fun j hj => ?_⟩
  obtain ⟨_, hi, _⟩ := exists_of_ap_ne hj
  have t := k.symm hi
  exact ⟨k.upper t, k.lower t, k.lower' t, k.upper' t⟩

lemma Signal.high (h : Signal i e u) : OBall coarse (full 6) u 1 := by
  refine h.tight.ball.dom fun j => ?_
  have a : Ev (‖u j‖ = 0 ∨ (1 ≤ lam j.1 ∧ lam j.1 ≤ 16 * e.k)) :=
    h.shell.mono fun t => (em _).imp norm_eq_zero.mpr fun n =>
      ⟨one_le_lam _, (t.2 j n).1⟩
  simp only [Wt.one_apply, full_apply]
  aprice [a, (range_band h.play.band).stock]

lemma Signal.tail [ExtractionCost] (h : Signal i e u) {z : Hy ESU} (g : FarArc z.1 e.center.1) :
    fieldMag e.k u z ≺[coarse] 1 := by
  have a := ExtractionCost.phase_smooth.shift
  have b := Budget.base_le coarse
  refine mag_negl (range_band h.play.band).stock (h.tight.point h.high g)
    ((h.tight.op (a.l2.mono b) ExtractionCost.phase_deep).point ?_ g)
  simpa only [one_mul] using! ((a.omb (show (6:ℝ)+0 ≤ 6 by norm_num)).mono b).ap h.high

lemma Signal.heard [ExtractionCost] (h : Signal i f u) (he : Playing i e)
    (g : Hits e f.k u) : ¬ FarArc e.center.1 f.center.1 ∧ ¬ Distant e f := by
  obtain ⟨z, a, w⟩ := g
  constructor
  · intro f0
    rcases f0.split z.1 with k|k
    · obtain ⟨_, ⟨d, r⟩, n⟩ := ((a.and (dims he)).and (k.symm.large 1)).exists_point
      exact n.not_ge ((le_max_left _ _).trans (le_trans d (by linarith only [r.2.1])))
    exact w (h.tail k)
  · intro d
    obtain ⟨p, q⟩ := d.remote he h.play a
    exact w (h.remote z p q)

variable [Kit] [Stage] [KitSym] [TieSym] [Front.RakeData]
variable [ConAPI] [BrightSky] [TimeAPI] [PaneAPI]

variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]

variable {x y : Hy RunField} {p q : Hy ℝ}

lemma Live.signal (h : Live i e p q) (hx : Tested i x) (hy : Tested i y) :
    Signal i e τ(i, e;p, q;x, y) := by
  have s := stamp hx.toPlayer hy.toPlayer h.event p q
  refine ⟨h.score hx hy, h.play, ?_, .of_forall (token_range ..),
    (h.mass hx hy).trans (by aprice [dims h.play])⟩
  exact Tight.scale (Tight.undo (e := e) (tight (s.wax.turn e).motif.ball s.far))
    (by price [ceiling_price i])

lemma wax_correction (hx : Tested i x) (hy : Tested i y) (he : Venue e) :
    Wax 7 i (e.correction p q x y) :=
  ((wax_token hx.toPlayer hy.toPlayer he).rsmul (by price [ceiling_price i])).congr
    (recovery i e p q x y)

lemma moot_correction (hx : Tested i x) (hy : Tested i y) (he : Venue e) (l : ¬ Live i e p q) :
    Moot (e.correction p q x y) :=
  correction_quiet he l hx.toPlayer hy.toPlayer

end

/-! ## Passing through filters -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

section
variable [Period] {I : Type} [Swap I] {u v w : CField I} {S : Set ℝ}

/-- Only rows in the frequency support of first argument matter in the second. -/
lemma cbra_on (s : ∀ j, u j ≠ 0 → lam j.1 ∈ S)
    (g : ∀ j, lam j.1 ∈ S → v j = w j) :
    cbra u v = cbra u w := by
  have a (j) (h : cbar u j ≠ 0) : lam j.1 ∈ S := by
    rw [cbar_apply, barOp_apply] at h
    simpa [lam, lamAt, slam, sbarIdx, S3.deg] using s _ (ne_zero_of_map (right_ne_zero_of_mul h))
  unfold cbra pair
  congr 1
  funext i
  by_cases h : cbar u i = 0
  · simp [h]
  rw [g i (a i h)]

end

lemma same_output {I J : Type} {A B : MatOp I J} {x : Arr I} {j : J}
    (h : ∀ i, x i ≠ 0 → A.get j i = B.get j i) :
    A x j = B x j := by
  rw [MatOp.ap_eq, MatOp.ap_eq]
  unfold pair
  congr 1
  funext i
  by_cases g : x i = 0
  · simp [g]
  simp [MatOp.col, MatOp.dag_get, h i g]

lemma aerate [CutAPI] [Period] {p q : ℝ} {u v : RawField}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (a : ∀ j, u j ≠ 0 → lam j.1 ∈ bandShell p)
    (b : ∀ j, v j ≠ 0 → lam j.1 ∈ bandShell q)
    (K : COp RawIx RawIx) :
    cbra u ((vent p ⊚ K ⊚ vent q) v) = cbra u (K v) := by
  have wide {l p : ℝ} (h : 1 ≤ p) (m : l ∈ bandShell p) :
      l ∈ Set.Icc (p / 2^24) (2^24 * p) := by
    constructor <;> linarith only [h, m.1, m.2.2]
  refine cbra_on a fun j g => same_output fun i hi => ?_
  have e : (vent q).col i = unit i :=
    funext fun _ => vent_eq hq (.inl (wide hq (b i hi)))
  rw [MatOp.mul_get, MatOp.mul_col, e, MatOp.ap_unit]
  have d : (vent p) (K.col i) j = (1 : COp RawIx RawIx) (K.col i) j := by
    refine same_output fun _ _ => ?_
    rw [MatOp.one_get, vent_eq hp (.inr (wide hp g))]
  rw [d, MatOp.one_ap]
  rfl

lemma ombK [Request] [Design] [Scene] [Kit] [RoughAPI] [KitCost] : OMB coarse 1 1 opK 1 :=
  KitCost.k.shift.l2.mono (Budget.base_le _)

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [RawKit] [BaseAPI] [GalaxyAPI] [RoughAPI]
variable {i : HPane} {e f : Hy Event} {u v : Hy RawField}

lemma Signal.slice_eq (h : Signal i e u) (k : Signal i f v)
    (K : Hy (COp RawIx RawIx)) :
    Ev (cbra u ((lamSlice (bandShell e.k) ⊚ K ⊚ lamSlice (bandShell f.k)) v) =
      cbra u (K v)) := by
  filter_upwards [h.shell, k.shell] with _ a b
  rw [lamSlice_mul_ap _ (fun j hj => (b.2 j hj).2)]
  exact cbra_on (fun j hj => (a.2 j hj).2) fun j g => by rw [lamSlice_ap, ite_eq_left g]

variable [Kit] [Stage] [KitSym] [ThroughAPI] [KitCost]

lemma signal_gap (h : Signal i e u) (k : Signal i f v) (g : ¬ Ev (Diag.Matched e f)) :
    ‖cbra u (opK v)‖ ≲[faint] 1 / √(e.k*f.k) := by
  have a := (dims h.play)
  have b := (dims k.play)
  have p := ThroughAPI.actual.band_gap a.right.right.right.left b.right.right.right.left
    (by unfold Diag.Matched at g; aprice [g, a, b])
  refine pay_eq ((h.slice_eq k opK).mono Eq.symm)
    ((pay_cbra h.l2 ((p.mono (Budget.base_le _)).ap k.l2)).trans ?_)
  aprice [a, b]

end

/-! ## Spatial separation -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

lemma phys [BaseAPI] [Period] {u v : RawField} (hu : Fits 1 u) (hv : Fits 1 v) :
    cbra u v = ∫ x, toFn u x ⬝ᵥ toFn v x ∂cylVol := by
  have b : cbar u = barOp u := by
    funext j; rw [cbar_apply]; rfl
  rw [cbra, b, (CRep.to_fn hu).bar.pair_eq (CRep.to_fn hv)]
  simp

open Matrix
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

lemma connection [Request] [Design] [Scene] [BaseAPI] [KernelAPI] [Sparse]
    {T : Hy (COp RawIx RawIx)} (r : Ev (RegularKernel .cyl T)) {u v : Hy RawField}
    (hu : Ev (Fits 1 u)) (hv : Ev (Fits 1 v))
    (g : ∀ x y : Hy ESU, ‖toFn u x‖ * ‖kernel .cyl T x y‖ * ‖toFn v y‖ ≺[coarse] 1) :
    ‖cbra u (T v)‖ ≺[coarse] 1 := by
  refine sn ?_ (int_small (f:= fun x => toFn u x ⬝ᵥ toFn (T v) x) ?_)
  · filter_upwards [hu, hv, r] with _ hu hv r
    obtain ⟨_, m⟩ := r.exists_mbd
    exact phys hu (m.maps.ap hv)
  · intro x
    have e : Ev (‖toFn (T v) x‖ = ‖∫ y, kernel .cyl T x y *ᵥ toFn v y ∂cylVol‖) := by
      filter_upwards [r, hv] with _ r v
      exact congrArg norm (r.eval_rep (CRep.to_fn v) x)
    obtain ⟨y, a⟩ := ev_exists.mp (.of_forall
      (int_some cylVol (fun y => kernel .cyl T x y *ᵥ toFn v y)))
    price [Ev.of_forall (dot_le (toFn u x) (toFn (T v) x)), e, a, vol_cost,
      Ev.of_forall (mv_le (kernel .cyl T x y) (toFn v y)), g x y]

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [RawKit] [BaseAPI] [GalaxyAPI] [RoughAPI]
variable {i : HPane} {e f : Hy Event} {u v : Hy RawField}

lemma Signal.fn (h : Signal i e u) (x : Hy ESU) :
    ‖toFn u x‖ ≲[faint] e.k^2 := by
  have b := (range_band h.play.band).pos.mono fun r => (pieces r.le u x).1
  aprice [b, h.point x]

lemma Signal.silent (h : Signal i e u) (x : Hy ESU)
    (g : Ev (0.000002 * ρ(e) ≤ cdist x e.center))
    (j : 1 ≺[faint] e.k * cdist x e.center) :
    ‖toFn u x‖ ≺[coarse] 1 := by
  have b := (range_band h.play.band).pos.mono fun r => (pieces r.le u x).1
  aprice [b, h.remote x g j]

lemma bridge_far [KernelAPI] {T : Hy (COp RawIx RawIx)}
    (h : Signal i e u) (k : Signal i f v) (m : e.k ≐[.base] f.k)
    (d : Distant e f)
    (swift : ∀ n, Swift .cyl .base 1 e.k n T) :
    ‖cbra u (T v)‖ ≺[coarse] 1 := by
  refine connection (swift 0).reg h.tight.ball.fits k.tight.ball.fits (fun x y => ?_)
  have a := range_band h.play.band
  have b := range_band k.play.band
  have p := dims h.play
  have q := dims k.play
  have kr := snap_point (swift 0) a.stock x y
  by_cases hx : Ev (0.000003 * max ρ(e) ρ(f) ≤ cdist x e.center)
  · have c := h.silent x (by aprice [p, q, hx]) (by aprice [hx, d.high, p, q, m])
    price [kr, c, k.fn y, b.stock]
  by_cases hy : Ev (0.000003 * max ρ(e) ρ(f) ≤ cdist y f.center)
  · have c := k.silent y (by aprice [p, q, hy]) (by aprice [hy, d.high, p, q])
    price [kr, c, h.fn x, a.stock]
  have g : Ev (0.000004 * max ρ(e) ρ(f) ≤ cdist x y) := by
    filter_upwards [ev_not.mpr d.far, ev_not.mpr hx, ev_not.mpr hy] with _ r hx hy
    rw [cdist_comm] at hx
    linarith only [r, hx, hy, cdist_triangle e.center x y, cdist_triangle e.center y f.center]
  have tail := snap_tail swift a.stock (x := x) (y := y)
    (by aprice [p, q, m, g, d.high]) (by aprice [p, q, g])
  price [tail, h.fn x, k.fn y, a.stock, b.stock]

variable [KernelAPI] [Kit] [Stage] [KitSym] [BandsAPI] [ThroughAPI] [KitCost]

lemma signal_distant (h : Signal i e u) (k : Signal i f v)
    (m : e.k ≐[.base] f.k) (d : Distant e f) : ‖cbra u (opK v)‖ ≺[coarse] 1 := by
  have a := (range_band h.play.band).one
  have b := (range_band k.play.band).one
  refine sn ?_ (bridge_far h k m d fun n =>
    (ThroughAPI.actual.snap₂ a b (Budget.bound_base.mp m.1) (Budget.bound_base.mp m.2)
      (BandsAPI.vent a) (BandsAPI.vent b) n).swift)
  filter_upwards [h.shell, k.shell, a, b] with _ h k a b
  exact (aerate a b (fun j hj => (h.2 j hj).2) (fun j hj => (k.2 j hj).2) opK).symm

lemma signal_time (h : Signal i e u) (k : Signal i f v)
    (g : FarArc e.center.1 f.center.1) :
    ‖cbra u (opK v)‖ ≺[coarse] 1 :=
  h.tight.separate (k.tight.op ombK KitCost.k_deep) g

end

/-! ## Coupling to a force -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

lemma witness_zone [Period] [LocalGeoAPI] (e : Event) (hp : 0 < ρ(e))
    (f : ESU → ℂ) :
    ∃ x, (ρ(e)^4 + e.zone.indicator (fun _ => (1:ℝ)) x) * ‖∫ y, f y ∂cylVol‖ ≤
      (ρ(e)^4 * (cylVol.real Set.univ + 1) + cylVol.real e.zone) * ‖f x‖ := by
  by_cases h : Integrable f cylVol
  · have hg := (integrable_const (ρ(e)^4)).add
      ((integrable_const (μ := cylVol) (1:ℝ)).indicator (measurable_zone e))
    obtain ⟨x, w⟩ := witness_bound (c := ρ(e)^4 * (cylVol.real Set.univ + 1) + cylVol.real e.zone)
      h.norm hg (by
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const _) ((integrable_const _).indicator (measurable_zone e)),
          integral_const, integral_indicator (measurable_zone e), setIntegral_const]
        simp only [smul_eq_mul]
        linarith [pow_pos hp 4]) (fun _ => norm_nonneg _) (fun _ =>
        add_nonneg (pow_nonneg hp.le _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    exact ⟨x, (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (add_nonneg (pow_nonneg hp.le _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))).trans w⟩

  refine ⟨e.center, ?_⟩
  rw [integral_undef h, norm_zero, mul_zero]
  positivity

set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [RawKit] [BaseAPI] [GalaxyAPI] [RoughAPI]
variable {i : HPane} {e f : Hy Event} {u v : Hy RawField}

lemma zone_price (h : Playing i e) : cylVol.real e.zone ≲[faint] ρ(e)^4 := by
  obtain ⟨C, v⟩ := Patch.vol_le
  have b : Ev (0 ≤ cylVol.real e.zone ∧ cylVol.real e.zone ≤ C * (0.000002 * ρ(e))^4) := by
    filter_upwards [(dims h).left] with _ hp
    refine ⟨measureReal_nonneg, ?_⟩
    have eq : e.zone = {q | cdist e.center q ≤ 0.000002 * ρ(e)} := by
      ext; simp only [Event.zone, Set.mem_ofPred_eq]; rw [cdist_comm]
    rw [eq]; exact v _ _ (by positivity)
  aprice [b]

lemma force_piece (h : Signal i e u) (c : CoreLine i e)
    (l : e.k ≲[faint] ceiling(i)) (g : Ev (Fits 1 v))
    (p : ∀ x : Hy ESU, ‖toFn v x‖ ≲[faint] m) :
    ‖cbra u v‖ ≲[faint] m * N ^ (-10 * nullGain) := by
  refine pay_eq ((h.tight.ball.fits.and g).mono fun a => phys a.1 a.2) ?_
  have hp := (dims h.play).left
  obtain ⟨x, w⟩ := ev_exists.mp (hp.mono fun a => witness_zone _ a (fun z => toFn u z ⬝ᵥ toFn v z))
  have d := Ev.of_forall (dot_le (toFn u x) (toFn v x))
  by_cases b : Ev (x ∈ e.zone)
  · have a := b.mono fun hx => Set.indicator_of_mem hx (fun _ => (1:ℝ))
    price [w, a, d, h.fn x, p x, hp, l, c.near, ceiling_price i, vol_cost, zone_price h.play]
  have a := (ev_not.mpr b).mono fun hx => Set.indicator_of_notMem hx (fun _ => (1:ℝ))
  have g : Ev (0.000002 * ρ(e) ≤ cdist x e.center) := (ev_not.mpr b).mono fun n => le_of_not_ge n
  have s := h.silent x g (by price [g, dims h.play, c.high])
  price [w, a, d, p x, hp, s, vol_cost, zone_price h.play]

variable [Kit] [Stage] [KitSym] [BandsAPI] [ExtractionBandsAPI] [TimeAPI] [SlotAPI]

lemma signal_force [DyadAPI] (h : Signal i e u) (c : CoreLine i e)
    (l : e.k ≲[faint] ceiling(i)) {F : Hy RawField} (g : GoodForce F) :
    ‖cbra u F‖ ≲[faint] m * N ^ (-10 * nullGain) := by
  have eq : Ev (cbra u F = ∑ p ∈ allBands, cbra u (cutTop p F)) := by
    refine .of_forall ?_
    intro; rw [← cbra_sum_right, ← MatOp.sum_ap, cutTop_sum, MatOp.one_ap]
  refine pay_eq eq (pay_total allBands_card fun p hp => ?_)
  have a := range_band hp
  by_cases low : Ev (p ≤ 256 * e.k)
  · have b := normal (i := i) hp (by price [a.one, low, l])
    refine pay_eq ?_ (force_piece h c l ?_ (g.bound p b))
    · exact b.mono fun d => by rw [cutTop_eq d]
    · exact a.one.mono fun d => ((cut_laws d).finite.ap _).fits 1
  have z : Ev (cbra u (cutTop p F) = 0) := by
    filter_upwards [a.one, h.shell, ev_not.mpr low] with _ hp sh lo
    rw [← cbra_zero_right u]
    refine cbra_on (S := Set.Iic (16*e.k)) (fun j hj => (sh.2 j hj).1) (fun j hj => ?_)
    change lam j.1 ≤ _ at hj
    change _ = 0
    by_contra! n
    obtain ⟨_, b, _⟩ := exists_of_ap_ne n
    have k := top_laws hp
    linarith only [k.lower (k.symm b), hj, lo]
  exact pay_eq z (by simp; aprice [])

end

/-! ## The possible regimes -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

set_option linter.unusedSectionVars false
open Null.Diag

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable {i : HPane} {e f : Hy Event}

/-- A pair of events which can use the same cell in the core regime. -/
structure Joint (i : HPane) (e f : Hy Event) : Prop where
  left : CoreLine i e
  right : CoreLine i f
  size : e.k ≐[.base] f.k
  together : Together e f

lemma near_radius (he : Playing i e) (hf : Playing i f)
    (m : Ev (Matched e f)) (d : ¬ Distant e f) :
    Ev (NearRadius e f) := by
  unfold Matched at m
  unfold NearRadius
  rw [ev_and]
  constructor
  · by_contra a
    exact d (distinct_radii he hf m.right ((ev_not.mpr a).mono not_le.mp)).1
  · by_contra a
    exact d (distinct_radii hf he m.left ((ev_not.mpr a).mono not_le.mp)).2

lemma resonance (he : Playing i e) (hf : Playing i f)
    (m : Ev (Matched e f)) : e.k ≐[.base] f.k := by
  unfold Matched at m
  aprice [dims he, dims hf, m]

lemma time_near (g : ¬ FarArc e.center.1 f.center.1) :
    Ev (arc e.center.1 f.center.1 ≤ d ^ (-0.2:ℝ)) := by
  by_contra r
  exact g ⟨0.2, by norm_num, (ev_not.mpr r).mono fun h => le_of_not_ge h⟩

lemma pair_matched (he : Playing i e) (hf : Playing i f)
    (a : Ev (f.tile.Active f.k)) (m : Ev (Matched e f))
    (g : ¬ FarArc e.center.1 f.center.1) (d : ¬ Distant e f) :
    Joint i e f ∨ (RayLine i e ∧ RayLine i f ∧ Ev (Neighbors e f)) := by
  have n := near_radius he hf m d
  have k := resonance he hf m
  unfold NearRadius at n
  have p := dims he
  have q := dims hf
  rcases classify hf a with c | r
  · left
    have l : N ^ dFlat ≲[faint] e.k * ρ(e) := by price [p, q, c.high, k, n]
    have z : ρ(e) * ceiling(i) ≲[faint] N ^ (Bcore + 0.75) := by aprice [n, p, q, c.near]
    refine ⟨⟨⟨based he (by price [l]), by price [z]⟩, z, l⟩, c, k, ?_⟩
    by_contra h
    exact d (distant he hf h (by price [k, l, p, q]))
  refine .inr ⟨⟨he, ?_⟩, r, n.and (time_near g)⟩
  rcases r.casewise with h|h
  · left; aprice [p, q, h, k, n]
  right; aprice [p, q, h, k, n]

lemma unit_event (he : Playing i e) (a : Ev (e.k ≤ N^thicken)) :
    RayLine i e ∧ Ev (ρ(e) = 1) := by
  obtain ⟨_, _, s⟩ := he.site
  refine ⟨⟨he, .inl (by price [a, dims he])⟩, ?_⟩
  filter_upwards [a, s] with _ a s
  refine s.hi.antisymm (le_trans ?_ (max_le_iff.mp s.lo).2)
  exact le_min le_rfl ((le_div_iff₀ (zero_lt_one.trans_le s.one)).mpr (by rwa [one_mul]))

variable [RawKit] [BaseAPI] [GalaxyAPI] [RoughAPI]
variable [KernelAPI] [Kit] [Stage] [KitSym] [BandsAPI] [ThroughAPI] [KitCost]

lemma pair_K {u v : Hy RawField} (h : Signal i e u) (k : Signal i f v)
    (a : Ev (f.tile.Active f.k))
    (w : ¬ ‖cbra u (opK v)‖ ≲[faint] N ^ (-10 * nullGain)) :
    Joint i e f ∨ (RayLine i e ∧ RayLine i f ∧ Ev (MaskC e f)) := by
  have t : ¬ FarArc e.center.1 f.center.1 := fun g => w (by price [signal_time h k g])
  by_cases m : Ev (Matched e f)
  · have d : ¬ Distant e f :=
      fun g => w (by price [signal_distant h k (resonance h.play k.play m) g])
    rcases pair_matched h.play k.play a m t d with g|⟨r, s, n⟩
    · exact .inl g
    exact .inr ⟨r, s, n.and (ev_or.mpr (.inl m))⟩
  have l : Ev (e.k ≤ N ^ thicken ∧ f.k ≤ N ^ thicken) := by
    price [signal_gap h k m, w, dims h.play, dims k.play]
  obtain ⟨r, p⟩ := unit_event h.play l.left
  obtain ⟨s, q⟩ := unit_event k.play l.right
  refine .inr ⟨r, s, ?_⟩
  filter_upwards [l, p, q, time_near t] with _ g p q a
  exact ⟨⟨by unfold NearRadius; rw [p, q]; norm_num, a⟩, .inr (max_le_iff.mpr g)⟩

end

/-! ## Exact symmetries -/

section

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

lemma mirror_cbra [BaseAPI] {I : Type} [Fintype I] [DecidableEq I] [Swap I]
    {d M} {R : Reflection → COp I I} (h : MirrorAction d M R) (r : Reflection)
    {x y : CField I} (hx : Fits 1 x) (hy : Fits 1 y) :
    cbra (R r x) (R r y) = cbra x y := by
  have m := (h.mbd r).maps
  rw [m.cbraLaw hx (bar_fits (m.ap hy)), h.dag, h.bar, h.inv]

variable [Request] [Design] [Scene] [Kit] [BaseAPI] [RoughAPI] [KitCost] [KitBasic]
variable {x y : Hy StateField}

lemma symmetricK (hx : Ev (Fits 1 x)) (hy : Ev (Fits 1 y)) :
    Ev (cbra x (opK y) = cbra y (opK x)) := by
  filter_upwards [hx, hy, KitBasic.k_bar, KitBasic.k_dag, ombK.maps] with _ hx hy b d m
  rw [m.cbraLaw' hy (bar_fits hx), d, b]
  exact (m.ap hx).cbra_comm_one hy

lemma wallK [MirrorOK] (hx : Ev (Fits 1 x)) (hy : Ev (Fits 1 y)) :
    Ev (cbra (reflectState .wall x) (opK (reflectState .wall y)) = cbra x (opK y)) := by
  filter_upwards [hx, hy, KitBasic.k_reflect .wall, ombK.maps] with _ hx hy r m
  have q := (MirrorOK.state.mbd .wall).maps
  rw [← m.mul_ap q hy, r, q.mul_ap m hy]
  exact mirror_cbra MirrorOK.state _ hx (m.ap hy)

end

open Ultra Micro RM Years Action MeasureTheory
open scoped Real Years.TimePrice FastInstances FastInstances.Normed

open Null.Diag
set_option linter.unusedSectionVars false

variable [Request] [Design] [Scene] [Pace] [Span] [Mosaic]
variable [GoodSpan] [Timing] [Sparse] [SiteAPI] [MosaicOK] [LocalGeoAPI] [CutAPI]
variable [Kit] [Stage] [KitSym] [TieSym] [RawKit] [Front.RakeData]
variable [RoughAPI] [ConAPI] [GalaxyAPI] [BrightSky] [BaseAPI] [TimeAPI] [PaneAPI]
variable [RunAPI] [ExtractionCost] [RawBasic] [MirrorOK] [BandsAPI] [ExtractionBandsAPI]
variable [TieAtomAPI] [SlotAPI] [BreachAPI] [ScoreAPI]
variable [KitCost] [KitBasic] [StageOK] [RawCost] [RawFormAPI]

variable {i : HPane} {e f : Hy Event} {p q r s : Hy ℝ}
variable {x y z t : Hy RunField} {A B C D : Hy ℝ}

/-- A term of the decomposition over events and all bands. -/
structure Slate (e : Hy Event) (p q : Hy ℝ) : Prop extends Venue e where
  first : Ev (p ∈ allBands)
  second : Ev (q ∈ allBands)

lemma Slate.turn (a : Slate e p q) : Slate (opp e) p q :=
  ⟨a.opposite, a.first, a.second⟩

lemma Author.writeBand (h : Author i x A) (b : Ev (p ∈ allBands)) :
    Ev (reflectState .wall (band p x) = band p x) := by
  filter_upwards [band_reflect h.motif.conorm (range_band b).one, h.mirror] with _ r m
  rw [← r, m]

lemma Author.writePair (h : Author i x A) (k : Author i y B)
    (e : Hy Event) (p q : Hy ℝ) :
    Ev (reflectState .wall (e.correction p q x y) = (opp e).correction p q x y) := by
  filter_upwards [correction_reflect h.motif.conorm k.motif.conorm e p q,
    h.mirror, k.mirror] with _ r m n
  rw [← r, m, n]

lemma wallA (a : Slate e p q)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (d : Hy Bool) :
    Ev (blockA e p q d x y z = blockA (opp e) p q d x y z) := by
  have c := cube_mirror a.toVenue d
    (Voice.single hx a.band).conorm
    (Voice.single hy a.first).conorm
    (Voice.single hz a.second).conorm
  have k := wallK
    (wax_correction (p := p) (q := q) hy.toTested hz.toTested a.toVenue).motif.ball.fits
    (ready_inject hx.toPlayer).motif.ball.fits
  unfold blockA
  filter_upwards [c, k, hx.writeBand a.band, hy.writeBand a.first, hz.writeBand a.second,
    hy.writePair hz e p q, hx.mirror, inject_reflect hx.motif.conorm .wall] with _ c k i j l m n h
  rw [← k, ← c, i, j, l, m, ← h, n]
  rfl

lemma wallB (a : Slate e p q) (b : Slate f r s)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) (d : Hy Bool) :
    Ev (blockB e p q f r s d x y z t = blockB (opp e) p q (opp f) r s d x y z t) := by
  have c := cube_mirror a.toVenue d
    (wax_correction (p := r) (q := s) hz.toTested ht.toTested b.toVenue).motif.conorm
    (Voice.single hx a.first).conorm
    (Voice.single hy a.second).conorm
  unfold blockB
  filter_upwards [c, hx.writeBand a.first, hy.writeBand a.second, hz.writePair ht f r s]
    with _ c i j k
  rw [← c, i, j, k]

lemma wallC (a : Slate e p q) (b : Slate f r s)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D) :
    Ev (blockC e p q f r s x y z t = blockC (opp e) p q (opp f) r s x y z t) := by
  have k := wallK
    (wax_correction (p := r) (q := s) hz.toTested ht.toTested b.toVenue).motif.ball.fits
    (wax_correction (p := p) (q := q) hx.toTested hy.toTested a.toVenue).motif.ball.fits
  unfold blockC
  filter_upwards [k, hx.writePair hy e p q, hz.writePair ht f r s] with _ k i j
  rw [← k, i, j]

/-! ## Participation criteria -/

lemma cube_needed (a : Venue e)
    {r s t : Part} {u v w : Hy RawField} {d : Hy Bool}
    (h : Voice i r u A) (g : Voice i s v B) (j : Voice i t w C)
    (n : ¬ ‖e.cube d u v w‖ ≺[coarse] 1) :
    Playing i e ∧ Hits e r.freq u := by
  have f : Ev (e.tile.factor tT ≠ 0) := by
    refine ev_not.mpr fun b => n ?_
    aprice [b.mono fun a => norm_eq_zero.mpr (inert_cube a d u v w)]
  obtain ⟨x, _, _, p⟩ := cube_life a (h.book e) (g.book e) (j.book e) n
  exact ⟨p.elim (h.playing a f) (fun b => b.elim (g.playing a f) (j.playing a f)), x⟩

lemma vote_size (k p q : Hy ℝ) : vote k p q ≲[faint] 1 := by
  have h : Ev (0 ≤ vote k p q ∧ vote k p q ≤ 1) := by
    refine .of_forall ?_
    intro
    unfold vote
    split_ifs <;> norm_num
  aprice [h]

lemma fades_add {u v : Hy ℂ} (h : ‖u‖ ≺[coarse] 1) (g : ‖v‖ ≺[coarse] 1) :
    ‖u + v‖ ≺[coarse] 1 := by aprice [h, g, Ev.of_forall (norm_add_le u v)]

lemma neededA (a : Slate e p q)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) {d : Hy Bool}
    (n : ¬ ‖blockA e p q d x y z‖ ≺[coarse] 1) : Playing i e := by
  by_contra g
  have c : ‖e.cube d (band e.k x) (band p y) (band q z)‖ ≺[coarse] 1 := by
    by_contra h
    exact g (cube_needed a.toVenue (.single hx a.band) (.single hy a.first)
      (.single hz a.second) h).1
  have k := ombK.ap (ready_inject hx.toPlayer).motif.ball
  simp only [one_mul] at k
  have m : Moot (e.correction p q y z) :=
    moot_correction hy.toTested hz.toTested a.toVenue (fun l => g l.play)
  apply n
  unfold blockA
  refine fades_add ?_ (moot_cbra_l m k)
  simp only [norm_smul, Real.norm_eq_abs]
  price [c, vote_size e.k p q]

lemma normalizeB (i : HPane) (e : Hy Event) (p q : Hy ℝ) (f : Hy Event) (r s : Hy ℝ)
    (d : Hy Bool) (x y z t : Hy RunField) :
    Ev (blockB e p q f r s d x y z t =
      ceiling(i) • e.cube d τ(i, f;r, s;z, t) (band p x) (band q y)) := by
  filter_upwards [recovery i f r s z t] with _ h
  rw [blockB, ← h]
  simp only [← Complex.coe_smul]
  exact (linear_cube e d).one.map_smul ..

lemma neededB (a : Slate e p q) (b : Slate f r s) (k : Ev (e.k = f.k))
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D)
    {d : Hy Bool} (n : ¬ ‖blockB e p q f r s d x y z t‖ ≺[coarse] 1) :
    Live i f r s ∧ (Joint i e f ∨ (RayLine i e ∧ RayLine i f ∧ Ev (MaskB e f))) := by
  have f0 : ¬ ‖e.cube d τ(i, f;r, s;z, t) (band p x) (band q y)‖ ≺[coarse] 1 := by
    intro h; apply n
    refine sn (normalizeB i e p q f r s d x y z t) ?_
    simp only [norm_smul, Real.norm_eq_abs]
    price [h, ceiling_price i]
  obtain ⟨he, h⟩ := cube_needed a.toVenue (.duet _ _ hz ht b.toVenue)
    (.single hx a.first) (.single hy a.second) f0
  have l : Live i f r s := by
    by_contra t
    obtain ⟨x, _, n⟩ := h
    exact n (quiet_token hz.toTested ht.toTested b.toVenue t x)
  have r := l.play
  obtain ⟨g, j⟩ := (l.signal hz.toTested ht.toTested).heard he h
  have m : Ev (Matched e f) := by unfold Matched; aprice [dims he, k]
  refine ⟨l, ?_⟩
  rcases pair_matched he r l.paying.2.left m g j with h|⟨p, q, t⟩
  · exact .inl h
  exact .inr ⟨p, q, t.and k⟩

lemma neededC [KernelAPI] [ThroughAPI] (a : Slate e p q) (b : Slate f r s)
    (hx : Author i x A) (hy : Author i y B) (hz : Author i z C) (ht : Author i t D)
    (n : ¬ ‖blockC e p q f r s x y z t‖ ≲[faint] ceiling(i)^2 * N ^ (-10 * nullGain)) :
    Live i e p q ∧ Live i f r s ∧
      (Joint i e f ∨ (RayLine i e ∧ RayLine i f ∧ Ev (MaskC e f))) := by
  unfold blockC at n
  have u := (wax_correction (p := p) (q := q) hx.toTested hy.toTested a.toVenue).motif.ball
  have v := (wax_correction (p := r) (q := s) hz.toTested ht.toTested b.toVenue).motif.ball
  have d := symmetricK v.fits u.fits
  have l : Live i f r s := by
    by_contra h
    have k := ombK.ap u
    simp only [one_mul] at k
    have m := moot_correction hz.toTested ht.toTested b.toVenue h
    price [n, ceiling_price i, moot_cbra_l m k]
  have j : Live i e p q := by
    by_contra h
    have k := ombK.ap v
    simp only [one_mul] at k
    have m := moot_correction hx.toTested hy.toTested a.toVenue h
    price [n, ceiling_price i, moot_cbra_l m k, d.mono (congrArg norm)]
  refine ⟨j, l, pair_K (j.signal hx.toTested hy.toTested) (l.signal hz.toTested ht.toTested)
    l.paying.2.left (fun k => n ?_)⟩
  have eq : Ev (‖cbra (f.correction r s z t) (opK (e.correction p q x y))‖ =
      ceiling(i)^2 * ‖cbra τ(i, e;p, q;x, y) (opK τ(i, f;r, s;z, t))‖) := by
    filter_upwards [d, recovery i e p q x y, recovery i f r s z t] with _ d i' j'
    rw [d, ← i', ← j', LinearMap.map_smul_of_tower, cbra_rsmul_left, cbra_rsmul_right,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (P_pos _).le, ← mul_assoc, pow_two]
  aprice [eq, k]

lemma neededF [DyadAPI] (a : Slate e p q) {F : Hy RawField} (g : GoodForce F)
    (hx : Author i x A) (hy : Author i y B)
    (n : ¬ ‖cbra (e.correction p q x y) F‖ ≲[faint] ceiling(i) * (m * N ^ (-10 * nullGain))) :
    RayLine i e := by
  have l : Live i e p q := by
    by_contra h
    have u := moot_correction hx.toTested hy.toTested a.toVenue h
    price [n, moot_cbra_l u g.motif.ball, ceiling_price i]
  refine (classify l.play l.paying.2.left).resolve_left fun c => n ?_
  have eq : Ev (‖cbra (e.correction p q x y) F‖ =
      ceiling(i) * ‖cbra τ(i, e;p, q;x, y) F‖) := by
    filter_upwards [recovery i e p q x y] with _ r
    rw [← r, cbra_rsmul_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (P_pos _).le]
  aprice [eq, signal_force (l.signal hx.toTested hy.toTested) c l.lo g]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Root
