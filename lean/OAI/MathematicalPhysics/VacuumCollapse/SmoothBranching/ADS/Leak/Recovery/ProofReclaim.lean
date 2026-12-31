module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Recovery.ProofGap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Plateau.Tail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CellsEnergy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Force.Worthy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVComm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIImage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastDegreeAPICalibration
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Recovery and strict score improvement

Proof of `Years.RestoreLeak`, combining action identities in pair variables,
the critical estimate in gap form (`Gap`), the plateau estimates,
and the high-band wave energy result.

Parts:

1. Closing the argument assuming the results of gradient work.
2. Working gradient bounds.

## Closing the argument

ADS Y Leak: “Recovery of the outside norms.” Use tested equations to
recover above-window smallness also for the elliptic fields; couple
this with the results of the wave energy argument and close an iteration
at the level of approximability in the pair norm.

* `Reimbursement` and `Earnings` package the returns from gradient work.
* The elliptic gain comes through duality (`Reimbursement.low`, `.tail`);
  wave gain comes from the wave energy and recovery argument
  (`MusterAPI`).
* These combine (`Earnings.step`); this gives meter score improvement,
  still as a function of the bill.
* `improve`: assume for contradiction that score didn't recover
  strictly. Use that to *stay* above the floor and do as many steps
  as needed: the bill shrinks so much the floor would be negligible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Recovery

set_option autoImplicit false

noncomputable section
open scoped Ultra.Auction

section
open scoped FilterAll
open Ultra Micro RM Years Action Front
open scoped FastInstances FastInstances.Normed

open Plateau
open scoped Years.TimePrice

attribute [local price_def] credit

/-! ## Elliptic tests

Assume reimbursement on near probes pairing against the elliptic
field in both a through-seam and an above-seam test. Split the field;
appropriately chosen Near tests now yield estimates on the through-seam
and above-seam parts themselves.
-/

section Ell

variable [Request] [Design] [Scene] [Pace] [Span] {i : HPane} {a u : Slide}
  {C : Hy ℝ}

def wage [Moment] [Tempo] [Horizon] (C : ℝ) (i : Pane) := C / W (mark i)

/-- Rejects the local narrow bandwidth specified by the slide. -/
def Reject (a : Slide) (i : HPane) (t : Hy EllField) : Prop :=
  ∀ b : Hy EllField, Around b i → LeanBw a i b → ‖pair t b‖ ≺[coarse] 1

/-- The two tests on the elliptic fields. -/
structure Reimbursement (C : Hy ℝ) (x : Hy EllField) : Prop where
  floor : 1 ≲[coarse] C
  motif : Motif 8 x
  through {u : Slide} {i : HPane} {a : Slide} {t : Hy EllField}
      (hm : Motif 8 t) (hn : Near t i)
      (hd : Dim (seam u (mark i)) t)
      (hr : Reject a i t)
      (hb : OBall faint 1 t 1) :
    Paid (pair t x) (wage C i)
  above {u : Slide} {i : HPane} {t : Hy EllField}
      (hm : Motif 8 t) (hn : Near t i)
      (hl : Loud (seam u (mark i)) t)
      (hb : OBall faint (temp 0.5) t 1) :
    Paid (pair t x) (wage C i)

attribute [local price_def] wage

theorem W_positive (i : HPane) : Ev (0 < W (mark i)) := .of_forall (W_pos _)

theorem wage_floor [Timing] [GoodSpan] (h : 1 ≲[coarse] C) (i : HPane) :
    1 ≲[coarse] wage C i := by
  aprice [h, coarse_m, W_positive i, W_small i]

section
omit [Pace] [Span]
variable {I : Type} {x y : Hy (CField I)} {T : Hy (COp I I)}

theorem slips_l (h : Moot x) (g : BL y) : Vapor (pair x y) := by
  have := h.pair_one g
  unfold Vapor; aprice [this]

theorem slips (h : BL x) (g : Moot y) : Vapor (pair x y) := by
  unfold Vapor
  have : Ev (‖pair x y‖ = ‖pair y x‖) := .of_forall (by intro; rw [← conj_pair, RCLike.norm_conj])
  aprice [this, (slips_l g h).small]

structure BalancedOp (T : Hy (COp I I)) : Prop where
  bop : BOp T
  adj : Ev (T† = T)

theorem BalancedOp.turn (h : BalancedOp T) (hx : BL x) (hy : BL y) :
    Ev (pair (T x) y = pair x (T y)) :=
  filter_all _ => by rw [(¡h.bop.maps).law ¡hx.fits (by simpa using ¡hy.fits), ¡h.adj]

variable [GalaxyAPI] [Fintype I]

theorem pane_balanced (i : HPane) : BalancedOp (pane (I := I) i) :=
  ⟨bop_pane i, .of_forall (pane_narrow _).dag⟩
end

variable [GoodSpan] [RatioAPI]

theorem wage_transport {j : HPane} (h : Halo i j) :
    wage C j ≲[faint] wage C i := by
  aprice [RatioAPI.W_flow.halo h, W_positive i, W_positive j]

section
variable [GalaxyAPI] [Sparse] {t y : Hy EllField}

theorem present (ht : BL t) (hy : BL y)
    (h : ∀ j : HPane, Halo i j → Paid (pair (pane j t) y) (wage C j)) :
    Paid (pair t (Wide i y)) (wage C i) := by
  simp only [Wide_sum, MatOp.sum_ap, pair_sum_right]
  have cnt : (wideSet i).card ≲[faint] (1 : Hy ℝ) := by
    refine Budget.Bound.trans ?_ paneCount_faint
    refine .of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall ?_)
    intro
    exact_mod_cast (Finset.card_le_univ _).trans (by simp [Pane])
  refine Budget.Bound.norm_sum' fun j hj => ?_
  have g := halo_of_wide hj
  exact cnt.mul_left (((h j g).congr ((pane_balanced j).turn ht hy)).weaken
    (wage_transport g)).bound

end

section
omit [RatioAPI] in
theorem dark [PitchAPI] (u) : BalancedOp (eclipse u) :=
  ⟨(PitchAPI.bound u).mono (Budget.subpow_le_poly ..), PitchAPI.adj u⟩

variable [PitchAPI] {t x : Hy EllField}

theorem Reject.eclipse (hr : Reject a i t) (hm : BL t) (u) :
    Reject a i (Leak.eclipse u t) := by
  intro b ha hb
  have lo := PitchAPI.low (u := u) hb
    ((RatioAPI.wheel_lt_boot _ _).trans (RatioAPI.boot_lt_seam _ _)) ha
  exact ((show Vapor _ from hr b ha hb).sub (slips hm lo) |>.congr
    (filter_all _ => by rw [¡((dark u).turn hm hb.oball), pair_sub_right, sub_sub_cancel])).small

namespace Reimbursement

variable [GalaxyAPI] [BrightSky]

theorem shone (hx : Reimbursement C x) (hm : Motif 8 t) (hn : Near t i)
    (hr : Reject a i t) (hb : OBall faint 1 t 1) (u) :
    Paid (pair t (eclipse u x)) (wage C i) :=
  (hx.through (PitchAPI.motif u hm)
    (hn.op (PitchAPI.deep _) (dark _).bop hm.ball)
    (PitchAPI.dim u hm.ball hn.around)
    (hr.eclipse hm.ball u) (pay_ap (PitchAPI.bound _) hb)).congr
    ((dark u).turn hm.ball hx.motif.ball)

variable [RoughAPI]

omit [RatioAPI] in
theorem shaded (hx : Reimbursement C x) (hm : Motif 8 t) (hn : Near t i)
    (hb : OBall faint (temp 0.5) t 1) (u) :
    Paid (pair t (x - eclipse u x)) (wage C i) :=
  (hx.above (hm.sub (PitchAPI.motif u hm))
    (hn.sub (hn.op (PitchAPI.deep _) (dark _).bop hm.ball))
    (PitchAPI.loud u hm.ball hn.around)
    (hb.sub (pay_ap (PitchAPI.temp_bound _ _) hb))).congr
    (filter_all _ => by
      rw [pair_sub_left, pair_sub_right, ¡((dark u).turn hm.ball hx.motif.ball)])

variable [ConAPI] [Sparse]

theorem tail_test (hx : Reimbursement C x) (hm : Motif 8 t)
    (hb : OBall faint (temp 0.5) t 1) (u) :
    Paid (pair t (Wide i (x - eclipse u x))) (wage C i) :=
  present hm.ball (hx.motif.sub (PitchAPI.motif u hx.motif)).ball fun j _ =>
    hx.shaded (hm.rough₁ ((smooth_pane _ _).tt le_rfl)) (near_pane _ hm.ball)
      (pay_ap (by simpa only [add_zero] using!
        ((smooth_pane faint j (I := EllIx)).tt le_rfl).shift.bound 0.5) hb) u

end Reimbursement
end

/-! ## Recovering norms -/

section
variable [Lens] [LensAPI] {I : Type} [Fintype I] {l p : Hy ℝ}
omit [Pace] [Span] [GoodSpan] [RatioAPI]

theorem lens_bound (l p : Hy ℝ) :
    OMB faint 1 1 (lens (I := I) l p) 1 :=
  .of_mbd (LensAPI.mbd.mono fun h => h _ _)

theorem lens_bal (l p : Hy ℝ) :
    BalancedOp (lens (I := I) l p) :=
  ⟨(lens_bound ..).mono (Budget.subpow_le_poly ..), LensAPI.adj.mono fun h => h _ _⟩

theorem motif_lens [RoughAPI] (ha : LargeAxes l p) {x : Hy (CField I)} (hx : Motif 8 x) :
    Motif 8 (lens l p x) := by
  simpa only [sub_sub_cancel] using hx.sub ((LensAPI.smooths ha hx.ball).motif _)

end

section
variable [Lens] [LensAPI] [GalaxyAPI] [BandAPI] [RoughAPI] {t : Hy EllField}

theorem pan_reject {j : HPane} (hh : Halo i j) {d : Slide} (hd : d < a)
    (ht : BL t) :
    Reject d j (pane j (lens (axle none a (mark i)) (wheel none a (mark i)) t)) := by
  intro z _ hz
  have la := RatioAPI.axes none a (mark i)
  have vz := hz.rough₁ ((smooth_pane _ j).tt le_rfl)
  have m := LensAPI.kills la vz
    (by aprice [(RatioAPI.axle_flow none a).halo hh, RatioAPI.axle_lt none hd (mark j)])
    (by aprice [(RatioAPI.wheel_flow none a).halo hh, RatioAPI.wheel_lt none hd (mark j)])
  let l : Hy ℝ := axle none a (mark i)
  let p : Hy ℝ := wheel none a (mark i)
  have s := (lens_bal l p).turn ht vz.oball
  have r := (pane_balanced j).turn ((lens_bal l p).bop.bl ht) hz.oball
  exact ((slips ht m).congr (filter_all _ => ((¡r).trans ¡s).symm)).small

variable [BrightSky] [PitchAPI] [ConAPI] [Sparse]

theorem Reimbursement.low_test {x : Hy EllField} (hx : Reimbursement C x)
    (ht : Motif 8 t) (hb : OBall faint 1 t 1) (a u) :
    Paid (pair t (lens (axle none a (mark i)) (wheel none a (mark i))
      (Wide i (eclipse u x)))) (wage C i) := by
  have bm := PitchAPI.motif u hx.motif
  have bw := bm.rough₁ ((smooth_Wide _ i).tt le_rfl)
  refine Paid.congr ?_ ((lens_bal _ _).turn ht.ball bw.ball)
  have mt := motif_lens (RatioAPI.axes none a (mark i)) ht
  obtain ⟨d, hd⟩ := exists_lt a
  exact present mt.ball bm.ball fun j hh =>
    hx.shone (mt.rough₁ ((smooth_pane _ _).tt le_rfl)) (near_pane _ mt.ball)
      (pan_reject hh hd ht.ball)
      (pay_ap ((smooth_pane _ _).tt le_rfl).shift.l2 (pay_ap (lens_bound ..) hb)) u

end

variable [RoughAPI]

omit [Pace] [Span] [GoodSpan] [RatioAPI] in
/-- Norm recovery using regular dual tests. -/
theorem norm_dual {w : Hy (Wt (CIdx × EllIx))} {x : Hy EllField}
    (hx : Ev (Fits w x))
    (hm : Motif 8 (MatOp.weight (w * w) x))
    (floor : 1 ≲[coarse] C)
    (test : ∀ t : Hy EllField, Motif 8 t → OBall faint w⁻¹ t 1 → Paid (pair t x) C) :
    OBall faint w x C := by
  refine ⟨_, hx.mono (fun h => h.self), ?_⟩
  by_cases hn : 1 ≲[coarse] wnorm w x
  · let t : Hy EllField := (wnorm w x)⁻¹ • weightOp (w * w) x
    have m : Motif 8 t := by
      simp only [MatOp.run_weight] at hm
      exact (hm.rsmul .rfl).mono (by aprice [hn])
    have s := (test t m ⟨_, hx.mono (fun h => h.self.dualWeight.normalize), .rfl⟩).bound
    have val : Ev (‖pair t x‖ = wnorm w x) := by
      unfold t
      filter_upwards [hx] with k g
      rw [pair_rsmul_left, ← wpair_eq, g.wpair_self, ← Complex.ofReal_mul, sq]
      rw [show ∀ a : ℝ, a⁻¹ * (a*a) = a from fun a => by
        by_cases h : a = 0; · simp [h]
        rw [inv_mul_cancel_left₀ h], Complex.norm_real, Real.norm_of_nonneg (wnorm_nonneg ..)]
    aprice [s, val]
  · aprice [hn, floor]

variable [GalaxyAPI] [BrightSky] [Sparse] [PitchAPI] [ConAPI] [Timing]

section
variable {x : Hy EllField}

theorem Reimbursement.tail (hx : Reimbursement C x) (i : HPane) (u) :
    OBall faint (temp (-0.5)) (Wide i (x - eclipse u x)) (wage C i) := by
  have hm := (hx.motif.sub (PitchAPI.motif u hx.motif)).rough₁ ((smooth_Wide _ i).tt le_rfl)
  refine norm_dual (hm.ball.fits.mono fun h => h.wmono (temp.le_one (by norm_num)))
    ?_ (wage_floor hx.floor i) ?_
  · simpa only [← SobWt.add, show (-0.5:ℝ) + -0.5 = -1 by ring] using PitchAPI.weight hm
  · intro _ mt bt
    simp only [← SobWt.neg, neg_neg] at bt
    exact hx.tail_test mt bt u

variable [Lens] [LensAPI] [BandAPI]

theorem Reimbursement.low (hx : Reimbursement C x) (i : HPane) (a u) :
    OBall faint 1 (lens (axle none a (mark i)) (wheel none a (mark i))
      (Wide i (eclipse u x))) (wage C i) := by
  have hm := motif_lens (RatioAPI.axes none a (mark i))
    ((PitchAPI.motif u hx.motif).rough₁ ((smooth_Wide _ i).tt le_rfl))
  refine norm_dual hm.ball.fits ?_ (wage_floor hx.floor i)
    fun _ mt bt => hx.low_test mt (by simpa using bt) a u
  simpa only [mul_one, MatOp.weight_one, MatOp.one_ap] using hm

end

end Ell

/-! ## Returning to the meter

There are two types of pieces. A slice is well approximated in a
*narrower* bandwidth than the meter; a tail is completely above
the broad bandwidth, and cheap in weak size.
-/

variable [Request] [Design] [Scene]

attribute [local price_def] wage

section Meter
variable [Lens] [LensAPI] {l p : Hy ℝ} {t : Hy RunField} {A : Hy ℝ}

theorem loud_residue [DimAPI] {s : Hy ℝ} (ht : BL t) (hl : Loud s t)
    (ha : LargeAxes l p) (gap : p ≺[faint] s) (floor : 1 ≲[coarse] A) :
    OBall faint 1 (t - lens l p t) A := by
  let z : Hy RunField := t - lens l p t
  have b : BL z := (LensAPI.smooths ha ht).oball
  have g := LensAPI.smooths ha b
  have v := (Dim.of_bw g).gap hl gap g.oball ht
  have e : Ev (‖pair (z - lens l p z) t‖ = wnorm 1 z ^ 2) := filter_all _ => by
    rw [pair_sub_left, ¡((lens_bal l p).turn b ht), ← pair_sub_right, (¡b.fits).pair_self,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact ⟨_, b.fits.mono (fun h => h.self), by aprice [e, v, floor]⟩

variable [DimAPI] {s : Hy ℝ}

theorem score_split {l' p' : Hy ℝ} {y b : Hy RunField}
    (ht : BL t) (hl : Loud s t) (hw : weakSize t ≲[faint] A)
    (hb : Bw l' p' b) (err : OBall faint 1 (y - b) A)
    (floor : 1 ≲[coarse] A)
    (ha : LargeAxes l p) (gap : p ≺[faint] s)
    (gl : l' ≺[faint] l) (gp : p' ≺[faint] p) :
    weakSize (lens l p (t + y)) ≲[faint] A := by
  have m := LensAPI.kills ha hb gl gp
  have low : OBall faint 1 (lens l p b) A := by
    obtain ⟨a, h, g⟩ := m
    exact ⟨_, h, by aprice [g, floor]⟩
  have rem : OBall faint 1 (lens l p (t + y) - t) A := by
    refine (((pay_ap (lens_bound l p) err).add low).sub
      (loud_residue ht hl ha gap floor)).congr (.of_forall ?_)
    intro
    rw [map_sub, map_add]
    abel
  have e : Ev (weakSize (lens l p (t + y)) ≤
      2 * wnorm 1 (lens l p (t + y) - t) + weakSize t) :=
    filter_all _ => by
      have h := (weakSize.weak_add ¡rem.fits ¡ht.fits).trans
        (add_le_add_left (weakSize.weak_le ¡rem.fits) _)
      rwa [sub_add_cancel] at h
  have n := show Ev (0 ≤ weakSize (lens l p (t + y))) from
    .of_forall (weakSize.weak_nonneg _)
  aprice [e, n, hw, rem.norm]

end Meter

/-! ## The approximating pair

Restoring symmetries with controlled cost, then reading off the
approximation in terms of its two components.
-/

variable [Kit] {A : Hy ℝ}

section

variable {x y : Hy WaveField}

theorem half_cost (fx : Full x) (fy : Full y)
    (bx : X opPath x ≲[faint] A) (by' : X opPath y ≲[faint] A) :
    X opPath ((2 : ℂ)⁻¹ • (x+y)) ≲[faint] A := by
  have b : X opPath (x+y) ≲[faint] A :=
    Budget.Bound.trans (.of_le (.of_forall (Xr_nonneg ..))
      (filter_all _ => Xr_add_le _ _ ¡(fx 1) ¡(fy 1))) (bx.add by')
  simp only [X, Xr_smul]
  exact (Budget.Bound.const _).mul_left b

variable [BaseAPI] [KitBasic] [JointAPI] [GraphAPI] [RoughAPI]
open Dock

theorem wave_cost (fx : Full x) (bx : X opPath x ≲[faint] A) :
    X opPath (Dock.wave x) ≲[faint] A := by
  have fc : Full (cbar x) :=
    fun r => filter_all _ => (¡(fx r)).cbar (.full _)
  have bc : X opPath (cbar x) ≲[faint] A :=
    Budget.Bound.trans (.of_ev_eq (filter_all _ => (¡Xr_cbar) _ _ ¡(fx 1))) bx
  have fd : Full (clean x) := (fx.add fc).smul _
  have bd : X opPath (clean x) ≲[faint] A := half_cost fx fc bx bc
  have rr : Balanced faint (reflectWave .wall) :=
    (Balanced.of_steady (steady_reflect _)).mono (Budget.base_le _)
  have fp : Full (polish reflectWave x) := (fd.add (rr.full_ap fd)).smul _
  have bp : X opPath (polish reflectWave x) ≲[faint] A :=
    half_cost fd (rr.full_ap fd) bd ((rr.graph fd).trans bd)
  have sp : Steady .base 1 pin.op := by
    simpa only [mul_one] using! steady_projectTT.mul (steady_cone pin.pos pin.gap pin.lt)
  exact (((Balanced.of_steady sp).graph fp).mono (Budget.base_le _)).trans bp

theorem dock_cost [MirrorOK] {z : Hy RunField} (fw : Full (wavePart z))
    (bw : X opPath (wavePart z) ≲[faint] A)
    (be : OBall faint 1 (ellPart z) A) :
    DNorm (dock z) ≲[faint] A := by
  simp only [DNorm, wave_dock, ell_dock]
  refine (wave_cost fw bw).add (RBall.norm ?_)
  have b : OBall faint (temp 0) (ellPart z) A := by simpa using be
  obtain ⟨r, h, g⟩ := b
  have d : OBall faint (temp 0) (Dock.ell (ellPart z)) A :=
    ⟨_, h.mono (fun h' => ell_ball h'), g.add g⟩
  simpa using d

end

section
variable [BaseAPI] [KitBasic] [JointAPI] [GraphAPI] [RoughAPI] [MirrorOK]
  [BandAPI] [GalaxyAPI] [BrightSky] [AlignedAPI] [SplitAPI] [SplitDeepAPI]
  [ConeAPI] [ConeDeep]
  [Lens] [LensAPI]

variable {l p C : Hy ℝ} {i : HPane} {y : Hy RunField}

theorem assemble (ha : LargeAxes l p)
    (al : Ev (Aligned 0.03 y)) (ar : Around y i) (hy : BL y)
    (hc : Ticket .strong faint y A)
    {w : Hy WaveField} (aw : Around w i) (fw : FullBw l p w)
    (cw : X opPath w ≲[faint] X opPath (wavePart y))
    (ew : X opPath (wavePart y - w) ≲[faint] C)
    (ee : OBall faint 1 (lens l p (ellPart y)) C) :
    ∃ z : Hy RunField, Ev (Aligned 0.2 z) ∧ Around z i ∧ Bw l p z ∧
      DNorm z ≲[faint] A ∧ DNorm (y - z) ≲[faint] C := by
  have he := Tether.right.bl hy
  have ae := Tether.right.around hy ar
  let e : Hy EllField := ellPart y - lens l p (ellPart y)
  have pe : Pad l p i e :=
    ⟨LensAPI.smooths ha he, ae.sub (ae.op (LensAPI.deep ha) (lens_bal ..).bop he)⟩
  have ce : OBall faint 1 e A := hc.ell.sub (pay_ap (lens_bound ..) hc.ell)
  have pw : Pad l p i w := ⟨fw.bw, aw⟩
  have d := (pw.sum_pair pe).docked
  refine ⟨_, .of_forall ((dock_aligned _).mono (by norm_num)), d.around, d.bw, ?_, ?_⟩
  · apply dock_cost <;> simp only [wavePart, ellPart, sumLeft_sumPair, sumRight_sumPair]
    · exact fw.full
    · exact cw.trans hc.wave
    · exact ce
  · have cost : DNorm (dock (y - sumPair w e)) ≲[faint] C := by
      apply dock_cost <;> simp only [map_sub, wavePart, ellPart, sumLeft_sumPair, sumRight_sumPair]
      · exact hc.ok.wave.sub fw.full
      · exact ew
      · simpa only [e, ellPart, sub_sub_cancel] using ee
    exact Budget.Bound.trans
      (.of_ev_eq (filter_all _ => by rw [dock_sub, dock_fixed ¡al])) cost

end

/-! ## Recovery step -/

def gain [Moment] : ℝ := N ^ (-kap / 10)
attribute [local price_def] gain

section
omit [Scene] [Kit]
variable [Moment] [SplitAPI]

theorem wave_Wide (i) (x : RunField) :
    wavePart (Wide i x) = Wide i (wavePart x) := sumLeft_Wide ..
theorem ell_Wide (i) (x : RunField) :
    ellPart (Wide i x) = Wide i (ellPart x) := sumRight_Wide ..

end

section
omit [Kit]

theorem credit_gain : credit ≲[faint] gain := by price []

theorem gain_poly : gain ≐[coarse] 1 := by price [coarse_m]

theorem gain_small : gain ≺[faint] 1 := by price [faint_m]
end

variable [Pace] [Span]
variable [Dial] [Fleet] [Voyage] [Shot] [Cargo] [Tow] [Vessel] [Bench]

/-- Returns from the working gradient estimates. -/
structure Earnings [WGeo.Yard] [Press] (r : Hy ℝ) : Prop where
  wave : ∀ u : Slide, ∃ v : Hy Veil, MusterWork (wavePart pairX) r u v
  ell : Reimbursement (credit * r) (ellPart pairX)

variable [Null.Tie] [GoodSpan] [GoodShot] [Sharp] [FloorAPI]

theorem motif : Motif 8 pairX :=
  FloorAPI.manifest.motifX.lower (by price [])

variable [GalaxyAPI] [BrightSky]

theorem warm_pair : Warm pairX := by
  intro i _ h
  have hi : ¬ Active i := fun g => h ⟨_, g, .rfl⟩
  unfold Active at hi
  have e := FloorAPI.manifest.inactive i ((ev_not.mpr hi).mono fun n m => n
    ⟨le_trans (by linarith only [L_pos]) m.1, m.2.trans (by linarith only [L_pos])⟩)
  have g : Agree pairX 0 i :=
    (agree_Wide i motif.ball).symm.trans (.of_moot (by simpa))
  simpa only [sub_zero] using g.moot_pane

variable [Meter] [Stage] [RawKit] [TailAPI]
  [RatioAPI] [BandAPI] [ConAPI] [RoughAPI] [JointAPI] [AlignedAPI]
  [SplitAPI] [SplitDeepAPI] [MirrorOK] {f r : Hy ℝ}

theorem muster (hf : Wager f) (ht : Tab f r) : Muster (wavePart pairX) r where
  motif := motif.rough₁ ((smooth_sumLeft.tt le_rfl).mono_budget (Budget.base_le _))
  cone := FloorAPI.manifest.aligned.mono fun h => (h.mono (by norm_num)).cone
  tt := FloorAPI.manifest.aligned.mono fun h => h.tt
  warm := RatioAPI.warm_op motif.ball warm_pair deep_sumLeft bop_left
  bill u i a := by
    obtain ⟨z, al, ar, zf, _, e⟩ := ht.memo i a u
    refine ⟨_, Tether.left.around zf.oball ar,
      (bw_wave zf).full_cone (by norm_num) (al.mono fun h => h.cone), ?_⟩
    have b : X opPath (wavePart (Wide i (slice u pairX) - z)) ≲[faint]
        DNorm (Wide i (slice u pairX) - z) :=
      .of_le (.of_forall (Xr_nonneg ..)) (.of_forall (X_le_DNorm _))
    simp only [map_sub, wave_Wide, slice_wave] at b
    aprice [b, e]
  tail u i := by
    have b : wnorm 1 (wavePart (Wide i (pairX - slice u pairX))) ≲[faint]
        weakSize (Wide i (pairX - slice u pairX)) :=
      .of_le (.of_forall (wnorm_nonneg ..))
        (.of_forall (le_add_of_nonneg_right (wnorm_nonneg ..)))
    simp only [wave_Wide, map_sub wavePart.run, slice_wave] at b
    aprice [b, (TailAPI.report hf u).tail i, ht.floor]

variable [WGeo.Yard] [Press] [MusterAPI]
  [PitchAPI] [Sparse] [Timing]

theorem Earnings.tail (h : Earnings r) (hf : Wager f) (ht : Tab f r) (i : HPane) (u) :
    weakSize (Wide i (pairX - slice u pairX)) ≲[faint] wage (gain * r) i := by
  simp only [weakSize, wave_Wide, ell_Wide, map_sub wavePart.run, map_sub ellPart.run,
    slice_wave, slice_ell]
  have b := MusterAPI.improve_tail _ _ ht.pos ht.poly.symm (muster hf ht) h.wave u i
  apply Budget.Bound.add
  · aprice [b, W_positive i]
  · aprice [(h.ell.tail i u).norm, credit_gain]

variable [BaseAPI] [KitBasic] [GraphAPI] [ConeAPI] [ConeDeep] [Lens] [LensAPI]

theorem Earnings.step (h : Earnings r) (hf : Wager f) (ht : Tab f r) :
    Memo pairX (gain * r) := by
  intro i a u
  have s := TailAPI.report hf u
  have al : Ev (Aligned 0.03 (Wide i (slice u pairX))) :=
    s.aligned.mono fun g => (g.aligned_Wide i).mono (by norm_num)
  have my := s.motif.rough₁ ((smooth_Wide _ i).tt le_rfl)
  have hc := Ticket.of_dn (Ticket.of_cone (by norm_num) (al.mono fun g => g.cone) my).ok (s.cap i)
  obtain ⟨w, aw, fw, _, _, cw, ew⟩ := MusterAPI.improve _ _ ht.pos ht.poly.symm
    (muster hf ht) h.wave u i a
  obtain ⟨z, az, ar, b, c, e⟩ := assemble (C := wage (gain * r) i)
    (RatioAPI.axes none a (mark i)) al (around_Wide _ s.motif.ball) my.ball hc aw fw
    (by simpa only [wave_Wide, slice_wave] using cw)
    (by simp only [wave_Wide, slice_wave]; aprice [ew, W_positive i])
    (by simp only [ell_Wide, slice_ell]; exact (h.ell.low i a u).trans (by aprice [credit_gain]))
  exact ⟨z, az, ar, b, c, by aprice [e, W_positive i]⟩

variable [TopMeter] [DimAPI]

theorem Earnings.score_gain (h : Earnings r) (hf : Wager f) (ht : Tab f r) :
    score pairX ≲[faint] gain * r := by
  let a : Slide := ⟨0.5, by norm_num, by norm_num⟩
  let u := a
  obtain ⟨i, l, p, hl, hp, bound⟩ := TopMeter.top pairX
  obtain ⟨z, az, _, bz, _, e⟩ := h.step hf ht i a u
  have s := TailAPI.report hf u
  have ey := s.motif.rough₁ ((smooth_Wide _ i).tt le_rfl)
  have vy := Ticket.of_cone (by norm_num)
    (s.aligned.mono fun g => (g.aligned_Wide i).cone) ey
  have vz := Ticket.of_cone (by norm_num) (az.mono fun g => g.cone) (bz.motif 8)
  have cost := score_split
    ((motif.sub s.motif).rough₁ ((smooth_Wide _ i).tt le_rfl)).ball
    (s.loud i) (h.tail hf ht i u) bz
    ((Ticket.of_dn (vy.ok.sub vz.ok) (by aprice [e, W_positive i])).l2)
    (wage_floor (by aprice [gain_poly, ht.poly]) i)
    ((RatioAPI.boot_axes (mark i)).congr (l' := l) (p' := p)
      (by aprice [hl]) (by aprice [hp]))
    (by aprice [hp, RatioAPI.boot_lt_seam u (mark i)])
    (by aprice [hl, RatioAPI.axle_lt_boot a (mark i)])
    (by aprice [hp, RatioAPI.wheel_lt_boot a (mark i)])
  simp only [map_sub, sub_add_cancel] at cost
  aprice [bound, cost, W_positive i]

theorem improve (hf : Wager f) (earn : ∀ r : Hy ℝ, Tab f r → Earnings r) :
    Ev (score pairX < f) := by
  by_contra bad
  have b : Ev (f ≤ score pairX) := (ev_not.mpr bad).mono fun h => le_of_not_gt h
  refine Budget.decay gain_small (A := m⁻¹) (by aprice [coarse_m]) (fun n => ?_) hf.poly.2
  suffices t : Tab f (gain ^ n * m⁻¹) from t.floor
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    refine ⟨.of_forall (inv_pos.mpr m_pos), by aprice [coarse_m], by price [hf.low], ?_⟩
    intro i a u
    refine ⟨0, .of_forall .zero, .zero, .zero (RatioAPI.axes none a _).toAxes,
      by simp only [DNorm_zero]; exact .zero, ?_⟩
    simp only [sub_zero]
    aprice [W_small i, W_positive i, (TailAPI.report hf u).cap i, brim_le i]
  | succ n ht =>
    simp only [pow_succ', mul_assoc]
    have g := earn _ ht
    exact ⟨ht.pos.mono (fun h => mul_pos (Real.rpow_pos_of_pos N_pos _) h),
      by aprice [gain_poly, ht.poly],
      by aprice [b, hf.pos, g.score_gain hf ht],
      g.step hf ht⟩

theorem by_power (F : ℕ) (hF : (Years.D : ℝ)^30 ≤ F)
    (h : Ev (score pairX ≤ m ^ F))
    (earn : ∀ f r : Hy ℝ, Wager f → Tab f r → Earnings r) :
    Ev (score pairX < m ^ F) := by
  obtain ⟨_, _, _, _, _, e⟩ := TopMeter.top pairX
  have hf : Wager (m ^ F) :=
    ⟨.of_forall (pow_pos m_pos _), by aprice [coarse_m],
     by price [hF], .of_le (e.mono fun g => g.1) h⟩
  exact improve hf fun r => earn _ r hf

end

/-!
# Working gradient bounds

The central estimate is `work`: nonlinear residual small at
the leakage cost with a gain, on probes rejecting the low
bandwidths. We isolate a phase throughout, also on the energy test.
With the gradient comparisons supplied by the plateau results
this leads to `earnings`, the energy and high-test estimates.
-/

-- Internal proof with common analysis dependencies.

set_option linter.unusedSectionVars false

open Ultra Micro RM Years Action Front
open scoped FastInstances FastInstances.Normed

open Plateau Null Front.Epoch
open scoped Lite

variable [Request] [Design] [Scene] [Pace] [Kit]
  [Sparse] [Timing] [BandAPI] [RatioAPI] [BaseAPI] [GalaxyAPI]
  [BrightSky] [ConAPI] [JointAPI] [AlignedAPI] [SplitAPI] [GraphAPI] [RoughAPI]
  [ConeAPI] [SplitDeepAPI] [ConeDeep] [DimAPI] [RunAPI]
variable [Dial] [Fleet] [Vessel] [Bench] [Tow] [Cargo] [Meter]
  [RawKit] [Stage] [Strip.Seed] [Null.Tie] [RakeData] [Potentials] [Press] [WGeo.Yard]
  [Channel] [Critical] [FloorAPI] [TailAPI]
  [CargoOK] [Force.Lit] [Force.Worthy] [FormAPI]
  [PrincipalBounds] [PotentialOK] [PotentialAlgebra] [PressAPI] [PressComm]

section

variable [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp]
variable {i : HPane} {a u v : Slide} {x y t : Hy RunField} {f r : Hy ℝ}

/-! ## Some costs -/

def rate [Moment] := N ^ (50*Years.eta)

section
open scoped Years.TimePrice Front.Epoch.Rates
attribute [local price_def] rate brim

lemma scale_poly (s : Hy ℝ) : P s ≐[coarse] 1 := by
  price [Timing.P_lower s, Timing.P_upper s]

lemma rate_range : Ev (1 ≤ rate ∧ rate ≤ N ^ (0.000001 : ℝ)) := by price []
lemma rate_poly : rate ≐[coarse] 1 := by price []
lemma rate_price (s : Hy ℝ) : brim s ≲[faint] rate / P s := by price [Timing.daylight s]

lemma rate_gain : (rate + N^b)^2 ≲[faint] N ^ (kap/10000) := by price []

lemma axle_in (a : Slide) (s : Hy ℝ) :
    N^(1.3:ℝ) ≲[faint] axle none a s ∧ N ≲[faint] axle none a s := by
  simp only [axle]
  price [Stretch.shift s, a.property.1]

lemma seam_big (u : Slide) (s : Hy ℝ) : N ≲[faint] seam u s := by
  unfold seam
  price [Timing.P_lower s, u.property.1]

lemma slip : Ev (0.02 + N ^ (-0.7 : ℝ) ≤ 0.05) := by
  simp only [← le_sub_iff_add_le']
  price []

end

/-! ## The phase

Under a cap, a pilot estimate suffices for the phase properties.
This works both on the sliced field and on narrow fillers.
-/

lemma Sheltered.phase (hx : Sheltered x) : YearVeil (potential incoming x) := by
  have hF := Force.Worthy.good
  have wide (j : HPane) : Native j (Wide j x) (rate / P (mark j)) :=
    ((hx.sized j).mono (rate_price _)).native
      (.of_forall (div_pos (Real.rpow_pos_of_pos N_pos _) (P_pos _)))
      (by aprice [rate_poly, scale_poly (mark j)])
  obtain ⟨b, p, l⟩ := PotentialOK.pilot hF hx.acceptable rate_range wide
  refine ⟨b, p, PotentialOK.scalar hF.motif Force.Lit.holds.real hx.acceptable
    (hx.aligned.mono fun g => g.real), ?_⟩
  intro z hz s t q hq g hg hs
  exact (l z hz s t q hq g hg hs).trans (rate_gain.mul .rfl)

lemma phase_band {V : Hy Veil} {l p : Hy ℝ} {x : Hy WaveField}
    (Vh : YearVeil V) (hl : N ≲[faint] l)
    (hx : FullBw l p x) (hc : Ev (InCone 0.4 x)) :
    FullBw l p (V.op x) :=
  (PressComm.fullBw Vh.basic Vh.placed hl hx).congr
    ((PressComm.compress_eq.and hc).mono fun g => g.1 V g.2)

lemma phase_bop {V : Hy Veil} (Vh : YearVeil V) : BOp V.op := by
  simpa only [Lane.wt_zero] using (PressAPI.shift Vh.basic).omb
    (show (0:ℝ) + 0 ≤ 0 by norm_num)

lemma phase_tt {V : Hy Veil} (Vh : YearVeil V) {x : Hy WaveField}
    (hx : BL x) (h : Ev (IsTT x)) : Ev (IsTT (V.op x)) := by
  filter_upwards [PressAPI.rules, h, hx.fits, (phase_bop Vh).maps] with _ r e f m
  have p : MMaps 1 1 projectTT := by
    rw [projectTT_eq]
    exact (mbd_cjoint _ zero_le_one (by intros; split <;> simp)).maps
  rw [IsTT, ← p.mul_ap m f, r.tt_op, m.mul_ap p f, e]

/-! ## Basic gradient estimates on projected probes -/

lemma dust {z : Hy ℂ} (h : ‖z‖ ≺₀[coarse] 1) : Dust z := by unfold Dust; aprice [h]

lemma g_agree {F G : Hy RawField}
    (hf : Motif 8 F) (hg : Motif 8 G)
    (hx : Motif 8 x) (hy : Motif 8 y) (ht : Motif 8 t) (hn : RM.Near t i)
    (ef : Agree F G i) (ex : Agree x y i) :
    Dust (gForce F x t - gForce G y t) := by
  unfold gForce
  exact FormAPI.gGrad_agree (hf.lower (by decide)) (hg.lower (by decide))
    (motif_inj (hx.lower (by decide))) (motif_inj (hy.lower (by decide)))
    (motif_inj (ht.lower (by decide))) (near_inj (ht.lower (by decide)) hn)
    ef (agree_inj (hx.lower (by decide)) (hy.lower (by decide)) ex)

open scoped Years.TimePrice Front.Epoch.Rates in
lemma replacement (i : HPane) (a : Slide) :
    ∃ F : Hy RawField, LeanBw a i F ∧ Agree incoming F i ∧ OBall faint 1 F 1 := by
  have axes := (RatioAPI.axes none a (mark i)).toAxes
  have c := Force.Lit.holds
  by_cases h : Halo 0 i
  · refine ⟨incoming, c.bw.widen axes (axle_in _ _).1 ?_, .refl _ _, ?_⟩
    · have pe := RatioAPI.P_flow.halo h
      simp only [mark_zero] at pe
      simp only [wheel]
      price [pe, a.property.1]
    · exact (c.temp_cost.wmono_ev
        (.of_forall (temp.one_le (by norm_num)))).trans (by price [])
  exact ⟨0, .zero axes, c.near.around.away h, .zero⟩

lemma gradient_crude {F : Hy RawField} {A B : Hy ℝ}
    (hf : Motif 8 F) (hx : Motif 8 x) (ht : Motif 8 t) (hn : RM.Near t i)
    (fa : MotifOver 4 faint A F) (xa : MotifOver 5 faint A x)
    (tb : OBall faint 1 (injectPair t) B)
    (ha : 1 ≲[faint] A) (hb : 1 ≲[coarse] B) :
    Paid (gForce F x t) (A^7 * B * P (mark i)^200) := by
  unfold gForce
  exact FormAPI.gGrad_crude (hf.lower (by decide)) (motif_inj (hx.lower (by decide)))
    (motif_inj (ht.lower (by decide))) (near_inj (ht.lower (by decide)) hn)
    (fa.rough₁ ((smooth_Wide _ i).tt le_rfl))
    ((motif_inj xa).rough₁ ((smooth_Wide _ i).tt le_rfl)) tb ha hb

namespace Probe

lemma feed (ht : Probe i a u t) : Dust (cbra (injectPair t) incoming) := by
  obtain ⟨F, b, e, -⟩ := replacement i a
  have mt := ht.motif.lower (show 1 ≤ 8 by decide)
  refine Dust.of_sub (cbra_agree (bl_inj mt) (near_inj mt ht.near)
    Force.Worthy.good.motif.ball b.oball e) ?_
  refine Dust.congr (ht.blind (b.rough₁ (rough_injectPair.dag.mono_budget faint.base_le))) ?_
  have f : Ev (Fits (Lane.T.wt 0.5) (cbar t)) :=
    mt.cbar.temp.fits.mono fun g => g.wmono (Lane.T.wt_mono (by norm_num))
  filter_upwards [f, b.fits, (omb_inj (b := faint)).maps, inject_bar ht.motif.conorm]
    with _ f₁ f₂ m h
  rw [cbra, cbra, ← m.law f₁ (by simpa), h]

lemma force_low (ht : Probe i a u t) (hx : LeanBw a i x) :
    Dust (gForce incoming x t) := by
  obtain ⟨F, b, e, -⟩ := replacement i a
  refine Dust.of_sub (g_agree Force.Worthy.good.motif (b.motif 8)
    (hx.motif 8) (hx.motif 8) ht.motif ht.near e (.refl _ _)) ?_
  obtain ⟨_, by', g⟩ := FormAPI.gForce_bw b hx
  exact Dust.congr (ht.blind by') ((g t ht.motif.conorm).mono Eq.symm)

lemma soft (ht : Probe i a u t) (hx : Player i x) : Dust (softTerm x x t) :=
  dust (PrincipalBounds.low_blind hx hx ht.toPlayer ht.low)

lemma residual_low (ht : Probe i a u t) (hx : Slim i a x) :
    Dust (residual incoming x t) := by
  have hc : Ev (InCone 0.4 (wavePart x)) := hx.cone.mono fun h => h.mono (by norm_num)
  have b := phase_band (Sheltered.localize hx.toSuit).phase (axle_in a (mark i)).2
    ((bw_wave hx.lean).full_cone (by norm_num) hc) hc
  exact Dust.sub (Dust.sub (Dust.add (ht.force_low hx.lean) ht.feed)
    (ht.blind_wave b.bw)) (ht.soft hx.player)

lemma cost (ht : Probe i a u t) :
    OBall faint 1 (injectPair t) (P (mark i)) := by
  have d := ht.dim.mono (RatioAPI.seam_lt_P u (mark i)).bound
  have c := d.dim_temp (t := 0.5) (s := 0) (Rain.P_large _).bound (scale_poly _).1
    (A := 1) (by simpa using (Sized.of_player ht.toPlayer).ball) .rfl (by norm_num) (by norm_num)
    ht.motif.temp
  exact (omb_inj.rbd.ap_right c).trans (by aprice [Rain.P_large (mark i)])

lemma terms_crude (ht : Probe i a u t) {l : Hy ℝ} (hx : Native i x l) :
    Dust (softTerm x x t) ∧
    Paid (potentialTerm incoming x x t) (P (mark i) * (m+l+P (mark i)*l^2) * l) := by
  have h : Dust (softTerm (l⁻¹ • x) (l⁻¹ • x) t) := ht.soft hx.player
  have p := PrincipalBounds.potential Force.Worthy.good hx hx.player ht.toPlayer
  simp only [← Complex.coe_smul] at h p
  constructor
  · have e : Ev (‖softTerm ((↑(l⁻¹):ℂ) • x) ((↑(l⁻¹):ℂ) • x) t‖ =
        |l⁻¹| * (|l⁻¹| * ‖softTerm x x t‖)) := by
      filter_upwards [PotentialAlgebra.laws] with _ r
      rw [(r.soft_left ..).map_smul, (r.soft_right ..).map_smul, norm_smul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs]
    unfold Dust at h ⊢
    aprice [e, h, hx.pos, hx.poly]
  · simp only [potentialTerm, map_smul, linear_cbra.two.map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs] at p
    unfold Paid potentialTerm
    aprice [p, hx.pos]

open scoped Years.TimePrice in
lemma starter (ht : Probe i a u t) : Starter i a incoming t where
  force := Force.Worthy.good
  tested := ht.toTested
  low hx := ht.residual_low hx
  crude {x} hx hm := by
    have L := Rain.P_large (mark i)
    have p := scale_poly (mark i)
    have p₆ : P (mark i)^6 ≐[coarse] 1 := by aprice [p]
    have floor : 1 ≲[coarse] P (mark i)^1000 := by aprice [p]
    obtain ⟨s, pot⟩ := ht.terms_crude (hx.native (.of_forall (pow_pos (P_pos _) _)) p₆)
    apply Paid.sub _ (.of_negligible s floor)
    apply Paid.sub _ (pot.weaken (by price [L]))
    apply Paid.add _ (.of_negligible ht.feed floor)
    obtain ⟨F, b, e, f⟩ := replacement i a
    have bf : MotifOver 4 faint (P (mark i)^6) F :=
      (b.motif_amp f .rfl 4).mono (by
        aprice [L, RatioAPI.wheel_lt_boot a (mark i), Rain.wheel (mark i)])
    exact Dust.drop (g_agree Force.Worthy.good.motif (b.motif 8)
      hx.motif hx.motif ht.motif ht.near e (.refl _ _)) floor
      ((gradient_crude (b.motif 8) hx.motif ht.motif ht.near bf (hm.lower (by decide))
        ht.cost (by aprice [L]) p.2).weaken (by aprice [L])).bound

end Probe

/-! ## Gradient estimate

`workload` uses raw forcing for the action, incoming forcing for
the potential.
-/

def workload [UIdx] (x t : RunField) :=
  gForce rawF x t - potentialTerm incoming x x t

attribute [local price_def] wage

variable (hf : Wager f) (ht : Tab f r)

lemma linear_load [UIdx] {x : RunField} : Laws (workload x) :=
  linear_gForce.sub (linear_cbra.one.comp linear_ap)

lemma work_localize (hx : Sheltered x) (hy : Suit i (Wide i x))
    (hi : Significant i) (hp : Probe i a u t) :
    Dust (workload x t - residual incoming (Wide i x) t) := by
  have e := (agree_Wide i hx.motif.ball).symm
  have g := g_agree CargoOn.f Force.Worthy.good.motif hx.motif hy.motif hp.motif hp.near
    (CargoOn.agree hi) e
  have p := dust (PrincipalBounds.potential_agree Force.Worthy.good.motif
    hx.acceptable hy.toAcceptable e hx.acceptable hy.toAcceptable e hp.toAcceptable hp.near)
  exact Dust.congr (Dust.add (Dust.sub (Dust.sub g p) hp.feed) (hp.soft hy.player))
    (.of_forall (by intro; unfold workload Null.residual; abel))

include hf in
lemma work_aim (hp : ProbeReady i a u t) (v : Slide) :
    Ev (workload (slice v pairX) (aim t) = workload (slice v pairX) t) := by
  have h := Sheltered.sliced hf v
  have b := bop_left.bl h.motif.ball
  have ht := phase_tt h.phase b h.acceptable.tt
  have c : Ev (InCone 0.05 ((potential incoming (slice v pairX)).op
      (wavePart (slice v pairX)))) := by
    filter_upwards [(TailAPI.report hf v).aligned, PressAPI.rules, slip] with _ al r e
    exact (r.cone (by norm_num) (by norm_num) _ al.cone).mono e
  filter_upwards [Aim.exact_wave hp ((phase_bop h.phase).bl b).fits c ht,
      Aim.inject hp] with _ pe e
  unfold workload gForce potentialTerm
  rw [pe, e]

-- Cheap at insignificant marks, or on negligible tests.

lemma work_coarse {C : Hy ℝ} (hx : Sheltered x) (mt : Motif 8 t) (hn : RM.Near t i)
    (hc : 1 ≲[coarse] C) (easy : 1 ≺[coarse] C ∨ Moot t) :
    Paid (workload x t) C := by
  apply Paid.sub
  · obtain ⟨p, p', pf⟩ := CargoOn.f.tighten
    obtain ⟨q, q', qx⟩ := hx.motif.tighten
    let A : Hy ℝ := max 1 (max |p| |q|)
    have a₀ : Ev (0 < A) := by unfold A; aprice []
    have poly : A ≲[coarse] 1 := by unfold A; aprice [p', q']
    let B : Hy ℝ := C / A^7 / P (mark i)^200
    have floor : 1 ≲[coarse] B := by
      unfold B; aprice [a₀, poly, hc, scale_poly (mark i)]
    have m₁ := mt.lower (show 1 ≤ 8 by decide)
    have b : OBall faint 1 (injectPair t) B := by
      rcases easy with g|g
      · refine RBall.iff.mpr ⟨(bl_inj m₁).fits, ?_⟩
        unfold B; aprice [g, (bl_inj m₁).norm, poly, a₀, scale_poly (mark i)]
      · exact negligible_to_faint (moot_inj m₁ g) floor
    refine (gradient_crude CargoOn.f hx.motif mt hn
      (((pf.lower (by decide)).mono_budget faint.base_le).mono (by unfold A; aprice []))
      (((qx.lower (by decide)).mono_budget faint.base_le).mono (by unfold A; aprice []))
      b (show 1 ≲[faint] A by unfold A; aprice []) floor).weaken ?_
    unfold B; aprice []
  · have b := (phase_bop hx.phase).bl (bop_left.bl hx.motif.ball)
    rcases easy with g|g
    · unfold potentialTerm cbra Paid
      aprice [(cbar_oball (bop_left.bl mt.ball)).pair_one b, g]
    · exact Paid.of_negligible (Vapor.cbra_moot (bop_left.moot g) b).small hc

include ht

lemma earnings_floor (i : HPane) : 1 ≲[coarse] wage (credit*r) i :=
  wage_floor (by aprice [Rain.credit_poly, ht.poly]) i

include hf

/-- Working gradient bound, sliced at v, on high probes. -/
lemma work (hp : ProbeReady i a u t) (hb : DNorm t ≲[faint] 1) (v : Slide) :
    Paid (workload (slice v pairX) t) (wage (credit*r) i) := by
  have hx := Sheltered.sliced hf v
  by_cases hi : Significant i
  · refine Paid.congr ?_ (work_aim hf hp v)
    have hp' := Aim.probe hp hb
    refine Dust.drop (work_localize hx (suit_sliced hf v i) hi hp') (earnings_floor ht i) ?_
    aprice [hp'.starter.sliced_gap hf ht v hi, W_positive i]
  exact work_coarse hx hp.motif hp.near (earnings_floor ht i)
    (.inl (by aprice [hi, W_positive i, Rain.credit_poly, ht.poly]))

/-! ## Consequences on high tests -/

omit hf ht

def tested [UIdx] (t : RunField) :=
  cbra (wavePart t) (opPi (wavePart pairX)) +
    cbra (ellPart t) (ellFlip (ellPart pairX))

lemma weak (mt : Motif 8 t) : Ev (tested t + gForce rawF pairX t = 0) := by
  have s := FloorAPI.manifest
  refine FormAPI.weak CargoOn.f.conorm s.motifU.conorm ?_ s.x mt.conorm
  intro a ha
  filter_upwards [CargoOn.var, s.v, ha.l2] with _ var e h
  rw [← e]
  exact var _ h

include hf ht in
lemma through (hp : ProbeReady i a u t) (hb : DNorm t ≲[faint] 1) (hv : u < v) :
    Paid (tested t + potentialTerm incoming (slice v pairX) (slice v pairX) t)
      (wage (credit*r) i) := by
  have d : Paid (gForce rawF pairX t - gForce rawF (slice v pairX) t)
      (wage (credit*r) i) := by
    unfold Paid
    aprice [(TailAPI.report hf v).below hv hp.toPrepared hb, ht.floor, W_positive i]
  refine ((d.add (work hf ht hp hb v)).mul_const (-1)).congr ?_
  filter_upwards [weak hp.motif] with _ e
  rw [workload, neg_one_mul, (eq_neg_of_add_eq_zero_left e)]
  abel

/-! ### Elliptic probes -/

lemma flip_rough (b : Budget) : Rough b 1 0 .T .T ellFlip :=
  (smooth_ellFlip.tt le_rfl).mono_budget b.base_le

lemma flip_small (b : Budget) : OMB b 1 1 ellFlip 1 := by
  simpa only [Lane.wt_zero] using (flip_rough b).shift.omb
    (show (0:ℝ) + 0 ≤ 0 by norm_num)

lemma flip_tether : Tether ellFlip := ⟨deep_ellFlip, flip_small _⟩

open scoped Years.TimePrice Front.Epoch.Rates in
lemma flip_flank (u : Slide) (s : Hy ℝ) : Flank (seam u s) 1 1 ellFlip :=
  .of_zero (by price [seam_big u s]) .rfl (flip_rough faint) le_rfl

def letter (x : EllField) := cbar (ellFlip x)

lemma letter_pair {x y : Hy EllField} (hx : BL x) (hy : BL y) :
    Ev (cbra (letter x) y = pair x (ellFlip y)) := by
  filter_upwards [hx.fits, hy.fits, flip_tether.bop.maps] with _ f g m
  rw [cbra, letter, cbar_cbar, m.law f (by simpa), dag_ellFlip]

lemma ell_motif : Motif 8 (ellPart pairX) :=
  motif.rough₁ ((smooth_sumRight.tt le_rfl).mono_budget coarse.base_le)

lemma letter_tested {z : Hy EllField} (h : BL z) :
    Ev (tested (ellIn (letter z)) = pair z (ellPart pairX)) := by
  filter_upwards [letter_pair h (flip_tether.bop.bl ell_motif.ball)] with _ e
  rw [tested, wave_ellIn, ell_ellIn, e, ellFlip_ellFlip, linear_cbra.one.map_zero, zero_add]

lemma letter_at {z : Hy EllField} (h : Motif 8 z) (hn : RM.Near z i) :
    Motif 8 (letter z) ∧ RM.Near (letter z) i :=
  ⟨(h.rough₁ (flip_rough coarse)).cbar,
    cbar_near (flip_tether.bop.bl h.ball) (flip_tether.near h.ball hn)⟩

include hf ht in
lemma reimburse : Reimbursement (credit*r) (ellPart pairX) where
  floor := by aprice [Rain.credit_poly, ht.poly]
  motif := ell_motif
  through {u i a z} h hn hd hr b := by
    obtain ⟨m, n⟩ := letter_at h hn
    have hp : ProbeReady i a u (ellIn (letter z)) := by
      refine ready_ell ⟨m, n, ((flip_flank _ _).dim₀ .rfl h.ball hd).dim_cbar⟩ ?_
      intro y hy by'
      exact Dust.congr (hr _ (flip_tether.around by'.oball hy) (by'.rough₁ (flip_rough _)))
        ((letter_pair h.ball by'.oball).mono Eq.symm)
    have b' : DNorm (ellIn (letter z)) ≲[faint] 1 := by
      simpa only [DNorm_ellIn, one_mul] using! (ball_turn ((flip_small _).rbd.ap_right b)).norm
    obtain ⟨v, hv⟩ := exists_gt u
    refine (through hf ht hp b' hv).congr ?_
    filter_upwards [letter_tested h.ball] with _ e
    rw [e, potentialTerm, wave_ellIn, linear_cbra.one.map_zero, add_zero]
  above {u i z} h hn hl b := by
    obtain ⟨m, n⟩ := letter_at h hn
    obtain ⟨v, hv⟩ := exists_lt u
    have l := ((flip_flank _ _).loud₀ (RatioAPI.seam_lt hv _) h.ball hl).loud_cbar
    have b' : OBall faint (temp 0.5) (letter z) 1 := by
      simpa only [one_mul] using! cbar_lane (l := .T) (((flip_rough faint).shift.omb
        (show (0.5:ℝ) + 0 ≤ 0.5 by norm_num)).rbd.ap_right b)
    have e : Ev (‖pair z (ellPart pairX)‖ = ‖gForce rawF pairX (ellPart† (letter z))‖) := by
      have p : Motif 8 (ellIn (letter z)) :=
        m.rough₁ ((smooth_sumRight.tt le_rfl).dag.mono_budget coarse.base_le)
      filter_upwards [weak p, letter_tested h.ball] with _ w g
      rw [← g, eq_neg_of_add_eq_zero_left w, norm_neg]
    unfold Paid
    aprice [(TailAPI.report hf u).above m n l b', ht.floor, W_positive i, e]

/-! ### Wave probes -/

lemma phase_high {z y : Hy WaveField} (hz : MusterTest u i a z)
    (hy : BL y) (hl : Loud (seam v (mark i)) y) (hv : u < v)
    {V : Hy Veil} (h : YearVeil V) :
    Dust (cbra z (V.op y)) := by
  have b := phase_band h (seam_big _ _) hz.through (hz.cone.mono fun g => g.mono (by norm_num))
  refine Dust.congr (Vapor.cbra_gap (Dim.of_bw b.bw) hl (RatioAPI.seam_lt hv _)
    b.oball hy).small ?_
  filter_upwards [(phase_bop h).maps, PressAPI.selfAdjoint h.scalar, PressAPI.real h.scalar,
    hz.motif.ball.fits, (ball_turn hz.motif.ball).fits, hy.fits] with _ m d r f g k
  rw [cbra, cbra, ← cbarMat_ap_cbar (.of_mmaps m f), r, m.law g (by simpa), d]

include hf in
lemma phase_tail {z : Hy WaveField} (hz : MusterTest u i a z)
    (hp : ProbeReady i a u (waveIn z))
    (hv : u < v) :
    Dust (potentialTerm incoming (slice v pairX) (pairX - slice v pairX) (waveIn z)) := by
  have p : Acceptable (waveIn z) :=
    acceptable hp.motif
      (by simp only [wave_waveIn]; exact hz.cone.mono fun g => g.mono (by norm_num))
      (by simpa only [wave_waveIn] using hz.tt)
  have w := Sheltered.sliced hf v
  have d := acceptable_sub Sheltered.pair.acceptable w.acceptable
  have d' : Acceptable (Wide i (pairX - slice v pairX)) := by
    simp only [map_sub]
    exact acceptable_sub (Sheltered.pair.sized i).toAcceptable (w.sized i).toAcceptable
  refine Dust.of_sub (dust (PrincipalBounds.potential_agree Force.Worthy.good.motif
    w.acceptable w.acceptable (.refl _ _) d d' (agree_Wide i d.motif.ball).symm p hp.near)) ?_
  simp only [potentialTerm, wave_waveIn]
  exact phase_high hz (bop_left.bl d'.motif.ball)
    (loud_parts.mp ((TailAPI.report hf v).loud i)).1 hv w.phase

include hf ht in
lemma wave_test {z : Hy WaveField} (hz : MusterTest u i a z) (hv : u < v) :
    Paid (cbra z ((opPi + (potential incoming (slice v pairX)).op) (wavePart pairX)))
      (wage (credit*r) i) := by
  have p := ready_wave hz.near hz.through hz.kills
  refine ((through hf ht p (by simpa only [DNorm_waveIn] using hz.size) hv).add
    (.of_negligible (phase_tail hf hz p hv) (earnings_floor ht i))).congr (.of_forall ?_)
  intro
  simp only [tested, potentialTerm, wave_waveIn, ell_waveIn, map_sub, MatOp.add_ap,
    linear_cbra.one.map_zero, linear_cbra.two.map_add, linear_cbra.two.map_sub]
  abel

/-! ## Energy work -/

variable {Q : Hy (COp WaveIx WaveIx)}

lemma load_smul {C A : Hy ℝ} (ha : Ev (0 < A))
    (h : Paid (workload x ((A⁻¹ : ℝ) • t)) C) : Paid (workload x t) (A*C) := by
  unfold Paid at *
  have e : Ev (‖workload x (A⁻¹ • t)‖ = |A⁻¹| * ‖workload x t‖) :=
    .of_forall (by intro; rw [← Complex.coe_smul, linear_load.map_smul, norm_smul,
      Complex.norm_real, Real.norm_eq_abs])
  aprice [ha, h, e]

include hf ht

lemma energy_local (g : Tilt r u a Q) (i : HPane) :
    Paid (workload (slice u pairX) (pane i (rock Q (slice u pairX)))) (credit*r^2) := by
  obtain ⟨b, h⟩ := exists_lt a
  have p := g.ready i b h
  by_cases hi : Significant i
  · obtain ⟨p', c⟩ := ready_unit p (by aprice [hi, ht.poly]) (g.cost hi)
    have b := work hf ht p' c u
    simp only [Complex.coe_smul] at b
    exact (load_smul (ht.pos.mono fun v => mul_pos (W_pos _) v) b).weaken (by aprice [])
  exact work_coarse (Sheltered.sliced hf u) p.motif p.near
    (by aprice [Rain.credit_poly, ht.poly]) (.inr (g.gone hi))

lemma energy_work (g : Tilt r u a Q) :
    Paid (workload (slice u pairX) (rock Q (slice u pairX))) (credit*r^2) := by
  refine (Paid.panes (b := fun i => workload (slice u pairX) (pane i (rock Q (slice u pairX))))
    (energy_local hf ht g)).congr (.of_forall ?_)
  intro
  rw [← linear_load.map_sum, ← MatOp.sum_ap, sum_pane, MatOp.one_ap]

lemma energy (g : Tilt r u a Q) :
    Paid (tested (rock Q pairX) +
      potentialTerm incoming (slice u pairX) (slice u pairX) (rock Q (slice u pairX)))
      (credit*r^2) := by
  have b := Paid.add g.variation (energy_work hf ht g)
  refine (b.mul_const (-1)).congr ?_
  filter_upwards [weak g.motif] with _ e
  rw [workload, neg_one_mul, eq_neg_of_add_eq_zero_left e]
  abel

omit hf ht in
lemma swap {I : Type} (x y : Arr I) : (pair x y).re = (pair y x).re := by
  rw [← conj_pair, Complex.conj_re]

omit hf ht in
lemma positive {x : Hy ℝ} {A : Hy ℝ} {z : Hy ℂ} (h : Paid z A)
    (e : Ev (z.re = x)) : max 0 x ≲[faint] A := by
  have b : Ev (|x| ≤ ‖z‖) := e.mono fun g => g ▸ Complex.abs_re_le_norm z
  aprice [b, h.bound]

lemma earnings [MirrorOK] : Earnings r where
  ell := reimburse hf ht
  wave u := by
    refine ⟨_, (Sheltered.sliced hf u).phase, ?_, ?_⟩
    · intro a Q hQ
      have g := TailAPI.tilt hf ht u hQ
      refine positive (energy hf ht g) ?_
      filter_upwards [g.still, g.wave, g.wave_sliced] with _ e w s
      rw [tested, Complex.add_re, Complex.add_re, e, add_zero, potentialTerm,
        cbra, cbra, w, s, slice_wave, swap, swap (tremor Q (comb u (wavePart pairX)))]
    · intro v hv i _ _ h
      change _ ≲[faint] credit*r
      aprice [(wave_test hf ht h hv).bound, W_positive i]

end

/-! ## Closing the leak -/

variable [MirrorOK] [MusterAPI] [PitchAPI] [KitBasic] [Lens] [LensAPI] [TopMeter]

open Filter

public theorem restore [MeterID] : RestoreLeak where
  improve := by
    refine Eventually.mono (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((Years.D : ℝ)^30))) ?_
    intro F hF _ _ _ _ _ _ h
    have g : Ev (score pairX ≤ m ^ F) := by
      filter_upwards [h, MeterID.eq] with _ h e using e ▸ h
    filter_upwards [by_power F hF g (fun _ _ hf ht => earnings hf ht),
      MeterID.eq] with _ b e using e.symm ▸ b

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Leak.Recovery.restore

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Recovery
