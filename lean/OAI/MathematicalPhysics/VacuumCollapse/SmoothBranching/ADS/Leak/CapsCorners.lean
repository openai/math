module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastDegreeAPIHigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.ReflectDecay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsErgoWeight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Full-frequency cutoffs and bandwidth

Connection to the ordinary axis of the leak bandwidths. In
particular the high pass `hicut` is negligible on a narrower full
band, and the low pass gives full bandwidth. Helpers for the
spectral cone and reality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Years

variable {I : Type}

theorem mbd_sub_hicut [Period] {r : ℝ} (hr : 0 < r) (n : ℕ) :
    MBd 1 (full n) (1 - hicut (I := I) r) ((2*r)^n) := by
  rw [hicut, ← MatOp.diag_one, ←map_sub]
  refine MBd.diag (by positivity) (fun i => ?_)
  rw [Wt.one_apply, mul_one, full_apply, Real.rpow_natCast, Pi.sub_apply, Pi.one_apply]

  rcases le_total (lam i.1) (2*r) with h|h
  · have hnorm (q : ℝ) : ‖1 - (Real.smoothTransition q : ℂ)‖ ≤ 1 := by
      rw [←Complex.ofReal_one, ←Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      exact sub_le_self _ (Real.smoothTransition.nonneg _)
    exact (mul_le_of_le_one_right (pow_nonneg (lam_pos _).le _) (hnorm _)).trans
      (pow_le_pow_left₀ (lam_pos _).le h _)
  · have hlo : 1 ≤ lam i.1 / r - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith
    rw [Real.smoothTransition.one_of_one_le hlo, Complex.ofReal_one, sub_self, norm_zero, mul_zero]
    positivity

section
open scoped Ultra.Auction
variable [Request] [Design] [Scene]
variable {l p r : Hy ℝ} {x : Hy (CField I)}

theorem regular_cost {w : Hy (Wt I)} {y : Hy (Arr I)} (h : OBall coarse w y 1) :
    ∃ A : Hy ℝ, A ≐[coarse] 1 ∧ OBall faint w y A :=
  let ⟨c,h,hc⟩ := h
  ⟨1 + |c|, by aprice [hc], _, h, by aprice []⟩

theorem omb_sub_hicut (hr : Ev (0 < r)) (n : ℕ) :
    OMB faint 1 (full n) (1 - hicut (I := I) r) (r ^ n) :=
  ⟨_, hr.mono (fun h => mbd_sub_hicut h n), by aprice []⟩

theorem bw_sub_hicut [BandAPI] [Fintype I]
    (hr : Ev (0 < r)) (hw : Axes r r) (hx : OBall coarse 1 x 1) :
    FullBw r r (x - hicut r x) :=
  let ⟨_, hA, h⟩ := regular_cost hx
  Band.of_sob hw (fun n => by
    simpa only [MatOp.sub_ap, MatOp.one_ap] using (omb_sub_hicut hr n).ap h) hA.1

theorem moot_hicut [BandAPI] [Fintype I]
    (hr : Ev (0 < r)) (hp : p ≺[faint] r) (hx : FullBw l p x) : Moot (hicut r x) := by
  obtain ⟨A,hA,h⟩ := regular_cost hx.oball
  have hb (n : ℕ) : OBall faint 1 (hicut r x) ((p/r)^n * A) := by
    have ht : OMB faint (full n) 1 (hicut (I := I) r) ((r ^ n)⁻¹) := by
      apply RMB.of_mbd
      filter_upwards [hr] with _ e
      simpa [Real.rpow_neg e.le] using mbd_hicut_gain (I := I) e (Nat.cast_nonneg n)
    exact (ht.ap (hx.full_ball h hA.2 n)).trans (by aprice [])
  exact RBall.iff.mpr ⟨(hb 0).fits, (Budget.decay (δ := p/r)
    (by aprice [hp]) hA.1 (fun n => (RBall.iff.mp (hb n)).2)).little⟩

theorem full_cone_bound [JointAPI] {b : Budget} {w s : ℝ} {A : Hy ℝ} {y : Hy Wave}
    (hw : w < 1) (hc : Ev (InCone w y)) (h : OBall b (temp s) y A) :
    OBall b (full s) y A := by
  have g : OMB b (temp s) (full s) (coneCut w) 1 :=
    ⟨_, .of_forall (mbd_coneCut_temp_full hw s), .const _⟩
  simpa only [one_mul] using (g.ap h).congr (hc.mono fun e => e.fixed)

theorem Band.pp_cone [BandAPI] [JointAPI] {w : ℝ} {y : Hy Wave}
    (h : Bw l p y) (hw : w < 1) (hc : Ev (InCone w y)) :
    FullBw p p y :=
  let ⟨_,hA,g⟩ := regular_cost h.oball
  Band.of_sob ⟨h.axes.p_lo, h.axes.p_hi, h.axes.p_lo, h.axes.p_hi⟩
    (fun n => full_cone_bound hw hc (h.temp_ball g hA.2 n)) hA.1

theorem Band.full_cone [BandAPI] [JointAPI] {w : ℝ} {y : Hy Wave}
    (h : Bw l p y) (hw : w < 1) (hc : Ev (InCone w y)) :
    FullBw l p y :=
  h.with_full (h.pp_cone hw hc)

end

namespace Corners

variable [BaseAPI] [Swap I]

theorem cbarMat_scalarOp [Period] (f : ESU → ℂ) :
    cbarMat (scalarOp (I := I) f) = scalarOp (fun p => star (f p)) := by
  classical
  ext q p
  have he : Function.Injective (Swap.rev : I → I) :=
    Function.Involutive.injective Swap.involutive
  rw [cbarMat_get, barMat_scalarOp]
  simp only [starRingEnd_apply]
  rw [scalarOp_eq, matrixOp, Modes.mop_get, Modes.mop_get]
  simp only [scalarMat_apply, unit_apply, he.eq_iff]

theorem cbarMat_clock [Period] (f : ESU → ℝ) :
    cbarMat (scalarOp (I := I) (fun p => f p)) = scalarOp (fun p => f p) := by
  rw [cbarMat_scalarOp]
  simp

theorem cbarMat_diag_even (d : CIdx × I → ℝ)
    (h : ∀ p, d (cbarSigned.idx p) = d p) :
    cbarMat (MatOp.diag fun p => Complex.ofReal (d p)) = MatOp.diag fun p => d p := by
  have e (x : CField I) :
      cbarMat (MatOp.diag fun p => d p) (cbar x) = MatOp.diag (fun p => d p) (cbar x) := by
    rw [cbarMat_ap_cbar (.of_rowFin (.diag _))]
    funext p
    simp only [cbar_apply, barOp_apply, MatOp.diag_ap, map_mul, Complex.conj_ofReal]
    rw [←h p]
    rw [mul_left_comm]; rfl
  ext q p
  have g := e (cbar (unit p))
  rw [cbar_cbar, MatOp.ap_unit, MatOp.ap_unit] at g
  exact congrFun g q

theorem cbarMat_hicut [Period] (r : ℝ) : cbarMat (hicut (I := I) r) = hicut r :=
  cbarMat_diag_even _ fun p => by
    have g : lam (cbarSigned.idx p).1 = lam p.1 := by
      simpa only [full_apply, Real.rpow_one] using BarEven.full 1 p
    rw [g]

end Corners

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
