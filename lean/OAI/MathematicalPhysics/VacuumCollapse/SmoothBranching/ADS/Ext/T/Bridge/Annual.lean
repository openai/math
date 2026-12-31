module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Hem
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Flask
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenStable
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Round

/-!
# Year-round estimates

The venue is specified by a single smooth representative (at each
world), to be used over and over through the iteration. We give
criteria in the block zoom for the absolute bounds we need **even in
arbitrarily late years**. We show how the raw guarantees are used to
establish the `View` in any Scenario.

Absolute low-order estimates have several scales (in particular we
allow a hard term in private lanes). We measure errors against a
hemmed Kerr reference metric. Globally the price is twice the h
exponent. Taking derivatives through order three, we charge about
the h exponent per derivative, doubled in private. Away from
the ring cluster we win back the corresponding power of distance
by analytic estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
section

open ZoomCalc Ell J.Anchor Glide Stage

namespace Annual
open scoped KArith
open Ultra
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev ref (a : ℝ) := Hem.stitch (Kerr.bl a)
abbrev kref [Zoom] (a : K) := Hem.stitchZ (KerrK.bl a)

abbrev jet (g : FieldM) (x : V 4) (n : ℕ) : ℝ :=
  ‖iteratedFDeriv ℝ n g x‖

/-! ### Criteria -/

structure Finish (l : Lane) (m : ℝ) (g : FieldM) : Prop where
  smooth : ContDiff ℝ ∞ g
  rotor : Rotor m g
  axial : l = .main → SymM g
  inert (x) : 0.49 ≤ |Ax.srad x - 3| → g x = eta 4

section

variable [Request] [Design] [Block]

abbrev loose (l : Lane) : ℝ :=
  -(if l = .main then s 580 else s 480 : ℝ)

def cost (l : Lane) : ℝ :=
  (if l = .main then hVal else 2*hVal) + s 330

structure Cell (P : ℝ → ℝ) (a C : ℝ) (l : Lane) (g : FieldM) (x : V 4) : Prop where
  sober : ‖g x - ref 0 x‖ ≤ 1e-100
  close : ‖g x - ref a x‖ ≤ P hVal
  sharp : 0.0000001 * P sVal ≤ |Ax.srad x - (3 + P sVal * ridgeR)| + |x 3| →
    (∀ n ≤ 3, jet (g - ref a) x n ≤ P (2*hVal - s 290) / (P sVal + |Ax.srad x - 3| + |x 3|)^n)
      ∧ jet g x 2 ≤ C
  rough₁ : jet g x 1 ≤ P (-(s 350 : ℝ))
  rough₂ : jet g x 2 ≤ P (-2 * hVal - s 350)
  one : l = .main → jet g x 1 ≤ C
  two : l = .main → jet g x 2 ≤ P (-(s 350 : ℝ))
  through : l = .main → ∀ n ≤ 3, jet (g - ref a) x n ≤
    P (1.999 * hVal) / (P (1.001 * hVal) + |x 3|)^n

/-- Raw guarantees to remember. -/
structure Year (P : ℝ → ℝ) (a C : ℝ) (l : Lane) (mz : ℝ) (g : FieldM) : Prop
    extends Finish l mz g where
  spin : |a| ≤ 0.5
  cell (x) : Cell P a C l g x
  coarse (x) : ∀ n ≤ 12, jet g x n ≤ P (loose l)

lemma Year.bound {P a C l mz g} (h : Year P a C l mz g) (x) (hx : |Ax.srad x - 3| ≤ 0.45) :
    ‖g x - Kerr.bl a x‖ ≤ P hVal := by
  rw [← Hem.center (Kerr.bl a) (hx.trans (by norm_num))]
  exact (h.cell x).close

section
variable [Zoom]

structure Clear (m : Magnitude) (dw : ℝ) (v : KFieldM) : Prop where
  close (x) : Price (dw * (2*hVal)) (v x - kref m.spin x)
  crisp {x} (p : ℝ) : 0 ≤ p → p ≤ dw * sVal →
    Low p (|AxK.srad x - m.rad| + |x 3|) → Hol v (disc p x)

end

/-- Block criterion for all-orders and year-round control. -/
structure Opening (l : Lane) (mz : Hy ℝ) (v : KFieldM) (g : Hy FieldM) : Prop
    extends Clear .base 1 v where
  finish : Ev (Finish l mz g)
  draws (x) : DrawsAt v g x
  hol (x) : Hol v (disc (wage l) x)
  charge (x) (n : ℕ) : n ≤ 3 → ∀ z, Price 0 z →
    Price (2*hVal - n*cost l) (iterZ n (v - kref Atlas.spin) x z)

end

section

variable [Zoom]

/-! ### The reference in any year -/

lemma decimal_low (n b e) (p : (OfScientific.ofScientific n b e : ℝ) ≠ 0) :
    ExactPrice 0 (OfScientific.ofScientific n b e : K) := by
  have h : K.real (OfScientific.ofScientific n b e) = (OfScientific.ofScientific n b e : K) := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]; rfl
  rw [← h]
  exact ExactPrice.real p

variable {a : K} {b : Hy ℝ}

lemma plain_rate [Kerr.BLTheory] (h : Ev (|b| ≤ 0.5)) :
    RateZ (ref b) (Set.univ : Set (KV 4)) 0 0 := by
  intro _ _ x _ n
  obtain ⟨C, u⟩ := Hem.reference_bound n
  refine ⟨h.mono (fun h => (Hem.reference _ h).stitched.1.contDiffAt.of_le
    (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  simpa only [mul_zero, sub_zero, stepR_zero] using
    ((Budget.Bound.of_le (b := thin) (.of_forall (norm_nonneg _))
      (h.mono (fun h => u _ h x))).trans (.const C))

variable [AxK.Theory]

omit [AxK.Theory] in
lemma plain_price [KerrK.Theory] (h : |a| ≤ 0.5) (x) :
    Price 0 (kref a x) := by
  have z : Price 0 (keta 4) :=
    Hem.erm.price_norm_iff.mpr (by simp only [stepR_zero]; exact .const _)
  refine z.add ?_
  by_cases e : x ∈ kBelt
  · have p := KerrK.price_bl (h.trans (by norm_num)) (le_of_lt
      (lt_trans (by norm_num) (kBelt_margin e).1))
    have w : Price 0 (Hem.fabricZ x) :=
      Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)
    simpa only [Hem.padZ, Pi.sub_apply, add_zero] using w.smul (p.sub z)
  · rw [Hem.padZ, Hem.off e, zero_smul]
    exact .zero

lemma plain_model [KerrK.Theory] (r : Reads a b) (h : Ev (|b| ≤ 0.5)) :
    ModelsOn (kref a) (ref b) Set.univ := by
  intro x _ y t
  apply Hem.erm.add
  by_cases e : x ∈ kBelt
  · exact (Hem.fabricated (Set.mem_univ x) t).smul
      ((KerrK.model_bl ⟨(r.abs.le (Hem.decimal 5 true 1) h).trans_lt (by norm_num),
       (KerrK.rplus_le a).trans_lt (lt_trans (by norm_num) (kBelt_margin e).1)⟩
       (r.pair t)).sub Hem.erm)
  · rw [Hem.padZ, Hem.off e, zero_smul]
    exact Reads.zero.congr ((ev_not.mpr (fun m => e (kBelt_sourceAnn t m))).mono
      (fun i => by rw [Hem.pad, Hem.down _ (Hem.outer i).le, zero_smul]))

lemma fit (a : K) {x} (hx : |AxK.srad x - 3| ≤ 0.45) :
    kref a =ᶠ[nhdsZ x] KerrK.bl a := by
  filter_upwards [eventually_high_nhdsZ 0] with y e
  obtain ⟨p, h, r⟩ := e
  have t : |AxK.srad y - AxK.srad x| < |0.01| :=
    ((AxK.price_srad_sub r).high h).abs_lt (decimal_low _ _ _ (by norm_num)).low
  rw [abs_of_pos (show (0:K) < 0.01 by norm_num)] at t
  exact Hem.centerZ _ ((abs_sub_le _ (AxK.srad x) _).trans (by karith [t, hx]))

omit [AxK.Theory] in
lemma schwarz [KerrK.Theory] {x : KV 4} (r : 2 < AxK.srad x) :
    KerrK.bl 0 x = Screen.schwarz 1 x := by
  have h : 1 - 2 * (AxK.srad x)⁻¹ = (AxK.srad x - 2) / AxK.srad x := by
    rw [sub_div, div_self (ne_of_gt (lt_trans (by norm_num) r)), div_eq_mul_inv 2]
  rw [KerrK.bl_zero r, Screen.schwarz, Screen.schwarzFar, mul_one, h,
    ← div_eq_mul_inv, div_div_div_cancel_right₀ (ne_of_gt (lt_trans (by norm_num) r))]
  rfl

lemma sober [KerrK.Theory] (x : KV 4) : Wholesome 0.01 (kref 0 x) := by
  by_cases e : x ∈ kBelt
  · have r := (kBelt_margin e).1
    rw [kref, Hem.stitchZ, Pi.add_apply, Hem.padZ, Pi.sub_apply,
      schwarz (lt_trans (by norm_num) r)]
    exact wholesome_blend (le_of_lt (lt_trans (by norm_num) r))
      (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)
  · rw [kref, Hem.stitchZ, Pi.add_apply, Hem.padZ, Hem.off e, zero_smul, add_zero]
    exact wholesome_keta

end

/-! ### From raw guarantees to View -/

lemma transfer [Zoom] [TransferTheory] {v : KFieldM} {g : Hy FieldM}
    (m : ModelsOn v g Set.univ) (t : TameZ g (Set.univ : Set (KV 4)))
    {x : KV 4} {n : ℕ} {b : K} {r : Hy ℝ} (e : Reads b r)
    (h : Ev (jet g (rep x) n ≤ r)) :
    Bound n v x b := by
  intro z hz
  have c (S : Finset (Fin n)) : Reads (1:K) (∏ i ∈ S, max ‖rep z i‖ 1) := by
    induction S using Finset.induction with
    | empty => simpa only [Finset.prod_empty] using (Reads.one (A := K))
    | @insert i S hi ih =>
        simpa only [max_eq_right (hz i), one_mul, Finset.prod_insert hi] using
          (((Reads.rep z i).size.max .one).mul ih)
  rw [← mul_one b]
  exact (m.reads_iterZ t .univ (.rep x) (.rep z)).size.le (e.mul (c _))
    (h.mono (fun h => (ContinuousMultilinearMap.le_opNorm ..).trans
      (mul_le_mul h (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => le_max_left _ _))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) ((norm_nonneg _).trans h))))

variable [Request] [Design] [Block]

section Use
variable [Zoom] [TransferTheory] [AxK.Theory] [KerrK.Theory]
    {P : Hy (ℝ → ℝ)} {a : Hy ℝ} {C : ℝ} {l : Lane}
    {v : KFieldM} {g : Hy FieldM} {z : K} {mz : Hy ℝ}

lemma firm {w : ℝ} (e : Reads z mz) (hz : z ≠ 0)
    (y : Ev (Year P a C l mz g))
    (M : ModelsOn v g Set.univ) (r : RateZ g (Set.univ : Set (KV 4)) 0 w) :
    Fill.Firm w l z v g where
  width := ⟨⟨_, M⟩, fun _ => (M.mono (Set.subset_univ _)).hol_of_rate (r.mono (Set.subset_univ _))⟩
  wholes x := by
    have g' := M (Set.mem_univ x) (.rep x)
    refine (sober x).neighbor (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · exact Matrix.IsSymm.ext fun i j => (g' j i).eq (g' i j)
        (y.mono (fun h => (h.rotor.symm _).apply _ _))
    · have b := plain_model (.zero (A := K)) (.of_forall (by norm_num))
        (Set.mem_univ x) (.rep x)
      exact fun i j => ((g'.sub b) i j).abs.le (Hem.decimal ..) (y.mono (fun h =>
        (Matrix.norm_entry_le_entrywise_sup_norm _).trans (h.cell _).sober))
  time := (Rotor.runs (y.mono (fun h => h.rotor)) e hz M).time
  axial := (Rotor.runs (y.mono (fun h => h.rotor)) e hz M).axial
  toric h x := by
    have g' := M (Set.mem_univ x) (.rep x)
    constructor
    · intro t
      have r := AxK.model_shiftT (Set.mem_univ _) ((Reads.rep t).pair (.rep x))
      exact (M (Set.mem_univ _) r).eq g' (y.mono (fun a => ((a.axial h).toric _).time _))
    · intro t
      have r := AxK.model_rot (Set.mem_univ _) ((Reads.rep t).pair (.rep x))
      have m := AxK.model_rotM (Set.mem_univ _) (.rep t)
      have m' : Reads (AxK.rotM t)ᵀ (Ax.rotM (rep t))ᵀ := fun i j => m j i
      exact (M (Set.mem_univ _) r).eq ((m.mul g').mul m')
        (y.mono (fun a => ((a.axial h).toric _).axial _))
  rev h x :=
    have g' := M (Set.mem_univ x) (.rep x)
    have r := AxK.model_rev (Set.mem_univ _) (.rep x)
    (M (Set.mem_univ _) r).eq ((AxK.reads_revM.mul g').mul AxK.reads_revM)
      (y.mono (fun a => (a.axial h).rev _))
  mink x hr :=
    have r := ((AxK.model_srad (Set.mem_univ _) (.rep x)).sub (.ofNat 3)).abs
    have h := (Hem.decimal 49 true 2).ev_lt r (lt_of_lt_of_le
      (by change 4 ≤ AxK.srad x at hr; change 0.49 < AxK.srad x - 3; karith [hr]) (le_abs_self _))
    (M (Set.mem_univ _) (.rep x)).eq Hem.erm ((y.and h).mono (fun h => h.1.inert _ h.2.le))
  models := M
  tame := r.tame
  smooth := y.mono (fun h => h.smooth)
  time_raw := y.mono (fun h => h.rotor.time)

variable {m : Magnitude}

theorem view [Kerr.BLTheory] {dw : ℝ} (pos : ∀ t, 0 < m.pow t)
    (scale : ∀ t, Reads (m.pow t) (P t)) (spin : Reads m.spin a)
    (axle : Reads z mz) (hz : z ≠ 0)
    (y : Ev (Year P a C l mz g))
    (M : ModelsOn v g Set.univ) (r : RateZ g (Set.univ : Set (KV 4)) 0 (dw * wage l))
    (c : Clear m dw v) : View m dw C l z v g := by
  have T := r.tame
  have b := y.mono (fun h => h.spin)
  have radius (x : KV 4) := AxK.model_srad (Set.mem_univ x) (.rep x)
  have last (x : KV 4) := (Reads.rep x 3).abs
  have far {x} (h : Far m x) :
      Ev (0.0000001 * P sVal ≤ |Ax.srad (rep x) - (3 + P sVal * ridgeR)| + |rep x 3|) :=
    have w : Reads m.rad (3 + P sVal * ridgeR) :=
      (.add (.ofNat 3) ((scale _).mul (.real _)))
    ( ((Hem.decimal 1 true 7).mul (scale _)).ev_lt
      (((radius x).sub w).abs.add (last x)) ((mul_lt_mul_of_pos_right (by norm_num) (pos sVal)).trans_le h)
    ).mono fun a => a.le
  have rel {x} (hx : |AxK.srad x - 3| ≤ 0.45) {n} {bnd : K} {bound : Hy ℝ}
      (e : Reads bnd bound) (h : Ev (jet (g - ref a) (rep x) n ≤ bound)) :
      Bound n (v - KerrK.bl m.spin) x bnd := by
    have m' : ModelsOn (v - kref m.spin) (g - ref a) Set.univ :=
      fun _ s _ e => (M s e).sub (plain_model spin b s e)
    intro q hq
    have w : v - kref m.spin =ᶠ[nhdsZ x] v - KerrK.bl m.spin :=
      (fit m.spin hx).mono fun _ e => congrArg (_ - ·) e
    rw [← iterZ_congr w]
    exact transfer m' (T.sub (plain_rate b).tame) e h q hq
  have sp : 0 < m.s := pos _
  refine ⟨fun _ _ hn => transfer M T (scale _) (y.mono (fun h => h.coarse _ _ hn)),
    firm axle hz y M r, r, y.mono (fun h => h.rotor.symm), ?_, ?_, ⟨?_, c.crisp, ?_, ?_, ?_⟩,
    fun hl => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact y.mono (fun h x hr => h.inert x (le_trans (by karith [hr]) (le_abs_self _)))
  · exact fun hl => y.mono (fun h x => ⟨(h.axial hl).toric x, (h.axial hl).rev x⟩)
  · intro x h
    simpa only [kref, Hem.centerZ _ (h.trans (by norm_num))] using c.close x
  · intro x hx h n hn
    exact rel hx ((scale _).div
      ((((scale _).add ((radius x).sub (.ofNat 3)).abs).add (last x)).pow n) (by positivity))
      ((y.and (far h)).mono (fun h => ((h.1.cell _).sharp h.2).1 n hn))
  · exact fun _ => transfer M T (scale _) (y.mono (fun h => (h.cell _).rough₁))
  · exact fun _ => transfer M T (scale _) (y.mono (fun h => (h.cell _).rough₂))
  · intro x hx n hn
    exact rel hx ((scale _).div (((scale _).add (last x)).pow n)
      (pow_pos (add_pos_of_pos_of_nonneg (pos _) (abs_nonneg _)) n).ne')
      (y.mono (fun h => (h.cell _).through hl n hn))
  · exact fun _ => transfer M T (.real C) (y.mono (fun h => (h.cell _).one hl))
  · exact fun _ => transfer M T (scale _) (y.mono (fun h => (h.cell _).two hl))
  · exact fun h => transfer M T (.real C) ((y.and (far h)).mono (fun p => ((p.1.cell _).sharp p.2).2))

omit [AxK.Theory] in
lemma Clear.late {w : ℝ} (spin : Reads m.spin a) (b : Ev (|a| ≤ 0.5))
    (M : ModelsOn v g Set.univ) (r : RateZ g (Set.univ : Set (KV 4)) 0 (0*w)) :
    Clear m 0 v := by
  rw [zero_mul] at r
  constructor
  · intro x; rw [zero_mul]
    exact ((M (Set.mem_univ x) (.rep x)).price_norm_iff.mpr (r.value (Set.mem_univ x) (.rep x))).sub
      (plain_price (spin.abs.le (Hem.decimal ..) b) x)
  · intro x p h _ _
    exact ((M.mono (Set.subset_univ (disc 0 x))).hol_of_rate (r.mono (Set.subset_univ _))).mono
      (disc_anti h)

end Use

/-! ### Globalization

In getting the raw guarantees we can assume the test points bounded,
thanks to periodicity and support. -/

section Periodic

open Ax

omit [Request] [Design] [Block]

abbrev warp (i : ℤ) : V 4 → V 4 :=
  shiftT (i*(2*Real.pi))

lemma unit (x : V 4) (h : srad x ≤ 8) :
    ∃ i : ℤ, ‖warp i x‖ ≤ 10 := by
  obtain ⟨i, t⟩ := existsUnique_add_zsmul_mem_Ico (show 0 < 2*Real.pi by positivity) (x 0) 0 |>.exists
  refine ⟨i, ?_⟩
  rw [warp, shiftT, norm_tx, Real.norm_eq_abs]
  rw [zsmul_eq_mul, zero_add] at t
  exact max_le ((abs_le.mpr ⟨by karith [t.1], by karith [t.2, Real.pi_le_four]⟩))
    ((norm_le_rad _).trans (h.trans (by norm_num)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma orbit {f : V 4 → E} (p : ∀ i x, f (warp i x) = f x)
    (i : ℤ) (x) (n : ℕ) :
    iteratedFDeriv ℝ n f (warp i x) = iteratedFDeriv ℝ n f x := by
  have e : (fun y => f (y + (i*(2*Real.pi)) • dt)) = f :=
    funext fun y => by rw [← shiftT_eq_add_smul]; exact p _ _
  rw [warp, shiftT_eq_add_smul, ← iteratedFDeriv_comp_add_right, e]

structure Tail (f : V 4 → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  period (i x) : f (warp i x) = f x
  outer (x) : 1 ≤ |srad x - 3| → f x = f 0

lemma Tail.reduce {f : V 4 → E} (h : Tail f) (x : V 4) :
    ∃ z : V 4, ‖z‖ ≤ 10 ∧ ∀ n, iteratedFDeriv ℝ n f z = iteratedFDeriv ℝ n f x := by
  by_cases k : srad x ≤ 8
  · obtain ⟨i, b⟩ := unit x k
    exact ⟨_, b, orbit h.period i x⟩
  · have g (z) (hz : 1 < |srad z - 3|) : f =ᶠ[𝓝 z] fun _ => f 0 :=
      ((continuous_srad.sub continuous_const).abs.continuousAt.eventually (le_mem_nhds hz)).mono h.outer
    refine ⟨0, by simp, fun n => ?_⟩
    rw [((g x (lt_of_lt_of_le (by karith [not_le.mp k]) (le_abs_self _))).iteratedFDeriv ℝ n).self_of_nhds,
      ((g 0 (by norm_num [srad, sp])).iteratedFDeriv ℝ n).self_of_nhds]
    cases n <;> simp [iteratedFDeriv_succ_const, iteratedFDeriv_zero_eq_comp]

lemma Finish.tail {l m g} (h : Finish l m g) : Tail g where
  smooth := h.smooth
  period := h.rotor.wrap
  outer x hx := (h.inert x (le_trans (by norm_num) hx)).trans
    (h.inert 0 (by norm_num [srad, sp])).symm

lemma all_orders [Zoom] {w a : ℝ} {f : Hy (V 4 → E)} (t : Ev (Tail f))
    (r : RateZ f (Set.univ : Set (KV 4)) a w) (n : ℕ) {p : ℝ} (l : p < a - n*w) :
    Ev (∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ stepR p) := by
  apply ev_forall.mpr
  intro x
  obtain ⟨z, e⟩ := ev_exists.mp (t.mono (fun h => h.reduce x))
  have m : Moderate ‖z‖ := (Moderate.const 10).of_bound
    (.of_le (.of_forall (norm_nonneg _)) (e.mono (fun h => h.1)))
  obtain ⟨q, k⟩ := m.exists_norm_value (A := KV 4)
  filter_upwards [thin_lt (r (Set.mem_univ q) k n).2 l, e] with i h b
  rw [← b.2 n]
  exact (le_abs_self _).trans h.le

lemma ev_below {n : ℕ} {f : Hy (ℕ → Prop)} (h : ∀ k ≤ n, Ev (f k)) :
    Ev (∀ k ≤ n, f k) :=
  (Filter.eventually_all.mpr (fun k : Fin (n+1) => h k (by omega))).mono
    (fun _ hn k l => hn ⟨k, Nat.lt_succ_of_le l⟩)

end Periodic

lemma Finish.extend [Kerr.BLTheory] {P a C l mz g} (f : Finish l mz g) (pos : ∀ t : ℝ, 0 < P t)
    (c : 1 ≤ C) (cold : |a| ≤ 0.5)
    (h : ∀ x, ‖x‖ ≤ 10 → Cell P a C l g x) (x) :
    Cell P a C l g x := by
  by_cases k : Ax.srad x ≤ 8
  · obtain ⟨i, b⟩ := unit x k
    have t (z : ℝ) (a : |z| ≤ 0.5) (i y) : ref z (warp i y) = ref z y :=
      ((Hem.reference z a).stitched.2.toric _).time _
    have v (i y) : (g - ref a) (warp i y) = (g - ref a) y :=
      congrArg₂ (· - ·) (f.tail.period i y) (t a cold i y)
    have r : Ax.srad (warp i x) = Ax.srad x := rfl
    have p : warp i x 3 = x 3 := rfl
    obtain ⟨so, cl, sh, u, w, j, m, th⟩ := h _ b
    simp only [f.tail.period, t 0 (by norm_num), t a cold] at so cl
    simp only [r, p, jet, orbit f.tail.period, orbit v] at sh th
    simp only [jet, orbit f.tail.period] at u w j m
    exact ⟨so, cl, sh, u, w, j, m, th⟩
  · have r : 0.49 < |Ax.srad x - 3| :=
      lt_of_lt_of_le (by karith [not_le.mp k]) (le_abs_self _)
    have e := (Ax.continuous_srad.sub continuous_const).abs.continuousAt.eventually (le_mem_nhds r)
    have d : g =ᶠ[𝓝 x] fun _ => eta 4 := e.mono f.inert
    have z (n) : jet g x (n+1) = 0 := by
      rw [jet, (d.iteratedFDeriv ℝ _).self_of_nhds, iteratedFDeriv_succ_const]; simp
    have j (n) : jet (g - ref a) x n = 0 := by
      have p : (g - ref a) =ᶠ[𝓝 x] 0 :=
        e.mono fun y h => sub_eq_zero.mpr ((f.inert y h).trans (Hem.inert _ h).symm)
      rw [jet, (p.iteratedFDeriv ℝ n).self_of_nhds]
      simp
    have s (a) : g x - ref a x = 0 :=
      sub_eq_zero.mpr ((f.inert x r.le).trans (Hem.inert _ r.le).symm)
    have n := fun t => (pos t).le
    have t := (z 1).le.trans (zero_le_one.trans c)
    refine ⟨by rw [s, norm_zero]; norm_num, by rw [s, norm_zero]; apply n, fun _ => ⟨?_, t⟩,
      (z 0).le.trans (n _), (z 1).le.trans (n _), fun _ => (z 0).le.trans (zero_le_one.trans c),
      fun _ => (z 1).le.trans (n _), fun _ => ?_⟩
    · exact fun _ _ => (j _).le.trans (div_nonneg (n _) (by have := pos sVal; positivity))
    · exact fun _ _ => (j _).le.trans (div_nonneg (n _) (pow_nonneg (add_nonneg (n _) (abs_nonneg _)) _))

/-! ### Getting raw guarantees in the opening

For the sharp error bound, pay the per-derivative cost at the price
of the distance using analyticity, up to the s-scale. For the
estimate through the ring cluster (main), the per-derivative cost
we pay there is also sufficient to get an estimate with vertical
height in the denominator. -/

abbrev scale : Hy (ℝ → ℝ) := fun p => d^p

lemma pos [UIdx] (p : ℝ) : 0 < scale p :=
  Real.rpow_pos_of_pos d_pos _

structure Cap (C : ℝ) : Prop where
  one : 1 ≤ C
  safe (a : ℝ) : |a| ≤ 0.5 → ∀ x, jet (ref a) x 1 ≤ C-1 ∧ jet (ref a) x 2 ≤ C-1

omit [Request] [Design] [Block] in
lemma cap [Kerr.BLTheory] : ∃ C, Cap C := by
  obtain ⟨A, b⟩ := Hem.reference_bound 1
  obtain ⟨B, c⟩ := Hem.reference_bound 2
  exact ⟨max 0 (max A B) + 1, le_add_of_nonneg_left (le_max_left ..),
    fun a h x => by
      rw [add_sub_cancel_right]
      exact ⟨le_max_of_le_right (le_max_of_le_left (b a h x)),
        le_max_of_le_right (le_max_of_le_right (c a h x))⟩⟩

abbrev Tiny (p : ℝ) (f : Hy ℝ) :=
  f ≲[thin] stepR p

variable {p q : ℝ} {x : Hy ℝ}

lemma Tiny.step (h : Tiny p x) (k : q < p) : Ev (x ≤ scale q) := by
  filter_upwards [thin_lt h k] with i h
  rw [step_d] at h
  exact (le_abs_self _).trans h.le

lemma Tiny.small (h : Tiny p x) (k : 0 < p) (t : ℝ) (ht : 0 < t) : Ev (x ≤ t) := by
  have r := (Moderate.of_thin h).reads
  have w := ((r.price_iff.mpr h).high k).abs_lt (ExactPrice.real ht.ne').low
  have t0 : (0 : K) < K.real t := (map_zero K.real).symm.trans_lt (K.real_strictMono ht)
  rw [abs_of_pos t0] at w
  exact (r.ev_lt (.real t) ((le_abs_self _).trans_lt w)).mono (fun h => h.le)

lemma Tiny.absolute (h : Tiny p x) (C : ℝ) (k : q < p) (l : q < 0) :
    Ev (x + C ≤ scale q) := by
  have c : Tiny 0 C := by
    simp only [Tiny, stepR_zero]
    exact .const C
  exact Tiny.step ((h.trans (stepR_thin_iff.mpr (min_le_left _ 0))).add
    (c.trans (stepR_thin_iff.mpr (min_le_right _ _)))) (lt_min k l)

lemma Tiny.relative (h : Tiny p x) {b : K} {br : Hy ℝ} (r : Reads b br) (z : 0 < b)
    (l : Price q b) (n : ℕ) {w : ℝ} (k : w < p+n*q) :
    Ev (x ≤ scale w / br^n) := by
  have t := (Moderate.of_thin h).reads
  have u := (t.mul (r.pow n)).price_iff.mp ((t.price_iff.mpr h).mul (l.pow n))
  exact ((Tiny.step u k).and (r.ev_pos z)).mono
    (fun h => (le_div_iff₀ (pow_pos h.2 n)).mpr h.1)

namespace Opening

lemma spin : Price sVal Atlas.spin := by
  have l : ExactPrice 0 (2 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (show (2:ℝ) ≠ 0 by norm_num))
  simpa only [Atlas.spin, zero_add, sub_zero] using
    ((Price.real (√3)).mul (Price.mon sVal)).div l.low

lemma small {a : K} (h : High 0 a) : |a| < 0.5 :=
  (h.abs_lt (decimal_low _ _ _ (by norm_num)).low).trans_eq (abs_of_pos (by norm_num))

lemma cold : Ev (|holeSpin| ≤ 0.5) :=
  (Atlas.spin_reads.abs.ev_lt (Hem.decimal ..) (small (spin.high sVal_pos))).mono (fun h => h.le)

lemma swing [ArcTheory] [AxK.Theory] [KerrK.Theory] (x : KV 4) :
    Price sVal (kref Atlas.spin x - kref 0 x) := by
  simp only [kref, Hem.stitchZ, Pi.add_apply, add_sub_add_left_eq_sub, Hem.padZ,
    ← smul_sub, Pi.sub_apply, sub_sub_sub_cancel_right]
  by_cases hx : x ∈ kBelt
  · have p : Price sVal ((Atlas.spin, x) - ((0:K), x)) :=
      price_prod_iff.mpr ⟨by simpa using spin, by simp⟩
    have r := KerrK.hol_bl (a := 0) (by norm_num)
      (le_of_lt (lt_trans (by norm_num) (kBelt_margin hx).1))
    have b : Price sVal (KerrK.bl Atlas.spin x - KerrK.bl 0 x) := by
      have u (y) (h : y ∈ disc 0 ((0:K), x)) :
          Price 0 (Function.uncurry KerrK.bl y) := by
        have m := mem_disc.mp h
        exact KerrK.price_bl ((small (by simpa using m.fst)).le.trans (by norm_num))
          (le_of_lt (lt_trans (by norm_num) (kBelt_margin (kBelt_disc hx m.snd)).1))
      simpa using r.price_sub_disc u (p.high sVal_pos) mem_disc_self p
    have a : Price 0 (Hem.fabricZ x) :=
      Price.one.of_le (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)
    simpa using a.smul b
  · rw [Hem.off hx, zero_smul]
    exact .zero

variable {l : Lane} {mz : Hy ℝ} {v : KFieldM} {g : Hy FieldM}
    (o : Opening l mz v g)
include o

lemma model : ModelsOn v g Set.univ :=
  fun x _ _ => (o.draws x).reads

lemma tame : TameZ g (Set.univ : Set (KV 4)) :=
  fun x _ => let ⟨_, u, _, t⟩ := o.draws x; @t x u.mem

variable [KerrK.Theory] [TransferTheory]

lemma rate : RateZ g (Set.univ : Set (KV 4)) 0 (1*wage l) := by
  have u (x) : Price 0 (v x) := by
    rw [← sub_add_cancel (v x) (kref Magnitude.base.spin x)]
    exact ((o.close x).mono (by price [])).add
      (plain_price (small (spin.high sVal_pos)).le x)
  rw [one_mul]
  intro x
  exact fun _ _ r => (o.model.mono (Set.subset_univ _)).rate_of_hol
    (o.tame.mono (Set.subset_univ _)) (o.hol x) (fun y _ => u y) mem_disc_self r

lemma coarse : Ev (∀ n ≤ 12, ∀ x, jet g x n ≤ scale (loose l)) := by
  apply ev_below
  intro n hn
  have h : (n:ℝ)*(1*wage l) ≤ 12*(1*wage l) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by cases l <;> simp only [wage] <;> price [])
  have b : loose l < 0 - 12*(1*wage l) := by
    cases l <;> simp only [loose, wage, ↓reduceIte, reduceCtorEq] <;> price []
  simpa only [step_d, scale] using all_orders (o.finish.mono fun h => h.tail) o.rate n
    (b.trans_le (sub_le_sub_left h 0))

variable [AxK.Theory] [Kerr.BLTheory] {x : KV 4} {xr : Hy (V 4)}

lemma errors (r : Reads x xr) :
    (∀ n : ℕ, n ≤ 3 → Tiny (2*hVal - n*cost l) (jet (g - ref holeSpin) xr n)) ∧
    (∀ p, 0 ≤ p → p ≤ sVal → Low p (|AxK.srad x - Atlas.rad| + |x 3|) →
      ∀ n : ℕ, Tiny (2*hVal - n*p) (jet (g - ref holeSpin) xr n)) := by
  have m := plain_model Atlas.spin_reads cold
  have t := plain_rate cold
  have mh : ModelsOn (v - kref Atlas.spin) (g - ref holeSpin) Set.univ :=
    fun _ s _ e => (o.model s e).sub (m s e)
  have th := o.tame.sub t.tame
  refine ⟨fun n h => (mh.price_iter_iff th .univ r).mpr (o.charge x n h),
    fun p a b h n => ?_⟩
  have c := ((m.mono (Set.subset_univ _)).hol_of_rate (t.mono (Set.subset_univ _))).mono
    (disc_anti (x := x) a)
  exact ((mh.mono (Set.subset_univ _)).rate_of_hol (th.mono (Set.subset_univ _))
    ((o.crisp p a (by rwa [one_mul]) h).sub c)
    (fun y _ => (o.close y).mono (by rw [one_mul])) mem_disc_self r n).2

omit [TransferTheory] [Kerr.BLTheory] in
lemma sober [ArcTheory] (r : Reads x xr) :
    Ev (‖g xr - ref 0 xr‖ ≤ 1e-100) := by
  have m := plain_model (.zero (A := K)) (.of_forall (by norm_num))
  have h : Price sVal (v x - kref 0 x) := by
    rw [← sub_add_sub_cancel (v x) (kref Atlas.spin x)]
    exact ((o.close x).mono (by price [])).add (swing x)
  exact Tiny.small (((o.model (Set.mem_univ x) r).sub (m (Set.mem_univ x) r)).price_norm_iff.mp h)
    sVal_pos _ (by norm_num)

omit o

abbrev dist (x : KV 4) := |AxK.srad x - Atlas.rad| + |x 3|

omit [AxK.Theory] [Kerr.BLTheory] [KerrK.Theory] [TransferTheory] in
lemma pay_coord (h : Price p (dist x)) : Price p |x 3| :=
  h.of_le (abs_nonneg _) (le_add_of_nonneg_left (abs_nonneg _))

omit [AxK.Theory] [Kerr.BLTheory] [KerrK.Theory] [TransferTheory] in
lemma pay {p} (h : Price p (dist x)) (b : p ≤ sVal) :
    Price p (mon sVal + |AxK.srad x - 3| + |x 3|) := by
  have d : Price p (AxK.srad x - Atlas.rad) :=
    h.of_abs_le ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _))
  have e : Price sVal (Atlas.rad - 3) := by
    rw [Atlas.rad, add_sub_cancel_left]
    simpa using (Price.mon sVal).mul (Price.real ridgeR)
  exact ((Price.mon _).mono b |>.add (by
    simpa using (d.add (e.mono b)).abs)).add (pay_coord h)

omit [Kerr.BLTheory] [KerrK.Theory] [TransferTheory] in
lemma low (r : Reads x xr) (h : Ev
    (0.0000001 * scale sVal ≤ |Ax.srad xr - (3 + scale sVal * ridgeR)| + |xr 3|)) :
    Low sVal (dist x) := by
  have b : 0.0000001 * sZ ≤ dist x :=
    ((Hem.decimal ..).mul (mon_reads _)).le
      ((((AxK.model_srad (Set.mem_univ _) r).sub
        ((Reads.ofNat 3).add ((mon_reads _).mul (.real ridgeR)))).abs).add (r 3).abs) h
  have k : ExactPrice sVal (0.0000001 * sZ) := by
    have t : ExactPrice 0 (0.0000001:K) := decimal_low _ _ _ (by norm_num)
    simpa using t.mul (ExactPrice.mon sVal)
  exact k.low.of_abs_le (by
    rw [abs_of_pos (mul_pos (by norm_num) (mon_pos _))]
    exact b.trans (le_abs_self _))

variable {C : ℝ}

include o

omit [AxK.Theory] [KerrK.Theory] [TransferTheory] in
lemma shift (cap : Cap C) (xr : Hy (V 4)) (n) (hn : n = 1 ∨ n = 2) :
    Ev (jet g xr n ≤ jet (g - ref holeSpin) xr n + (C-1)) := by
  filter_upwards [o.finish, cold] with i f b
  have sub : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have t := (Hem.reference _ b).stitched.1.of_le sub
  have s : ContDiff ℝ (n:ℕ∞ω) (g - ref holeSpin) := (f.smooth.of_le sub).sub t
  conv_lhs => rw [← sub_add_cancel g (ref holeSpin), jet,
    iteratedFDeriv_add_apply s.contDiffAt t.contDiffAt]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  exact hn.elim (fun e => e ▸ (cap.safe _ b _).1) (fun e => e ▸ (cap.safe _ b _).2)

lemma sharp (cap : Cap C) (r : Reads x xr) (d : Price 0 (dist x)) (l : Low sVal (dist x)) :
    Ev ((∀ n ≤ 3, jet (g - ref holeSpin) xr n ≤
        scale (2*hVal - s 290) / (scale sVal + |Ax.srad xr - 3| + |xr 3|)^n)
      ∧ jet g xr 2 ≤ C) := by
  obtain ⟨p, e⟩ := exists_exact l.ne_zero
  have b := e.price.le l
  have paid := (o.errors r).2 p (d.le e.low) b e.low
  apply ev_and.mpr
  constructor
  · refine ev_below fun n _ => (paid n).relative
      (((mon_reads _).add ((AxK.model_srad (Set.mem_univ x) r).sub (.ofNat 3)).abs).add (r 3).abs)
      (by have := mon_pos sVal; positivity)
      (pay e.price b) n ?_
    rw [sub_add_cancel]; price []
  · have k : 0 < 2*hVal - (↑(2:ℕ) : ℝ)*p := by push_cast; price [b]
    filter_upwards [o.shift cap xr 2 (.inr rfl), (paid 2).small k 1 zero_lt_one]
      with i a b using a.trans (by karith [b])

lemma stretch (r : Reads x xr) (d : Price 0 (dist x)) (hl : l = .main) :
    Ev (∀ n ≤ 3, jet (g - ref holeSpin) xr n ≤
      scale (1.999*hVal) / (scale (1.001*hVal) + |xr 3|)^n) := by
  apply ev_below
  intro n hn
  have mp := (mon_reads (1.001*hVal)).add (r 3).abs
  have k := add_pos_of_pos_of_nonneg (mon_pos (1.001*hVal)) (abs_nonneg (x 3))
  have t := (Price.mon (1.001*hVal)).mono (show sVal ≤ _ by price [])
  by_cases v : Low sVal (dist x)
  · obtain ⟨p, e⟩ := exists_exact v.ne_zero
    have b := e.price.le v
    exact ((o.errors r).2 p (d.le e.low) b e.low n).relative mp k
      ((t.mono b).add (pay_coord e.price)) n (by rw [sub_add_cancel]; price [])
  have h : High sVal (dist x) := not_not.mp v
  refine ((o.errors r).1 n hn).relative mp k (t.add (pay_coord h.price)) n ?_
  simp only [cost, ite_eq_left hl]
  have b := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 3 by exact_mod_cast hn)
    (show 0 ≤ hVal + s 330 - sVal by price [])
  have u : 1.999*hVal < 2*hVal - 3 * (hVal + s 330 - sVal) := by price []
  karith [b, u]

lemma cell [ArcTheory] (cap : Cap C) (xr : Hy (V 4)) (b : Ev (‖xr‖ ≤ 10)) :
    Ev (Cell scale holeSpin C l g xr) := by
  have k : Tiny 0 ‖xr‖ := by
    simp only [Tiny, stepR_zero]
    exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) b).trans (.const 10)
  obtain ⟨x, r⟩ := (Moderate.of_thin k).exists_norm_value (A := KV 4)
  have p := r.price_norm_iff.mpr k
  have d : Price 0 (dist x) := by
    have a : Price 0 (AxK.srad x) :=
      AxK.price_srad_iff.mpr (fun i => price_pi_iff.mp p _)
    have b : Price 0 Atlas.rad :=
      (Price.ofNat _).add (by simpa using ((Price.mon sVal).mono sVal_pos.le).mul (Price.real ridgeR))
    exact (a.sub b).abs.add (price_pi_iff.mp p 3).abs
  have paid := (o.errors r).1
  have j := paid 1 (by decide)
  have w := paid 2 (by decide)
  have a := o.shift cap xr 1 (.inl rfl)
  have b := o.shift cap xr 2 (.inr rfl)
  have close : Ev (‖g xr - ref holeSpin xr‖ ≤ scale hVal) := by
    simpa only [jet, norm_iteratedFDeriv_zero, Pi.sub_apply] using
      ((paid 0 (by decide)).step (q := hVal) (by push_cast; price []))
  have r1 := (j.absolute (C-1) (q := -(s 350 : ℝ))
    (by push_cast; unfold cost; split <;> price []) (by price []))
  have r2 := (w.absolute (C-1) (q := -2*hVal - s 350)
    (by push_cast; unfold cost; split <;> price []) (by price []))
  have far : Ev (0.0000001 * scale sVal ≤
        |Ax.srad xr - (3 + scale sVal * ridgeR)| + |xr 3| →
      (∀ n ≤ 3, jet (g - ref holeSpin) xr n ≤ scale (2*hVal - s 290) /
        (scale sVal + |Ax.srad xr - 3| + |xr 3|)^n)
      ∧ jet g xr 2 ≤ C) := ev_imp.mpr (fun h => o.sharp cap r d (low r h))
  by_cases l : l = .main
  · have u := j.small (by push_cast; simp only [cost, ite_eq_left l]; price []) 1 zero_lt_one
    have v := (w.absolute (C-1) (q := -(s 350 : ℝ))
      (by push_cast; simp only [cost, ite_eq_left l]; price []) (by price []))
    filter_upwards [o.sober r, close, far, r1, r2, a, b, u, v, o.stretch r d l]
      with i sob cl s r1 r2 a b u v t
    exact ⟨sob, cl, s, a.trans r1, b.trans r2, fun _ => a.trans (by karith [u]), fun _ => b.trans v,
      fun _ => t⟩
  · filter_upwards [o.sober r, close, far, r1, r2, a, b] with i sob cl s r1 r2 a b
    exact ⟨sob, cl, s, a.trans r1, b.trans r2, fun h => (l h).elim, fun h => (l h).elim, fun h => (l h).elim⟩

variable [ArcTheory]

theorem year (c : Cap C) : Ev (Year scale holeSpin C l mz g) := by
  have h : Ev (∀ x, ‖x‖ ≤ 10 → Cell scale holeSpin C l g x) :=
    ev_forall.mpr (fun x => ev_imp.mpr (o.cell c x))
  filter_upwards [o.finish, cold, h, o.coarse] with i f a h b
  exact ⟨f, a, f.extend pos c.one a h, fun x n hn => b n hn x⟩

theorem now {z : K} (c : Cap C) (e : Reads z mz) (hz : z ≠ 0) :
    View .base 1 C l z v g :=
  view mon_pos mon_reads Atlas.spin_reads e hz (o.year c) o.model o.rate o.toClear

end Opening
end Annual
end

/-!
## Rereading warranties

*Carry* a raw guarantee on the block worlds for use in any
Scenario. To ensure tameness in the new zoom we must carry enough
of every jet. We use the scheduling budget to pay for occasional
very high derivatives, whose normalized costs might themselves
outgrow the block parameters.

See the framework for infinite iteration in `Bus`.
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

namespace Warrant
open Annual Ultra

variable [Request] [Design] [Forecast]

/-- A guarantee in block worlds, parameterized by year's mark. -/
abbrev Claim := Hy (Mark → Prop)

/-- Can be carried at the cost of a reserve request. -/
def Can (P : Claim) : Prop :=
  ∃ f : Hy (ℕ → ℝ), (∀ n, Ev (f n ≤ 1)) ∧
    Ev (∀ z : Mark, (∀ n ≤ z.ready, f n ≤ z.X) → P z)

variable {P Q : Claim}

lemma Can.free (h : Ev (∀ z, P z)) : Can P :=
  ⟨fun _ => 1, fun _ => .of_forall le_rfl, h.mono (fun h z _ => h z)⟩

lemma Can.fixed {p : Hy Prop} (h : Ev p) : Can (fun _ => p) :=
  Can.free (h.mono fun h _ => h)

lemma Can.mono (h : Can P) (k : ∀ [UIdx] z, P z → Q z) : Can Q :=
  let ⟨f, u, v⟩ := h
  ⟨f, u, v.mono (fun h z p => k z (h z p))⟩

lemma Can.and (h : Can P) (k : Can Q) : Can (fun z => P z ∧ Q z) := by
  obtain ⟨f, u, v⟩ := h
  obtain ⟨g, a, b⟩ := k
  refine ⟨fun n => max (f n) (g n), fun n => ((u n).and (a n)).mono (fun h => max_le h.1 h.2), ?_⟩
  filter_upwards [v, b] with i v b z p
  exact ⟨v z (fun n l => (le_max_left ..).trans (p n l)),
    b z (fun n l => (le_max_right ..).trans (p n l))⟩

lemma Can.all {ι : Type} [Finite ι] {p : Hy (Mark → ι → Prop)}
    (h : ∀ i, Can (fun z => p z i)) :
    Can (fun z => ∀ i, p z i) := by
  classical
  let := Fintype.ofFinite ι
  have g (s : Finset ι) : Can (fun z => ∀ i ∈ s, p z i) := by
    induction s using Finset.induction with
    | empty => exact Can.free (.of_forall (by intros _ _ _ m; cases m))
    | @insert i s _ ih =>
      exact ((h i).and ih).mono (by
        rintro _ _ ⟨a, b⟩ j m
        rcases Finset.mem_insert.mp m with rfl | m
        · exact a
        · exact b j m)
  exact (g Finset.univ).mono (fun _ h i => h i (Finset.mem_univ _))

variable [Block]

def Can.reserve (c : Can P) : Reserve where
  bound _ _ := c.choose
  startup l n := (c.choose_spec.1 n).mono (fun b => b.trans l.one_lt_start.le)

def check (P : Claim) : EnvTest :=
  fun i => @P i.world i.mark

lemma Can.good [Play] (c : Can P) (h : c.reserve.Honored) (l : Lane) (env : Hy Bus) :
    Play.AllOK (check P) l env := by
  filter_upwards [h, c.choose_spec.2] with w honored u i ih
  exact u _ (honored l i ih)

section
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Price charged is the normalized size of an order-n derivative,
raised to the k-th power. -/
def tax (d : ℝ) (w : ℕ → ℝ) (f : V 4 → E) (n k : ℕ) (x : V 4) : ℝ :=
  (‖iteratedFDeriv ℝ n f x‖ * d ^ (-w n))^k

structure Kept (d : ℝ) (w : ℕ → ℝ) (f : V 4 → E) (z : Mark) : Prop where
  smooth : ContDiff ℝ ∞ f
  cost (n k : ℕ) : Nat.pair n k ≤ z.ready → ∀ x, tax d w f n k x ≤ z.X

variable {a : ℝ} {w : ℕ → ℝ}

omit [Request] [Design] [Forecast] [Block] in
lemma bdd {f : V 4 → E} (t : Tail f) (n k : ℕ) :
    BddAbove (Set.range (tax a w f n k)) := by
  have c : Continuous (tax a w f n k) :=
    (((t.smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).norm).mul
      continuous_const).pow k
  obtain ⟨b, h⟩ := ((isCompact_closedBall (0 : V 4) 10).image c).bddAbove
  refine ⟨b, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, p, e⟩ := t.reduce x
  exact h ⟨z, by simpa using p, by unfold tax; rw [e]⟩

variable {f : Hy (V 4 → E)}

lemma keep {r : ℝ} (h : RateZ f (Set.univ : Set (KV 4)) a r)
    (t : Ev (Tail f)) (l : ∀ n : ℕ, w n < a - n*r) :
    Can (Kept d w f) := by
  have b (n k) : Ev (⨆ x, tax d w f n k x ≤ 1) := by
    filter_upwards [all_orders t h n (l n)] with i u
    refine ciSup_le fun x => pow_le_one₀
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg d_pos.le _)) ?_
    rw [Real.rpow_neg d_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos d_pos _), one_mul]
    rw [← step_d]; exact u x
  refine ⟨fun i => ⨆ x, tax d w f i.unpair.1 i.unpair.2 x, fun i => b _ _, ?_⟩
  filter_upwards [t] with i t z h
  exact ⟨t.smooth, fun n k p x => (le_ciSup (bdd t n k) x).trans
    (by simpa only [Nat.unpair_pair] using h _ p)⟩

open Desk Calendar
variable [Zoom] [Desk] [Calendar]

omit [Request] [Design] [Forecast] [Block] [Desk] [Calendar] in
lemma rooting {x : K} {p : ℝ} (h : ∀ n : ℕ, Price p (x^n)) : Price 0 x := by
  by_cases z : x = 0
  · rw [z]
    exact .zero
  obtain ⟨q, e⟩ := exists_exact z
  apply e.price.mono
  by_contra! n
  obtain ⟨k, w⟩ := exists_nat_gt (p/q)
  exact (div_lt_iff_of_neg n |>.mp w).not_ge ((h k).le (e.pow k).low)

/-- `visit f` is the usual choice here; any raw field paying on the visit works. -/
lemma rate (l : Late) (h : Ev (Kept (visit d) w f here)) :
    RateZ f (Set.univ : Set (KV 4)) 0 0 := by
  intro _ _ x _ n
  refine ⟨h.mono (fun h => h.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  have pos : Ev (0 ≤ tax (visit d) w f n 1 x) := .of_forall
    (pow_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg visit_d_pos.le _)) _)
  have b (k : ℕ) : Ev (tax (visit d) w f n k x ≤ stepR (-xw 0)) := by
    filter_upwards [h, X_eq, rich (Nat.pair n k)] with i h e r
    exact (h.cost n k r x).trans e.le
  obtain ⟨z, r⟩ := (Moderate.of_thin (.of_le pos (b 1))).exists_value
  have pos := r.nonneg pos
  simp only [tax, pow_one] at r
  have paid : Price 0 z := rooting fun k =>
    (Price.mon _).of_le (pow_nonneg pos _) ((r.pow k).le (.mon _) (b k))
  obtain ⟨t, a⟩ := stamp_scale.read_rpow scale_read (-w n)
  rw [dw_late l, zero_mul] at a
  have e := (r.div t a.pos.ne').congr (.of_forall
    (mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos visit_d_pos _).ne'))
  exact e.price_iff.mp (by simpa using paid.div a.low)

end

abbrev floor (p e : ℝ) (n : ℕ) : ℝ :=
  p - n*e - 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Stays (p e : ℝ) (g : Hy (V 4 → E)) : Prop where
  rate : RateZ g (Set.univ : Set (KV 4)) p e
  tail : Ev (Tail g)

variable {p e : ℝ} {g : Hy (V 4 → E)}

lemma Stays.keep (h : Stays p e g) :
    Can (Kept d (floor p e) g) :=
  Warrant.keep h.rate h.tail (fun _ => sub_lt_self _ zero_lt_one)

open Desk Calendar

lemma Stays.visit [z : Zoom] [Desk] [Calendar] (h : Stays p e g)
    (r : Ev (Kept (visit d) (floor p e) (visit g) here)) :
    RateZ (visit g) (Set.univ : Set (KV 4)) (dw*p) (dw*e) := by
  by_cases l : Late
  · rw [dw_late l, zero_mul, zero_mul]
    exact Warrant.rate l r
  · obtain rfl : z = Block.zoom := Calendar.zoom l
    have hg : @Calendar.visit _ _ _ _ _ _ _ _ g = @g := by
      funext i; exact visit_early g l
    rw [dw_early l, one_mul, one_mul, hg]
    exact h.rate

end Warrant
end

/-!
## Carrying the venue through the years

Schedule provisions, assembling views of the scenery both at startup
and throughout.
-/

section

open ZoomCalc Ell J.Anchor Glide Stage

open Annual Ultra Warrant Silo

open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

def centered (r : Screw ℝ) : Prop := 0.5 ≤ r.a ∧ r.a ≤ 2 ∧ |r.b| ≤ 2

def fixedCap [Kerr.BLTheory] := cap.choose

lemma read_center [Zoom] {r : Hy (Screw ℝ)} (h : Ev (centered r)) :
    Reads (Screw.read r) r ∧ (Screw.read r).Mild := by
  have a := ((Moderate.const 2).of_bound (.of_le (h.mono (fun h => (by norm_num : (0:ℝ) ≤ 0.5).trans h.1))
    (h.mono (fun h => h.2.1))))
  have b := (Moderate.const 2).of_bound (.of_abs_le (h.mono (fun h => h.2.2.trans (le_abs_self _))))
  refine ⟨Screw.reads_read a b, ?_⟩
  have lo : 0.5 ≤ (Screw.read r).a := (Hem.decimal ..).le a.reads (h.mono (fun h => h.1))
  have v := abs_of_pos (show (0:K) < 0.5 by norm_num)
  refine ⟨⟨(Price.ofNat 2).of_le ((by norm_num : (0:K) ≤ 0.5).trans lo) (a.reads.le
    (.ofNat 2) (h.mono (fun h => h.2.1))), ?_⟩, ?_⟩
  · have t : ExactPrice 0 (0.5:K) := decimal_low _ _ _ (by norm_num)
    exact t.low.of_abs_le (v.trans_le (lo.trans (le_abs_self _)))
  · exact (Price.ofNat 2).of_abs_le ((b.reads.abs.le (.ofNat 2) (h.mono (fun h => h.2.2))).trans
      (le_abs_self _))

open scoped ContDiff in
lemma exclusion [Zoom] [AxK.Theory] [TransferTheory]
    {w : ℝ} {f : Hy (V 4 → ℝ)} (r : RateZ f (Set.univ : Set (KV 4)) 0 w)
    (cd : Ev (ContDiff ℝ ∞ f)) (h : Ev (PlainPitch f)) :
    Exclusion w (shadowZ (KV 4) K f) f := by
  have m : ModelsOn (shadowZ (KV 4) K f) f Set.univ := r.tame.models_shadowZ
  refine ⟨m, ⟨⟨_, m⟩, fun _ => (r.mono (Set.subset_univ _)).hol_shadowZ⟩,
    r, cd, fun _ => r.price_shadowZ (Set.mem_univ _),
    fun t x => (m (Set.mem_univ _) (AxK.model_shiftT (Set.mem_univ (t, x))
      ((Reads.rep t).pair (.rep x)))).eq (m (Set.mem_univ x) (.rep x))
      (h.mono (fun h => h.time _ _)),
    fun z x => (m (Set.mem_univ _) (AxK.model_rot (Set.mem_univ (z, x))
      ((Reads.rep z).pair (.rep x)))).eq (m (Set.mem_univ x) (.rep x))
      (h.mono (fun h => h.rot _ _)),
    fun x => (m (Set.mem_univ _) (AxK.model_rev (Set.mem_univ x)
      (.rep x))).eq (m (Set.mem_univ x) (.rep x)) (h.mono (fun h => h.rev _))⟩

variable [Request] [Design] [Forecast] [Block]

def wind (l : Lane) : Hy ℝ := if l = .main then 1 else mz

attribute [local instance] Scenario.calendar

omit [Forecast] in
lemma wind_now (l : Lane) :
    Reads (axle l) (wind l) ∧ axle l ≠ 0 := by
  cases l <;> simp only [axle, wind, reduceCtorEq, ↓reduceIte]
  · exact ⟨.one, one_ne_zero⟩
  · exact ⟨Round.mz_reads, Round.mz_pos.ne'⟩

section
open Stage.Scenario
open Calendar (visit dw)
variable [Script] [z : Zoom] [Desk] [Desk.Compact] [Scenario]

lemma bill_pow (q : ℝ) :
    Reads (mag.pow q) (visit (Annual.scale q)) ∧ Calendar.Stamp (dw * q) (mag.pow q) :=
  Calendar.stamp_scale.read_rpow Calendar.scale_read q

lemma bill_spin : Reads mag.spin (visit holeSpin) := by
  have e : Reads mag.s (visit photonWidth) :=
    (bill_pow sVal).1.congr (.of_forall (by
      intro
      exact Real.rpow_sub Calendar.visit_d_pos _ _))
  exact ((Reads.real _).mul e).div (.ofNat _) (by norm_num)

lemma wind_visit (l : Lane) :
    Reads (Fill.order world l) (visit (wind l)) ∧ Fill.order world l ≠ 0 := by
  cases l <;> simp only [Fill.order, wind, reduceCtorEq, ↓reduceIte]
  · exact ⟨Reads.one (A := K), one_ne_zero⟩
  · have e : Reads (mag.pow (hVal * (-3 / 2))) ((visit h) ^ (-3 / 2 : ℝ)) :=
      (bill_pow _).1.congr (.of_forall (by
        intro
        exact Real.rpow_mul Calendar.visit_d_pos.le _ _))
    have p := (bill_pow (hVal * (-3 / 2))).2.pos
    have b : Moderate (visit T.mz) := (e.add .one).moderate.of_bound
      (.of_le (.of_forall (Nat.cast_nonneg _))
        (.of_forall (Nat.ceil_lt_add_one (Real.rpow_nonneg
          (Real.rpow_nonneg Calendar.visit_d_pos.le hVal) (-3/2))).le))
    exact ⟨b.reads, (p.trans_le (e.le b.reads (.of_forall (Nat.le_ceil _)))).ne'⟩

end

section
attribute [local instance] Block.zoom
open Stage.Scenario Calendar
variable [Script] [Desk] [Desk.Compact] [Scenario]

lemma mag_base (l : ¬Desk.Late) : mag = Magnitude.base :=
  have e : mag.pow = Magnitude.base.pow :=
    funext fun q => (bill_pow q).1.eq (mon_reads q) (.of_forall (visit_early _ l))
  congrArg Magnitude.mk e

end

variable [Vista] [Fill.Flask] [Fill.Table]

/-- Block criteria for the venue and scenery. -/
class Solstice : Prop where
  clean : Ev Fill.Clean
  screws (i) : Ev (centered (Fill.Table.screw i))
  opening (l) : Opening l (wind l) (venue l) (Vista.venue l)
  bed (l) : Stays 0 (Fill.seed l) (Fill.bed l)
  off : Stays 0 (s 476) Vista.off
  gate (i) : Stays 0 (s 476) (Fill.gate i)

namespace Solstice

variable [Solstice]

def retained : Claim :=
  fun z =>
    Fill.Clean ∧
    (∀ i, centered (Fill.Table.screw i)) ∧
    (∀ l, Kept d (floor 0 (Fill.seed l)) (Fill.bed l) z) ∧
    Kept d (floor 0 (s 476)) Vista.off z ∧
    (∀ i, Kept d (floor 0 (s 476)) (Fill.gate i) z) ∧
    (∀ l, Kept d (floor 0 (1*wage l)) (Vista.venue l) z)

variable [Kerr.BLTheory] [ArcTheory] [AxK.Theory] [KerrK.Theory] [TransferTheory]

def record : Claim :=
  fun z => retained z ∧ (∀ l, Annual.Year Annual.scale holeSpin fixedCap l (wind l) (Vista.venue l)) ∧
    (∀ x y, |Vista.off x - Vista.off y| ≤ Annual.scale (-(s 477 : ℝ)) * ‖x-y‖)

lemma available : Can record := by
  unfold record retained
  refine Can.and (Can.and (.fixed clean) (Can.and (.all (fun i => .fixed (screws i)))
    (Can.and (.all (fun l => (bed l).keep)) (Can.and off.keep
      (Can.and (.all (fun i => (gate i).keep)) (.all ?_)))))) ?_
  · intro l
    exact Stays.keep ⟨(opening l).rate, (opening l).finish.mono (fun t => t.tail)⟩
  · refine Can.and (.all (fun l => .fixed ((opening l).year cap.choose_spec))) (.fixed ?_)
    filter_upwards [off.tail, all_orders off.tail off.rate 1 (p := -(s 477 : ℝ)) (by push_cast; price [])]
      with u h b x y
    have k (x) : ‖fderiv ℝ Vista.off x‖ ≤ Annual.scale (-(s 477 : ℝ)) := by
      simpa only [step_d, Annual.scale, norm_iteratedFDeriv_one] using b x
    exact (convex_univ).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => h.smooth.differentiable (by simp) _) (fun _ _ => k _) (Set.mem_univ y) (Set.mem_univ x)

def request := available.reserve
def test := check record

stage_reserve request
stage_ok test

theorem funded [Agenda] [request.Filed] [Play] [Grants] : request.Honored :=
  Grants.reserve request request.Filed.mem

theorem runMain [Agenda] [request.Filed] [Script] [Play] [MainEnv] [Grants] :
    test.Main :=
  ⟨available.good funded .main MainEnv.env⟩

theorem runDisk [Agenda] [request.Filed] [Script] [Play] [DiskEnv] [Grants] :
    test.Disk :=
  ⟨fun i => available.good funded (.disk i) (DiskEnv.env i)⟩

@[instance_reducible] def forecast : Outlook where
  C := fixedCap
  one_le := cap.choose_spec.one
  view l := (opening l).now cap.choose_spec (wind_now l).1 (wind_now l).2
  real l := ((opening l).year cap.choose_spec).mono fun h x hx =>
    (h.bound x hx).trans (Real.rpow_natCast _ _).le
  exclusion := exclusion off.rate (off.tail.mono (fun h => h.smooth)) (clean.mono (fun h => h.off))

theorem fill : Fill.Clear Fill.dawn 1 where
  clean := clean
  bed l := by rw [one_mul]; exact (bed l).rate
  gate i := by rw [one_mul]; exact (gate i).rate
  off := by rw [one_mul]; exact off.rate
  venue l := (forecast.view l).firm
  screw i := (read_center (screws i)).1
  mild i := (read_center (screws i)).2

variable [Script] [test.Read]

open Stage.Scenario
open Calendar (dw visit visit_early)

section
variable [z : Zoom] [Desk] [Desk.Compact] [Scenario]

omit [Solstice] [ArcTheory] [AxK.Theory] [KerrK.Theory] [TransferTheory] in
lemma booked : Ev (visit record Desk.here) :=
  point_good.mono (fun h => test.Read.get point h)

omit [ArcTheory] in
theorem see (l : Lane) :
    View mag dw fixedCap l (Fill.order world l)
      (Fill.readCloth (visit (Vista.venue l))) (visit (Vista.venue l)) := by
  have y := booked.mono (fun h => h.2.1 l)
  have e := booked.mono (fun h => h.1.2.2.2.2.2 l)
  have s : Stays 0 (1*wage l) (Vista.venue l) :=
    ⟨(opening l).rate, (opening l).finish.mono (fun t => t.tail)⟩
  have r := s.visit e
  rw [mul_zero, one_mul] at r
  have m : ModelsOn (Fill.readCloth (visit (Vista.venue l))) _ _ := r.tame.models_shadowZ
  apply view (fun q => (bill_pow q).2.pos) (fun q => (bill_pow q).1)
    bill_spin (wind_visit l).1 (wind_visit l).2 y m r
  by_cases b : Desk.Late
  · rw [Calendar.dw_late b] at r ⊢
    exact Clear.late bill_spin (y.mono (fun h => h.spin)) m r
  · obtain rfl : z = Block.zoom := Calendar.zoom b
    have h : @visit _ _ _ _ _ _ _ _ (Vista.venue l) = (Vista.venue l : Hy _) := by
      funext i; exact visit_early _ b
    rw [Calendar.dw_early b, mag_base b, h]
    exact (opening l).toClear

omit [ArcTheory] in
theorem scenery : Fill.Clear world dw where
  clean := booked.mono (fun h => h.1.1)
  bed l := by
    have t := (bed l).visit (booked.mono (fun h => h.1.2.2.1 l))
    rw [mul_zero] at t; exact t
  off := by
    have t := off.visit (booked.mono (fun h => h.1.2.2.2.1))
    rw [mul_zero] at t; exact t
  gate i := by
    have t := (gate i).visit (booked.mono (fun h => h.1.2.2.2.2.1 i))
    rw [mul_zero] at t; exact t
  venue l := (see l).firm
  screw i := (read_center (booked.mono (fun h => h.1.2.1 i))).1
  mild i := (read_center (booked.mono (fun h => h.1.2.1 i))).2

omit [Vista] [Fill.Table] [Fill.Flask] [Solstice] [Kerr.BLTheory] [ArcTheory] [AxK.Theory]
    [KerrK.Theory] [TransferTheory] [test.Read] in
lemma order : nowAxle = Fill.order world lane := by
  by_cases h : lane = .main
  · simp only [nowAxle, Fill.order, ite_eq_left h]
  · simp only [nowAxle, Fill.order, ite_eq_right h]
    rfl

end

section
attribute [local instance] forecast

theorem summer : Survey where
  view := by intros; rw [order]; exact see _
  exclusion := exclusion scenery.off
    (booked.mono (fun h => h.1.2.2.2.1.smooth)) (scenery.clean.mono (fun h =>
      @Fill.Clean.off _ _ _ _ _ _ _ world h))

theorem flip : Switch where
  lip x y :=
    have m := summer.exclusion.models
    ((m (Set.mem_univ x) (.rep x)).sub (m (Set.mem_univ y) (.rep y))).abs.le
      ((bill_pow _).1.mul (((Reads.rep x).sub (.rep y)).size))
      (booked.mono (fun h => h.2.2 _ _))

end

omit [ArcTheory] in
theorem again : Fill.Reused where
  holds h := by rw [← Calendar.dw_late h]; exact scenery

end Solstice
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Bridge.Solstice.runMain
  SmoothBranching.ADS.Ext.T.Bridge.Solstice.runDisk
  SmoothBranching.ADS.Ext.T.Bridge.Solstice.forecast
  SmoothBranching.ADS.Ext.T.Bridge.Solstice.summer
  SmoothBranching.ADS.Ext.T.Bridge.Solstice.again
  SmoothBranching.ADS.Ext.T.Bridge.Solstice.flip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
