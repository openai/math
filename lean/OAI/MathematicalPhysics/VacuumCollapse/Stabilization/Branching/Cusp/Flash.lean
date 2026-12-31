module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspConstruct
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp

open scoped Names

open_stabilization_methods

/-!
# One page

Variation of the single packet. In aligned variables the frame
identity differentiates into an exact polynomial vector field,
so all chart terms (apart from that hitting the cutoff) join
the word of the variation. This keeps variation of the center
Eulerian even when the reading tip is moving. See Hc4, V.F2.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped Extensions.Matrix SmoothBranching.Ultra.UPar

section
open SmoothBranching.Extensions
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg _root_.Set _root_.Filter Branching.WJ SmoothBranching.WJ SchwartzMap
open SmoothBranching.Ground (Span)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}

section

variable {a : ℕ}

private def unitX (x : V 3) : Mode a → V 3
  | .ang s => Taylor.mon s.val (sp x) • Pi.single 0 1
  | .scale => x 0 • Pi.single 0 1
  | .move i => Pi.single i.succ 1
  | .mat i j => x j.succ • Pi.single i.succ 1
  | .spin => 0

private lemma slot_unitX (i : Mode a) (x : V 3) :
    Slot.X (Pi.single i 1) x = unitX x i := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · cases i <;> simp [unitX, Slot.X_v, Slot.P, Slot.c, Taylor.unpack, Pi.single_apply]
  · rw [Slot.X, tx_succ, Slot.y]
    cases i <;> simp [unitX, Matrix.mulVec, dotProduct, Slot.A, Slot.B, Pi.single_apply]
    rename_i i l
    fin_cases l <;> simp [sp]

private lemma slot_X (s : Slot a) (x : V 3) :
    s.X x = ∑ i, s i • unitX x i := by
  let L := (Slot.lin_X (a := a) x).mk' _
  have e : s = ∑ i, s i • Pi.single i 1 := by ext; simp [Pi.single_apply]
  calc
    _ = L (∑ i, s i • Pi.single i 1) := congrArg L e
    _ = _ := by simp_rw [map_sum, map_smul, ← slot_unitX]; rfl

lemma opSlot_act {n : Type} [Fintype n] [DecidableEq n] (s : Slot a) (f : Profile n) (x) :
    (opSlot n s).act f x = fderiv ℝ f x (s.X x) := by
  rw [opSlot, WOp.act_sum, LinearMap.sum_apply, sum_apply, slot_X, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WOp.act_smul, LinearMap.smul_apply, WOp.act_letter, smul_apply, mul_smul, map_smul]
  congr 1
  cases i <;> simp only [opWeight, opMode, unitX, map_smul]
  · rw [add_comm, Mono.act_add_poly, Mono.act_D, Xp_apply, D1_apply, Taylor.mon, mul_smul]
    simp [Multi.eval, Fin.prod_univ_succ, Taylor.powMon_eq_prod, sp]
  · rw [add_comm, Mono.act_add_X, Mono.act_D, X1_apply, D1_apply, one_smul]
  · rw [Mono.act_D, D1_apply, one_smul]
  · rw [add_comm, Mono.act_add_X, Mono.act_D, X1_apply, D1_apply, one_smul]
  · simp
end

lemma vol_eq (r : Rates) (d) : r.vol d = Real.exp (d * r.κ * -r.m) :=
  (Real.exp_mul ..).symm

lemma vol_pos (r : Rates) (d) : 0 < r.vol d := by rw [vol_eq]; exact Real.exp_pos _

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ∞ω} {x : E} {r : E → Rates} {d : E → ℝ}

lemma cd_vol (hr : ContDiffAt ℝ k r x) (hd : ContDiffAt ℝ k d x) (hn : (r x).κ ≠ 0) :
    ContDiffAt ℝ k (fun y => (r y).vol (d y)) x := by
  simp_rw [vol_eq]
  exact ((hd.mul hr.fst).mul ((Rates.contDiffAt_m hn).comp _ hr).neg).exp

lemma cd_dil (hr : ContDiffAt ℝ k r x) (hd : ContDiffAt ℝ k d x) :
    ContDiffAt ℝ k (fun y => (r y).dil (d y)) x :=
  contDiffAt_pi.mpr fun i =>
    (hd.mul (contDiffAt_pi.mp (Rates.contDiff_speed.comp_contDiffAt _ hr) i)).exp

lemma cd_C {m n : Type} [Fintype m] [Fintype n] :
    ContDiff ℝ k (fun A : Matrix m n ℝ => WOp.C A) :=
  (WOp.singleL (m := m) (n := n) 0).contDiff

lemma cd_moveIn {n : Type} [Fintype n] {u : E → WOp n (Fin 2)} {D : ℕ}
    (hr : ContDiffAt ℝ k r x) (hd : ContDiffAt ℝ k d x)
    (hu : ContDiffAt ℝ k u x) (hD : ∀ᶠ z in 𝓝 x, (u z).depth ≤ D) :
    ContDiffAt ℝ k (fun z => (r z).moveIn (d z) (u z)) x := by
  simp_rw [Rates.moveIn_def]
  have ha := WOp.contDiffAt_scale (hd.smul (Rates.contDiff_speed.comp_contDiffAt _ hr)) hu hD
  have hb₀ := Rates.contDiff_rot.comp_contDiffAt _ (hr.prodMk hd.neg)
  have hb : ContDiffAt ℝ k (fun z => WOp.C ((r z).rot (-d z))) x :=
    cd_C.comp_contDiffAt _ hb₀
  exact WOp.contDiffAt_mul ha hb
    (show ∀ᶠ z in 𝓝 x, _ ≤ D by simpa using hD)
    (show ∀ᶠ z in 𝓝 x, _ ≤ 0 by simp)

lemma cd_hit {n : Type} [Fintype n] {u : E → WOp SymIx n} {D : ℕ}
    {y : E → V 3} {g : V 3 → ℝ} (f : Profile n)
    (hr : ContDiffAt ℝ k r x) (hd : ContDiffAt ℝ k d x)
    (hu : ContDiffAt ℝ k u x) (hy : ContDiffAt ℝ k y x) (hg : ContDiffAt ℝ k g (y x))
    (hn : (r x).κ ≠ 0) (hD : ∀ᶠ z in 𝓝 x, (u z).depth ≤ D) (hk : k ≤ ∞) :
    ContDiffAt ℝ k (fun z => hit (r z) (d z) g (u z) f (y z)) x :=
  ((hg.comp _ hy).mul (cd_vol hr hd hn)).smul
    (WOp.act_cd f hu ((cd_dil hr hd).mul hy) hD hk)

end

namespace Sample

def delay (o : ℝ) (z : Sample θ) := o - z.1 0
def xpos (z : Sample θ) := z.2.frame.inv (sp z.1)
def readout (o : ℝ) (z : Sample θ) := z.2.r.dil (delay o z) * xpos z

variable {z : Sample θ}

lemma cd_delay (o) : ContDiffAt ℝ ∞ (delay o) z :=
  contDiffAt_const.sub (contDiffAt_pi.mp contDiffAt_fst _)

lemma cd_xpos (hz : z.2.frame.OK) : ContDiffAt ℝ ∞ xpos z :=
  Slot.cd_inv contDiffAt_snd.snd.fst.fst contDiffAt_fst.sp hz

lemma cd_readout (o) (hz : z.2.frame.OK) : ContDiffAt ℝ ∞ (readout o) z :=
  (cd_dil contDiffAt_snd.fst (cd_delay o)).mul (cd_xpos hz)

end Sample

open Sample

lemma cd_flash [TransportAPI] (hθ : θ.Valid) (cut o) (p : Page)
    {z : Sample θ} (hw : z.2.Fine) :
    ContDiffAt ℝ ∞ (flash θ cut o p) z :=
  cd_hit _ contDiffAt_snd.fst (cd_delay o)
    (cd_moveIn contDiffAt_snd.fst (cd_delay o)
      ((View.cd_center (TransportAPI.smooth hθ hw).cd_J).comp _ contDiffAt_snd)
      (.of_forall fun _ => View.depth_center _))
    (cd_xpos hw.ok) (mask_cd cut).contDiffAt hw.bright.valid.κ_pos.ne'
    (.of_forall fun _ => by rw [Rates.depth_moveIn]; exact View.depth_center _) le_rfl

lemma vanish_flash (hθ : θ.Valid) (cut o) {p : Page}
    {z : Sample θ} (hw : z.2.frame.OK) (hz : readout o z ∉ tsupport p) :
    flash θ cut o p =ᶠ[𝓝 z] 0 := by
  filter_upwards [(cd_readout o hw).continuousAt.eventually ((isClosed_tsupport p).isOpen_compl.mem_nhds hz)]
    with y hy
  let W := y.2.r.moveIn (delay o y) y.2.center
  have hW : W.depth ≤ θ.L := by
    rw [Rates.depth_moveIn]
    exact (View.depth_center _).trans (width_le hθ)
  change _ • W.act (Dv θ.L p) (readout o y) = 0
  apply smul_eq_zero_of_right; apply image_eq_zero_of_notMem_tsupport
  exact fun h => hy (WOp.tsupport_act_Dv_subset hW p h)

lemma far_flash {cut : ℝ} (hc : 0 < cut) (o) (p : Page)
    {z : Sample θ} (hw : z.2.frame.OK) (hz : cut < ‖xpos z‖) :
    flash θ cut o p =ᶠ[𝓝 z] 0 := by
  filter_upwards [(cd_xpos hw).continuousAt.norm.eventually (lt_mem_nhds hz)] with y hy
  unfold xpos at hy
  rw [flash, View.strike, View.spot, hit, mask_zero hc (le_of_lt hy), zero_mul, zero_smul]
  rfl

namespace View

lemma spot_star {w : View θ} (ho : w.frame.OK) (hv : w.r.Valid θ.a)
    (d g) {W : Word} (hW : W.depth ≤ θ.L) (p : Page) (y) :
    w.spot d g W p (w.frame.X y) =
      g y • W.act (Dv θ.L (Cusp.star θ w.r d p)) y := by
  rw [spot, ho.inv_X, hit, Build.act_star _ hW, smul_apply, ← hv.vol, smul_smul]
  rfl

variable [TransportAPI] (hθ : θ.Valid) (cut o : ℝ) (p : Page)
  {w v : View θ} (hw : w.Fine) (t : ℝ) (y : V 3)
include hθ hw

private lemma both (hr : v.r = 0) :
    fderiv ℝ (flash θ cut o p) (tx t (w.frame.X y), w) (tx 0 (v.frame.X y), v) =
      mask cut y • (w.δcenter v).act (Dv θ.L (Cusp.star θ w.r (o - t) p)) y := by
  let u (s : ℝ) := w + s • v
  have h0 : u 0 = w := by simp [u]
  have hdr : HasDerivAt u v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add w
  let L : View θ →L[ℝ] Slot θ.a :=
    .comp (.fst ..) (.comp (.fst ..) (.snd ..))
  have hc := (TransportAPI.smooth hθ hw).cd_J
  have hd : HasDerivAt (center ∘ u) (w.δcenter v) 0 := by
    rw [← fd_center (hc.differentiableAt (by decide)), ← h0]
    exact ((cd_center (h0.symm ▸ hc)).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hdr
  let z s := (tx t ((u s).frame.X y), u s)
  have hz : HasDerivAt z (tx 0 (v.frame.X y), v) 0 :=
    ((hasDerivAt_const _ _).tx
      (lin_hasDerivAt (Slot.lin_X y) (L.hasFDerivAt.comp_hasDerivAt _ hdr))).prodMk hdr
  have e : (tx t (w.frame.X y), w) = z 0 := by simp [z, h0]
  rw [e]
  have hf := cd_flash hθ cut o p (z := z 0) (e ▸ hw)
  apply ((hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hz).unique
  apply ((WOp.act_deriv _ _ hd (.of_forall fun s => (u s).depth_center)).const_smul _).congr_of_eventuallyEq
  filter_upwards [hdr.continuousAt.eventually (h0.symm ▸ hw.eventually)] with s hs
  have hr' : (u s).r = w.r := by change w.r + s • v.r = _; simp [hr]
  simp only [Function.comp_apply, z, flash, sp_tx, strike]
  rw [spot_star hs.ok hs.bright.valid _ _ ((u s).depth_center.trans (width_le hθ)), hr']
  rfl

private lemma outer (Y) :
    let f := w.center.act (Dv θ.L (Cusp.star θ w.r (o - t) p))
    fderiv ℝ (flash θ cut o p) (tx t (w.frame.X y), w) (tx 0 (w.frame.DX y *ᵥ Y), 0) =
      mask cut y • fderiv ℝ f y Y + fderiv ℝ (mask cut) y Y • f y := by
  intro f
  let u (s : ℝ) := y + s • Y
  have h0 : u 0 = y := by simp [u]
  have hdr : HasDerivAt u Y 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const Y).const_add y
  let z s := (tx t (w.frame.X (u s)), w)
  have hz : HasDerivAt z (tx 0 (w.frame.DX y *ᵥ Y), 0) 0 := by
    rw [Slot.DX, jacmat_mulVec, ← h0]
    exact ((hasDerivAt_const _ _).tx
      ((w.frame.diff_X _).hasFDerivAt.comp_hasDerivAt _ hdr)).prodMk (hasDerivAt_const ..)
  have e : (tx t (w.frame.X y), w) = z 0 := by simp [z, h0]
  rw [e]
  have hf := cd_flash hθ cut o p (z := z 0) hw
  apply ((hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ hz).unique
  rw [← h0]
  apply HasDerivAt.congr_of_eventuallyEq
    ((((mask_cd cut).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt _ hdr).smul
      (f.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hdr))
  filter_upwards with s
  simp only [Function.comp_apply, z, flash, sp_tx, strike]
  exact spot_star hw.ok hw.bright.valid _ _ (w.depth_center.trans (width_le hθ)) _ _
end View

lemma width_plus_le (hθ : θ.Valid) : width θ + θ.a + 2 ≤ θ.L := by
  unfold width N
  upar at hθ.tower

lemma fd_flash [TransportAPI] (hθ : θ.Valid) (cut o : ℝ) (p : Page) (z : V 4)
    {w v : View θ} (hw : w.Fine) (hr : v.r = 0) :
    fderiv ℝ (flash θ cut o p) (z, w) (0, v) =
      w.spot (o - z 0) (mask cut) (w.dcenter v) p (sp z) +
      w.spot (o - z 0) (dmask cut (w.pre v)) w.center p (sp z) := by
  obtain ⟨t, y, rfl⟩ : ∃ t y, z = tx t (w.frame.X y) :=
    ⟨_, _, by rw [hw.ok.X_inv, tx_sp]⟩
  have ha : 1 ≤ θ.a := le_trans (by decide) hw.bright.valid.large
  have h := View.outer hθ cut o p hw t y ((w.pre v).X y)
  unfold View.pre at h
  rw [hw.ok.DX_mul_pre ha] at h
  have e : ((0 : V 4), v) = (tx 0 (v.frame.X y), v) - (tx 0 (v.frame.X y), 0) := by simp
  rw [e, map_sub, h, View.both hθ cut o p hw t y hr, sp_tx,
      View.spot_star hw.ok hw.bright.valid _ _ ((w.depth_dcenter v).trans (width_plus_le hθ)),
      View.spot_star hw.ok hw.bright.valid _ _ (w.depth_center.trans (width_le hθ)), tx_zero]
  have d : (opSlot SymIx (w.pre v)).depth + w.center.depth ≤ θ.L := by
    have := width_plus_le hθ
    exact (Nat.add_le_add (depth_opSlot ..) w.depth_center).trans (by omega)
  rw [View.dcenter, WOp.act_sub, LinearMap.sub_apply, WOp.act_mul ((mom_Dv ..).mono d), sub_apply,
    opSlot_act, dmask, neg_smul, smul_sub, sub_add_eq_sub_sub, ← sub_eq_add_neg]
  rfl

end

/-!
# Estimates with large dilations

In bounding jets of packets it helps to test on generalized
sequences. The large dilation exp(T) may be unlimited. Compute
estimates allowing losses polynomial or even subpower of the
dilation, so differentiating a rate-dependent exponential costs
nothing on the exponent. At the end convert to an arbitrarily
small loss.
-/

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ SchwartzMap
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}

namespace Build

open SmoothBranching.Ultra

variable {b : Budget}

lemma near_bound {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) : x ≲ 1 := by
  obtain ⟨C, -, g⟩ := h.bounded
  exact bound_one_iff.mpr ⟨_, g.mono fun h => h.le⟩

lemma near_unit {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) (ha : a ≠ 0) : 1 ≲ x := by
  have h0 : Ev (x ≠ 0) := h.ev (eventually_ne_nhds ha)
  calc
    1 ≲ x⁻¹ * x := .of_ev_eq (h0.mono fun h => (inv_mul_cancel₀ h).symm)
    _ ≲ 1 * x := (near_bound (h.inv ha)).mul .rfl
    _ ≲ x := .of_ev_eq (.of_forall (one_mul _))

lemma near_exp {x : Hy ℝ} {a : ℝ} (h : Near (𝓝 a) x) :
    Near (𝓝 (Real.exp a)) (Real.exp x) :=
  h.map_nhds Real.continuous_exp.continuousAt

section

variable {T x y : Hy ℝ} {a d : ℝ}

/-- Dilation time not unlimited negative. -/
def Late (T : Hy ℝ) := (∃ t, Near (𝓝 t) T) ∨ Near atTop T

lemma late (h : Ev (a ≤ T)) : Late T := by
  apply or_iff_not_imp_right.mpr
  intro h'
  rw [near_atTop] at h'
  obtain ⟨c, g⟩ := not_forall.mp h'
  have u : Ev (T ∈ Icc a c) := by
    filter_upwards [h, ev_not.mpr g] with i h g
    exact ⟨h, le_of_not_ge g⟩
  obtain ⟨t, -, ht⟩ := isCompact_Icc.exists_near u
  exact ⟨_, ht⟩

lemma Late.mul (h : Late T) (hx : Near (𝓝 a) x) (ha : 0 < a) : Late (T * x) := by
  rcases h with ⟨t, h⟩ | h
  · exact .inl ⟨_, h.mul hx⟩
  · exact .inr (h.tendsto.atTop_mul_pos ha hx)

lemma Late.compare (h : Late T) (hx : Near (𝓝 a) x) (hy : Near (𝓝 d) y) (he : Ev (x ≤ y)) :
    Real.exp (x * T) ≲ Real.exp (y * T) := by
  rcases h with ⟨t, h⟩ | h
  · exact (near_bound (near_exp (hx.mul h))).trans
      (near_unit (near_exp (hy.mul h)) (Real.exp_pos _).ne')
  · apply Bound.of_le (.of_forall (Real.exp_pos _).le)
    filter_upwards [he, near_atTop.mp h 0] with i he h
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right he h)

lemma Late.one (h : Late T) : 1 ≲ Real.exp T := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    h.compare (.const 0) (.const 1) (.of_forall zero_le_one)

/-- Time affordable. -/
structure Pass (b : Budget) (T : Hy ℝ) : Prop where
  late : Late T
  ok : T ≲[b] 1

lemma Pass.mul (h : Pass b T) (hx : Near (𝓝 a) x) (ha : 0 < a) : Pass b (T * x) :=
  ⟨h.late.mul hx ha, h.ok.mul_left (b.of_bound (near_bound hx))⟩

lemma Late.relax (h : Late T) (g : ∀ b, Pass b T → x ≲[b] y) {ε : ℝ} (he : 0 < ε) :
    x ≲ Real.exp (ε * T) * y := by
  rcases h with ⟨t, h⟩ | h
  · have hy := Budget.bound_base.mp (g _ ⟨.inl ⟨_, h⟩, Budget.base.of_bound (near_bound h)⟩)
    have one := near_unit (near_exp ((Near.const ε).mul h)) (Real.exp_pos _).ne'
    simpa only [one_mul] using one.mul hy
  · have ht : Huge 0 T := by
      intro z hz
      obtain ⟨a, hz⟩ := std_zero_iff.mp hz
      filter_upwards [hz, h.ev (eventually_gt_atTop a)] with i h g
      exact h.trans_lt g
    have ok := ht.exp.log_subpow
    simp only [Real.log_exp] at ok
    have A := ht.exp.bound_subpow_iff.mp (g _ ⟨.inr h, ok⟩) ε (.const _) (.of_forall he)
    apply Bound.of_abs_le
    filter_upwards [A] with i A
    rwa [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm ε, Real.exp_mul]

end

lemma le_smooth (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  simpa only [WithTop.coe_natCast] using WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)

private lemma all_real {f c : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : ∀ j y, |iteratedDeriv j f y| ≤ c y) (y : Hy ℝ) :
    AllJetAt b (c y) f y := by
  intro k
  apply JetAt.of_bound .rfl
  apply Ev.of_forall
  intro i
  exact ⟨(hf.of_le (le_smooth _)).contDiffAt,
    jnorm_le_iff.mpr fun j _ => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hc ..⟩

lemma all_sin (y : Hy ℝ) : AllJetAt b 1 Real.sin y :=
  all_real (c := fun _ => 1) Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one _

lemma all_cos (y : Hy ℝ) : AllJetAt b 1 Real.cos y :=
  all_real (c := fun _ => 1) Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one _

lemma all_exp (y : Hy ℝ) : AllJetAt b (Real.exp y) Real.exp y :=
  all_real Real.contDiff_exp (by simp [iteratedDeriv_eq_iterate]) _

lemma all_R (y : Hy ℝ) : AllJetAt b 1 Rotate.R y :=
  (((all_cos y).smul (.const (.const _))).add
    ((all_sin y).smul (.const (.const _)))).mono (.const _)

variable {E F G : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F]
 [NormedAddCommGroup G] [NormedSpace ℝ G]
 {x : Hy E}

lemma chain {f : Hy (E → F)} (hf : AllJetAt b 1 f x) {y} (hy : Near (𝓝 y) (f x))
    {g : F → G} (hg : ContDiffAt ℝ ∞ g y) :
    AllJetAt b 1 (fun z => g (f z)) x :=
  hf.comp_left (AllJetAt.of_near hg hy)

/-- Base data with delay. The loss budget is chosen so that
delay itself is affordable. -/
structure Scale (b : Budget) (θ : Turf) (r : Hy (E → Rates)) (d : Hy (E → ℝ))
    (x : Hy E) : Prop where
  late : Late (d x * (r x).κ)
  near : ∃ r0 : Rates, r0.Valid θ.a ∧ Near (𝓝 r0) (r x)
  rates : AllJetAt b 1 r x
  delay : AllJetAt b 1 d x

namespace Scale

variable {r : Hy (E → Rates)} {d : Hy (E → ℝ)}
variable (h : Scale b θ r d x)
include h

lemma valid : Ev ((r x).Valid θ.a) := by
  obtain ⟨_, hv, hr⟩ := h.near
  exact hr.ev hv.eventually

lemma vol : AllJetAt b ((r x).vol (d x)) (fun z => (r z).vol (d z)) x := by
  obtain ⟨r0, hv, hr⟩ := h.near
  have hm := chain h.rates hr (Rates.contDiffAt_m hv.κ_pos.ne')
  simp_rw [vol_eq]
  exact (((h.delay.mul h.rates.fst).mul hm.neg).mono (.const _)).comp_left (all_exp _)

lemma weight : AllJetAt b 1 (fun z => (r z).weight) x := by
  obtain ⟨r0, hv, hr⟩ := h.near
  exact chain h.rates hr (Rates.contDiffAt_weight hv.κ_pos.ne')

lemma near_weight : ∃ v, Near (𝓝 v) (r x).weight := by
  obtain ⟨r0, hv, hr⟩ := h.near
  exact ⟨_, hr.map_nhds (Rates.contDiffAt_weight (k := ∞) hv.κ_pos.ne').continuousAt⟩

lemma speed : AllJetAt b 1 (fun z => (r z).speed) x := by
  obtain ⟨_, _, hr⟩ := h.near
  exact chain h.rates hr Rates.contDiff_speed.contDiffAt

lemma rot : AllJetAt b 1 (fun z => (r z).rot (-d z)) x :=
  (((AllJetAt.const (hc := .const _) |>.mul h.rates.snd.snd).mul h.delay.neg).mono (.const _)).comp_left
    (all_R _)

lemma dil : AllJetAt b (Real.exp (d x * (r x).κ)) (fun z => (r z).dil (d z)) x := by
  apply AllJetAt.pi
  intro i
  apply (((h.delay.mul (h.speed.apply i)).mono (.const _)).comp_left (all_exp _)).mono
  obtain ⟨_, hw⟩ := h.near_weight
  have c := h.late.compare (near_pi.mp hw i) (.const 1)
    (h.valid.mono fun hv => hv.weight_le_one i)
  simp only [one_mul] at c
  refine .trans (.of_ev_eq ?_) (b.of_bound c)
  filter_upwards [h.valid] with _ hv
  rw [← hv.κ_mul_weight i, mul_comm ((r x).weight i), mul_assoc]

lemma dil_neg :
    AllJetAt b (Real.exp (-(0.999 * θ.α) * (d x * (r x).κ))) (fun z => (r z).dil (-d z)) x := by
  apply AllJetAt.pi
  intro i
  apply (((h.delay.neg.mul (h.speed.apply i)).mono (.const _)).comp_left (all_exp _)).mono
  obtain ⟨_, hw⟩ := h.near_weight
  have c := h.late.compare (near_pi.mp hw i).neg (.const (-(0.999 * θ.α)))
    (h.valid.mono fun hv => neg_le_neg (((hv.α_lower' _).le).trans (hv.weight_min i)))
  refine .trans (.of_ev_eq ?_) (b.of_bound c)
  filter_upwards [h.valid] with _ hv
  rw [← hv.κ_mul_weight i, neg_mul, neg_mul, mul_comm ((r x).weight i), mul_assoc]

lemma factor {m : Mono} {g : ℝ} (he : Ev (g ≤ m.gain (r x).weight)) :
    AllJetAt b (Real.exp (-g * (d x * (r x).κ))) (fun z => (r z).moveFactor (d z) m) x := by
  have hd := ((h.delay.smul h.speed).mono (.const _)).map m.gainL
  apply (hd.neg.comp_left (all_exp _)).mono
  obtain ⟨_, hw⟩ := h.near_weight
  have c := h.late.compare (hw.map_nhds m.gainL.continuous.continuousAt).neg (.const (-g))
    (he.mono fun e => neg_le_neg e)
  refine .trans (.of_ev_eq ?_) (b.of_bound c)
  filter_upwards [h.valid] with _ hv
  change (r x).moveFactor (d x) m = _
  rw [hv.moveFactor_eq, Mono.gainL_apply, neg_mul, neg_mul, mul_comm]

variable {m n : Type} [Fintype m] [Fintype n] {N : ℕ} {g : ℝ}

lemma scale {w : Hy (E → WOp m n)} (hw : AllJetAt b 1 w x)
    (hdepth : Ev (∀ᶠ z in 𝓝 x, (w z).depth ≤ N))
    (hon : Ev (∀ᶠ z in 𝓝 x, (w z).On fun a => g ≤ a.gain (r x).weight)) :
    AllJetAt b (Real.exp (-g * (d x * (r x).κ))) (fun z => (w z).scale (d z • (r z).speed)) x := by
  let A : Hy ℝ := Real.exp (-g * (d x * (r x).κ))
  let u : Hy (E → WOp m n) := fun z => (w z).scale (d z • (r z).speed)
  have c (a : Mono) : AllJetAt b A (fun z => (u z).coeff a) x := by
    simp only [u, WOp.coeff_scale]
    by_cases he : Ev (g ≤ a.gain (r x).weight)
    · exact ((h.factor he).smul (hw.map (WOp.coeffL a))).mono (.mul_right .rfl .rfl)
    · apply AllJetAt.zero.congr
      filter_upwards [hon, ev_not.mpr he] with _ hs he
      filter_upwards [hs] with y hy
      rw [hy.eq_zero he, smul_zero]
  let f : Hy (Mono → E → WOp m n) := fun a z => WOp.single a ((u z).coeff a)
  apply (AllJetAt.sum (f := f) (s := Mono.box N) fun a _ => (c a).map (WOp.singleL a)).congr
  filter_upwards [hdepth] with _ hd
  filter_upwards [hd] with z hz
  exact (WOp.sum_box (by rw [WOp.depth_scale]; exact hz)).symm

lemma moveIn {w : Hy (E → WOp m (Fin 2))} (hw : AllJetAt b 1 w x)
    (hdepth : Ev (∀ᶠ z in 𝓝 x, (w z).depth ≤ N))
    (hon : Ev (∀ᶠ z in 𝓝 x, (w z).On fun a => g ≤ a.gain (r x).weight)) :
    AllJetAt b (Real.exp (-g * (d x * (r x).κ))) (fun z => (r z).moveIn (d z) (w z)) x := by
  have hC : AllJetAt b 1 (fun z => WOp.C ((r z).rot (-d z))) x :=
    h.rot.map (WOp.singleL 0)
  have c := (h.scale hw hdepth hon).bilinear (WOp.boxMul N 0) hC
  apply (c.mono (.mul_right .rfl .rfl)).congr
  filter_upwards [hdepth] with _ hd
  filter_upwards [hd] with z hz
  rw [Rates.moveIn_def, WOp.boxMul_eq (by simpa using hz) (by simp)]

end Scale

section

variable {k : ℕ} {A B : Hy ℝ}

lemma comp_cost {f : Hy (E → F)} {g : Hy (F → G)}
    (hf : JetAt b k B f x) (hg : JetAt b k A g (f x)) (hB : 1 ≲[b] B) :
    JetAt b k (A * B ^ k) (fun y => g (f y)) x := by
  apply JetAt.of_bound
    (((Budget.Bound.const (k.factorial : ℝ)).mul_left hg.bound).mul ((hB.max hf.bound).pow k))
  filter_upwards [hf.cd, hg.cd] with _ hf hg
  exact ⟨hg.comp _ hf, jnorm_comp hg hf⟩

lemma profile_cost (q : ℕ) {f : Hy 𝓢(E, F)} (hf : size (k + q) f ≲[b] A) :
    JetAt b k (A * ((1 + ‖x‖) ^ q)⁻¹) f x := by
  apply JetAt.of_bound (((Budget.Bound.const (2 ^ (k + q))).mul_left hf).mul .rfl)
  apply Ev.of_forall
  intro i
  exact ⟨(f.smooth k).contDiffAt, jnorm_le_iff.mpr fun j hj => by
    rw [← div_eq_mul_inv, le_div_iff₀' (by positivity)]
    exact one_add_le_size (by omega) (by omega) ..⟩

variable {m n : Type} [Fintype m] [Fintype n]
    {w : Hy (E → WOp m n)} {y : Hy (E → V 3)}
    {N : ℕ} {C : Hy ℝ} {f : Hy (Profile n)}

lemma act_cost (q : ℕ) (hw : JetAt b k A w x) (hy : JetAt b k B y x)
    (hB : 1 ≲[b] B)
    (hd : Ev (∀ᶠ z in 𝓝 x, (w z).depth ≤ N))
    (hm : Ev (Mom N f))
    (hf : size (k + q + 2 * N) f ≲[b] C) :
    JetAt b k (A * ((C * ((1 + ‖y x‖) ^ q)⁻¹) * B ^ k)) (fun z => (w z).act f (y z)) x := by
  let M := WOp.box m n N
  have cost (U : M) : size (k + q) (U.val.act f) ≲[b] C := by
    obtain ⟨D, _, h⟩ := WOp.size_act m n (k + q) N
    have du := WOp.mem_box.mp U.property
    exact .trans (.of_le (.of_forall (size_nonneg ..)) (hm.mono fun e => h _ _ du (e.mono du)))
      (.mul_left (.const _) hf)
  let p := Module.finBasis ℝ M
  let L i := (p.coord i).toContinuousLinearMap.comp (WOp.boxProj N)
  have term i := (hw.map (L i)).smul (comp_cost hy (profile_cost q (cost (p i))) hB) (.const _)
  apply (JetAt.sum
    (f := fun i z => L i (w z) • (p i).val.act f (y z))
    (s := Finset.univ) fun i _ => term i).congr
  filter_upwards [hd] with _ hd
  filter_upwards [hd] with z hz
  conv_lhs =>
    rw [← WOp.boxProj_eq hz, ← p.sum_repr (WOp.boxProj N (w z))]
  rw [Submodule.coe_sum, WOp.act_sum, LinearMap.sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower, WOp.act_smul]
  rfl

end

end Build
end

/-!
# Bounds on a single page

Uniform ambient and leading estimates. Longitudinal tails
are dealt with by weights on the Schwartz estimate. The
variation of the phase can thus be bounded at once, just
paying an arbitrarily small loss on the dilation for powers
of the delay. The angular hole gives an exact cutoff to the
past.
-/

open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ SchwartzMap
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}

namespace Bright

variable {r : Rates}

lemma κ_bounds_inv (h : Bright θ r) : θ.S - 0.71 < r.κ⁻¹ ∧ r.κ⁻¹ < θ.S - 0.69 := by
  have := abs_lt.mp h.near
  unfold Turf.Splan Rates.s at *
  constructor <;> linarith

lemma m_bounds (h : Bright θ r) : θ.S - 1 < r.m ∧ r.m < θ.S := by
  have := h.κ_bounds_inv
  unfold Rates.m Rates.mean Rates.s
  constructor <;> linarith [h.valid.α_small 0, h.valid.α_small 1, h.valid.α_pos 0, h.valid.α_pos 1]

lemma κ_lower (h : Bright θ r) : 1 ≤ θ.S * r.κ := by
  rw [← div_le_iff₀ h.valid.κ_pos, one_div]
  linarith [h.κ_bounds_inv.2]

lemma weight_lower (h : Bright θ r) (j) : 0.999 * θ.α ≤ r.weight j :=
  (h.valid.α_lower' _).le.trans (h.valid.weight_min j)

lemma slow {d : ℝ} (h : Bright θ r) (hd : d ≤ 0) :
    ‖r.dil d‖ ≤ Real.exp (0.999 * θ.α * (d * r.κ)) := by
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro j
  rw [Real.norm_of_nonneg (r.dil_pos ..).le, Rates.dil, Real.exp_le_exp,
      ← h.valid.κ_mul_weight j, ← mul_assoc, mul_comm (d * r.κ)]
  exact mul_le_mul_of_nonpos_right (h.weight_lower j)
    (mul_nonpos_of_nonpos_of_nonneg hd h.valid.κ_pos.le)

end Bright

open Sample

variable {cut R : ℝ}

lemma early_flash (hθ : θ.Valid) (hc : 0 < cut) (hR : 0 < R) :
    ∃ A : ℝ, ∀ p, Page.In R p → ∀ o (z : Sample θ), delay o z < A → z.2.Fine →
      flash θ cut o p =ᶠ[𝓝 z] 0 := by
  have ha : 0 < 0.999 * θ.α := mul_pos (by norm_num) (common_pos _)
  let e := min 0 (Real.log (R⁻¹ / cut) / (0.999 * θ.α))
  have hs : e ≤ 0 := min_le_left ..
  refine ⟨e * θ.S, fun p hp o z hd hw => ?_⟩
  by_cases hx : cut < ‖xpos z‖
  · exact far_flash hc _ _ hw.ok hx
  apply vanish_flash hθ _ _ hw.ok
  intro hg
  have hd' : delay o z ≤ 0 := hd.le.trans (mul_nonpos_of_nonpos_of_nonneg hs (Nat.cast_nonneg _))
  have ht : delay o z * z.2.r.κ < e := calc
    _ < e * θ.S * z.2.r.κ := by gcongr; exact hw.bright.valid.κ_pos
    _ ≤ e := by rw [mul_assoc]; simpa using mul_le_mul_of_nonpos_left hw.bright.κ_lower hs
  refine lt_irrefl (R⁻¹) (lt_of_le_of_lt (b := Real.exp (0.999 * θ.α * (delay o z * z.2.r.κ)) * cut) ?_ ?_)
  · exact (((hp.tsupp hg).1.trans (norm_sp_le _)).trans (norm_mul_le ..)).trans
      (mul_le_mul (hw.bright.slow hd') (le_of_not_gt hx) (norm_nonneg _) (Real.exp_pos _).le)
  · rw [← lt_div_iff₀ hc, ← Real.lt_log_iff_exp_lt (by positivity), ← lt_div_iff₀' ha]
    exact ht.trans_le (min_le_right ..)

namespace Build

open SmoothBranching.Ultra
variable [TransportAPI] {b : Budget}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Hy E} {w : Hy (E → View θ)} {w0 : View θ} {d : Hy (E → ℝ)}
    (hθ : θ.Valid) (hn : Near (𝓝 w0) (w x)) (hf : w0.Fine)
    (hw : AllJetAt b 1 w x)
    (hs : Scale b θ (fun z => (w z).r) d x)
include hθ hn hf hw hs

lemma center_cost : AllJetAt b 1 (fun z => (w z).r.moveIn (d z) (w z).center) x := by
  have h := chain hw hn (View.cd_center (TransportAPI.smooth hθ hf).cd_J)
  simpa only [neg_zero, zero_mul, Real.exp_zero] using hs.moveIn (g := 0) h
    (.of_forall (Eventually.of_forall (fun _ => View.depth_center _))) (by
      filter_upwards [hs.valid] with _ hv
      apply Eventually.of_forall
      intro z
      exact (WOp.on_single (by simp)).add
        ((WaveSlots.gain_amend _).mono fun _ h =>
          le_trans (by unfold Turf.α; positivity) (h _ hv).1))

omit [TransportAPI] hθ hn hf in
lemma amend_cost :
    AllJetAt b (Real.exp (-(0.47 * θ.α) * (d x * (w x).r.κ)))
      (fun z => (w z).r.moveIn (d z) (w z).q.wave.amend) x :=
  hs.moveIn
    (by simp_rw [← View.amendL_apply]; exact hw.map View.amendL)
    (.of_forall (Eventually.of_forall (fun _ => WaveSlots.depth_amend _))) (by
      filter_upwards [hs.valid] with _ hv
      exact Eventually.of_forall fun _ =>
        (WaveSlots.gain_amend _).mono fun _ h => (h _ hv).1)

end

section

omit [TransportAPI]

lemma jet_affine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {x : Hy E} {c : Hy F} (h : ‖c + L x‖ ≲[b] 1) :
    AllJetAt b 1 (fun z => c + L z) x := by
  let y : Hy E := x + -x
  have hy : Ev (y = 0) := .of_forall (add_neg_cancel _)
  have hj : AllJetAt b 1 (fun z => z) y :=
    .id ((.of_ev_eq (hy.mono (by simp +contextual)) : ‖y‖ ≲[b] 0).trans .zero)
  have g : AllJetAt b 1 (fun z => -x + z) x :=
    .comp_add_left (-x) (hf := hj.congr_point (.of_forall (add_comm ..)))
  apply ((AllJetAt.const h).add (g.map L)).congr
  exact .of_forall (.of_forall fun z => by simp)

lemma jet_delay {z : Hy (Sample θ)} {o : Hy ℝ} (h : delay o z ≲[b] 1) :
    AllJetAt b 1 (delay o) z :=
by
  let L : Sample θ →L[ℝ] ℝ := -((ContinuousLinearMap.proj 0).comp (.fst ..))
  exact jet_affine L (c := o) (x := z) h.abs

lemma near_spatial {z : Hy (Sample θ)} {w y}
    (hw : w.frame.OK) (hn : Near (𝓝 w) z.2) (hy : Near (𝓝 y) (xpos z)) :
    Near (𝓝 (w.frame.X y)) (sp z.1) := by
  have hd : ContDiffAt ℝ ∞ (fun p : View θ × V 3 => p.1.frame.X p.2) (w, y) :=
    Slot.cd_X contDiffAt_fst.snd.fst.fst contDiffAt_snd
  exact ((hn.prodMk hy).map_nhds hd.continuousAt).congr
    ((hn.snd.fst.fst.ev hw.eventually).mono fun h => h.X_inv _)

lemma jet_xpos {z : Hy (Sample θ)} {w y}
    (hw : w.frame.OK) (hn : Near (𝓝 w) z.2) (hy : Near (𝓝 y) (xpos z)) :
    AllJetAt b 1 xpos z := by
  let L : Sample θ →L[ℝ] View θ × V 3 :=
    (.prod (.snd ..) ((spCLM 3).comp (.fst ..)))
  have hd : ContDiffAt ℝ ∞ (fun p : View θ × V 3 => p.1.frame.inv p.2) (w, w.frame.X y) :=
    Slot.cd_inv contDiffAt_fst.snd.fst.fst contDiffAt_snd hw
  have ha : Near (𝓝 (w, w.frame.X y)) (L z) := hn.prodMk (near_spatial hw hn hy)
  exact chain (.of_clm (.const _) (b.of_bound (near_bound ha.norm))) ha hd
end

variable {w : View θ} {k q n : ℕ} {z : Hy (Sample θ)} {o : Hy ℝ} {p : Hy Page}

/-- Cost with arbitrary tail weight. -/
private lemma flash_pass (hθ : θ.Valid) (hf : w.Fine) (hn : Near (𝓝 w) z.2)
    {y} (hy : Near (𝓝 y) (xpos z))
    (ht : Pass b (delay o z * z.2.r.κ))
    (hk : k + q + 2 * width θ + θ.L ≤ n) :
    ‖xpos z‖ ^ q * jnorm k (flash θ cut o p) z ≲[b]
      Real.exp ((k - z.2.r.m - q * (0.999 * θ.α)) * (delay o z * z.2.r.κ)) * size n p := by
  have hj : AllJetAt b 1 Prod.snd z :=
    AllJetAt.of_clm (x := z) (L := (ContinuousLinearMap.snd ℝ (V 4) (View θ))) (.const _) (b.of_bound (near_bound hn.norm))
  have hd : delay o z ≲[b] 1 := by
    have hr : Near (𝓝 w.r.κ) z.2.r.κ := hn.fst.fst
    have pos := hf.bright.valid.κ_pos
    refine .trans (.of_ev_eq ?_) (ht.ok.mul_left (b.of_bound (near_bound (hr.inv pos.ne'))))
    exact (hr.ev_pos pos).mono fun e => (mul_inv_cancel_right₀ e.ne' _).symm
  have hs : Scale b θ (fun a => a.2.r) (delay o) z :=
    ⟨ht.late, ⟨_, hf.bright.valid, hn.fst⟩, hj.fst, jet_delay hd⟩
  have hx := jet_xpos (b := b) hf.ok hn hy
  let D : Hy ℝ := Real.exp (delay o z * z.2.r.κ)
  let V : Hy ℝ := z.2.r.vol (delay o z)
  let Y : Hy (SmoothBranching.V 3) := readout o z
  have hyc : AllJetAt b D (readout o) z := (hs.dil.mul hx).mono (.mul_right .rfl .rfl)
  have hw := center_cost hθ hn hf hj hs
  have he := act_cost (N := width θ) (C := size n p) (f := Dv θ.L p) q
    (hw k) (hyc k) (b.of_bound ht.late.one)
    (.of_forall (Eventually.of_forall fun e => by rw [Rates.depth_moveIn]; exact e.2.depth_center))
    (.of_forall ((mom_Dv ..).mono (width_le hθ)))
    (.of_le (.of_forall (size_nonneg ..))
      (.of_forall ((size_Dv ..).trans (size_mono hk p))))
  have hg := (((chain hx hy (mask_cd cut).contDiffAt).mul hs.vol) k).smul he (.const _)
  have hf : jnorm k (flash θ cut o p) z ≲[b]
      V * (size n p * ((1 + ‖Y‖) ^ q)⁻¹ * D ^ k) :=
    hg.bound.trans (.of_ev_eq (.of_forall (by simp [V, Y])))
  have hxy : ‖xpos z‖ ≲[b] Real.exp (-(0.999 * θ.α) * (delay o z * z.2.r.κ)) * (1 + ‖Y‖) := by
    apply Budget.Bound.trans _ (hs.dil_neg.val.mul .rfl)
    apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
    apply Ev.of_forall
    intro i
    have e : z.2.r.dil (-delay o z) * Y = xpos z := by
      unfold Y readout
      rw [← mul_assoc, ← Rates.dil_add, neg_add_cancel, Rates.dil_zero, one_mul]
    rw [← e]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  apply ((hxy.pow q).mul hf).trans
  apply Budget.Bound.of_ev_eq
  apply Ev.of_forall
  intro i
  have e : Real.exp ((k - z.2.r.m - q * (0.999 * θ.α)) * (delay o z * z.2.r.κ)) =
      Real.exp (-(0.999 * θ.α) * (delay o z * z.2.r.κ)) ^ q * V * D ^ k := by
    rw [← Real.exp_nat_mul]
    unfold V D
    rw [vol_eq, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e, mul_pow]
  field_simp

private lemma flash_hy (hθ : θ.Valid) (hf : w.Fine) (hn : Near (𝓝 w) z.2)
    (hc : 0 < cut) (hR : 0 < R) (hp : Ev (Page.In R p))
    (hk : k + q + 2 * width θ + θ.L ≤ n) :
    ‖xpos z‖ ^ q * jnorm k (flash θ cut o p) z ≲
      Real.exp ((k + 0.01 - z.2.r.m - q * (0.999 * θ.α)) * (delay o z * z.2.r.κ)) * size n p := by
  by_cases hh : Ev (flash θ cut o p =ᶠ[𝓝 z] 0)
  · apply Bound.trans _ .zero
    apply Bound.of_ev_eq
    filter_upwards [hh] with _ hh
    rw [jnorm_congr hh]
    exact mul_eq_zero_of_right _ (le_antisymm (jnorm_le_iff.mpr fun _ _ => by simp) (jnorm_nonneg ..))
  have hw := hn.ev hf.eventually
  have hx : Ev (‖xpos z‖ ≤ cut) := by
    filter_upwards [ev_not.mpr hh, hw] with _ hh hw
    exact le_of_not_gt (fun e => hh (far_flash hc _ _ hw.ok e))
  obtain ⟨y, hy⟩ := exists_near_of_norm_le hx
  obtain ⟨a, ha⟩ := early_flash hθ hc hR
  have hd : Ev (a ≤ delay o z) := by
    filter_upwards [ev_not.mpr hh, hw, hp] with _ hh hw hp
    exact le_of_not_gt (fun e => hh (ha _ hp _ _ e hw))
  have ht : Late (delay o z * z.2.r.κ) := (late hd).mul hn.fst.fst hf.bright.valid.κ_pos
  apply (ht.relax (fun _ h => flash_pass hθ hf hn hy h hk) (ε := 0.01) (by norm_num)).trans
  apply Bound.of_ev_eq
  apply Ev.of_forall
  intro i
  rw [← mul_assoc, ← Real.exp_add]
  apply congrArg (fun t => Real.exp t * size n p)
  ring

omit [TransportAPI] in
lemma uniform {α : Type} (s : α → Prop) (f g : α → ℝ) (hg : ∀ x, s x → 0 ≤ g x)
    (h : ∀ x : Hy α, Ev (s x) → f x ≲ g x) :
    ∃ C, 0 ≤ C ∧ ∀ x, s x → f x ≤ C * g x := by
  obtain ⟨C, hC, h⟩ := uniformizeBound s f g h
  exact ⟨_, hC.le, fun x hx => (le_abs_self _).trans (by
    simpa only [abs_of_nonneg (hg x hx)] using ev_const.mp h x hx)⟩

omit [TransportAPI] in
lemma finite_ev {α : Type} {s : Set α} (hs : s.Finite) {x : Hy α} (hx : Ev (x ∈ s)) :
    ∃ a ∈ s, Ev (x = a) := by
  by_contra! h
  have hg : Ev (∀ a ∈ s, x ≠ a) := by
    exact (eventually_all_finite hs).mpr (fun a ha => ev_not.mpr (h a ha))
  obtain ⟨_, u, h⟩ := (hx.and hg).exists_point
  exact h _ u rfl

lemma weighted_flash (hθ : θ.Valid) (hc : 0 < cut) (hR : 0 < R)
    {H : Set (View θ)} (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine)
    (hk : k + q + 2 * width θ + θ.L ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ (z : Sample θ), z.2 ∈ H → ∀ o p, Page.In R p → ∀ j ≤ k,
      ‖xpos z‖ ^ q * jnorm j (flash θ cut o p) z ≤
        C * (Real.exp ((j + 0.01 - z.2.r.m - q * (0.999 * θ.α)) * (delay o z * z.2.r.κ)) * size n p) := by
  let s : Sample θ × ℝ × Page × ℕ → Prop :=
    fun (z, _, p, j) => z.2 ∈ H ∧ Page.In R p ∧ j ≤ k
  obtain ⟨C, c, h⟩ := uniform s
    (fun (z, o, p, j) => ‖xpos z‖ ^ q * jnorm j (flash θ cut o p) z)
    (fun (z, o, p, j) => Real.exp ((j + 0.01 - z.2.r.m - q * (0.999 * θ.α)) * (delay o z * z.2.r.κ)) * size n p)
    (by rintro ⟨_, _, _, _⟩ _; exact mul_nonneg (Real.exp_pos _).le (size_nonneg ..))
    (by
      intro u hu
      have h : Ev (u.1.2 ∈ H ∧ Page.In R u.2.2.1 ∧ u.2.2.2 ≤ k) := hu
      obtain ⟨w, hw, hn⟩ := hK.exists_near h.left
      obtain ⟨j, hj, he⟩ := finite_ev (finite_Iic k) h.right.right
      change j ≤ k at hj
      apply (flash_hy (o := u.2.1) (z := u.1) hθ (hf w hw) hn hc hR h.right.left
        (show j + q + 2 * width θ + θ.L ≤ n by omega)).congr
      all_goals
        filter_upwards [he] with _ he
        rw [← he])
  exact ⟨_, c, fun z hz o p hp j hj => h (z, o, p, j) ⟨hz, hp, hj⟩⟩

abbrev Ray (θ : Turf) := ℝ × V 3 × View θ

namespace Ray

def tip (z : Ray θ) := z.2.2.r.dil (-z.1) * z.2.1

def CW (z : Ray θ) := z.2.2.r.moveIn z.1 z.2.2.center

def AW (z : Ray θ) := z.2.2.r.moveIn z.1 z.2.2.q.wave.amend

def EW (cut : ℝ) (z : Ray θ) := (mask cut (tip z) - 1) • CW z + AW z

section
omit [TransportAPI]

lemma EW_depth (cut) (z : Ray θ) : (EW cut z).depth ≤ width θ := by
  apply WOp.depth_add_le
  · refine (WOp.depth_smul ..).trans ?_
    rw [CW, Rates.depth_moveIn]
    exact View.depth_center _
  · rw [AW, Rates.depth_moveIn]
    exact WaveSlots.depth_amend _

lemma EW_eq (cut) (z : Ray θ) :
    EW cut z = mask cut (tip z) • CW z - WOp.C (z.2.2.J * z.2.2.r.rot (-z.1)) := by
  rw [EW, sub_smul, one_smul, sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
  congr 1
  rw [CW, AW, ← map_sub, View.center, add_sub_cancel_right, Rates.moveIn_def, WOp.scale_C, WOp.C_mul]

lemma lead_eq (cut p) (z : Ray θ) (ho : z.2.2.frame.OK) :
    View.leadError cut p z = (EW cut z).act (Dv θ.L p) z.2.1 := by
  rw [EW_eq, WOp.act_sub, WOp.act_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      sub_apply, smul_apply, WOp.act_C, Weyl.mat_apply]
  simp only [View.leadError, View.strike, View.spot, hit, ho.inv_X]
  rw [← mul_assoc, ← Rates.dil_add, add_neg_cancel, Rates.dil_zero, one_mul, smul_smul,
    mul_left_comm, inv_mul_cancel₀ (vol_pos ..).ne', mul_one]
  rfl

lemma lead_event (cut p) {z : Ray θ} (ho : z.2.2.frame.OK) :
    View.leadError cut p =ᶠ[𝓝 z] fun y => (EW cut y).act (Dv θ.L p) y.2.1 :=
  ((continuousAt_snd.snd.snd.fst.fst).eventually ho.eventually).mono fun _ => lead_eq cut p _

lemma cd_tip (z : Ray θ) : ContDiffAt ℝ ∞ tip z :=
  (cd_dil contDiffAt_snd.snd.fst contDiffAt_fst.neg).mul contDiffAt_snd.fst

end

lemma cd_EW (hθ : θ.Valid) (cut) {z : Ray θ} (hf : z.2.2.Fine) :
    ContDiffAt ℝ ∞ (EW cut) z := by
  apply ContDiffAt.add
  · apply ContDiffAt.smul ((((mask_cd cut).contDiffAt.comp _ (cd_tip z)).sub contDiffAt_const))
    exact cd_moveIn contDiffAt_snd.snd.fst contDiffAt_fst
      ((View.cd_center (TransportAPI.smooth hθ hf).cd_J).comp (f := fun z => z.2.2) z contDiffAt_snd.snd)
      (.of_forall fun _ => View.depth_center _)
  · exact cd_moveIn contDiffAt_snd.snd.fst contDiffAt_fst
      (by simp_rw [← View.amendL_apply]; exact View.amendL.contDiff.comp_contDiffAt _ contDiffAt_snd.snd)
      (.of_forall fun _ => WaveSlots.depth_amend _)

lemma cd_lead (hθ : θ.Valid) (cut p) {z : Ray θ} (hf : z.2.2.Fine) :
    ContDiffAt ℝ ∞ (View.leadError cut p) z :=
  (WOp.act_cd _ (cd_EW hθ cut hf) contDiffAt_snd.fst
    (.of_forall (EW_depth cut)) le_rfl).congr_of_eventuallyEq (lead_event _ _ hf.ok)

variable {u : Hy (Ray θ)}

section
omit [TransportAPI]

lemma near_dil_zero {r : Hy Rates} {r0 : Rates} (hv : r0.Valid θ.a) (hr : Near (𝓝 r0) r)
    {d : Hy ℝ} (hd : Near atTop d) :
    Near (𝓝 0) (r.dil (-d)) := by
  have hs := near_pi.mp (hr.map_nhds (Rates.contDiff_speed (k := 1)).continuous.continuousAt)
  exact near_pi.mpr fun j => Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp hd).atBot_mul_pos (hv.speed_pos j) (hs j))

lemma EW_late (hf : w.Fine) (hn : Near (𝓝 w) u.2.2)
    {y} (hy : Near (𝓝 y) u.2.1) (hd : Near atTop u.1) (hc : 0 < cut) :
    Ev (EW cut =ᶠ[𝓝 u] AW) := by
  have ht : Near (𝓝 0) (tip u) := by
    simpa using! (near_dil_zero hf.bright.valid hn.fst hd).mul hy
  filter_upwards [ht.norm.ev_lt (.const (cut / 2)) (by simpa)] with _ h
  filter_upwards [(cd_tip u).continuousAt.norm.eventually (gt_mem_nhds h)] with _ h
  rw [EW, mask_one hc (le_of_lt h), sub_self, zero_smul, zero_add]

end

lemma lead_hy (hθ : θ.Valid) (hf : w.Fine) (hn : Near (𝓝 w) u.2.2)
    {y} (hy : Near (𝓝 y) u.2.1) (hd : Late u.1) (hc : 0 < cut)
    (hk : k + 2 * width θ + θ.L ≤ n) :
    jnorm k (View.leadError cut p) u ≲
      Real.exp (-0.45 * θ.α * u.1 * u.2.2.r.κ) * size n p := by
  let T : Hy ℝ := u.1 * u.2.2.r.κ
  have ht : Late T := hd.mul hn.fst.fst hf.bright.valid.κ_pos
  have h : ∀ b, Pass b T →
      jnorm k (View.leadError cut p) u ≲[b] Real.exp (-(0.47 * θ.α) * T) * size n p := by
    intro b hb
    have hde : u.1 ≲[b] 1 :=
      .trans (.of_ev_eq ((hn.fst.fst.ev_pos hf.bright.valid.κ_pos).mono fun e =>
            (mul_inv_cancel_right₀ e.ne' _).symm))
        (hb.ok.mul_left (b.of_bound (near_bound (hn.fst.fst.inv hf.bright.valid.κ_pos.ne'))))
    have hj : AllJetAt b 1 (fun x => x) u :=
      .id (hde.abs.max (b.of_bound (near_bound (hy.prodMk hn).norm)))
    have he : AllJetAt b (Real.exp (-(0.47 * θ.α) * T)) (EW cut) u := by
      rcases hd with ⟨d, hd⟩ | hd
      · have hc := cd_EW hθ cut (z := (d, y, w)) hf
        exact (AllJetAt.of_near hc (hd.prodMk (hy.prodMk hn))).mono
          (b.of_bound (near_unit
            (near_exp ((Near.const _).mul (hd.mul hn.fst.fst)))
            (Real.exp_pos _).ne'))
      · exact (amend_cost hj.snd.snd
          ⟨ht, ⟨_, hf.bright.valid, hn.fst⟩, hj.snd.snd.fst, hj.fst⟩).congr
          (EW_late hf hn hy hd hc)
    have g := act_cost (N := width θ) (C := size n p) (f := Dv θ.L p) 0
      (he k) (hj.snd.fst k) .rfl
      (.of_forall (Eventually.of_forall (EW_depth cut)))
      (.of_forall ((mom_Dv ..).mono (width_le hθ)))
      (.of_le (.of_forall (size_nonneg ..))
        (.of_forall ((size_Dv ..).trans (size_mono hk p))))
    simp only [pow_zero, inv_one, one_pow, mul_one] at g
    exact (g.congr ((hn.ev hf.eventually).mono fun e => lead_event _ _ e.ok)).bound
  apply (ht.relax h (ε := 0.02 * θ.α) (mul_pos (by norm_num) (common_pos _))).trans
  apply Bound.of_ev_eq
  apply Ev.of_forall
  intro i
  rw [← mul_assoc, ← Real.exp_add]
  unfold T
  apply congrArg (fun t => Real.exp t * size n p)
  ring

lemma lead_bound (hθ : θ.Valid) (hc : 0 < cut)
    {H : Set (View θ)} (hK : IsCompact H) (hf : ∀ w ∈ H, w.Fine)
    (hk : k + 2 * width θ + θ.L ≤ n) (A : ℝ) :
    ∃ C, ∀ w ∈ H, ∀ d, -A ≤ d → ∀ y, ‖y‖ ≤ A → ∀ p,
      jnorm k (View.leadError cut p) (d, y, w) ≤
        C * Real.exp (-0.45 * θ.α * d * w.r.κ) * size n p := by
  obtain ⟨C, -, h⟩ := uniform (α := Ray θ × Page)
    (fun z => z.1.2.2 ∈ H ∧ -A ≤ z.1.1 ∧ ‖z.1.2.1‖ ≤ A)
    (fun z => jnorm k (View.leadError cut z.2) z.1)
    (fun z => Real.exp (-0.45 * θ.α * z.1.1 * z.1.2.2.r.κ) * size n z.2)
    (fun _ _ => mul_nonneg (Real.exp_pos _).le (size_nonneg ..))
    (by intro z hz
        obtain ⟨_, hw, hn⟩ := hK.exists_near hz.left
        obtain ⟨_, hy⟩ := exists_near_of_norm_le hz.right.right
        exact lead_hy hθ (hf _ hw) hn hy (late hz.right.left) hc hk)
  refine ⟨C, fun w hw d hd y hy p => ?_⟩
  rw [mul_assoc]
  exact h ((d, y, w), p) ⟨hw, hd, hy⟩

end Ray

theorem make_flash : FlashAPI where
  cd hθ cut o p _ _ h := cd_flash hθ cut o p h
  vanish hθ cut o _ _ _ h e := vanish_flash hθ cut o h.ok e
  fd := fd_flash
  cd_lead hθ cut p _ _ _ hf := Ray.cd_lead hθ cut p hf
  bound {θ} hθ _ hc _ hR _ hK hf := by
    obtain ⟨C, -, h⟩ := weighted_flash hθ hc hR hK hf (k := θ.S ^ 2) (q := 0) (n := θ.S ^ 4)
      (by unfold width N; upar at hθ.tower)
    refine ⟨C, fun w hw o z p hp k hk => (iteratedFDeriv_le_jnorm le_rfl).trans ?_⟩
    simpa [delay, mul_assoc] using h (z, w) hw o p hp k hk
  lead {θ} hθ _ hc _ hK hf k A := by
    obtain ⟨C, h⟩ := Ray.lead_bound hθ hc hK hf (k := k) (n := k + θ.S ^ 4)
      (by rw [add_assoc]; apply Nat.add_le_add_left; unfold width N; upar at hθ.tower) A
    exact ⟨C, fun w hw d hd y hy p =>
      (iteratedFDeriv_le_jnorm le_rfl).trans (h w hw d hd y hy p)⟩

end Build

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.Build.make_flash

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp
