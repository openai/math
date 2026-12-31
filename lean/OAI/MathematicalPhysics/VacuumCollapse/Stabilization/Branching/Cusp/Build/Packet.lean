module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build.Shear
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Emit
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build

open scoped Names

open_stabilization_methods

/-!
# The packet identity

A packet packeted at `o` is a curve of profiles. At time `t`, shear to
coordinates comoving with that curve. Each pin (place of a coefficient)
of this sheared operator is applied through time differentiation and
one spatial Weyl monomial; spatial Taylor expansion of that operator
is now matched exactly by the indicial script. The sign is the one
in the residual.

Also the quantitative statement for actual coefficients, with cutoff.
The estimate uses the spatial Taylor gain in the sheared coordinates and
arbitrarily rapid packet decay away from the tip. See V.F2.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix SmoothBranching.KArith

section
open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

open scoped SmoothBranching.Weyl.Fast

open SmoothBranching.Extensions

lemma cdReach {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k x y} {f : E → F} {g : F → G}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g y) (h : f x = y) :
    ContDiffAt ℝ k (fun x => g (f x)) x := by
  subst y; exact hg.comp x hf

open Indicial

abbrev Wave := Profile SymIx

/-- Profiles furnishing the time derivatives in one slice. -/
structure CoilSpec (U : V 4 →Ten ℝ) (g : Fin 3 →Wave) : Prop where
  cd (y) : ContDiffAt ℝ 2 U (tx 0 y)
  eq (y) : U (tx 0 y) = g 0 y
  time (y) : HasDerivAt (fun s => U (tx s y)) (g 1 y) 0
  two (y) : iteratedDeriv 2 (fun s => U (tx s y)) 0 = g 2 y

def port (u : Jet2 (Ten ℝ)) : Pin → Ten ℝ
  | .constant => u.1.1
  | .first i => u.1.2 i
  | .second i j => u.2 i j

lemma pin_resid (l : LC SymIx ℝ) (u) :
    - l.resid u = ∑ k : Pin, k.coeff l *ᵥ port u k := by
  simp [LC.resid, LC.lower, boxJet, sum_pin, Pin.coeff, port,
    Matrix.smul_mulVec, add_assoc]

namespace CoilSpec

variable {U : V 4 → Ten ℝ} {g : Fin 3 → Wave} (h : CoilSpec U g)
include h

lemma dt (y) : pd 0 U (tx 0 y) = g 1 y :=
  (hasDerivAt_tx_left ((h.cd y).differentiableAt (by decide))).unique (h.time y)

lemma dx (y i) : pd i.succ U (tx 0 y) = D1 i (g 0) y := by
  rw [← pd_tx_right ((h.cd y).differentiableAt (by decide)), funext h.eq, D1_apply, pd]

lemma dtt (y) : pd 0 (pd 0 U) (tx 0 y) = g 2 y := by
  rw [← h.two, iteratedDeriv_succ, iteratedDeriv_one]
  have d := ((h.cd y).pd (m := 1) 0 le_rfl).differentiableAt one_ne_zero
  rw [← (hasDerivAt_tx_left d).deriv]
  apply EventuallyEq.deriv_eq
  filter_upwards [(hasDerivAt_tx_left' 0 y).continuousAt.eventually
    ((h.cd y).eventually (by decide))] with t ht
  exact (hasDerivAt_tx_left (ht.differentiableAt (by decide))).deriv.symm

omit h in
lemma actDD (i j) (p : Wave) :
    (Mono.D i + Mono.D j).act p = D1 i (D1 j p) := by
  rw [Mono.act_def, Mono.diff_nat (Pi.single i 1 + Pi.single j 1)]
  · simp [Dp_add]
  · intro; simp [Pi.single_apply]

lemma dxt (y i) : pd i.succ (pd 0 U) (tx 0 y) = D1 i (g 1) y := by
  rw [← pd_tx_right ((((h.cd y).pd (m := 1) 0 le_rfl).differentiableAt one_ne_zero)),
    funext h.dt, D1_apply, pd]

lemma face (y k) :
    port (j2 U (tx 0 y)) k = k.space.act (g k.time) y := by
  cases k with
  | constant => rw [Pin.space, Mono.act_zero]; exact h.eq y
  | first i =>
    cases i using Fin.cases <;> simp only [Pin.space, Pin.spatial, Fin.cons_succ, Fin.cons_zero,
      Mono.act_zero, Mono.act_D, Pin.time, Fin.succ_ne_zero, ↓reduceIte]
    · exact h.dt y
    · exact h.dx y _
  | second i j =>
    change pd i (pd j U) _ = _
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Pin.space, Pin.spatial, Fin.cons_succ, Fin.cons_zero,
        Mono.act_zero, Mono.act_D, Pin.time, Fin.succ_ne_zero, ↓reduceIte, zero_add, add_zero]
    · exact h.dtt y
    · rw [pd_comm (h.cd _), h.dxt]
    · exact h.dxt y _
    · rw [← pd_tx_right (((h.cd y).pd (m := 1) _ le_rfl).differentiableAt one_ne_zero),
        funext (fun z => h.dx z _), actDD, D1_apply, pd]

lemma term (y s l) (k : Pin) :
    k.coeff (Taylor.mon s y • l) *ᵥ port (j2 U (tx 0 y)) k =
      (k.term s l).act (g k.time) y := by
  rw [h.face, k.lin_coeff.map_smul, Matrix.smul_mulVec]
  rw [Pin.term, WOp.act_smul, LinearMap.smul_apply, WOp.act_single, Pin.mono,
    add_comm, Mono.act_add_poly, smul_apply, Weyl.mat_apply, Xp_apply, Matrix.mulVec_smul]
  rw [Taylor.mon, mul_smul, Taylor.powMon_eq_prod, Multi.eval]

lemma piece_eq (y s l) :
    -LC.resid (Taylor.mon s y • l) (j2 U (tx 0 y)) =
      ∑ j, (piece s l j).act (g j) y := by
  simp only [pin_resid, h.term, piece, Finset.sum_apply, WOp.act_sum, LinearMap.sum_apply,
    sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single_of_mem k.time (Finset.mem_univ _), Pi.single_eq_same]
  intro j _ n; simp [n]

lemma action {n} (a : Copy n) (y) :
    -LC.resid (Taylor.unpack a y) (j2 U (tx 0 y)) =
      ∑ j, (raw a j).act (g j) y := by
  rw [Taylor.unpack, ← LC.residL_apply, map_sum, sum_apply,
    ← Finset.sum_neg_distrib]
  simp only [LC.residL_apply, h.piece_eq, raw, Finset.sum_apply, WOp.act_sum, LinearMap.sum_apply,
    sum_apply]
  rw [Finset.sum_comm]

end CoilSpec

variable {I : Type} [Fintype I] {d n : ℕ}

/-- Packet field with mask omitted; the argument is in the fixed sheared
coordinates including a translation so the observation slice is at zero. -/
def stroke (a : V 3) (W : ℝ → WOp SymIx I) (f : Profile I) (x : V 4) : Ten ℝ :=
  (W (x 0)).act f (dilation a (sp x))

lemma coil_traces (a : V 3) {W : ℝ → WOp SymIx I} (hc : ContDiffAt ℝ 2 W 0)
    (hd : ∀ᶠ s in 𝓝 0, (W s).depth ≤ d) (f) :
    CoilSpec (stroke a W f) (fun j => dilate a ((iteratedDeriv j.val W 0).act f)) where
  cd y := by
    have h : ContDiffAt ℝ 2 (fun z : V 4 => z 0) (tx 0 y) := (contDiff_apply _ _ _).contDiffAt
    exact WOp.act_cd f (cdReach h hc rfl)
      ((dilation a).contDiff.comp_contDiffAt _ contDiffAt_id.sp)
      (h.continuousAt.eventually hd) (by decide)
  eq y := by simp [stroke]
  time y := by
    simp only [stroke, tx_zero, sp_tx, dilate_apply, Fin.val_one, iteratedDeriv_one]
    exact WOp.act_deriv _ _ ((hc.differentiableAt (by decide)).hasDerivAt) hd
  two y := by
    simp only [stroke, tx_zero, sp_tx, dilate_apply, Fin.val_two, iteratedDeriv_succ, iteratedDeriv_zero]
    have h := ((hc.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero)
    refine (WOp.act_deriv f _ h.hasDerivAt (hd.eventually_nhds.mono fun _ => WOp.depth_deriv)).congr_of_eventuallyEq ?_ |>.deriv
    filter_upwards [hd.eventually_nhds, hc.eventually (by decide)] with s ds cs
    exact (WOp.act_deriv _ _ ((cs.differentiableAt (by decide)).hasDerivAt) ds).deriv

lemma depth_iter {W : ℝ → WOp SymIx I} {t : ℝ}
    (hd : ∀ᶠ s in 𝓝 t, (W s).depth ≤ d) (j) :
    (iteratedDeriv j W t).depth ≤ d := by
  induction j generalizing t with
  | zero => rw [iteratedDeriv_zero]; exact hd.self_of_nhds
  | succ j ih => rw [iteratedDeriv_succ]; exact WOp.depth_deriv (hd.eventually_nhds.mono fun _ => ih)

lemma raw_stroke (a : V 3) {W : ℝ → WOp SymIx I} (hc : ContDiffAt ℝ 2 W 0)
    (hd : ∀ᶠ s in 𝓝 0, (W s).depth ≤ d)
    {f} (hf : Mom (n + d + 10) f) (b : Copy n) (y) :
    -LC.resid (Taylor.unpack b y) (j2 (stroke a W f) (tx 0 y)) =
      WOp.act (∑ j : Fin 3, (raw b j).scale a * iteratedDeriv j.val W 0) f (dilation a y) := by
  rw [(coil_traces a hc hd f).action, WOp.act_sum, LinearMap.sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have d₁ := depth_raw b j
  have d₂ := depth_iter hd j.val
  rw [WOp.act_dilate, WOp.act_mul, dilate_apply]
  · exact hf.mono (by rw [WOp.depth_scale]; omega)
  · exact WOp.mom_act _ (hf.mono (by omega))

section Bend
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bend (c t : ℝ) (W : ℝ → E) (s : ℝ) :=
  Real.exp (s * c) • W (s + t)

lemma bend_cd (c) {t} {W : ℝ → E} (h : ContDiffAt ℝ 2 W t) :
    ContDiffAt ℝ 2 (bend c t W) 0 :=
  (contDiffAt_id.mul contDiffAt_const).exp.smul
    (cdReach (contDiffAt_id.add contDiffAt_const) h (zero_add t))

lemma bend_zero (c t) (W : ℝ → E) :
    bend c t W 0 = W t := by simp [bend]

lemma bend_step (c t) {W : ℝ → E} {s} (h : DifferentiableAt ℝ W (s + t)) :
    deriv (bend c t W) s = bend c t (fun z => c • W z + deriv W z) s := by
  have hw : HasDerivAt (fun u => W (u + t)) (deriv W (s + t)) s :=
    h.hasDerivAt.comp_add_const s t
  refine (((hasDerivAt_id' s).mul_const c).exp.smul hw).deriv.trans ?_
  rw [bend, one_mul, add_comm, smul_add, mul_smul]

lemma bend_one (c) {t} {W : ℝ → E} (h : DifferentiableAt ℝ W t) :
    deriv (bend c t W) 0 = c • W t + deriv W t := by
  rw [bend_step, bend_zero]
  rwa [zero_add]

lemma shiftTo (t : ℝ) : Tendsto (fun s => s + t) (𝓝 0) (𝓝 t) := by
  simpa using (show Continuous (fun s => s + t) from continuous_id.add continuous_const).tendsto 0

lemma bend_two (c) {t} {W : ℝ → E} (h : ContDiffAt ℝ 2 W t) :
    iteratedDeriv 2 (bend c t W) 0 =
      c ^ 2 • W t + (2 * c) • deriv W t + iteratedDeriv 2 W t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have he : deriv (bend c t W) =ᶠ[𝓝 0] bend c t (fun z => c • W z + deriv W z) :=
    ((shiftTo t).eventually (h.eventually (by decide))).mono
      (fun s hs => bend_step _ _ (hs.differentiableAt (by decide)))
  have hd := (((h.differentiableAt (by decide)).hasDerivAt.const_smul c).add
    (((h.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt))
  change HasDerivAt (fun z => c • W z + deriv W z) _ _ at hd
  rw [he.deriv_eq, bend_one c hd.differentiableAt, hd.deriv]
  rw [smul_add, sq, mul_smul, two_mul, add_smul]
  simp [add_assoc]

end Bend

lemma slide_bend (a : V 3) (c) {t} {W : ℝ → WOp SymIx I} (h : ContDiffAt ℝ 2 W t)
    (M : Triple) :
    ∑ j : Fin 3, (M j).scale a * iteratedDeriv j.val (bend c t W) 0 =
      ∑ j : Fin 3, (slide c M j).scale a * iteratedDeriv j.val W t := by
  simp [Fin.sum_univ_three, slide, bend_zero, bend_one _ (h.differentiableAt (by decide)), bend_two _ h,
    WOp.add_mul, WOp.mul_add, WOp.smul_mul, WOp.mul_smul]
  abel

def lon : Drum := WOp.letter SymIx (Mono.D 0)

lemma lon_undo : lon * undo = 1 := by
  rw [lon, undo, WOp.letter, WOp.letter, WOp.single_mul_deriv_right _ (by rfl),
    ← Mono.long_one, ← Mono.long_add, add_neg_cancel, one_mul, Mono.long_zero]
  rfl

def zoom (r : Rates) (o t : ℝ) := (o - t) • r.speed

lemma scale_lon (r o t) :
    lon.scale (zoom r o t) = Real.exp ((o - t) * r.κ) • lon := by
  simp [lon, WOp.letter, WOp.scale_single, zoom]

def stampOut (r : Rates) (o t e : ℝ) (w : WOp SymIx I) : WOp SymIx I :=
  (e * Real.exp ((o - t) * r.κ)) • (lon * w)

lemma undo_stamp (r o t) {e : ℝ} (he : e ≠ 0) (b : Copy n)
    (W : ℝ → WOp SymIx I) :
    stampOut r o t e (induce r o (stamp r e⁻¹ b) W t) =
      -∑ j : Fin 3, (slide r.drift (raw b) j).scale (zoom r o t) * iteratedDeriv j.val W t := by
  rw [stampOut, mul_smul, ← WOp.smul_mul, ← scale_lon, induce, WOp.mul_sum,
    Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← WOp.mul_assoc, zoom, ← WOp.scale_mul, stamp, WOp.mul_smul,
    ← WOp.mul_assoc, lon_undo, one_mul, WOp.scale_smul, WOp.smul_mul, ← mul_smul, mul_neg,
    mul_inv_cancel₀ he, neg_one_smul]

def bare (r : Rates) (o t : ℝ) (W : ℝ → WOp SymIx I) (f : Profile I) :=
  stroke (zoom r o t) (bend r.drift t W) f

lemma bend_depth (c) {t} {W : ℝ → WOp SymIx I} (hd : ∀ᶠ s in 𝓝 t, (W s).depth ≤ d) :
    ∀ᶠ s in 𝓝 0, (bend c t W s).depth ≤ d :=
  ((shiftTo t).eventually hd).mono fun _ h => (WOp.depth_smul ..).trans h

lemma bare_id (r o) {t e} (he : e ≠ 0)
    {W : ℝ → WOp SymIx I} (hc : ContDiffAt ℝ 2 W t)
    (hd : ∀ᶠ s in 𝓝 t, (W s).depth ≤ d)
    {f} (hf : Mom (n + d + 10) f) (b : Copy n) (y) :
    LC.resid (Taylor.unpack b y) (j2 (bare r o t W f) (tx 0 y)) =
      (stampOut r o t e (induce r o (stamp r e⁻¹ b) W t)).act f (r.dil (o - t) * y) := by
  rw [bare, undo_stamp _ _ _ he, ← slide_bend _ _ hc, WOp.act_neg, LinearMap.neg_apply, neg_apply]
  rw [← neg_eq_iff_eq_neg]
  exact raw_stroke _ (bend_cd _ hc) (bend_depth _ hd) hf b y

/-! ## Changing chart -/

lemma jetScale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : V 4 → E) (c : ℝ) (x) :
    j2 (c • u) x = c • j2 u x :=
  Prod.ext (Prod.ext rfl (funext fun _ => pd_const_smul c))
    (funext fun i => funext fun j => pds_const_smul (l := [i, j]) c)

variable {θ : Turf}

lemma j2_shift (s x : V 4) : j2 (fun y => y - s) x = Jet2.ident (x - s) := by
  have h (i) : pd i (fun y => y - s) = fun _ => Pi.single i 1 := by
    funext y
    exact (pd_sub_const (f := id) s).trans pd_id
  refine Prod.ext (Prod.ext rfl (funext fun i => congrFun (h i) _))
    (funext fun i => funext fun j => ?_)
  change pd i (pd j _) _ = 0
  rw [h, pd_const]

def warp (i : Input θ) (t : ℝ) : V 4 → V 4 :=
  i.r.unroll 0 ∘ (fun y => y - tx t 0) ∘ unchart i.frame

def loc (i : Input θ) (z) := sp (unchart i.frame z)

lemma ix (i : Input θ) (z) : tx (z 0) (loc i z) = unchart i.frame z :=
  tx_sp (unchart i.frame z)

lemma warp_at (i : Input θ) (z) : warp i (z 0) z = tx 0 (loc i z) := by
  rw [warp, Function.comp_apply, Function.comp_apply, ← ix, ← tx_sub, sub_self, sub_zero]
  funext j; simp [Rates.unroll_apply, Rates.dil4]

lemma warp_cd {i : Input θ} {z} (ho : (i.frame (z 0)).OK)
    (hc : ContDiffAt ℝ 2 i.frame (z 0)) :
    ContDiffAt ℝ 2 (warp i (z 0)) z :=
  (i.r.contDiff_unroll _).comp_contDiffAt _ ((cd_unchart hc ho).sub contDiffAt_const)

lemma warp_push {i : Input θ} {z} (ho : (i.frame (z 0)).OK)
    (hc : ContDiffAt ℝ 2 i.frame (z 0)) (l : V 4 → LC SymIx ℝ) :
    (l z).push (j2 (warp i (z 0)) z) = shear i.r (loc i z) (i.al l (tx (z 0) (loc i z))) := by
  rw [warp, j2_comp (i.r.contDiff_unroll _).contDiffAt,
    j2_comp (u := fun y => y - tx (z 0) 0) (contDiffAt_id.sub contDiffAt_const) (cd_unchart hc ho),
    j2_shift, LC.push_comp, LC.push_comp, LC.push_ident, shear, Input.al, ix, chart_unchart ho]
  rw [Function.comp_apply]
  simp only [← ix, ← tx_sub, sub_self, sub_zero]
  exact (cd_unchart hc ho).sub contDiffAt_const

def veil (r : Rates) (cut : ℝ) (x : V 4) :=
  mask cut (r.dil (x 0) * sp x)

lemma veil_cd (cut) :
    ContDiff ℝ ∞ (fun z : Rates × V 4 => veil z.1 cut z.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => (mask_cd cut).comp_contDiffAt _
    ((cd_dil contDiffAt_fst ((contDiff_apply _ _ 0).comp_contDiffAt _ contDiffAt_snd)).mul contDiffAt_snd.sp)

lemma veil_tx (r cut y) : veil r cut (tx 0 y) = mask cut y := by simp [veil, Rates.dil_zero]

lemma warp_field {i : Input θ} (hr : i.r.Valid θ.a) (cut o t)
    (W : ℝ → WOp SymIx I) (f) :
    i.packet cut o W f =
      i.r.vol (o - t) • ((fun x => veil i.r cut x • bare i.r o t W f x) ∘ warp i t) := by
  funext z
  have h0 : warp i t z 0 = z 0 - t := rfl
  have hs : sp (warp i t z) = i.r.dil (t - z 0) * loc i z := by
    rw [warp, Function.comp_apply, Function.comp_apply, ← ix, ← tx_sub, sub_zero]
    funext j
    change i.r.unroll _ _ j.succ = _
    simp [Rates.unroll_apply]
  have hd (x) : dilation (zoom i.r o t) x = i.r.dil (o - t) * x := rfl
  rw [Input.packet, hit, Pi.smul_apply, Function.comp_apply,
    bare, stroke, bend, veil, h0, sub_add_cancel, WOp.act_smul, LinearMap.smul_apply, smul_apply, hd, hs,
    ← mul_assoc, ← Rates.dil_add, sub_add_sub_cancel, sub_self, Rates.dil_zero, one_mul,
    ← mul_assoc, ← Rates.dil_add, sub_add_sub_cancel,
    smul_comm (i.r.vol _), mul_smul]
  have hv : i.r.vol (o - t) * Real.exp ((z 0 - t) * i.r.drift) = i.r.vol (o - z 0) := by
    rw [vol_eq, vol_eq, ← Real.exp_add, ← hr.κ_mul_m']
    congr 1; ring
  rw [← hv, mul_smul]
  rfl

/-- Gap between sheared residual and Taylor sheared residual, trading
cutoff on output for cutoff on input. -/
def splitErr (cut : ℝ) (n : ℕ) (r : Rates) (y : V 3) (l : Slice)
    (u : V 4 → Ten ℝ) : Ten ℝ :=
  (shear r y (l y)).resid (j2 (fun x => veil r cut x • u x) (tx 0 y)) -
    mask cut y • LC.resid (Taylor.unpack (trace r n l) y) (j2 u (tx 0 y))

lemma identity {i : Input θ} (hr : i.r.Valid θ.a)
    {z} (ho : (i.frame (z 0)).OK) (hc : ContDiffAt ℝ 2 i.frame (z 0))
    (cut o) {d0 : ℝ → ℝ} (he : d0 (z 0) ≠ 0)
    (l : V 4 → LC SymIx ℝ) {W : ℝ → WOp SymIx I} (hw : ContDiffAt ℝ 2 W (z 0))
    (hd : ∀ᶠ s in 𝓝 (z 0), (W s).depth ≤ d)
    {f} (hf : Mom (n + d + 10) f) :
    (l z).resid (j2 (i.packet cut o W f) z) - i.signal cut o d0 (i.playthrough n o d0 l W) f z =
      i.r.vol (o - z 0) • splitErr cut n i.r (loc i z)
        (fun y => i.al l (tx (z 0) y)) (bare i.r o (z 0) W f) := by
  rw [warp_field hr _ _ (z 0), jetScale, j2_comp _ (warp_cd ho hc), warp_at,
      LC.resid_smul, ← LC.resid_push, warp_push ho hc,
      splitErr, bare_id _ _ he hw hd hf,
      smul_sub, smul_comm _ (mask cut _), ← mul_smul]
  · rfl
  · rw [warp_at]
    exact (cdAt_app₂ (fun r x => veil r cut x) ((veil_cd cut).of_le (by decide))
      contDiffAt_const contDiffAt_id).smul ((coil_traces _ (bend_cd _ hw) (bend_depth _ hd) f).cd _)

lemma behind (r : Rates) (y : V 3) :
    Tendsto (fun x => r.dil (x 0) * sp x) (𝓝 (tx 0 y)) (𝓝 y) := by
  have h : Continuous (fun x => r.dil (x 0) * sp x) := by
    apply Continuous.mul _ continuous_id.sp
    exact (contDiff_iff_contDiffAt.mpr fun _ =>
      cd_dil (k := 0) contDiffAt_const (contDiff_apply _ _ 0).contDiffAt).continuous
  simpa [Rates.dil_zero] using h.tendsto (tx 0 y)

variable {cut : ℝ}

lemma split_far (hc : 0 < cut) (n r) {y} (hy : cut < ‖y‖) (l u) :
    splitErr cut n r y l u = 0 := by
  have h : (fun x => veil r cut x • u x) =ᶠ[𝓝 (tx 0 y)] (0 : ℝ) • u := by
    filter_upwards [(behind r y).norm.eventually (lt_mem_nhds hy)] with x hx
    rw [veil, mask_zero hc hx.le]
    rfl
  rw [splitErr, j2_congr h, jetScale, LC.resid_smul, mask_zero hc hy.le, zero_smul, zero_smul, sub_self]

def smudge (cut : ℝ) (r : Rates) (y : V 3) (u : V 4 → Ten ℝ) :=
  j2 (fun x => veil r cut x • u x) (tx 0 y) - mask cut y • j2 u (tx 0 y)

lemma clean (hc : 0 < cut) (r) {y} (hy : ‖y‖ < cut / 2) (u) :
    smudge cut r y u = 0 := by
  rw [smudge, mask_one hc hy.le, one_smul, sub_eq_zero]
  apply j2_congr
  filter_upwards [(behind r y).norm.eventually (gt_mem_nhds hy)] with x hx
  rw [veil, mask_one hc hx.le, one_smul]

lemma split_sum (cut n r y l u) :
    splitErr cut n r y l u =
      (shear r y (l y)).resid (smudge cut r y u) +
      LC.resid (shear r y (l y) - Taylor.unpack (trace r n l) y) (mask cut y • j2 u (tx 0 y)) := by
  rw [splitErr, smudge]
  simp only [← LC.residL_apply, map_sub, sub_apply, map_smul]
  rw [smul_sub, sub_add_sub_cancel]

/-! ## Taylor error with spatial decay -/

open SmoothBranching.Ultra
variable {r : Hy Rates} {o t : Hy ℝ} {A M U : Hy ℝ} {y : Hy (V 3)}

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Budget}

lemma nsJet {u : Hy (V 4 → E)} {z : Hy (V 4)} (h : JetAt b (n + 2) A u z) :
    JetAt b n A (j2 u) z :=
  let h₁ : JetAt b (n + 1) A u z := h.of_le (.of_forall (Nat.le_succ _))
  ((h₁.of_le (.of_forall (Nat.le_succ _))).prodMk (.pi fun i : Fin 4 => h₁.pd i)).prodMk
    (.pi fun i : Fin 4 => .pi fun j : Fin 4 => ((h.pd (k := n + 1) j).pd i))

lemma nsClm {L : Hy (E →L[ℝ] F)} {x : Hy E}
    (h : ‖L‖ ≲[b] A) (hx : ‖x‖ ≲[b] M) :
    ‖L x‖ ≲[b] A * M := .norm_of_le (.of_forall (L.le_opNorm _)) (h.mul hx)

lemma nsRes {l : Hy (LC SymIx ℝ)} {u : Hy (Jet2 (Ten ℝ))}
    (h : ‖l‖ ≲[b] A) (hx : ‖u‖ ≲[b] M) :
    ‖l.resid u‖ ≲[b] A * M := by
  simp_rw [← LC.residL_apply]
  have hh := nsClm (nsMap (LC.residL _ _) h) hx
  exact hh

lemma nsTx {x : Hy (V 3)} (hx : ‖x‖ ≲[b] 1) :
    ‖tx 0 x‖ ≲[b] 1 :=
  nsPi (fun i => Fin.cases (Budget.Bound.const ‖(0 : ℝ)‖) (nsApply hx) i)
end

open SmoothBranching.Ultra.Budget (base)

lemma jet_cont {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ n f) {x : Hy E} (hx : ‖x‖ ≲[base] 1) :
    JetAt base n 1 f x :=
  let ⟨_, h⟩ := nsNear hx
  .of_near hf.contDiffAt h

variable {a : ℕ}

lemma jetVeil (cut : ℝ) (hr : Ev (r.Valid a)) (hu : r.κ ≲[base] 1)
    (hy : ‖y‖ ≲[base] 1) :
    JetAt base 2 1 (veil r cut) (tx 0 y) :=
  let j := Zoom.noSpin hr hu
  ((JetAt.const j).prodMk (.id (nsTx hy))).comp_left
    (jet_cont ((veil_cd cut).of_le (by decide)) (nsProd j (nsTx hy))) (.const _)

lemma trace_cut (r n l) :
    Taylor.unpack (trace r n l) = Taylor.cut n (fun y => shear r y (l y)) := by
  rw [Taylor.cut, ← Taylor.unpack_pack]; rfl

lemma jetSplit (hc : 0 < cut) (hr : Ev (r.Valid a)) (hu : r.κ ≲[base] 1)
    (hy : ‖y‖ ≲[base] 1)
    {l : Hy Slice}
    (hl : ∀ x : Hy (V 3), Ev (x ∈ segment ℝ 0 y) → JetAt base (n + 1) M l x)
    {u : Hy (V 4 → Ten ℝ)} (hj : JetAt base 2 A u (tx 0 y)) :
    ‖splitErr cut n r y l u‖ ≲[base] M * ‖y‖ ^ (n + 1) * A := by
  have c (x : Hy (V 3)) (h : Ev (x ∈ segment ℝ 0 y)) :=
    jet_shear hr hu (nsSegment h hy) (hl x h)
  have maskJet : ‖mask cut y • j2 u (tx 0 y)‖ ≲[base] A := by
    have hb : ‖mask cut y‖ ≲[base] 1 :=
      (jet_cont (n := 0) ((mask_cd cut).of_le (by decide)) hy).val
    simp only [norm_smul]
    exact hb.mul_left (nsJet (n := 0) hj).val
  simp_rw [split_sum]
  refine Budget.Bound.norm_add ?_ (nsRes ?_ maskJet)
  · simp only [mul_assoc]
    refine nsRes (c y (.of_forall (right_mem_segment ..))).val ?_
    by_cases p : Ev (‖y‖ < cut / 2)
    · exact .trans (.norm_ev_eq (p.mono fun h => clean hc _ h _)) .norm_zero_bound
    have cheap : 1 ≲[base] ‖y‖ ^ (n + 1) := by
      have s : 1 ≲[base] cut / 2 := Budget.bound_base.mpr (near_unit tendsto_const_nhds (by positivity))
      simpa only [one_pow] using
        (s.trans (.of_le (.of_forall (by intro; positivity)) ((ev_not.mpr p).mono le_of_not_gt))).pow (n + 1)
    have masked := (jetVeil cut hr hu hy).smul hj (.const _)
    have m := (nsJet (n := 0) masked).val
    simp only [one_mul] at m
    exact (m.norm_sub maskJet).trans (.trans (.of_ev_eq (.of_forall (one_mul _).symm))
      (cheap.mul .rfl))
  · simp_rw [trace_cut]; have hh := nsRemainder c; exact hh

/-! The weight available from profile decay. -/

lemma Zoom.dilInv (h : Zoom a r o t) :
    ‖r.dil (o - t)‖ ≲[base] r.d o t ^ (-1 : ℝ) := by
  apply nsPi; intro i
  exact .abs (.trans (.of_ev_eq (h.valid.mono fun hr => dil4_pow hr _ _ i.succ))
    (h.toDim.mono ((weight h.valid i).neg) (.const _) (h.valid.mono fun hr =>
      neg_le_neg (hr.weight_le_one i))))

def taper (n : ℕ) (r : Rates) (o t) (y : V 3) :=
  ((1 + ‖r.dil (o - t) * y‖) ^ (n + 1))⁻¹

lemma Zoom.tapered (h : Zoom a r o t) (n : ℕ) :
    ‖y‖ ^ (n + 1) * taper n r o t y ≲[base] r.d o t ^ (r.α 0 * (n + 1)) := by
  have pf : ‖y‖ / (1 + ‖r.dil (o - t) * y‖) ≲[base] r.d o t ^ r.α 0 := by
    apply Budget.Bound.div_scale
    have eq (r : Rates) o t (y : V 3) : y = r.dil (t - o) * (r.dil (o - t) * y) := by
      rw [← mul_assoc, ← Rates.dil_add, sub_add_sub_cancel, sub_self, Rates.dil_zero, one_mul]
    exact .norm_of_le (.of_forall ((congrArg norm (eq ..)).trans_le (norm_mul_le ..)))
      (h.dil.mul (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_add_of_nonneg_left zero_le_one))))
  simp only [taper, ← div_eq_mul_inv, ← div_pow]
  exact (pf.pow (n + 1)).trans (.of_ev_eq (h.pos.mono fun hp => by
    rw [Real.rpow_mul hp.le, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]))

lemma jetBend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hr : Ev (r.Valid a)) (hu : r.κ ≲[base] 1) {W : Hy (ℝ → E)}
    (hw : JetAt base n U W t) :
    JetAt base n U (bend r.drift t W) 0 := by
  have hh : JetAt base n U (fun s => W (s + t)) 0 :=
    (JetAt.comp_add_left t (hw.congr_point (.of_forall (add_zero _).symm))).congr
      (.of_forall (.of_forall fun _ => congrArg W (add_comm ..)))
  have b := Zoom.noSpin hr hu
  have he : JetAt base n 1 (fun s => Real.exp (s * r.drift)) 0 :=
    ((JetAt.const b).prodMk (.id (.const _))).comp_left
      (g := fun z => Real.exp (z.2 * z.1.drift)) (jet_cont (x := (r.pure, (0 : ℝ))) (contDiff_snd.mul
        (Rates.contDiff_drift.comp contDiff_fst)).exp (nsProd b (.const ‖(0 : ℝ)‖))) (.const _)
  exact (he.smul hh (.const _)).mono (.mul_left .rfl .rfl)

variable {W : Hy (ℝ → WOp SymIx I)} {f : Hy (Profile I)}

lemma jetBare (h : Zoom a r o t) (hy : ‖y‖ ≲[base] 1)
    (hw : JetAt base 2 U W t) (hd : Ev (∀ᶠ s in 𝓝 t, (W s).depth ≤ d))
    (hm : Ev (Mom d f)) (n : ℕ) :
    JetAt base 2 (U * ((size (cost n d) f * taper n r o t y) * (r.d o t ^ (-1 : ℝ)) ^ 2))
      (bare r o t W f) (tx 0 y) := by
  have val := nsTx hy
  have ws : JetAt base 2 U (fun z => bend r.drift t W (z 0)) (tx 0 y) :=
    ((JetAt.id val).apply 0).comp_left (jetBend (n := 2) h.valid h.upper hw) (.const _)
  have pos : JetAt base 2 (r.d o t ^ (-1 : ℝ))
      (fun z => r.dil (o - t) * sp z) (tx 0 y) :=
    ((JetAt.const h.dilInv).mul (jet_cont contDiff_id.sp val) (.const _)).mono (.mul_right .rfl .rfl)
  have hi : 1 ≲[base] r.d o t ^ (-1 : ℝ) := by
    simpa only [Real.rpow_zero] using h.toDim.mono (.const 0) (.const (-1))
      (.of_forall (by intro; norm_num))
  have dep : Ev (∀ᶠ z in 𝓝 (tx 0 y), (bend r.drift t W (z 0)).depth ≤ d) :=
    hd.mono fun e => ((continuous_apply (0 : Fin 4)).tendsto (tx 0 y)).eventually (bend_depth r.drift e)
  have size : size (2 + (n + 1) + 2 * d) f ≲[base] size (cost n d) f :=
    .of_le (.of_forall (size_nonneg ..)) (.of_forall (size_mono (by unfold cost; omega) _))
  have j := act_cost (n + 1) ws pos hi dep hm size
  simp only [sp_tx] at j
  exact j

lemma bare_est (hc : 0 < cut) (h : Zoom a r o t)
    (hw : JetAt base 2 U W t) (hd : Ev (∀ᶠ s in 𝓝 t, (W s).depth ≤ d))
    (hm : Ev (Mom d f))
    {l : Hy Slice}
    (hl : Ev (‖y‖ ≤ cut) → ∀ x : Hy (V 3), Ev (x ∈ segment ℝ 0 y) →
       JetAt base (n + 1) M l x) :
    ‖splitErr cut n r y l (bare r o t W f)‖ ≲[base]
      M * U * size (cost n d) f * r.d o t ^ (common a * n / 2 - 4) := by
  by_cases p : Ev (‖y‖ ≤ cut)
  swap
  · exact .trans (.norm_ev_eq ((ev_not.mpr p).mono fun v => split_far hc _ _ (not_le.mp v) _ _))
      .norm_zero_bound
  have b : ‖y‖ ≲[base] 1 := .norm_of_le p (.const _)
  refine (jetSplit hc h.valid h.upper b (hl p) (jetBare h b hw hd hm n)).trans ?_
  have square : (r.d o t ^ (-1 : ℝ)) ^ 2 ≲[base] r.d o t ^ (-2 : ℝ) :=
    .of_ev_eq (h.pos.mono fun hp => by rw [sq, ← Real.rpow_add hp]; norm_num)
  have final : ‖y‖ ^ (n + 1) * taper n r o t y * (r.d o t ^ (-1 : ℝ)) ^ 2 ≲[base]
      r.d o t ^ (common a * n / 2 - 4) := by
    refine ((h.tapered n).mul square).trans (h.toDim.combine
      ((Zoom.α h.valid _).mul_right (.const _)) (.const _) (.const _) ?_)
    filter_upwards [h.valid] with i hi
    karith [hi.α_pos 0, mul_le_mul_of_nonneg_right (hi.α_lower' 0).le (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (common_pos a).le (Nat.cast_nonneg (α := ℝ) n)]
  refine Budget.Bound.trans (.of_ev_eq (.of_forall ?_)) (.mul .rfl final)
  intro
  have e (m y u f t g : ℝ) : m * y * (u * (f * t * g)) = m * u * f * (y * t * g) := by ac_rfl
  exact e ..

lemma jetStd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {b : Budget}
    {k : Hy ℕ} {g : Hy (E → F)} {x : Hy E}
    (h : Ev (ContDiffAt ℝ k g x ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j g x‖ ≤ M)) :
    JetAt b k M g x :=
  .of_iter (h.mono fun p => p.1) (fun _ hj => .norm_of_le ((h.and hj).mono fun p =>
    p.1.2 _ p.2) .rfl)

set_option genInjectivity false in
structure BareTest (I : Type) [Fintype I] where
  r : Rates
  o : ℝ
  t : ℝ
  M : ℝ
  U : ℝ
  W : ℝ → WOp SymIx I
  y : V 3
  l : Slice
  f : Profile I

structure BareOk (a n d : ℕ) (cut A : ℝ) (v : BareTest I) : Prop where
  rate : v.r.Valid a
  upper : v.r.κ ≤ A
  scale : v.r.d v.o v.t ≤ A
  nonneg : 0 ≤ v.M
  slice : ‖v.y‖ ≤ cut → SliceBound (n + 1) v.l (segment ℝ 0 v.y) v.M
  cd : ContDiffAt ℝ 2 v.W v.t
  dep : ∀ᶠ s in 𝓝 v.t, (v.W s).depth ≤ d
  cur : ∀ j ≤ 2, ‖iteratedDeriv j v.W v.t‖ ≤ v.U
  mom : Mom d v.f

lemma bare_uniform (a n d : ℕ) (hc : 0 < cut) (B : ℝ) :
    ∃ C > 0, ∀ v : BareTest I, BareOk a n d cut B v →
      ‖splitErr cut n v.r v.y v.l (bare v.r v.o v.t v.W v.f)‖ ≤
        C * (v.M * v.U * size (cost n d) v.f * v.r.d v.o v.t ^ (common a * n / 2 - 4)) := by
  refine uniformly ?_ ?_
  · intro v hv
    exact mul_nonneg (mul_nonneg (mul_nonneg hv.nonneg ((norm_nonneg _).trans (hv.cur 2 le_rfl)))
      (size_nonneg ..)) (Real.rpow_nonneg (v.r.d_pos ..).le _)
  intro v hv
  have h : Zoom a v.r v.o v.t := {
    pos := .of_forall (Rates.d_pos ..)
    bound := .trans (.of_le (.of_forall (Rates.d_pos ..).le) (hv.mono fun h => h.scale)) (.const _)
    valid := hv.mono fun h => h.rate
    upper := .trans (.of_le (hv.mono fun h => h.rate.κ_pos.le) (hv.mono fun h => h.upper)) (.const _)
  }
  refine bare_est hc h (jetStd ?_) (hv.mono fun h => h.dep) (hv.mono fun h => h.mom)
    (fun p _ s => jetStd (((hv.and p).and s).mono fun u => u.1.1.slice u.1.2 _ u.2))
  exact hv.mono fun h => ⟨h.cd, fun j hj => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h.cur _ hj⟩

theorem make_packet : PacketAPI where
  residual I _ θ _ cut hc n d A := by
    obtain ⟨C, hC, h⟩ := bare_uniform (I := I) θ.a n d hc A
    refine ⟨C, hC, ?_⟩
    intro i hr hu z o t hs ho hfr d0 he l M hM hl W hw hd U hc f hf
    rw [identity hr ho hfr cut o he l hw hd hf,
      norm_smul_of_nonneg (vol_pos ..).le,
      mul_assoc _ (i.r.vol _), mul_left_comm _ (i.r.vol _),
      mul_assoc C, mul_assoc C, mul_assoc C]
    exact mul_le_mul_of_nonneg_left
      (h ⟨i.r, o, t, M, U, W, loc i z, _, f⟩ ⟨hr, hu, hs, hM, hl, hw, hd, hc, hf.mono (by omega)⟩)
      (vol_pos ..).le

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cusp.Build.make_packet

/-!
# Conservation of the packet

The row cancellation along slot transport. In particular the center's
indicial residual word has high gain. Also, truncation is consistent
modulo high gains; here we work on arbitrary word pairs to include
Eulerian variations later.

See V.F2–3, Hc4.
-/

open SmoothBranching SmoothBranching.Cusp

open Branching.Frame SmoothBranching.Frame SmoothBranching.Weyl Branching.EAlg SmoothBranching.EAlg Set Filter Branching.WJ SmoothBranching.WJ
open SmoothBranching.Ground (Span)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast SmoothBranching.Weyl.Fast
sb_fix_matrix

variable {θ : Turf}
open scoped SmoothBranching.Weyl.Fast

open scoped SmoothBranching.Ultra.UPar

open Indicial
variable {t : ℝ} {T : Set ℝ} {A B : ℝ → Word}

structure Clean (A : ℝ → Word) (t : ℝ) : Prop where
  cd : ContDiffAt ℝ 2 A t
  finite : ∃ n, ∀ s, (A s).depth ≤ n

lemma Clean.add (ha : Clean A t) (hb : Clean B t) : Clean (A + B) t := by
  obtain ⟨n, hn⟩ := ha.finite
  obtain ⟨m, hm⟩ := hb.finite
  exact ⟨ha.cd.add hb.cd, max n m, fun s => WOp.depth_add_le
    ((hn s).trans (le_max_left ..)) ((hm s).trans (le_max_right ..))⟩

lemma Clean.neg (ha : Clean A t) : Clean (-A) t := by
  obtain ⟨n, hn⟩ := ha.finite
  exact ⟨ha.cd.neg, n, fun s => by simpa using hn s⟩

lemma Clean.sub (ha : Clean A t) (hb : Clean B t) : Clean (A - B) t := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma Clean.trim (ha : Clean A t) (n : ℕ) : Clean (fun s => brief n (A s)) t :=
  ⟨(WOp.cutL (fun m => m.depth ≤ n)).contDiff.comp_contDiffAt t ha.cd,
    n, fun _ => WOp.depth_le.mpr (WOp.on_cut _ _)⟩

lemma depth_diff {n} (ha : ∀ s, (A s).depth ≤ n) (r t) :
    (diff r A t).depth ≤ n :=
  WOp.depth_le.mpr (diff_on (fun s => WOp.depth_le.mp (ha s)) r t)

lemma Clean.d (ha : Clean A t) : DifferentiableAt ℝ A t :=
  ha.cd.differentiableAt (by decide)

lemma Clean.dd (ha : Clean A t) (r) : DifferentiableAt ℝ (diff r A) t := by
  obtain ⟨n, hn⟩ := ha.finite
  have h : ContDiffAt ℝ 2 (fun t => col r (A t)) t :=
    (WOp.contDiffAt_grading contDiffAt_const ha.cd (.of_forall hn)).add
      (WOp.contDiffAt_mul ha.cd contDiffAt_const (.of_forall hn) (.of_forall fun _ => (WOp.depth_C _).le))
  exact ((ha.cd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).add (h.differentiableAt (by decide))

lemma Clean.eventually (ha : Clean A t) : ∀ᶠ s in 𝓝 t, Clean A s :=
  (ha.cd.eventually (by decide)).mono fun _ h => ⟨h, ha.finite⟩

lemma diff_add (ha : DifferentiableAt ℝ A t) (hb : DifferentiableAt ℝ B t) (r) :
    diff r (A + B) t = diff r A t + diff r B t := by
  rw [Indicial.diff, deriv_add ha hb, Pi.add_apply, col, map_add, WOp.add_mul,
    add_add_add_comm (WOp.grading r.speed (A t)), add_add_add_comm]
  rfl

lemma apply_add (ha : Clean A t) (hb : Clean B t) (r M) :
    Indicial.apply r M (A + B) t = Indicial.apply r M A t + Indicial.apply r M B t := by
  have h : diff r (A + B) =ᶠ[𝓝 t] diff r A + diff r B := by
    filter_upwards [ha.eventually, hb.eventually] with s a b
    exact diff_add a.d b.d _
  have k : diff r (diff r (A + B)) t = diff r (diff r A) t + diff r (diff r B) t := by
    rw [← diff_add (ha.dd r) (hb.dd r), Indicial.diff, h.deriv_eq, h.self_of_nhds]
    rfl
  rw [Indicial.apply, k, h.self_of_nhds, Pi.add_apply, Pi.add_apply, WOp.mul_add,
    WOp.mul_add, WOp.mul_add, add_add_add_comm (_ * A t), add_add_add_comm]
  rfl

lemma apply_sub (ha : Clean A t) (hb : Clean B t) (r M) :
    Indicial.apply r M (A - B) t = Indicial.apply r M A t - Indicial.apply r M B t := by
  rw [eq_sub_iff_add_eq, ← apply_add (ha.sub hb) hb, sub_add_cancel]

lemma add_apply (A r M Q t) :
    Indicial.apply r (M + Q) A t = Indicial.apply r M A t + Indicial.apply r Q A t := by
  simp only [Indicial.apply, Pi.add_apply, WOp.add_mul]
  rw [add_add_add_comm (M 0 * A t), add_add_add_comm]

lemma sub_apply (A r M Q t) :
    Indicial.apply r (M - Q) A t = Indicial.apply r M A t - Indicial.apply r Q A t := by
  rw [eq_sub_iff_add_eq, ← add_apply, sub_add_cancel]

lemma smul_apply (A r M t) (c : ℝ) :
    Indicial.apply r (c • M) A t = c • Indicial.apply r M A t := by
  simp [Indicial.apply, smul_add, WOp.smul_mul]

lemma base_apply (A r R t) :
    Indicial.apply r (base R) A t = diff r A t - WOp.C R * A t := by
  simp [Indicial.apply, base, sub_eq_neg_add]

/-! ## Moving the indicial calculation between page origins -/

lemma hdr_cam (i : Input θ) (o) (ha : DifferentiableAt ℝ A t)
    {n} (h : ∀ t, (A t).depth ≤ n) :
    HasDerivAt (i.cam o A) (i.cam o (diff i.r A) t) t := by
  have dt : HasDerivAt (fun t => o - t) (-1) t := (hasDerivAt_id' t).const_sub o
  have s := WOp.hasDerivAt_scale (dt.smul_const i.r.speed) ha.hasDerivAt (.of_forall h)
  have k : HasDerivAt (fun t => WOp.C (i.r.rot (-(o - t))))
      (WOp.C (i.r.spin * i.r.rot (-(o - t)))) t := by
    have e : HasDerivAt (fun t => i.r.rot (-(o - t))) (i.r.spin * i.r.rot (-(o - t))) t := by
      simpa [Rates.spin, Function.comp_def] using (i.r.hasDerivAt_rot _).scomp t dt.neg
    exact (WOp.singleL (m := Fin 2) (n := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t e
  have p := WOp.hasDerivAt_mul s k
    (.of_forall fun t => (WOp.depth_scale ..).le.trans (h t)) (.of_forall fun _ => (WOp.depth_C _).le)
  rw [neg_one_smul, WOp.neg_grading, sub_neg_eq_add, WOp.C_mul, ← WOp.mul_assoc] at p
  unfold Input.cam
  rw [Rates.moveIn_def, Indicial.diff, col, ← add_assoc, WOp.scale_add, WOp.scale_mul, WOp.scale_C, WOp.add_mul]
  exact p

lemma Clean.cam (ha : Clean A t) (i : Input θ) (o) : Clean (i.cam o A) t := by
  obtain ⟨n, hn⟩ := ha.finite
  refine ⟨?_, n, fun s => by simpa only [Input.cam, Rates.depth_moveIn] using hn s⟩
  have cd : ContDiffAt ℝ 2 (fun t => o - t) t := contDiffAt_const.sub contDiffAt_id
  exact WOp.contDiffAt_mul
    (WOp.contDiffAt_scale (cd.smul contDiffAt_const) ha.cd (.of_forall hn))
    ((WOp.singleL (m := Fin 2) (n := Fin 2) 0).contDiff.comp_contDiffAt _
      (cdAt_app₂ Rates.rot Rates.contDiff_rot contDiffAt_const cd.neg))
    (.of_forall fun t => (WOp.depth_scale ..).le.trans (hn t))
    (.of_forall fun _ => (WOp.depth_C _).le)

lemma Clean.cam₁ (ha : Clean A t) (i : Input θ) (o) :
    deriv (i.cam o A) t = i.cam o (diff i.r A) t := by
  obtain ⟨_, hn⟩ := ha.finite
  exact (hdr_cam i o ha.d hn).deriv

lemma Clean.cam₂ (ha : Clean A t) (i : Input θ) (o) :
    iteratedDeriv 2 (i.cam o A) t = i.cam o (diff i.r (diff i.r A)) t := by
  have h : deriv (i.cam o A) =ᶠ[𝓝 t] i.cam o (diff i.r A) :=
    ha.eventually.mono fun s hs => hs.cam₁ i o
  obtain ⟨_, hn⟩ := ha.finite
  rw [iteratedDeriv_succ, iteratedDeriv_one, h.deriv_eq]
  exact (hdr_cam i o (ha.dd i.r) (depth_diff hn i.r)).deriv

lemma Clean.playthrough (ha : Clean A t) (i : Input θ) (n o d0 l) :
    i.playthrough n o d0 l (i.cam o A) t =
      i.r.moveIn (o - t) (Indicial.apply i.r (i.script n d0 l t) A t) := by
  simp only [Input.playthrough, induce, Indicial.apply, map_add, Rates.moveIn_mul',
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    iteratedDeriv_zero, iteratedDeriv_one, ha.cam₁, ha.cam₂]
  rfl

/-! ## The row equations telescope -/

variable {i v : Input θ}

lemma q_sizes (hθ : θ.Valid) : 1 ≤ θ.a ∧ θ.a ≤ N θ := by
  unfold N
  constructor <;> upar at hθ.tower

lemma at_tip {k} (hk : k ≤ buffer θ) (hv : v.Class (buffer θ) T) (i : Input θ) (ht : t ∈ T) :
    ContDiffAt ℝ k v.g (i.tip t) :=
  ((hv.s.at ht).prodMk (hv.u.at ht)).of_le (by exact_mod_cast hk)

section
variable [Engine]

lemma view_valid (hθ : θ.Valid) (hi : i.Motion T) (ht : t ∈ T) :
    ContDiffAt ℝ 2 i.view t :=
  Input.cd_view_sample (k := 2) (at_tip (by have := q_sizes hθ; unfold buffer; omega) hi.reg i ht).snd
    (hi.qclass t ht)

lemma dview_valid (hθ : θ.Valid) (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T) :
    ContDiffAt ℝ 2 (i.dview v) t := by
  have := q_sizes hθ
  exact Input.cd_dview_sample (k := 2)
    (at_tip (by unfold buffer; omega) hi.reg i ht).snd (hi.qclass t ht)
    (at_tip (by unfold buffer; omega) hv.reg i ht).snd (hv.qclass t ht)

variable [TransportAPI]

lemma clean_center (hθ : θ.Valid) (hi : i.Motion T) (ht : t ∈ T) :
    Clean i.center t :=
  ⟨((View.cd_center (TransportAPI.smooth hθ (hi.view ht)).cd_J).of_le
    (by decide)).comp _ (view_valid hθ hi ht),
   width θ, fun s => (i.view s).depth_center⟩

lemma clean_dcenter (hθ : θ.Valid) (hi : i.Motion T) (hv : i.DMotion v T) (ht : t ∈ T) :
    Clean (i.dcenter v) t :=
  let h := cdReach ((view_valid hθ hi ht).prodMk (dview_valid hθ hi hv ht))
    ((View.cd_dcenter (q_sizes hθ).1 (hi.ok t ht)
      (TransportAPI.smooth hθ (hi.view ht)).cd_J).of_le (by decide)) rfl
  ⟨h,
   width θ + θ.a + 2, fun s => (i.view s).depth_dcenter _⟩

lemma clean_row (hθ : θ.Valid) (hi : i.Motion T) (ht : t ∈ T) (k) :
    Clean (i.row k) t := by
  refine ⟨?_, k * (N θ + 20), fun s => WOp.depth_le.mpr
    (((i.view s).used_row k).mono fun _ h => h.1.1)⟩
  cases k with
  | zero =>
    have h := TransportAPI.smooth hθ (hi.view ht)
    exact (WOp.singleL (m := SymIx) (n := Fin 2) 0).contDiff.comp_contDiffAt t
      ((h.cd_J.of_le (by decide)).comp t (view_valid hθ hi ht))
  | succ k =>
    unfold Input.row
    simp only [View.row]
    split
    · exact (WaveSlots.correctionL _).contDiff.comp_contDiffAt t (hi.qclass t ht).snd
    · exact contDiffAt_const

end

def rootDenom (i : Input θ) (t : ℝ) : ℝ := -2 * (i.alc (tx t 0)).w

def pitch (i : Input θ) (t) := i.script (N θ) (rootDenom i) i.lc t

lemma pitch_base (i : Input θ) (t) : pitch i t = i.M t + base (i.R t) :=
  (sub_add_cancel _ _).symm

lemma row_zero_eq (hi : i.LiftLaw T) (ht : t ∈ T) :
    diff i.r (i.row 0) t = WOp.C (i.R t) * i.row 0 t := by
  have h : HasDerivAt (i.row 0)
      (WOp.C (i.R t * i.J t - i.J t * i.r.spin)) t :=
    (WOp.singleL (m := SymIx) (n := Fin 2) 0).hasFDerivAt.comp_hasDerivAt t (hi t ht)
  rw [Indicial.diff, h.deriv, col, show i.row 0 t = WOp.C (i.J t) from rfl,
    WOp.grading_C, zero_add, map_sub, WOp.C_mul, WOp.C_mul, sub_add_cancel]

section
variable [Engine] [TransportAPI] [LiftAPI] [RowAPI]

lemma telescope (hθ : θ.Valid) (hT : Span T) (hi : i.Motion T) (ht : t ∈ T) :
    Indicial.apply i.r (pitch i t) i.center t =
      Indicial.apply i.r (i.M t) (i.row (N θ)) t := by
  let A k := ∑ j ∈ Finset.range (k + 1), i.row j
  have eq : i.center = A (N θ) := by
    funext s; dsimp only [A]; rw [Finset.sum_apply]
    exact (i.view s).sum_row.symm
  suffices ∀ k ≤ N θ, Clean (A k) t ∧
      Indicial.apply i.r (pitch i t) (A k) t =
        Indicial.apply i.r (i.M t) (i.row k) t by rw [eq]; exact (this _ le_rfl).2
  intro k hk
  induction k with
  | zero =>
    rw [show A 0 = i.row 0 by simp [A]]
    refine ⟨clean_row hθ hi ht _, ?_⟩
    rw [pitch_base, add_apply, base_apply,
      row_zero_eq (LiftAPI.lift hθ hT hi) ht, sub_self, add_zero]
  | succ k ih =>
    obtain ⟨ha, p⟩ := ih (Nat.le_of_succ_le hk)
    rw [show A (k + 1) = A k + i.row (k + 1) from Finset.sum_range_succ ..]
    have hb := clean_row hθ hi ht (k + 1)
    refine ⟨ha.add hb, ?_⟩
    rw [apply_add ha hb, p, pitch_base, add_apply, base_apply,
      RowAPI.row hθ hT hi ht hk, sub_right_comm, sub_self, zero_sub]
    exact add_add_neg_cancel'_right ..

end

/-! ## Gain heights -/

def Height (r : Rates) (g : ℝ) (m : Mono) := g ≤ m.gain r.weight

def burst (θ : Turf) : ℝ := 0.47 * θ.α * N θ

lemma reserve_mono {n m : ℕ} (h : n ≤ m) : Cusp.reserve θ n ≤ Cusp.reserve θ m :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

lemma burst_reserve (hθ : θ.Valid) : 100 * Cusp.reserve θ (N θ) ≤ burst θ := by
  unfold burst Cusp.reserve N; upar at hθ.tower

lemma relax {I J : Type} {X : WOp I J} {r g₁ g₂}
    (h : X.On (Height r g₁)) (le : g₂ ≤ g₁) : X.On (Height r g₂) :=
  h.mono fun _ hm => le.trans hm

lemma height_mul {I J K : Type} [Fintype J] {X : WOp I J} {Y : WOp J K} {r g₁ g₂}
    (hx : X.On (Height r g₁)) (hy : Y.On (Height r g₂)) :
    WOp.On (Height r (g₁ + g₂)) (X * Y) :=
  hx.mul hy fun _ _ _ p q e => (add_le_add p q).trans (e.gain_eq _).ge

lemma height_apply {M : Triple} {r g₁ g₂} (h : ∀ j, (M j).On (Height r g₁))
    (ha : ∀ t, (A t).On (Height r g₂)) (t) :
    (Indicial.apply r M A t).On (Height r (g₁ + g₂)) :=
  ((height_mul (h _) (ha _)).add (height_mul (h _) (diff_on ha _ _))).add
    (height_mul (h _) (diff_on (diff_on ha _) _ _))

lemma height_center (hr : i.r.Valid θ.a) (t) : (i.center t).On (Height i.r 0) := by
  change (i.view t).center.On _
  rw [← View.sum_row]
  exact WOp.on_sum fun k _ => ((i.view t).used_row k).mono fun m h =>
    le_trans (by unfold Turf.α; positivity) (h.2 _ hr)

lemma script_congr (n d0) {l m} (h : i.matchAt t l m) :
    i.script n d0 l t = i.script n d0 m t := by
  have c : Continuous (i.frame t).X :=
    continuous_iff_continuousAt.mpr fun _ =>
      (Slot.cd_X (contDiffAt_const (n := (0 : ℕ∞ω))) contDiffAt_id).continuousAt
  have e : (i.frame t).X 0 = sp (i.tip t) := (sp_tx ..).symm
  apply write_congr
  unfold Input.matchAt at h; rw [← e] at h
  filter_upwards [c.continuousAt.eventually h] with x hx
  unfold Input.al
  simp [chart, hx]

lemma script_rescale (i : Input θ) (n d0 d1 l t) (h : d1 t ≠ 0) :
    i.script n d0 l t = ((d0 t)⁻¹ * d1 t) • i.script n d1 l t := by
  funext j
  simp [Input.script, Indicial.write, stamp, smul_smul, h]

section
variable [Engine] [LocatorAPI] [AlignAPI]

lemma rootDenom_ne (hθ : θ.Valid) (hi : i.Motion T) (ht : t ∈ T) :
    rootDenom i t ≠ 0 :=
  mul_ne_zero (by norm_num) (AlignAPI.aligned hθ (hi.lamp hθ) ht).w_neg.ne

variable [SupportAPI]

lemma used_M (hθ : θ.Valid) (hi : i.Motion T) (ht : t ∈ T) (j) :
    (i.M t j).On (Used θ 1) := by
  have h := AlignAPI.aligned hθ (hi.lamp hθ) ht
  exact SupportAPI.overtone hθ hi.bright.valid (q_sizes hθ).2 le_rfl
    (h.cd.of_le (by norm_cast; omega)) h.pattern h.w_neg.ne j

lemma height_M (hθ : θ.Valid) (hi : i.Motion T) (ht : t ∈ T) (j) :
    (i.M t j).On (Height i.r (0.47 * θ.α)) :=
  (used_M hθ hi ht j).mono fun _ h => by simpa [Height] using h.2 i.r hi.bright.valid

variable [TransportAPI] [LiftAPI] [RowAPI]

lemma full_gain (hθ : θ.Valid) (hT : Span T) (hi : i.Motion T) (ht : t ∈ T)
    (d0) :
    (Indicial.apply i.r (i.script (N θ) d0 i.lc t) i.center t).On
      (Height i.r (burst θ)) := by
  rw [script_rescale _ _ _ _ _ _ (rootDenom_ne hθ hi ht), smul_apply,
    ← pitch, telescope hθ hT hi ht]
  refine (relax (height_apply (height_M hθ hi ht)
    (g₂ := burst θ) (A := i.row (N θ)) ?_ t) ?_).smul _
  · exact fun t => ((i.view t).used_row (N θ)).mono fun _ h => h.2 i.r hi.bright.valid
  · exact le_add_of_nonneg_left (by unfold Turf.α; positivity)

end

/-! ## Consistency under truncation -/

variable {n : ℕ} [SupportAPI]

lemma height_script (hr : i.r.Valid θ.a) (n d0 l t j) :
    (i.script n d0 l t j).On (Height i.r (-1)) :=
  SupportAPI.stamp hr _ _ _ j

lemma trim_script (hθ : θ.Valid) (hr : i.r.Valid θ.a) (hn : Deep θ n) (d0 l t j) :
    (i.script (N θ) d0 l t j - i.script n d0 l t j).On
      (Height i.r (2 * Cusp.reserve θ n)) :=
  (SupportAPI.trim hθ hr hn 0 0 _ _ _ j).2.2

lemma trim_center (hθ : θ.Valid) (hr : i.r.Valid θ.a) (hn : Deep θ n) (trunc t) :
    (i.center t - i.clip n trunc t).On (Height i.r (2 * Cusp.reserve θ n)) := by
  rw [Input.clip]; split
  · exact (SupportAPI.trim hθ hr hn _ 0 0 0 0 0).1
  · rw [sub_self]; exact WOp.on_zero

lemma trim_dcenter (hθ : θ.Valid) (hr : i.r.Valid θ.a) (hn : Deep θ n) (v trunc t) :
    (i.dcenter v t - i.dclip v n trunc t).On (Height i.r (2 * Cusp.reserve θ n)) := by
  rw [Input.dclip]; split
  · exact (SupportAPI.trim hθ hr hn _ _ 0 0 0 0).2.1
  · rw [sub_self]; exact WOp.on_zero

lemma consistent (hθ : θ.Valid) (hr : i.r.Valid θ.a) (hn : Deep θ n)
    (ha : Clean A t) (hb : Clean B t)
    (g : ∀ s, (A s).On (Height i.r (-1)))
    (h : ∀ s, (A s - B s).On (Height i.r (2 * Cusp.reserve θ n))) (o d0 l) :
    (i.r.moveIn (o - t) (Indicial.apply i.r (i.script (N θ) d0 l t) A t) -
      i.playthrough n o d0 l (i.cam o B) t).On (Height i.r (Cusp.reserve θ n)) := by
  rw [hb.playthrough, ← map_sub, Rates.on_moveIn,
    ← sub_add_sub_cancel _ (Indicial.apply i.r (i.script n d0 l t) A t),
    ← sub_apply, ← apply_sub ha hb]
  refine (relax (height_apply (M := i.script (N θ) d0 l t - i.script n d0 l t)
    (trim_script hθ hr hn d0 l t) g t) ?_).add
    (relax (height_apply (A := A - B) (height_script hr n d0 l t) h t) ?_)
  all_goals karith [hn.large]

variable [Engine] [TransportAPI]

lemma consistent_center (hθ : θ.Valid) (hi : i.Motion T) (ht : t ∈ T) (hn : Deep θ n)
    (trunc o d0 l) :
    (i.r.moveIn (o - t) (Indicial.apply i.r (i.script (N θ) d0 l t) i.center t) -
      i.playthrough n o d0 l (i.cam o (i.clip n trunc)) t).On
        (Height i.r (Cusp.reserve θ n)) := by
  have c := clean_center hθ hi ht
  refine consistent hθ hi.bright.valid hn c ?_
    (fun s => relax (height_center hi.bright.valid s) (by norm_num))
    (trim_center hθ hi.bright.valid hn trunc) _ _ _
  cases trunc
  · exact c
  · exact c.trim n

lemma consistent_dcenter (hθ : θ.Valid) (hi : i.Motion T) (hv : i.DMotion v T)
    (ht : t ∈ T) (hn : Deep θ n) (trunc o d0 l) :
    (i.r.moveIn (o - t) (Indicial.apply i.r (i.script (N θ) d0 l t) (i.dcenter v) t) -
      i.playthrough n o d0 l (i.cam o (i.dclip v n trunc)) t).On
        (Height i.r (Cusp.reserve θ n)) := by
  have c := clean_dcenter hθ hi hv ht
  refine consistent hθ hi.bright.valid hn c ?_
    (fun _ => SupportAPI.dcenter hi.bright.valid rfl _ _)
    (trim_dcenter hθ hi.bright.valid hn v trunc) _ _ _
  cases trunc
  · exact c
  · exact c.trim n

lemma reduce_dward (hθ : θ.Valid) (hi : i.Motion T) (hv : i.DMotion v T)
    (ht : t ∈ T) (hn : Deep θ n) (trunc o d0) {l dl}
    (hl : i.matchAt t l i.lc) (hd : i.matchAt t dl (i.dlc v))
    (g : (Indicial.apply i.r (i.script (N θ) d0 i.lc t) (i.dcenter v) t +
      Indicial.apply i.r (i.script (N θ) d0 (i.dlc v) t) i.center t).On
        (Height i.r (Cusp.reserve θ (N θ)))) :
    (i.playthrough n o d0 l (i.cam o (i.dclip v n trunc)) t +
      i.playthrough n o d0 dl (i.cam o (i.clip n trunc)) t).On (High θ i.r n) := by
  have d := (consistent_dcenter hθ hi hv ht hn trunc o d0 l).add
    (consistent_center hθ hi ht hn trunc o d0 dl)
  rw [← add_sub_add_comm, ← map_add, script_congr _ _ hl, script_congr _ _ hd] at d
  have h := ((i.r.on_moveIn (o - t) _).mpr (relax g (reserve_mono hn.le))).sub d
  rw [sub_sub_cancel] at h
  exact h

variable [AlignAPI] [LocatorAPI] [RowAPI] [LiftAPI]

lemma center_ward (hθ : θ.Valid) (hT : Span T) (hi : i.Motion T)
    (ht : t ∈ T) (hn : Deep θ n) (trunc o d0) {l}
    (hl : i.matchAt t l i.lc) :
    (i.playthrough n o d0 l (i.cam o (i.clip n trunc)) t).On (High θ i.r n) := by
  have d := consistent_center hθ hi ht hn trunc o d0 l
  rw [script_congr _ _ hl] at d
  have le : Cusp.reserve θ n ≤ burst θ := by
    karith [burst_reserve hθ, reserve_mono (θ := θ) hn.le, hn.large]
  have h := ((i.r.on_moveIn (o - t) _).mpr (relax (full_gain hθ hT hi ht d0) le)).sub d
  rw [sub_sub_cancel] at h
  exact h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Build
