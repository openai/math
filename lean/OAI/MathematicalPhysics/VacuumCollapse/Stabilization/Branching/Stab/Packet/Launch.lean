module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Packet.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet

open scoped Names

open_stabilization_methods

/-!
# Launching the rays

Actual single-page probes as sparks in the physical flux identity. Around
each point of the limiting support we also take a local *isotropic* zoom to
read Eulerian jets (including a velocity derivative).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Packet

open Branching.Frame SmoothBranching.Frame Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg _root_.Filter _root_.Set SmoothBranching.Micro
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed Cusp.Fast
sb_fix_matrix

structure Capsule (θ : Turf) where
  P : ℝ
  cut : ℝ
  i : Input θ

def wash : Ten ℝ →L[ℝ] Ten ℂ := LinearMap.toContinuousLinearMap {
  toFun := fun x i => x i
  map_add' := by intros; ext : 1; simp
  map_smul' := by intros; ext : 1; simp }

variable {θ : Turf}

namespace Capsule

variable (c : Capsule θ)

def w := c.i.view 0
def v := deriv c.i.view 0

def line (t : ℝ) := c.w + t • c.v

def scope : Scope where
  k := θ.a
  s := c.w.frame
  d := c.v.frame
  r := c.w.r
  P := c.P
  S := θ.S

structure Ready : Prop where
  turf : θ.Valid
  pos : 0 < c.P
  well : c.i.Well c.cut univ
  dv : DifferentiableAt ℝ c.i.view 0

abbrev r := c.i.r

abbrev Δ := c.scope.Δ
abbrev image := c.scope.image

@[simp] lemma line_zero : c.line 0 = c.w := by simp [line]
lemma line_deriv : HasDerivAt c.line c.v 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const c.v).const_add c.w)

lemma line_cd : ContDiff ℝ ∞ c.line :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private def frameL : View θ →L[ℝ] Slot θ.a :=
  (ContinuousLinearMap.fst ..).comp
    ((ContinuousLinearMap.fst ..).comp (ContinuousLinearMap.snd ..))

namespace Ready

variable {c} (hc : c.Ready)
include hc

lemma w : c.w.Well c.cut := hc.well.view (mem_univ _)

lemma bright : Bright θ c.r := hc.w.bright

lemma scope : c.scope.OK := by
  refine ⟨hc.w.ok, hc.bright.valid, hc.pos, ?_, ?_, hc.turf.oddS⟩
  · apply interior_maximal (t := Metric.ball 0 0.12) _ Metric.isOpen_ball
    · exact hc.w.small ⟨_, Metric.mem_closedBall_self hc.w.pos.le, rfl⟩
    · intro x hx
      exact le_trans (by simpa using (Metric.mem_ball.mp hx).le : ‖x‖ ≤ 0.12) (by norm_num)
  · change (θ.S : ℝ) - 1 < c.r.s - 1/2 - (c.r.α 0 + c.r.α 1)/2
    have hn := (abs_lt.mp hc.bright.near).1
    unfold Turf.Splan at hn
    linarith only [hn, hc.bright.valid.α_small 0, hc.bright.valid.α_small 1]

lemma frame : HasDerivAt c.i.frame c.v.frame 0 :=
  frameL.hasFDerivAt.comp_hasDerivAt _ hc.dv.hasDerivAt

lemma line_r (t) : (c.line t).r = c.r := by
  let L : View θ →L[ℝ] Rates := ContinuousLinearMap.fst ..
  have hz : L c.v = 0 :=
    (L.hasFDerivAt.comp_hasDerivAt _ hc.dv.hasDerivAt).unique
      (hasDerivAt_const 0 c.r)
  change L (c.w + t • c.v) = L c.w
  simp [hz]

end Ready

private abbrev Args (θ : Turf) := ℝ × V 3 × View θ

private def shift (n : ℕ) : Args θ := (c.Δ n, 0)

private def err (p : Page) (n : ℕ) (a : Args θ) :=
  View.leadError c.cut p (c.shift n + a)

/-- Strike in shifted variables, valid when the view has the capsule rate. -/
private def outer (p : Page) (n : ℕ) (a : Args θ) : Ten ℂ :=
  wash (c.r.vol a.1 • (c.err p n a +
    (a.2.2.J * (c.r.rot (-c.Δ n) * c.r.rot (-a.1))) *ᵥ Weyl.Dv θ.L p a.2.1))

private def auxArgs (n : ℕ) (z : V 4) : Args θ :=
  (-(z 0),
    c.r.dil (c.Δ n - z 0) * (c.line (z 0)).frame.inv (sp z),
    c.line (z 0))

/-- Flash calculation on a straight line through the slot/view
values (sufficient to compute the Cauchy pair). -/
private def shot (p : Page) (n : ℕ) (z : V 4) :=
  wash (flash θ c.cut (c.Δ n) p (z, c.line (z 0)))

private def head (p : Page) (R : Mat 2 2) (a : Args θ) :=
  wash (c.r.vol a.1 •
    ((a.2.2.J * (R * c.r.rot (-a.1))) *ᵥ Weyl.Dv θ.L p a.2.1))

private theorem vol_exp (t) :
    c.r.vol t = Real.exp ((t*c.r.κ)*(-c.r.m)) := by
  rw [Rates.vol, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

namespace Ready

variable {c} (hc : c.Ready)
include hc

private lemma args_seam (n y) :
    c.auxArgs n (tx 0 (c.image n y)) = (0,y,c.w) := by
  rw [auxArgs, tx_zero, sp_tx, line_zero, sub_zero, neg_zero]
  exact congrArg (fun z => (0,z,c.w)) (hc.scope.pre_image n y)

private lemma outer_eq (p : Page) (n) (z : V 4) (ho : (c.line (z 0)).frame.OK) :
    c.outer p n (c.auxArgs n z) = c.scope.wt 0 n • c.shot p n z := by
  simp only [outer, auxArgs, err, View.leadError, shift, Prod.fst_add, Prod.snd_add,
    zero_add, hc.line_r, shot, flash, ← sub_eq_add_neg]
  rw [dil_cancel_left, ho.X_inv, show -(c.Δ n - z 0) = -c.Δ n + - -z 0 by ring,
    Rates.rot_add, sub_add_cancel, smul_smul, map_smul]
  obtain e : c.r.vol (-z 0) * (c.r.vol (c.Δ n - z 0))⁻¹ = c.scope.wt 0 n := by
    rw [vol_exp, vol_exp, ← Real.exp_neg, ← Real.exp_add, Scope.wt]
    congr 1
    change _ = c.Δ n * ((c.r.m - _) * c.r.κ)
    push_cast
    ring
  rw [e]
where
  dil_cancel_left (r : Rates) (s) (y : V 3) : r.dil (-s) * (r.dil s * y) = y := by
    simpa using dil_cancel r (-s) y

variable {l : Filter ℕ} (hl : l ≤ atTop)
include hl

private lemma err_jet [FlashAPI] (p : Page) (z : V 3) (m) :
    TendsJet m (l ×ˢ 𝓝 z) (fun i => c.err p i.1)
      (fun i => (0,i.2,c.w)) (fun _ => 0) (0,z,c.w) := by
  have add (n y) : c.shift n + (0,y,c.w) = (c.Δ n,y,c.w) :=
    Prod.ext (add_zero _) (zero_add _)
  have cd (n y) : ContDiffAt ℝ ∞ (c.err p n) (0,y,c.w) :=
    ContDiffAt.comp _ (by
      rw [add]; exact FlashAPI.cd_lead hc.turf _ _ _ _ hc.w.toFine)
      (contDiffAt_const.add contDiffAt_id)
  refine ⟨contDiffAt_const, .of_forall fun _ => (cd _ _).of_le
    (WithTop.coe_le_coe.mpr le_top), ?_⟩
  intro k _
  obtain ⟨C,hC⟩ := FlashAPI.lead hc.turf hc.w.pos isCompact_singleton
    (show ∀ w ∈ ({c.w} : Set _), w.Fine by simpa using hc.w.toFine) k (‖z‖+1)
  have ht := (hc.scope.top.mono_left hl).comp (tendsto_fst (g := 𝓝 z))
  have hn : Tendsto (fun i : ℕ × V 3 =>
      Real.exp (-0.45 * θ.α * c.Δ i.1 * c.w.r.κ)) (l ×ˢ 𝓝 z) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((ht.const_mul_atTop_of_neg
      (mul_neg_of_neg_of_pos (by norm_num) (by unfold Turf.α; positivity))).atBot_mul_const
        hc.bright.valid.κ_pos)
  change Tendsto _ _ (𝓝 (iteratedFDeriv ℝ k (0 : Args θ → Ten ℝ) _))
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  have q := (hn.const_mul C).mul_const (Weyl.size (k + θ.S^4) p)
  rw [mul_zero, zero_mul] at q
  refine squeeze_zero_norm' ?_ q
  filter_upwards [ht.eventually (eventually_ge_atTop (-(‖z‖+1))),
    tendsto_snd.norm.eventually (ge_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))]
    with i hi hj
  unfold err
  simp only [iteratedFDeriv_comp_add_left, add]
  exact hC c.w rfl _ hi _ hj p

private lemma outer_jet [FlashAPI] [Cusp.TransportAPI]
    {R} (hr : Tendsto (fun n => c.r.rot (-c.Δ n)) l (𝓝 R))
    (p : Page) (z : V 3) (m) :
    TendsJet m (l ×ˢ 𝓝 z) (fun i => c.outer p i.1)
      (fun i => (0,i.2,c.w)) (c.head p R) (0,z,c.w) := by
  let F (b : Args θ × Mat 2 2 × Ten ℝ) :=
    wash (c.r.vol b.1.1 • (b.2.2 +
      (b.1.2.2.J * (b.2.1 * c.r.rot (-b.1.1))) *ᵥ Weyl.Dv θ.L p b.1.2.1))
  have hj := (Cusp.TransportAPI.smooth hc.turf hc.w.toFine).cd_J
  have cd : ContDiffAt ℝ ∞ F ((0,z,c.w),R,0) := by
    unfold F
    simp_rw [c.vol_exp]
    refine wash.contDiff.comp_contDiffAt _ ?_
    refine (((contDiffAt_fst.fst.mul contDiffAt_const).mul contDiffAt_const).exp).smul
      (contDiffAt_snd.snd.add ?_)
    apply ContDiffAt.matrix_mulVec
    · apply ContDiffAt.matrix_mul
      · exact hj.comp (((0,z,c.w),R,0) : Args θ × Mat 2 2 × Ten ℝ)
          contDiffAt_fst.snd.snd
      · apply ContDiffAt.matrix_mul contDiffAt_snd.fst
        have e := (Rates.contDiff_rot (k := ∞)).comp_contDiffAt
          (((0,z,c.w),R,0) : Args θ × Mat 2 2 × Ten ℝ)
          ((contDiffAt_const (c := c.r)).prodMk contDiffAt_fst.fst.neg)
        exact e
    · have e := ((Weyl.Dv θ.L p).smooth ⊤).comp_contDiffAt
        (((0,z,c.w),R,0) : Args θ × Mat 2 2 × Ten ℝ) contDiffAt_fst.snd.fst
      exact e
  have he := hc.err_jet hl p z m
  have hx : Tendsto (fun i : ℕ × V 3 => ((0 : ℝ),i.2,c.w))
      (l ×ˢ 𝓝 z) (𝓝 (0,z,c.w)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_snd.prodMk_nhds tendsto_const_nhds)
  refine (((TendsJet.id hx).prodMk
    ((TendsJet.const (hr.comp tendsto_fst)).prodMk he)).post
      (cd.of_le (WithTop.coe_le_coe.mpr le_top))).congr
      (.of_forall fun _ => .rfl) ?_
  exact .of_forall fun _ => by simp [F, head]

private lemma args_jet (z : V 3) (m) :
    Blows m (l ×ˢ 𝓝 z) (fun i h => c.auxArgs i.1
      (tx 0 (c.image i.1 i.2) + shrink c.r (c.Δ i.1) • h))
      (fun h => (0,z + (c.scope.ξ ⬝ᵥ h) • long,c.w)) := by
  let s (t) := (c.line t).frame
  have s0 : s 0 = c.w.frame := by simp [s]
  have cd : ContDiff ℝ ∞ s := frameL.contDiff.comp c.line_cd
  have dv : HasDerivAt s c.v.frame 0 :=
    frameL.hasFDerivAt.comp_hasDerivAt _ c.line_deriv
  have he (i : ℕ × V 3) : c.image i.1 i.2 =
      (s 0).X (c.r.dil (-c.Δ i.1) * i.2) := by rw [s0]; rfl
  have top : Tendsto (fun i => c.Δ i.1) (l ×ˢ 𝓝 z) atTop :=
    (hc.scope.top.mono_left hl).comp tendsto_fst
  have bx := chart_zoom top tendsto_snd hc.bright.valid he (s0 ▸ hc.w.ok)
    cd.contDiffAt dv m
  rw [s0] at bx
  have bt : Blows m (l ×ˢ 𝓝 z)
      (fun i (h : V 4) => (tx 0 (c.image i.1 i.2) + shrink c.r (c.Δ i.1) • h) 0)
      (fun _ => 0) := by
    simp only [Pi.add_apply, tx_zero, zero_add, Pi.smul_apply]
    simpa using! (TendsJet.const ((shrink_tends hc.bright.valid).comp top)).smul
      (((contDiff_apply (n := (m:ℕ∞ω)) ℝ ℝ (0 : Fin 4)).contDiffAt).tendsJet
        (tendsto_const_nhds (x := (0 : V 4))))
  have d : ContDiff ℝ m c.r.dil :=
    contDiff_pi.mpr fun i => (contDiff_id.mul contDiff_const).exp
  apply (bt.neg.prodMk (((bt.neg.post d.contDiffAt).mul bx).prodMk
    (bt.post (c.line_cd.contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top))))).congr
  · refine .of_forall fun i => .of_forall fun h => ?_
    simp only [unchart, sp_tx, s, auxArgs, ← mul_assoc, ← Rates.dil_add, neg_add_eq_sub]
  · exact .of_forall fun h => by simp only [neg_zero, Rates.dil_zero, line_zero, one_mul]; rfl

end Ready

variable [Engine]

/-- The real probe. -/
def page (p : Page) (n : ℕ) :=
  c.i.play c.cut c.P (Pi.single (n:ℤ) p)

def spark (p : Page) (K : Set (V 3)) (R : Mat 2 2) : Spark (Ten ℂ) where
  x n z := wash (c.page p n 0 z)
  y n z := wash ((c.page p n).dt 0 z)
  K := K
  lead j z := wash ((c.w.J * R) *ᵥ Weyl.Dv (j + θ.L) p z)

namespace Ready

variable {c} (hc : c.Ready)
include hc

private lemma shows [FlashAPI] [Cusp.TransportAPI] {l : Filter ℕ}
    (hl : l ≤ atTop) {R} (hr : Tendsto (fun n => c.r.rot (-c.Δ n)) l (𝓝 R))
    (p K z) :
    ((c.spark p K R).swell c.scope l z).Shows
      (fun i => tx 0 (c.image i.1 i.2)) c.scope.ξ 0
      (fun i => c.shot p i.1) 1 := by
  intro m
  apply ((hc.args_jet hl z m).andThen
    ((hc.outer_jet hl hr p z m).congr_point
      (.of_forall fun i => by simp [hc.args_seam]) (by simp))).congr
  · refine .of_forall fun i => ?_
    let t (h : V 4) := (tx 0 (c.image i.1 i.2) + shrink c.r (c.Δ i.1) • h) 0
    have t0 : t 0 = 0 := by simp [t]
    have ct : Continuous t := by unfold t; fun_prop
    have tl := c.line_cd.continuous.continuousAt.tendsto.comp (ct.tendsto 0)
    rw [t0, line_zero] at tl
    filter_upwards [tl.eventually hc.w.eventually] with h hh
    exact hc.outer_eq p i.1 _ hh.ok
  · exact .of_forall fun h => by simp [head, vol_exp, Spark.swell, spark]

variable [FlashAPI]

omit [Engine] in
private lemma shot_cd (p : Page) (n x) :
    ContDiffAt ℝ ∞ (c.shot p n) (tx 0 x) := by
  unfold shot
  refine wash.contDiff.comp_contDiffAt _ ?_
  have cp : ContDiffAt ℝ ∞ (fun z : V 4 => (z,c.line (z 0))) (tx 0 x) :=
    contDiffAt_id.prodMk (c.line_cd.comp_contDiffAt _ (contDiff_apply ℝ ℝ _).contDiffAt)
  refine ContDiffAt.comp (g := flash θ c.cut (c.Δ n) p) _ ?_ cp
  simpa using FlashAPI.cd hc.turf c.cut (c.Δ n) p (tx 0 x) hc.w.toFine

omit [Engine] in
private lemma shot_vanish {p : Page} {n x}
    (hx : c.scope.pre n x ∉ tsupport p) :
    c.shot p n =ᶠ[𝓝 (tx 0 x)] 0 := by
  have h := FlashAPI.vanish hc.turf c.cut (c.Δ n) (p := p)
    (z := tx 0 x) hc.w.toFine (by simpa only [sp_tx, tx_zero, sub_zero])
  have cp : Tendsto (fun z : V 4 => (z,c.line (z 0))) (𝓝 (tx 0 x)) (𝓝 (tx 0 x,c.w)) := by
    simpa using! (continuous_id.prodMk
      (c.line_cd.continuous.comp (continuous_apply 0))).tendsto (tx 0 x)
  filter_upwards [cp.eventually h] with y hy
  rw [shot, hy]
  simp

variable [EmitAPI]

private lemma pair {p : Page} {R : ℝ} (hR : 0 < R) (hp : Page.In R p)
    (n) {x : V 3} (hx : ‖x‖ ≤ 0.6) :
    wash (c.page p n 0 x) = c.shot p n (tx 0 x) ∧
    wash ((c.page p n).dt 0 x) = pd 0 (c.shot p n) (tx 0 x) := by
  let f := flash θ c.cut (c.Δ n) p
  have eqn (t) : c.page p n t x = f (tx t x,c.i.view t) := by
    rw [page, EmitAPI.play, emit_single hc.turf hc.pos hR hp
      (by simpa only [sp_tx]) (hc.well.view (mem_univ _))]
    rw [Int.cast_natCast]; rfl
  let a := (tx 0 x,c.w)
  let d := ((tx 1 0 : V 4), c.v)
  have ht := (hasDerivAt_id' (0:ℝ)).tx (hasDerivAt_const _ x)
  have hf : HasFDerivAt f (fderiv ℝ f a) a :=
    ((FlashAPI.cd hc.turf _ _ _ _ hc.w.toFine).differentiableAt (by decide)).hasFDerivAt
  have hy : (c.page p n).dt 0 x = fderiv ℝ f a d := by
    rw [Ground.dt, funext eqn]
    exact (hf.comp_hasDerivAt 0 (ht.prodMk hc.dv.hasDerivAt)).deriv
  have hline : HasDerivAt (fun t => f (tx t x,c.line t)) (fderiv ℝ f a d) 0 :=
    hf.comp_hasDerivAt_of_eq _ (ht.prodMk c.line_deriv) (by simp [a])
  have hs : HasDerivAt (fun t => c.shot p n (tx t x)) (wash (fderiv ℝ f a d)) 0 :=
    wash.hasFDerivAt.comp_hasDerivAt _ hline
  constructor
  · rw [eqn, shot, tx_zero, line_zero]; rfl
  · have e : (Pi.single 0 1 : V 4) = tx 1 0 := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hy,pd,e]
    have hu := (((hc.shot_cd p n x).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht rfl)
    exact hs.unique hu

omit hc [EmitAPI] [FlashAPI] in
private lemma jet (p K R j z) (t : ℝ) :
    HasDerivAt (fun t => (c.spark p K R).lead j (z+t•long))
      ((c.spark p K R).lead (j+1) (z+t•long)) t := by
  have hx : HasDerivAt (fun t => z+t•long) long t := by
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const long).const_add z
  simp only [spark]
  rw [show j+1+θ.L = 1+(j+θ.L) by omega, Weyl.Dv_add 1, Weyl.Dv_one, Weyl.D1_apply]
  have e := ((Weyl.Dv (j+θ.L) p).differentiableAt).hasFDerivAt.comp_hasDerivAt t hx
  exact (wash.comp (c.w.J*R).mulVecLin.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t e

omit [EmitAPI] [FlashAPI] in
private lemma ok {l : Filter ℕ} (hl : l ≤ atTop) (p K R z) :
    ((c.spark p K R).swell c.scope l z).OK where
  small := ((shrink_tends hc.scope.rates).comp hc.scope.top).comp (tendsto_fst.mono_right hl)
  shift j i := by
    simp only [Spark.swell, Scope.wt, shrink, ← Real.exp_add]
    congr 1; push_cast; ring
  jet := fun j t => jet (c := c) p K R j z t

omit hc [Engine] [FlashAPI] [EmitAPI] in
private lemma paper {f : V 3 → Ten ℂ} (hp : TPer f)
    (h : ∀ x ∈ cell, ContDiffAt ℝ ∞ f x) : Paper f := by
  refine ⟨hp, contDiff_iff_contDiffAt.mpr fun x => ?_⟩
  obtain ⟨y,hy,k,rfl⟩ := cell_repr x
  have hc : ContDiffAt ℝ ∞ (f ∘ (fun x => x - grid k)) (y + grid k) :=
    ContDiffAt.comp _ (by simpa using h y hy) (contDiffAt_id.sub contDiffAt_const)
  refine hc.congr_of_eventuallyEq (.of_forall fun z => ?_)
  simpa using! hp (z-grid k) k

lemma sent [Cusp.TransportAPI] {l : Filter ℕ}
    (hl : l ≤ atTop) {R} (hr : Tendsto (fun n => c.r.rot (-c.Δ n)) l (𝓝 R))
    {p : Page} {r : ℝ} (hrp : 0 < r) (hp : Page.In r p)
    {K} (hK : IsCompact K) (hk : tsupport p ⊆ K) :
    (c.spark p K R).Sent c.scope l := by
  let s := c.spark p K R
  have per n : (c.page p n).Per univ :=
    (EmitAPI.foot hc.turf hc.pos hc.well 0 _ 0).1.per
  have both (n x) (hx : x ∈ cell) :
      s.x n =ᶠ[𝓝 x] (fun y => c.shot p n (tx 0 y)) ∧
      s.y n =ᶠ[𝓝 x] (fun y => pd 0 (c.shot p n) (tx 0 y)) := by
    apply eventually_and.mp
    have h : ‖x‖ < 0.6 := lt_of_le_of_lt (show ‖x‖ ≤ 1/2 from hx) (by norm_num)
    filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds h)] with y hy
    exact hc.pair hrp hp n hy
  have inside z : ∀ᶠ i in l ×ˢ 𝓝 z, c.image i.1 i.2 ∈ cell :=
    ((hc.scope.tends z).mono_left (Filter.prod_mono hl le_rfl)).eventually
      (mem_interior_iff_mem_nhds.mp hc.scope.inside)
  have txcd : ContDiff ℝ ∞ (fun y : V 3 => tx 0 y) :=
    contDiff_const.tx contDiff_id
  refine ⟨hK, ?_, ?_, ?_, jet p K R, ?_, ?_⟩
  · intro n
    refine paper (fun x k => congrArg wash (per n 0 trivial x k)) (fun x hx => ?_)
    exact ((hc.shot_cd p n x).comp x txcd.contDiffAt).congr_of_eventuallyEq (both n x hx).1
  · intro n
    refine paper (fun x k => ?_) (fun x hx => ?_)
    · simp only [spark, Ground.dt]
      rw [funext (fun t => per n t trivial x k)]
    · have h := (hc.shot_cd p n x).pds [0] (m := ∞) (by simp)
      exact (h.comp x txcd.contDiffAt).congr_of_eventuallyEq (both n x hx).2
  · intro n x hx h
    have e := hc.shot_vanish (n := n) (x := x) (fun hm => h (hk hm))
    exact ⟨(both n x hx).1.trans (e.comp_tendsto txcd.continuous.continuousAt),
      (both n x hx).2.trans (((e.pds [0]).trans
        (.of_forall fun _ => pds_zero)).comp_tendsto txcd.continuous.continuousAt)⟩
  · intro z
    apply (hc.shows hl hr p K z).slice.congr
    exact (inside z).mono fun i hi => (both _ _ hi).1.symm
  · intro z
    have h := (hc.shows hl hr p K z).step (hc.ok hl p K R z) 0
    rw [mul_one] at h
    exact h.slice.congr ((inside z).mono fun i hi => (both _ _ hi).2.symm)

end Ready

/-- The visible directions at the source (as a real subspace suffices). -/
def beams : Set (Ten ℂ) := Set.range (fun v => wash (c.w.J *ᵥ v))

/-- Sparks whose Cauchy data are genuine probes. -/
def pool : Set (Spark (Ten ℂ)) :=
  {s | ∃ p, Page.Built θ p ∧
    (∀ n x, s.x n x = wash (c.page p n 0 x)) ∧
    ∀ n x, s.y n x = wash ((c.page p n).dt 0 x)}

omit [Engine] in
private lemma in_box {K : Set (V 3)} (h : IsCompact K)
    (ha : ∀ z ∈ K, sp z ≠ 0) :
    ∃ r > 0, K ⊆ Page.box r := by
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨D,hD⟩ := h.exists_bound_of_continuousOn
    (Packet.continuous_sp.norm.continuousOn.inv₀ (fun x hx => norm_ne_zero_iff.mpr (ha x hx)))
  let r := max 1 (max C D)
  have hp : 0 < r := lt_of_lt_of_le one_pos (le_max_left ..)
  refine ⟨r,hp, fun z hz => ⟨⟨?_,?_⟩,?_⟩⟩
  · exact (inv_le_comm₀ hp (norm_pos_iff.mpr (ha z hz))).mpr
      (((le_abs_self _).trans (hD _ hz)).trans (le_trans (le_max_right ..) (le_max_right ..)))
  · exact (pi_norm_le_iff_of_nonempty _).mpr fun i =>
      (norm_le_pi_norm z _).trans ((hC _ hz).trans
        (le_trans (le_max_left ..) (le_max_right ..)))
  · exact (norm_le_pi_norm z 0).trans ((hC _ hz).trans
      (le_trans (le_max_left ..) (le_max_right ..)))

omit [Engine] in
private lemma dv_scalar (f : SchwartzMap (V 3) ℝ) (j) :
    (Weyl.Dv j f : V 3 → ℝ) = (derive long)^[j] f := by
  induction j with
  | zero => rw [Weyl.Dv_zero]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← ih, add_comm, Weyl.Dv_add, Weyl.Dv_one]
    exact funext (Weyl.D1_apply 0 _)

omit [Engine] in
private lemma rot (l : Ultrafilter ℕ) :
    ∃ R : Mat 2 2,
      Tendsto (fun n => c.r.rot (-c.Δ n)) (l : Filter ℕ) (𝓝 R) ∧
      R * Rᵀ = 1 := by
  obtain ⟨R,_,h⟩ := (isCompact_closedBall (0 : Mat 2 2) 1).ultrafilter_le_nhds
    (l.map (fun n => c.r.rot (-c.Δ n)))
    (le_principal_iff.mpr (show ∀ᶠ n in (l : Filter ℕ), _ from
      .of_forall fun n => by simpa using c.r.norm_rot_le (-c.Δ n)))
  change Tendsto (fun n => c.r.rot (-c.Δ n)) (l : Filter ℕ) (𝓝 R) at h
  refine ⟨R, h, tendsto_nhds_unique ?_ (tendsto_const_nhds (f := (l : Filter ℕ)))⟩
  have hc : Continuous (fun r : Mat 2 2 => r * rᵀ) := by fun_prop
  exact (hc.continuousAt.tendsto.comp h).congr (fun n => by
    simp only [Function.comp_apply]
    rw [Rates.rot_transpose, Rates.rot_mul_neg])

variable [EmitAPI] [FlashAPI] [Cusp.TransportAPI]

theorem Ready.fleet {c} (hc : Ready (θ := θ) c)
    {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) :
    Fleet c.scope l c.pool c.beams := by
  obtain ⟨R,ht,hR⟩ := c.rot l
  refine ⟨θ.S + θ.L + θ.μ, ?_⟩
  rintro _ ⟨v,rfl⟩ f hf hk ha
  let L := ContinuousLinearMap.toSpanSingleton ℝ (Rᵀ *ᵥ v)
  let g := hk.toSchwartzMap hf
  let q : Page := SchwartzMap.postcompCLM L g
  have hs : Function.support q ⊆ tsupport f := by
    intro x hx
    apply subset_closure
    change g x ≠ 0
    intro hx0
    exact hx (show L (g x) = 0 from hx0 ▸ map_zero _)
  have hs' : tsupport q ⊆ tsupport f := closure_minimal hs (isClosed_tsupport _)
  let p := Page.long θ q
  have hp : Page.Built θ p := by
    obtain ⟨r,hr,he⟩ := in_box hk ha
    exact ⟨r,hr,q,hs.trans he,rfl⟩
  obtain ⟨r,hr,hpr⟩ := hp.exists_in
  refine ⟨c.spark p (tsupport f) R, ⟨p,hp,fun _ _ => rfl,fun _ _ => rfl⟩,
    hc.sent hl ht hr hpr hk ((Page.tsupport_long ..).trans hs'), rfl, ?_⟩
  intro z
  change wash ((c.w.J * R) *ᵥ Weyl.Dv (θ.S + θ.L) (Weyl.Dv θ.μ q) z) = _
  rw [← Weyl.Dv_add]
  have e (j) : Weyl.Dv j q z = ((derive long)^[j] f z) • (Rᵀ *ᵥ v) := by
    have := congrArg (fun p : Page => p z) (Weyl.Dp_post (Pi.single 0 j) L g)
    change Weyl.Dv j q z = L (Weyl.Dv j g z) at this
    rw [this, dv_scalar]
    rfl
  rw [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hR, Matrix.mul_one, map_smul]

end Capsule

/-! ## Visibility -/

lemma wash_mul (A : Matrix SymIx SymIx ℝ) (x) :
    wash (A *ᵥ x) = (A.map Complex.ofReal) *ᵥ wash x := by
  ext i
  change ((A *ᵥ x) i : ℂ) = ∑ j, (A i j : ℂ) * (x j : ℂ)
  simp [Matrix.mulVec, dotProduct]

private lemma wash_test (A : Matrix SymIx SymIx ℝ) (v) :
    ((A.map Complex.ofReal)ᴴ *ᵥ v) = 0 ↔
    ∀ x, star v ⬝ᵥ wash (A *ᵥ x) = 0 := by
  have he := Matrix.star_mulVec (A.map Complex.ofReal)ᴴ v
  rw [Matrix.conjTranspose_conjTranspose] at he
  simp only [wash_mul, Matrix.dotProduct_mulVec, ← he]
  constructor
  · intro h x; rw [h, star_zero, zero_dotProduct]
  · intro h
    rw [← star_eq_zero]
    ext i
    have e : wash (Pi.single i 1) = Pi.single i 1 := by
      ext j; change (((Pi.single i 1 : Ten ℝ) j) : ℂ) = _
      by_cases he : j=i <;> simp [he]
    simpa [e] using h (Pi.single i 1)

private lemma decompose {w : View θ} (hw : w.Fine) (hf : w.LiftFacts) (x) :
    ∃ y z, Reduced.proj1 w.u w.ζ *ᵥ x =
      w.J *ᵥ y + Reduced.proj0 w.u w.ζ *ᵥ z := by
  have hz : w.ζ ≠ 0 := by
    intro he
    have := hf.mixed; simp [View.mixed, he] at this
  let t := Reduced.proj1 w.u w.ζ *ᵥ x
  let y := w.π *ᵥ t
  let z := t - w.J *ᵥ y
  refine ⟨y,z,?_⟩
  have ht : w.lor *ᵥ t = 0 := by
    have h0 : w.lor * Reduced.proj0 w.u w.ζ = 0 := by
      change w.lor * (w.gauge * w.back) = 0
      rw [← Matrix.mul_assoc, hf.lor_gauge, Matrix.zero_mul]
    have h2 : w.lor * Reduced.proj2 w.u w.ζ = w.lor := Reduced.sC_proj2 hw.good hz
    rw [show t = _ from rfl, Matrix.mulVec_mulVec, Reduced.proj1,
      Matrix.mul_sub, Matrix.mul_sub, h0,h2]
    simp
  have hl : w.lor *ᵥ z = 0 := by simp [z, Matrix.mulVec_sub, ht,
    Matrix.mulVec_mulVec, hf.lor_J]
  have hp : w.π *ᵥ z = 0 := by
    unfold z
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec y w.π w.J, hf.π_J, Matrix.one_mulVec,
      show y = w.π *ᵥ t from rfl, sub_self]
  have e := hf.gauge_of z hl hp
  rw [Matrix.mulVec_mulVec] at e
  change t = w.J *ᵥ y + (w.gauge * w.back) *ᵥ z
  rw [e]; exact (add_sub_cancel ..).symm

namespace Capsule

variable {c : Capsule θ}

lemma Ready.visible [Cusp.TransportAPI] (hc : c.Ready)
    (F : FlagCocycle SymIx Ang) (x : Ang)
    (h0 : F.p x 0 = ((Reduced.proj0 c.w.u c.w.ζ).map Complex.ofReal)ᴴ)
    (h1 : F.p x 1 = ((Reduced.proj1 c.w.u c.w.ζ).map Complex.ofReal)ᴴ) :
    Visible F x c.beams := by
  intro v hv hm
  rw [h0,wash_test] at hv
  rw [h1,wash_test]
  intro t
  obtain ⟨y,z,e⟩ := decompose hc.w.toFine (Cusp.TransportAPI.facts hc.turf hc.w.toFine) t
  rw [e,map_add,dotProduct_add,hv,add_zero]
  exact hm _ ⟨y,rfl⟩

lemma ready_of_reg (ht : θ.Valid) (hP : 0 < c.P)
    (hw : c.i.Well c.cut univ) (hb : c.i.Class 1 univ)
    (hq : c.i.QClass 1 univ) : c.Ready := by
  have hz := mem_univ (0:ℝ)
  exact ⟨ht,hP,hw,(Input.hdr_view (hb.tip hz)
    ((hq _ hz).differentiableAt (by decide)).hasDerivAt).differentiableAt⟩

open SmoothBranching.Geometry

structure Seat (c : Capsule θ) (a : Axis) : Prop where
  ready : c.Ready
  axis : a.Good
  period : c.P = a.P
  order : a.a = θ.a
  metric : c.i.met = a.g
  κ : c.r.κ = a.κ
  match_zoom : Sheet.Matched a.h a.g a.P a.src a.sink c.r c.i.frame

namespace Seat

variable {a : Axis} (h : c.Seat a)
include h

lemma tip : c.scope.tip = a.source.1 :=
  congrArg Prod.fst h.match_zoom.red

lemma scan [Sheet.ZoomGentleAPI] [Sheet.RayAPI] {t} (ht : Tube.Good t a) :
    ∃ D, Scan.Good D a t ∧ D.image = c.scope.image := by
  unfold Scope.image
  rw [show c.scope.P = a.P from h.period]
  exact h.axis.scan h.match_zoom h.κ ht

lemma slow [Sheet.PoleAPI] [Frame.ReadingAPI] : a.slow = c.r.b := by
  obtain ⟨w,hw⟩ := h.axis.pole.laws.red
  have hz := h.match_zoom.aligned.facts.red
  rw [h.match_zoom.red] at hz
  rw [h.order] at hw
  exact congrArg Rates.b (hz.facts.unique hw)

lemma rate [Sheet.PoleAPI] [Frame.ReadingAPI] {t} (ht : Tube.Good t a) :
    c.scope.shrinkStep = Real.exp (-a.P * indicial θ.S a.κ a t a.src) := by
  have e : c.scope.rate = indicial θ.S a.κ a t a.src := by
    rw [indicial, ht.log_src, mul_div_cancel_right₀ _ h.axis.P_pos.ne',
      halfRate, ← h.κ, h.slow]
    change (c.r.κ + c.r.b _ + c.r.b _ + (c.r.m-θ.S)*c.r.κ) = _
    linear_combination h.ready.bright.valid.κ_mul_m
  rw [Scope.shrinkStep, e, show c.scope.P = _ from h.period]

lemma ζ [InstantAPI] : c.scope.ξ = c.w.ζ := by
  have hf := h.ready.frame
  have hg := h.match_zoom.aligned.good 0
  have hz := hf.unique (h.match_zoom.aligned.hasDerivAt 0)
  have hpt := (InstantAPI.kinematic (by
    exact (by decide : 2 ≤ 100).trans h.ready.bright.valid.large)
      hg hf (congrArg Slot.X hz)).pt
  have vel : c.v.frame.X 0 =
      Bichar.vel (a.g (tx 0 (c.w.frame.X 0))) c.w.frame.ray.2 := by
    have hv := ((hasDerivAt_id' _).tx
      (lin_hasDerivAt (Slot.lin_X 0) hf)).unique hpt
    exact congrArg sp hv
  change tx (-(c.w.frame.ray.2 ⬝ᵥ c.v.frame.X 0)) _ = _
  have e : c.w.frame.ray.2 ⬝ᵥ c.v.frame.X 0 =
      Bichar.ham (a.g (tx 0 (c.w.frame.X 0))) c.w.frame.ray.2 := by
    rw [vel]
    exact Bichar.dot_vel hg.reg.sliced (hg.ok.normal_ne _)
  rw [e]
  change Bichar.wav _ c.w.frame.ray.2 = _
  rw [← h.metric, Input.met, Reduced.decode, Bichar.wav_scale (Real.exp_pos _)]
  rfl

lemma cov :
    ∃ r : ℝ, 0 < r ∧ Bichar.cov a.g 0 a.source = r • c.w.ζ := by
  rw [show a.source = Bichar.normed c.w.frame.ray from h.match_zoom.red.symm]
  have hp : 0 < (rad c.w.frame.ray.2)⁻¹ := inv_pos.mpr (rad_pos_iff.mpr (h.ready.w.ok.normal_ne 0))
  refine ⟨_, hp, ?_⟩
  change Bichar.wav _ ((rad c.w.frame.ray.2)⁻¹ • c.w.frame.ray.2) = _
  rw [Bichar.wav_smul _ _ hp.le, ← h.metric, Input.met, Reduced.decode,
    Bichar.wav_scale (Real.exp_pos _)]
  rfl

lemma in_lamp [InstantAPI] {α : V 3 → ℂ} {v : V 3 → V 3}
    (va : ContDiff ℝ 10 α) (vv : ContDiff ℝ 10 v) (pa : TPer α) (pv : TPer v)
    (hn : α a.source.1 ≠ 0)
    (ne : v a.source.1 ⬝ᵥ a.source.2 ≠
      - Bichar.ham (a.g (tx 0 a.source.1)) a.source.2) :
    Lamp c.scope α v := by
  refine ⟨vv,va,pv,pa,h.tip.symm ▸ hn, ?_⟩
  rw [h.tip,h.ζ, sub_ne_zero]
  obtain ⟨r,_,e⟩ := h.cov
  intro he
  apply ne
  suffices v a.source.1 ⬝ᵥ sp (Bichar.cov a.g 0 a.source) =
      Bichar.cov a.g 0 a.source 0 by exact this
  rw [e, sp_smul, Pi.smul_apply, dotProduct_smul, ← he]

end Seat

/-- Flux criterion for a model at actual cusp inputs.
The remaining flux hypothesis is testing at seam data whose displacement
and velocity are the indicated probes (can use the spark properties, e.g.
smallness of lower derivatives, in verifying it). -/
theorem Seat.flux [Sheet.PoleAPI] [Sheet.RayAPI] [Sheet.ZoomGentleAPI]
    [Frame.ReadingAPI] [Frame.InstantAPI]
    [TraceAPI] [Engine] [EmitAPI] [FlashAPI] [Cusp.TransportAPI]
    {a : Axis} (h : c.Seat a)
    {t F} {s : Singular SymIx} (hm : Model a t F s)
    (sharp : ∀ x, x ≠ a.S →
      F.Sharp (Real.exp (-a.P * indicial θ.S a.κ a t a.src)) a.N x)
    (h0 : F.p a.N 0 =
      ((Reduced.proj0 (c.i.u 0 a.source.1) (Bichar.cov a.g 0 a.source)).map Complex.ofReal)ᴴ)
    (h1 : F.p a.N 1 =
      ((Reduced.proj1 (c.i.u 0 a.source.1) (Bichar.cov a.g 0 a.source)).map Complex.ofReal)ᴴ)
    {α : V 3 → ℂ} {v : V 3 → V 3}
    (va : ContDiff ℝ 10 α) (vv : ContDiff ℝ 10 v) (pa : TPer α) (pv : TPer v)
    (hn : α a.source.1 ≠ 0)
    (ne : v a.source.1 ⬝ᵥ a.source.2 ≠
      - Bichar.ham (a.g (tx 0 a.source.1)) a.source.2)
    (test : ∀ l : Filter ℕ, l ≤ atTop → ∀ p ∈ c.pool, p.Sent c.scope l →
      Tendsto (fun n => pair (multiply α (s.y s.P)) (vanalyze (p.run (θ.S/2) v n)))
        l (𝓝 0)) :
    Fits (vsob (29/100)) (s.y s.P) := by
  obtain ⟨D, hd, he⟩ := h.scan hm.tube
  have hz : c.i.u 0 a.source.1 = c.w.u := by rw [← h.tip]; rfl
  obtain ⟨r,hr,eqn⟩ := h.cov
  rw [hz,eqn,Reduced.proj0_smul _ hr.ne'] at h0
  rw [hz,eqn,Reduced.proj1_smul _ hr.ne'] at h1
  have hl : ((Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) ≤ atTop :=
    Ultrafilter.of_le _
  exact (h.ready.fleet hl).visible h.ready.scope hl hm hd he
    (by rw [h.rate hm.tube]; exact sharp)
    (h.ready.visible _ _ h0 h1)
    (h.in_lamp va vv pa pv hn ne) (test _ hl)

end Capsule

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Packet
