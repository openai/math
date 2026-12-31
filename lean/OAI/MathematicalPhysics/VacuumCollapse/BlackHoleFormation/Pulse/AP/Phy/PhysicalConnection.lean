module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Bundle.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalTractor
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalCoords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeCurv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.CR
import all Mathlib.Basic.Complex.Basic

/-!
# AP fields as a tractor connection

Criterion identifying the tractor curvature `Curved`, construction
of the tractor connection `conn`, equivalence of that criterion with
the AP curvature equations, and descent to the physical vacuum
equation (`ricci_pg`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Tractor curvature criterion

`Curved` prescribes the full tractor curvature in terms of a scale w
and a Weyl spinor (the AP curvature prescription). At nonzero scale:

* It implies normality. The horizontal trace uses the trace-freeness
  of the Weyl model; the other directions use annihilation of the
  distinguished line and scale tractor.
* In normal geometry it identifies the spinor with the projection of
  w⁻¹ times the Weyl tensor.
* Conversely, normality and annihilation of the scale tractor ensure
  `Curved` with this choice of spinor.
-/

section Curved
open scoped SmoothBranching.VRing

open SmoothBranching.Cartan _root_.Filter
open scoped Topology
open SmoothBranching.Cartan renaming X → XX, pair → τ

/-! ### Weyl reconstruction

At η, verify trace-freeness of `model` and that every Weyl tensor equals the
model of its projection, by finite linear algebra directly. Transfer to
other frames using CEFE curvature lemmas.
-/

open SmoothBranching.CEFE (ricContract AlgebraicCurv ricContract_pull)

private lemma ric_eta (d : T4 4) :
    ricContract (eta 4) d =
      Matrix.of (fun j l => -d 0 j 0 l + d 1 j 1 l + d 2 j 2 l + d 3 j 3 l) := by
  unfold ricContract
  rw [inv_eta]
  simp [eta, Fin.sum_univ_four]

private lemma trace_model (ψ : Spinor) :
    ricContract (eta 4) (model ψ) = 0 := by
  rw [ric_eta]
  vring

private lemma model_project {d : T4 4} (hd : AlgebraicCurv d)
    (ht : ricContract (eta 4) d = 0) :
    model (project d) = d := by
  have hl : d = fun i j k l => -d j i k l := by
    funext i j k l
    exact hd.left ..
  have hr : d = fun i j k l => -d i j l k := by
    funext i j k l
    exact hd.right ..
  have hc : (fun i j k l => d i j k l + d i k l j + d i l j k) = 0 := by
    funext i j k l
    exact hd.cyclic ..
  rw [ric_eta] at ht
  show model (project d) = d
  vring_mod [hl, hr, hc, ht]

private lemma reconstruct {m : Mat 4 4} {d : T4 4} (hm : m.det ≠ 0)
    (hd : AlgebraicCurv d) (ht : ricContract (pull (eta 4) m) d = 0) :
    pull4 (model (project (pull4 d m⁻¹))) m = d := by
  have hi : (m⁻¹).det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hm
  have h := ricContract_pull (pull (eta 4) m) d hi
  rw [← pull_mul, mat_mul_inv hm, pull_one, ht, pull, mul_zero, zero_mul] at h
  rw [model_project (hd.pull4 _) h, ← pull4_mul, mat_inv_mul hm, pull4_one]

private lemma ric_scale (g : Mat 4 4) (d : T4 4) (r : ℝ) :
    ricContract g (r • d) = r • ricContract g d := by
  ext
  simp only [ricContract, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (g⁻¹ _ _) r, Finset.mul_sum]

private lemma curv_scale {d : T4 4} (h : AlgebraicCurv d) (r : ℝ) :
    AlgebraicCurv (r • d) where
  left i j k l := by simp only [Pi.smul_apply]; rw [h.left, smul_neg]
  right i j k l := by simp only [Pi.smul_apply]; rw [h.right, smul_neg]
  cyclic i j k l := by simp only [Pi.smul_apply, ← smul_add, h.cyclic, smul_zero]
  exch i j k l := by simp only [Pi.smul_apply]; rw [h.exch]

/-! ### AP curvature test -/

def entry (a : Fiber) (w : ℝ) (ψ : Spinor) (i j : Fin 4) : Mat 6 6 :=
  enc w (cap w (hank ψ (biv
    (unpack ((coframe a).col i)) (unpack ((coframe a).col j)))))

def Curved (A : Cartan.Conn) (z : V 4) (w : ℝ) (ψ : Spinor) : Prop :=
  ∀ i j, Cartan.F A z i j = entry (A z) w ψ i j

lemma pair_entry {a : Fiber} (ha : Good a) (w : ℝ) (ψ : Spinor)
    (l k i j : Fin 4) :
    τ (e a l) (entry a w ψ i j *ᵥ e a k) =
      w * pull4 (model ψ) (coframe a) l k i j :=
  entry_enc ψ w (ha.sk l).mulVec_X_zero (ha.sk k).mulVec_X_zero _ _

variable {A : Cartan.Conn} {z : V 4} {w : ℝ} {ψ : Spinor}

lemma ext_null {a : Fiber} (ha : Good a) (hw : w ≠ 0) {v : V 6}
    (hx : τ XX v = 0) (hs : τ (scale w) v = 0) (he : ∀ i, τ (e a i) v = 0) :
    v = 0 := by
  have h := ha.basis.eq_smul hx he
  rw [h, Cartan.pair_smul_right, Cartan.pair_X_right, scale_top] at hs
  rw [h, (mul_eq_zero.mp hs).resolve_right hw, zero_smul]

lemma entry_unique {a : Fiber} (ha : Good a) (hw : w ≠ 0)
    {i j : Fin 4} {f : Mat 6 6} (hf : skew f)
    (hx : f *ᵥ XX = 0) (hs : f *ᵥ scale w = 0)
    (he : ∀ l k, τ (e a l) (f *ᵥ e a k) =
      w * pull4 (model ψ) (coframe a) l k i j) :
    f = entry a w ψ i j := by
  have hg : skew (entry a w ψ i j) := enc_skew ..
  have hgx : entry a w ψ i j *ᵥ XX = 0 := enc_cap_X ..
  have hgs : entry a w ψ i j *ᵥ scale w = 0 := enc_scale ..
  apply ha.basis.skew_ext hf hg (hx.trans hgx.symm)
  intro k
  apply sub_eq_zero.mp
  apply ext_null ha hw
  · rw [Cartan.pair_sub_right, hf.pair_right, hg.pair_right, hx, hgx, sub_self]
  · rw [Cartan.pair_sub_right, hf.pair_right, hg.pair_right, hs, hgs, sub_self]
  · intro l
    rw [Cartan.pair_sub_right, he, pair_entry ha, sub_self]

lemma Curved.horizontal (h : Curved A z w ψ) (ha : Good (A z)) :
    wCurv A z = w • pull4 (model ψ) (coframe (A z)) := by
  funext l k i j
  rw [wCurv, h]
  exact pair_entry ha ..

lemma Curved.normal (h : Curved A z w ψ) (ha : Regular A 1 z) (hw : w ≠ 0) :
    Normal A z := by
  have hk : K A z = 0 := by
    funext i j
    rw [K, h]
    exact enc_cap_X ..
  have hs (i j) : Cartan.F A z i j *ᵥ scale w = 0 := by
    rw [h]
    exact enc_scale ..
  have ht : ricContract (metric (A z)) (wCurv A z) = 0 := by
    rw [h.horizontal ha.good, metric_eq ha.good.sk, ric_scale,
      ricContract_pull _ _ ha.good.det_coframe, trace_model, pull, mul_zero, zero_mul, smul_zero]
  refine ⟨hk, ?_⟩
  funext j
  apply ext_null ha.good hw (ha.X_L hk j) (ha.orth_L hs j)
  intro i
  rw [ha.e_L, neg_eq_zero]
  exact congrArg (fun m => m i j) ht

lemma Curved.spinor (h : Curved A z w ψ) (ha : Good (A z)) (hw : w ≠ 0)
    {d : T4 4} (hd : wCurv A z = w • d) :
    ψ = project (pull4 d (coframe (A z))⁻¹) := by
  have eqd : d = pull4 (model ψ) (coframe (A z)) :=
    smul_right_injective _ hw (hd.symm.trans (h.horizontal ha))
  rw [eqd, ← pull4_mul, mat_mul_inv ha.det_coframe, pull4_one, project_model]

lemma curved_of_normal [CurvatureAPI] (ha : Regular A 2 z) (hw : w ≠ 0)
    (hn : ∀ᶠ y in 𝓝 z, Normal A y)
    (hs : ∀ i j, Cartan.F A z i j *ᵥ scale w = 0)
    {d : T4 4} (hd : Coord.weyl (toMetric A) z = w • d) :
    Curved A z w (project (pull4 d (coframe (A z))⁻¹)) := by
  have ed : d = w⁻¹ • Coord.weyl (toMetric A) z := by rw [hd, inv_smul_smul₀ hw]
  have c : AlgebraicCurv d := by
    rw [ed]
    exact curv_scale ⟨⟨ha.met.weyl_skew_left, ha.met.weyl_skew_right⟩,
      ha.met.weyl_bianchi, ha.met.weyl_swap⟩ _
  have t : ricContract (metric (A z)) d = 0 := by
    have e : ricContract (metric (A z)) (Coord.weyl (toMetric A) z) = 0 :=
      Matrix.ext ha.met.trace_weyl
    rw [ed, ric_scale, e, smul_zero]
  rw [metric_eq ha.good.sk] at t
  have hc := (ha.curvature_nf (hn.mono fun _ h => h.k) hn.self_of_nhds.l).2.trans hd
  intro i j
  have hx : K A z i j = 0 := by rw [hn.self_of_nhds.k]; rfl
  apply entry_unique ha.good hw ((ha.of_le (by decide)).skew_F i j) hx (hs i j)
  intro l k
  rw [reconstruct ha.good.det_coframe c t, ← wCurv, hc]
  rfl

end Curved

/-!
## From Poincaré-valued 1-forms to radial gauge

This operation on the coordinate chart uses any given defining function w.
The tractor connection `develop w P` is defined by a direct algebraic
formula. Equivalently it is the gauge change by G(−w) from P, which gives
its curvature.
-/

section Develop

open _root_.Filter
open scoped Topology

section
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

def curvature (P : U → U →L[ℝ] Gen) (z d e : U) : Gen :=
  Bundle.extD P z d e + bracket (P z d) (P z e)

lemma curvature_pull {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : W → U} {z : W} (hg : ContDiffAt ℝ 2 g z)
    {P : U → U →L[ℝ] Gen} (hp : DifferentiableAt ℝ P (g z)) (d e : W) :
    curvature (Bundle.pull g P) z d e =
      curvature P (g z) (fderiv ℝ g z d) (fderiv ℝ g z e) := by
  unfold curvature
  rw [Bundle.extD_pull hg hp]
  rfl

end

variable (w : V 4 → ℝ) (P : V 4 → V 4 →L[ℝ] Gen)

def develop : Cartan.Conn := fun z i =>
  pd i w z • nilB + enc (w z) (P z (Pi.single i 1))

lemma skew_develop (z i) : Cartan.skew (develop w P z i) :=
  (skew_nilB.smul _).add (enc_skew ..)

def rep : Cartan.Conn := fun z i =>
  pn (P z (Pi.single i 1))

variable {w P} {z : V 4}

lemma cd_develop {k : ℕ∞ω} (hw : ContDiffAt ℝ (k + 1) w z)
    (hp : ContDiffAt ℝ k P z) :
    ContDiffAt ℝ k (develop w P) z := by
  have hw' : ContDiffAt ℝ k w z := hw.of_le le_self_add
  exact contDiffAt_pi.mpr fun i =>
    ((hw.pd i le_rfl).smul contDiffAt_const).add
      (((cd_G hw'.neg).matrix_mul
        (pnL.contDiff.comp_contDiffAt z (hp.clm_apply contDiffAt_const))).matrix_mul
          (cd_G hw'))

lemma pd_G (hw : DifferentiableAt ℝ w z) (i : Fin 4) :
    pd i (fun y => G (w y)) z = pd i w z • nilB := by
  unfold G
  rw [pd_const_add, pd_smul_const hw]

lemma develop_eq (hw : DifferentiableAt ℝ w z) :
    develop w P z = Cartan.changeGauge (rep P) (fun y => G (-w y)) z := by
  funext i
  rw [develop, Cartan.changeGauge, pd_G (w := fun y => -w y) hw.neg, pd_fun_neg, G_inv, neg_neg,
    sub_mul, smul_mul_assoc, nilB_G, neg_smul, sub_neg_eq_add, add_comm]
  rfl

lemma develop_parallel (hw : DifferentiableAt ℝ w z) :
    Cartan.D (develop w P) (fun y => scale (w y)) z = 0 := by
  funext i
  have h : pd i (fun y => scale (w y)) z = pd i w z • Cartan.Y₀ := by
    unfold scale
    rw [pd_sub_const, pd_smul_const hw]
  have hb : nilB *ᵥ scale (w z) = -Cartan.Y₀ := by
    rw [← nilB_G (w z), ← Matrix.mulVec_mulVec, G_scale, Matrix.mulVec_neg, nilB_E]
  rw [Cartan.D, h, develop, Matrix.add_mulVec, Matrix.smul_mulVec, enc_scale,
    add_zero, hb, smul_neg, add_neg_cancel]
  rfl

lemma diff_rep (hp : DifferentiableAt ℝ P z) :
    DifferentiableAt ℝ (rep P) z :=
  differentiableAt_pi.mpr fun _ =>
    pnL.differentiableAt.comp z (hp.clm_apply (differentiableAt_const _))

lemma f_rep (hp : DifferentiableAt ℝ P z) (i j : Fin 4) :
    Cartan.F (rep P) z i j = pn (curvature P z (Pi.single i 1) (Pi.single j 1)) := by
  have h (i j : Fin 4) :
      pd i (rep P) z j = pn (pd i P z (Pi.single j 1)) := by
    rw [← pd_apply (diff_rep hp)]
    change pd i (fun y => pnL (P y (Pi.single j 1))) z = _
    rw [pd_clm_comp _ (hp.clm_apply (differentiableAt_const _)),
      pd_clm_apply hp (differentiableAt_const _), pd_const, map_zero, add_zero]
    rfl
  have e (u v : Gen) : pn (u - v) = pn u - pn v := map_sub pnL u v
  rw [Cartan.F, h, h, curvature, pn_add, pn_bracket, Bundle.extD, e, add_sub_assoc]
  rfl

lemma f_develop (hw : ContDiffAt ℝ 2 w z) (hp : DifferentiableAt ℝ P z)
    (i j : Fin 4) :
    Cartan.F (develop w P) z i j =
      enc (w z) (curvature P z (Pi.single i 1) (Pi.single j 1)) := by
  have he : develop w P =ᶠ[𝓝 z] Cartan.changeGauge (rep P) (fun y => G (-w y)) :=
    (hw.eventually (by decide)).mono fun _ hy =>
      develop_eq (hy.differentiableAt (by decide))
  have hg : ContDiffAt ℝ 2 (fun y => G (-w y)) z := cd_G hw.neg
  rw [Cartan.F_congr he, Cartan.changeGauge_F (diff_rep hp) hg (G_ortho _).det_ne,
    G_inv, neg_neg, f_rep hp]
  rfl

end Develop

/-!
## AP equations as curvature of a Poincaré-valued 1-form

We use the Bundle description, assembling its six components into one
Lie-algebra-valued 1-form. The flatness condition is exactly the
assignment of its curvature in terms of the Weyl spinor.
-/

section GenForm
open scoped CR

open Bundle

/-! ### Projections to six components -/

section
open ContinuousLinearMap
def ga : Gen →L[ℝ] ℂ := .fst _ _ _
def gb : Gen →L[ℝ] ℂ := (fst _ _ _).comp (snd _ _ _)
def gc : Gen →L[ℝ] ℂ := (fst _ _ _).comp ((snd _ _ _).comp (snd _ _ _))
def transl : Gen →L[ℝ] Herm := (snd _ _ _).comp ((snd _ _ _).comp (snd _ _ _))
def gy : Gen →L[ℝ] ℂ := Complex.ofRealCLM.comp ((fst _ _ _).comp transl)
def gt : Gen →L[ℝ] ℂ := (fst _ _ _).comp ((snd _ _ _).comp transl)
def gq : Gen →L[ℝ] ℂ := Complex.ofRealCLM.comp ((snd _ _ _).comp ((snd _ _ _).comp transl))
end

lemma gen_ext (u v : Gen) : u = v ↔
    ga u = ga v ∧ gb u = gb v ∧ gc u = gc v ∧
    gy u = gy v ∧ gt u = gt v ∧ gq u = gq v := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨a, b, c, y, t, q⟩
    apring [a, b, c, y, t, q]

variable (l : Pt → ℝ) (s : Pt → State)

/-! ### Putting the six components together -/

/-- Poincaré-valued connection, on spin frames. -/
def genForm (p : Pt) : Pt →L[ℝ] Gen :=
  (af s p).prod ((bf s p).prod ((cf s p).prod
    ((Complex.reCLM.comp (yf l p)).prod ((tf s p).prod (Complex.reCLM.comp (qf s p))))))

lemma yf_eq (p d : Pt) : yf l p d = (l p * d.v : ℝ) := by
  rw [yf, form_apply]
  simp [pair, y, Bundle.line]

lemma qf_real (p d : Pt) : (qf s p d).re = (qf s p d : ℂ) := by
  have h : conj (qf s p d) = qf s p d := by
    rw [qf, ← cc_apply, ← form_rc, State.rc_q]
  exact Complex.conj_eq_iff_re.mp h

lemma af_proj : af s = fun p => ga.comp (genForm l s p) := rfl
lemma bf_proj : bf s = fun p => gb.comp (genForm l s p) := rfl
lemma cf_proj : cf s = fun p => gc.comp (genForm l s p) := rfl
lemma tf_proj : tf s = fun p => gt.comp (genForm l s p) := rfl

lemma yf_proj : yf l = fun p => gy.comp (genForm l s p) := by
  funext p
  refine ContinuousLinearMap.ext fun d => ?_
  change yf l p d = (yf l p d).re
  rw [yf_eq, Complex.ofReal_re]

lemma qf_proj : qf s = fun p => gq.comp (genForm l s p) := by
  funext p
  exact ContinuousLinearMap.ext (fun d => (qf_real s p d).symm)

section

variable {l s} {p : Pt} {k : ℕ∞ω}

private lemma cd_prod {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → E →L[ℝ] F} {g : E → E →L[ℝ] G} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun r => (f r).prod (g r)) x :=
  (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := E) (F := F) (G := G) ℝ).contDiff
    |>.comp_contDiffAt x (hf.prodMk hg)

lemma cd_genForm (hu : p.u ≠ 0) (hl : ContDiffAt ℝ k l p)
    (hs : ContDiffAt ℝ k s p) :
    ContDiffAt ℝ k (genForm l s) p := by
  have h {f : Pt → Row} (hf : ContDiffAt ℝ k f p) :
      ContDiffAt ℝ k (fun r => form r (f r)) p :=
    contDiffAt_form contDiffAt_id hu hf
  unfold genForm
  refine cd_prod ?_ (cd_prod ?_ (cd_prod ?_ (cd_prod ?_ (cd_prod ?_ ?_))))
  · exact (h (State.aL.contDiff.comp_contDiffAt p hs)).add (contDiffAt_omega hu)
  · exact h (State.bL.contDiff.comp_contDiffAt p hs)
  · exact h (State.cL.contDiff.comp_contDiffAt p hs)
  · exact contDiffAt_const.clm_comp (h (yL.contDiff.comp_contDiffAt p hl))
  · exact h (State.tL.contDiff.comp_contDiffAt p hs)
  · exact contDiffAt_const.clm_comp (h (State.qL.contDiff.comp_contDiffAt p hs))

end

/-! ### Solder form and curvature -/

lemma kval_genForm (p d : Pt) :
    (kval p.w (genForm l s p d) : ℂ) = form p ((s p).k p.w) d := by
  change (((2 * (form p (s p).a d + omega p d).re + p.w * (qf s p d).re : ℝ) : ℂ)) = _
  have ho : (omega p d).re = 0 := by
    have h : conj (omega p d) = -(omega p d) := by rw [← cc_apply, cc_omega]; rfl
    generalize omega p d = z at *
    apring [h]
  rw [Complex.add_re, ho, add_zero, Complex.ofReal_add,
    ← Complex.add_conj, Complex.ofReal_mul, qf_real,
    State.k_row, form_add, form_add, form_rc, form_smul]
  rfl

/-- Conformal coframe on spin frames, in Hermitian slots. -/
def hermForm (p d : Pt) : Herm :=
  ((yf l p d).re, zf s p d, (xf s p d).re)

lemma xf_real (p d : Pt) : (xf s p d).re = (xf s p d : ℂ) := by
  have h : conj (xf s p d) = xf s p d := by rw [xf, ← cc_apply, ← form_rc, State.rc_x]
  exact Complex.conj_eq_iff_re.mp h

lemma solder_genForm (p d : Pt) :
    solder p.w d.w (genForm l s p d) = hermForm l s p d := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change -(form p (s p).b d) + (p.w : ℂ) * form p (s p).t d = zf s p d
    rw [zf, State.z_row, neg_add_eq_sub, neg_add_eq_sub, form_sub, form_smul]
    rfl
  · change d.w + p.w * kval p.w _ = (xf s p d).re
    have h : form p X d = d.w := by simp [form_apply, pair, X, Bundle.line]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul, kval_genForm, xf_real, xf,
      State.x_row, form_add, form_smul, add_apply, h]
    rfl

lemma hank_biv_hermForm (p d e : Pt) :
    hank (s p).psi (biv (hermForm l s p d) (hermForm l s p e)) =
      (chi l s p 0 d e, chi l s p 1 d e, chi l s p 2 d e) := by
  have he (d : Pt) : ((yf l p d).re : ℂ) = yf l p d := by rw [yf_eq, Complex.ofReal_re]
  simp only [hermForm, biv, he, xf_real]
  rfl

lemma genForm_eq_iff (p d e : Pt) (h : DifferentiableAt ℝ (genForm l s) p) :
    curvature (genForm l s) p d e =
      cap p.w (hank (s p).psi (biv (hermForm l s p d) (hermForm l s p e))) ↔
      Flat l s p d e := by
  rw [curvature, hank_biv_hermForm, gen_ext, flat_mk_iff]
  -- The six components are projections; commute the projections and d.
  simp only [af_proj l s, bf_proj l s, cf_proj l s, yf_proj l s, tf_proj l s,
    qf_proj l s, extD_post _ h, ww, add_apply, sub_apply, cc_apply,
    ContinuousLinearMap.comp_apply]
  -- Check the structure constants.
  generalize extD (genForm l s) p d e = k, genForm l s p d = u,
    genForm l s p e = v, p.w = w,
    chi l s p 0 d e = A, chi l s p 1 d e = B, chi l s p 2 d e = C
  have aux {a b c d : ℂ} (h : a = c) (h' : b = d) : a = b ↔ c = d := by rw [h, h']
  repeat' apply and_congr
  all_goals apply aux <;> first | rfl | apring

lemma genForm_dw (p : Pt) : genForm l s p dw = 0 := by
  have h : omega p dw = 0 := (aForm p.u).map_zero
  simp [genForm, af, bf, cf, tf, qf, form_dw, h, yf_eq, show dw.v = 0 from rfl]

end GenForm

/-!
## Tractor connection on a patch

Pull `genForm` back by a local section, then develop. The solder
identity identifies the resulting coframe and metric with those
of Coords.

The AP curvature equations become precisely our criterion `Curved`.
Here we use naturality of curvature, and that testing on pairs
tangent to the section suffices for AP residuals, as sections
recover all AP vector components.
-/

open _root_.Filter Kerr SmoothBranching.Cartan Bundle
open scoped Topology

/-- Tractor connection on a section of spin frames. -/
def conn (f : V 3 → Q) (l : Pt → ℝ) (s : Pt → State) : Cartan.Conn :=
  develop x (Bundle.pull (sec f) (genForm l s))

lemma enc_linear (w : ℝ) : IsLinearMap ℝ (enc w) where
  map_add _ _ := by rw [enc, pn_add, mul_add, add_mul]; rfl
  map_smul _ _ := by rw [enc, pn_smul, mul_smul_comm, smul_mul_assoc]; rfl

variable {f : V 3 → Q} {z : V 4} (l : Pt → ℝ) (s : Pt → State)

lemma conn_skew (i) : Cartan.skew (conn f l s z i) := skew_develop ..

namespace Patch
variable (h : Patch f z)
include h

lemma conn_parallel :
    Cartan.D (conn f l s) (scale ∘ x) z = 0 :=
  develop_parallel (differentiableAt_x h.lt)

lemma conn_slot (i) :
    conn f l s z i =
      (pd i (sec f) z).w • nilB + enc (x z) (genForm l s (sec f z) (pd i (sec f) z)) := by
  rw [Pt.w, ← pd_fst h.diff, ← pd_snd h.diff.fst]
  rfl

lemma eval_conn (ξ : V 4) :
    evalOne (conn f l s z) ξ =
      (fderiv ℝ (sec f) z ξ).w • nilB +
        enc (sec f z).w (genForm l s (sec f z) (fderiv ℝ (sec f) z ξ)) := by
  have L : IsLinearMap ℝ (fun d : Pt => d.w • nilB) := by
    constructor
    · intro u v; exact add_smul u.w v.w _
    · intro r d; exact mul_smul r d.w _
  refine IsLinearMap.ext_single (evalOne_linear _)
    ((L.add ((enc_linear _).comp (genForm l s _).isLinear)).comp
      (fderiv ℝ (sec f) z).isLinear) ?_ ξ
  intro i
  rw [evalOne_single]
  exact h.conn_slot l s i

lemma eval_conn_depth :
    evalOne (conn f l s z) (depthVec z) = nilB := by
  rw [h.eval_conn, h.fd_dw, genForm_dw, (enc_linear _).map_zero,
    show dw.w = 1 from rfl, one_smul, add_zero]

lemma eval_e (ξ : V 4) :
    evalOne (e (conn f l s z)) ξ =
      ofMiddle (pack (hermForm l s (sec f z) (fderiv ℝ (sec f) z ξ))) -
        kval (sec f z).w (genForm l s (sec f z) (fderiv ℝ (sec f) z ξ)) • Cartan.X := by
  rw [evalOne_e, h.eval_conn, enc_solder, solder_genForm]

lemma coframe_col (i) :
    (coframe (conn f l s z)).col i =
      pack (hermForm l s (sec f z) (pd i (sec f) z)) := by
  rw [← Matrix.mulVec_single_one, coframe_mulVec, h.eval_e, middle_sub, middle_smul,
      middle_X, middle_ofMiddle, smul_zero, sub_zero]
  rfl

lemma herm (ξ : V 4) :
    hermForm l s (sec f z) (fderiv ℝ (sec f) z ξ) =
      hval (l (sec f z)) (s (sec f z)) (sec f z) ξ := by
  change ((AP.pair (y _) (Bundle.line _ _)).re, AP.pair _ (Bundle.line _ _),
    (AP.pair _ (Bundle.line _ _)).re) = _
  rw [h.line, pair_y]
  rfl

lemma coframe_eq :
    coframe (conn f l s z) = cofr (l (sec f z)) (s (sec f z)) (sec f z) := by
  ext i j
  have he := h.coframe_col l s j
  rw [pd, h.herm] at he
  exact congrFun he i

lemma metric_eq :
    metric (conn f l s z) = gmat (l (sec f z)) (s (sec f z)) (sec f z) := by
  rw [Cartan.metric_eq (conn_skew l s), h.coframe_eq, gmat_eq]

variable {l s}

lemma cd_conn {k : ℕ∞ω}
    (hl : ContDiffAt ℝ k l (sec f z)) (hs : ContDiffAt ℝ k s (sec f z)) :
    ContDiffAt ℝ k (conn f l s) z :=
  cd_develop (contDiffAt_x h.lt) (contDiffAt_pull h.cd (cd_genForm h.hu hl hs))

lemma curved_iff_flat (hd : DifferentiableAt ℝ (genForm l s) (sec f z)) :
    Curved (conn f l s) z (x z) (s (sec f z)).psi ↔
      ∀ i j, Flat l s (sec f z) (pd i (sec f) z) (pd j (sec f) z) := by
  unfold Curved
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have he : Cartan.F (conn f l s) z i j =
      enc (x z) (curvature (genForm l s) (sec f z) (pd i (sec f) z) (pd j (sec f) z)) :=
    (f_develop (contDiffAt_x h.lt) (diff_pull h.cd hd) i j).trans
      (congrArg (enc (x z)) (curvature_pull h.cd hd ..))
  rw [he, entry, (enc_injective _).eq_iff, h.coframe_col, h.coframe_col,
    unpack_pack, unpack_pack]
  exact genForm_eq_iff l s _ _ _ hd

lemma test_zero {r : Row}
    (ht : ∀ i, AP.pair r (Bundle.line (sec f z) (pd i (sec f) z)) = 0) :
    r = 0 := by
  apply row_zero h.hu
  intro d
  rw [← vrow_fderiv_event h.hu h.hw, ← h.line, ← form_apply]
  exact IsLinearMap.ext_single
    ((form (sec f z) r).isLinear.comp (fderiv ℝ (sec f) z).isLinear)
    IsLinearMap.zero (fun i => (form_apply _ _ _).trans (ht i)) _

lemma curved_iff_residual
    (hl : ContDiffAt ℝ 2 l (sec f z)) (hs : ContDiffAt ℝ 2 s (sec f z))
    (il : InvAt l (sec f z)) (es : EquivAt s (sec f z)) :
    Curved (conn f l s) z (x z) (s (sec f z)).psi ↔
      ∀ i j, AP.F 1 l s (sec f z) i j = 0 := by
  have dl := hl.differentiableAt (by decide)
  have ds := hs.differentiableAt (by decide)
  rw [h.curved_iff_flat ((cd_genForm h.hu hl hs).differentiableAt (by decide))]
  constructor
  · intro hf i j
    funext k
    have hzero : (fun a b => AP.F 1 l s (sec f z) a b k) = 0 := by
      funext a
      apply h.test_zero
      intro j
      exact congrFun (h.test_zero (fun i =>
        (flat_iff h.hu dl il ds es _ _).mp (hf i j) k)) a
    exact congrFun (congrFun hzero i) j
  · intro he _ _
    exact (flat_all_iff h.hu dl il ds es).mpr he ..

/-! ## Vacuum on descent from AP fields -/

lemma cg_eq (il : InvAt l (sec f z)) (es : EquivAt s (sec f z)) :
    cg l s z = metric (conn f l s z) :=
  (congrArg (cg l s) h.ev).symm.trans
    ((cg_event h.hu h.hw il es).trans (h.metric_eq l s).symm)

lemma regular {k : ℕ∞ω}
    (hl : ContDiffAt ℝ k l (sec f z)) (hs : ContDiffAt ℝ k s (sec f z))
    (hg : (s (sec f z)).Good (sec f z).w (l (sec f z))) :
    Regular (conn f l s) k z := by
  have hc := h.cd_conn hl hs
  have hd : (Cartan.metric (conn f l s z)).det ≠ 0 := by
    rw [h.metric_eq]; exact (lorentz_gmat h.hu h.hw hg).det_ne
  exact ⟨hc, ((cd_metric hc).continuousAt.matrix_det.eventually_ne hd).mono
    fun _ hy => ⟨conn_skew _ _, hy⟩⟩

lemma vac (hx : x z ≠ 0)
    (hl : ContDiffAt ℝ 2 l (sec f z)) (hs : ContDiffAt ℝ 2 s (sec f z))
    (il : InvAt l (sec f z)) (es : EquivAt s (sec f z))
    (hf : FullAt 1 l s (sec f z)) :
    Vac (conn f l s) (scale ∘ x) 0 z :=
  have ha := h.regular hl hs hf.good
  have hc := (h.curved_iff_residual hl hs il es).mpr hf.curv
  ⟨hc.normal (ha.of_le (by decide)) hx, h.conn_parallel l s, scale_null _⟩

end Patch

variable {l s}

lemma ricci_pg [GeometryAPI] {p : Pt} (hu : p.u ≠ 0) (hw : p.w < 2) (hw0 : p.w ≠ 0)
    (hl : ContDiffAt ℝ 2 l p) (hs : ContDiffAt ℝ 2 s p)
    (eqs : ∀ᶠ q in 𝓝 p, InvAt l q ∧ EquivAt s q ∧ FullAt 1 l s q) :
    Coord.ricci (pg l s) (event p) = 0 := by
  obtain ⟨f, h, he⟩ := exists_patch hu hw
  rw [← he] at hw0 hl hs eqs
  change x (event p) ≠ 0 at hw0
  have ha := h.regular hl hs eqs.self_of_nhds.2.2.good
  have hi : ContDiffAt ℝ 3 (scale ∘ x) (event p) := cd_scale (contDiffAt_x h.lt)
  have hv : ∀ᶠ z in 𝓝 (event p), Vac (conn f l s) (scale ∘ x) 0 z := by
    filter_upwards [h.eventually, continuous_x.continuousAt.eventually_ne hw0,
      h.tendsto.eventually (hl.eventually (by decide)),
      h.tendsto.eventually (hs.eventually (by decide)),
      h.tendsto.eventually eqs] with z hz hx hl' hs' eq
    exact hz.vac hx hl' hs' eq.1 eq.2.1 eq.2.2
  have ho : omegaOf (scale ∘ x) = x := funext fun _ => scale_top _
  have hr := ricci_phys ha hi hv (by rwa [ho])
  rw [ho, mul_zero, zero_smul] at hr
  refine Eq.trans (Coord.ricci_congr ?_) hr
  filter_upwards [h.eventually, h.tendsto.eventually eqs] with z hz eq
  rw [pg, hz.cg_eq eq.1 eq.2.1]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy
