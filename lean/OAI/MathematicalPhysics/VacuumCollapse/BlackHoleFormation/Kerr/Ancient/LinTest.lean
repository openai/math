module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ctx
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rel.RelNorm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Hist.Valid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow

/-!
# The linearized equations as tests

In the extraction of a low ancient error, we want the limiting fields
to solve the linearized equations. Here we package these equations
as linear pointwise tests with stationary coefficients. We show that the
residual of these tests on the finite errors is negligible at the relevant
scale. Only amplitude bounds at a single point are needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix
open Set Filter
open scoped ContDiff Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix

open SmoothBranching
open scoped SmoothBranching.PolyFamily SmoothBranching.Ultra.Grow

open SmoothBranching.CEFE SmoothBranching.Ultra

@[expose] public section

/-- Inputs to the test: first jet of connection error, Weyl error,
parameter rate. -/
abbrev TestInput :=
  ((Frm TAlg × (V 4 →L[ℝ] Frm TAlg)) × Two LorAlg) × V 4

/-- Output bundles three equations: stabilizer, algebraic Weyl, curl. -/
abbrev TestOutput := Tcr × Tri HP × TAlg

end

/-- Linear tests with stationary coefficients. -/
public def linTest (y : V 3) (i j : Fin 4) : TestInput →L[ℝ] TestOutput :=
  let z := tx 0 y
  let A := (plin% (fun t : TestInput => (t.1.1.1 i).act (Model.I z))).mk' _
  let B := (plin% (fun t : TestInput => hWedge e4 t.1.2)).mk' _
  let P (i j : Fin 4) : TestInput →ₗ[ℝ] TAlg :=
    ⟨⟨fun t => t.1.1.2 (e4 i) j, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let D (i j : Fin 4) := P i j + (Model.K z i).toLinearMap.comp
    ((plin% (fun t : TestInput => t.1.1.1 j)).mk' _)
  let C := (Model.curlCoeff z 0 0 i j).toLinearMap.comp
    ((plin% (fun t : TestInput => ((t.1.1.1, t.1.2), t.2))).mk' _)
  (A.prod (B.prod (D i j - D j i - C))).toContinuousLinearMap

lemma linTest_apply {a : V 4 → Frm TAlg} {z : V 4} (ha : DifferentiableAt ℝ a z)
    (w : Two LorAlg) (v : V 4) (i j : Fin 4) :
    linTest (sp z) i j (((a z, fderiv ℝ a z), w), v) =
      ((a z i).act (Model.I z), hWedge e4 w,
        connCurl Model.K i j a z - Model.curlCoeff z 0 0 i j ((a z, w), v)) := by
  have h : sp z = sp (tx 0 (sp z)) := (sp_tx ..).symm
  simp only [connCurl, connPd, pd_apply ha, Model.I_eq_of_sp_eq h,
    Model.K_eq_of_sp_eq h, Model.curlCoeff_eq_of_sp_eq h]
  rfl

public lemma error_of_test {T b : ℝ} {a : V 4 → Frm TAlg}
    {w : V 4 → Two LorAlg} {v : ℝ → V 4}
    (ha : ContDiffOn ℝ 20 a (dom T b))
    (hw : ContDiffOn ℝ 20 w (dom T b))
    (hv : ContDiffOn ℝ 20 v (Iio T))
    (h : ∀ z ∈ dom T b, ∀ i j,
      linTest (sp z) i j (((a z, fderiv ℝ a z), w z), v (z 0)) = 0) :
    Error T b a w v := by
  have hd (z : V 4) (hz : z ∈ dom T b) :=
    (ha.contDiffAt (isOpen_dom.mem_nhds hz)).differentiableAt (by decide)
  have H (z : V 4) (hz : z ∈ dom T b) (i j : Fin 4) :=
    (linTest_apply (hd z hz) _ _ i j).symm.trans (h z hz i j)
  simp only [Prod.mk_eq_zero, sub_eq_zero, Model.curlCoeff_zero,
    eq_sub_iff_add_eq] at H
  exact ⟨ha, hw, hv, fun z hz i => (H z hz i 0).1,
    fun z hz => (H z hz 0 0).2.1, fun z hz i j => (H z hz i j).2.2⟩

/-- Estimate a difference of products. The coefficient vanishes after
subtraction at zero and is locally Lipschitz. -/
lemma little_diff {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : P → E →L[ℝ] F) (hc : ContDiffAt ℝ 1 c 0)
    {p p' : Hy P} {u u' : Hy E} {ε α : Hy ℝ}
    (hε : ε ≺₀ 1) (hdp : ‖p - p'‖ ≲ ε) (hp' : ‖p'‖ ≺₀ 1)
    (hdu : ‖u - u'‖ ≲ ε * α) (hu' : ‖u'‖ ≺₀ α) :
    ‖(c p - c 0) u - (c p' - c 0) u'‖ ≺₀ ε * α := by
  have hp : Near (𝓝 0) p := by
    rw [near_nhds_iff]
    vgrow! [hdp, hε, hp']
  have hp'' : Near (𝓝 0) p' := by rw [near_nhds_iff]; vgrow [hp']
  have hc₁ := near_nhds_iff.mp (hp.map hc.continuousAt)
  obtain ⟨C, s, hs, lip⟩ := hc.exists_lipschitzOnWith
  have hc₂ : Ev (‖c p - c p'‖ ≤ C * ‖p - p'‖) := by
    filter_upwards [hp.tendsto hs, hp''.tendsto hs] with _ hp hp' using lip.norm_sub_le hp hp'
  have eq : Ev ((c p - c 0) u - (c p' - c 0) u' =
      (c p - c 0) (u - u') + (c p - c p') u') := by
    refine Ev.of_forall ?_
    intro _
    rw [map_sub]
    simp only [sub_apply]
    abel
  vgrow [eq, hc₁, hc₂, hdp, hdu, hu']

abbrev P := V 4 × Frm TAlg
abbrev U := Curl.Pair × V 4

def param (h : Hist) (z : V 4) : P := (h.p (z 0), h.errA z)
def field (h : Hist) (z : V 4) : U := (h.err z, deriv h.p (z 0))

def coeff (y : V 3) (i j : Fin 4) (p : P) :=
  Model.curlCoeff (tx 0 y) p.1 p.2 i j

lemma cd_coeff {y : V 3} (hy : x (tx 0 y) ∈ Model.band) (i j : Fin 4) :
    ContDiffAt ℝ 1 (coeff y i j) 0 := by
  have h := Model.contDiffAt_curlCoeff Model.small_zero hy 0 i j
  have := h.comp (0 : P) (f := fun p => (tx 0 y, p)) (contDiffAt_const.prodMk contDiffAt_id)
  exact this.of_le (by simp)

variable [CartanAPI]

lemma hist_test {h : Hist} {S : Set (V 4)} (hv : h.Valid S) (hs : UniqueDiffOn ℝ S)
    {z : V 4} (hz : z ∈ S) (i j : Fin 4) :
    let c := coeff (sp z) i j
    linTest (sp z) i j (((h.errA z, fderiv ℝ h.errA z), h.errW z), deriv h.p (z 0)) =
      (0, 0, (c (param h z) - c 0) (field h z)) := by
  simp only [coeff, param, field, Prod.fst_zero, Prod.snd_zero, sub_apply]
  rw [linTest_apply ((hv.cd_errA hz).differentiableAt (by simp)),
    hv.stab_errA hs hz, hv.weyl_errW hz, hv.curl_fixed hz,
    Model.curlCoeff_eq_of_sp_eq (sp_tx ..), Hist.err]

lemma pair_test {h g : Hist} {S : Set (V 4)} (hv : h.Valid S) (gv : g.Valid S)
    (hs : UniqueDiffOn ℝ S)
    {z : V 4} (hz : z ∈ S) {y : V 3} (hy : sp z = y) (i j : Fin 4) :
    let c := coeff y i j
    ‖linTest y i j (((h.errA z - g.errA z, fderiv ℝ (h.errA - g.errA) z),
        h.errW z - g.errW z), deriv h.p (z 0) - deriv g.p (z 0))‖ =
      ‖(c (param h z) - c 0) (field h z) - (c (param g z) - c 0) (field g z)‖ := by
  subst y
  dsimp only
  rw [fderiv_sub ((hv.cd_errA hz).differentiableAt (by simp))
    ((gv.cd_errA hz).differentiableAt (by simp))]
  simp only [← Prod.mk_sub_mk]
  rw [map_sub, hist_test hv hs hz, hist_test gv hs hz]
  simp

/-- The pointwise finite errors pass the linear test to leading order.
No bounds on their derivatives are needed here. -/
public lemma linTest_small (c : Ctx) (z : Hy (V 4)) (y : V 3)
    (hz : Ev (z ∈ c.d.zone.set)) (hy : Ev (sp z = y))
    (amp : Hy ℝ) (hm : amp ≲ 1)
    (hp : ‖c.s.h.p (z 0) - c.s'.h.p (z 0)‖ ≲ c.ε)
    (hp' : ‖c.s'.h.p (z 0)‖ ≺₀ 1)
    (ha : ‖c.s.h.errA z - c.s'.h.errA z‖ ≲ c.ε * amp)
    (hw : ‖c.s.h.errW z - c.s'.h.errW z‖ ≲ c.ε * amp)
    (hv : ‖deriv c.s.h.p (z 0) - deriv c.s'.h.p (z 0)‖ ≲ c.ε * amp)
    (ha' : ‖c.s'.h.errA z‖ ≺₀ amp)
    (hw' : ‖c.s'.h.errW z‖ ≺₀ amp)
    (hv' : ‖deriv c.s'.h.p (z 0)‖ ≺₀ amp)
    (i j : Fin 4) :
    ‖linTest y i j (((c.s.h.errA z - c.s'.h.errA z,
        fderiv ℝ (c.s.h.errA - c.s'.h.errA) z), c.s.h.errW z - c.s'.h.errW z),
        deriv c.s.h.p (z 0) - deriv c.s'.h.p (z 0))‖ ≺₀ c.ε * amp := by
  have hx : x (tx 0 y) ∈ Model.band := by
    rcases (hz.and hy).exists_point with ⟨_, hz, rfl⟩
    rw [x_tx]
    change x z ∈ Model.band
    exact ⟨lt_trans (by norm_num) (c.d.good.x_pos hz),
      lt_of_le_of_lt (hz.2.2.trans c.d.good.inner.2) (by norm_num)⟩
  have hdp : ‖param c.s.h z - param c.s'.h z‖ ≲ c.ε := by
    simp only [param, Prod.mk_sub_mk]
    exact Rel.norm_pair (b := false) hp (ha.trans (by ugrow [hm]))
  have hp₂ : ‖param c.s'.h z‖ ≺₀ 1 := by
    unfold param
    exact Rel.norm_pair (b := true) hp' (ha'.trans_bound hm)
  have hdu : ‖field c.s.h z - field c.s'.h z‖ ≲ c.ε * amp := by
    simp only [field, Hist.err, Prod.mk_sub_mk]
    exact Rel.norm_pair (b := false) (Rel.norm_pair ha hw) hv
  have hu₂ : ‖field c.s'.h z‖ ≺₀ amp := by
    unfold field Hist.err
    exact Rel.norm_pair (b := true) (Rel.norm_pair ha' hw') hv'
  have H := little_diff _ (cd_coeff hx i j) c.tiny hdp hp₂ hdu hu₂
  refine Bound.trans_little (Bound.of_ev_eq ?_) H
  filter_upwards [hz, hy] with _ hz hy
  have := pair_test c.s.valid c.s'.valid (c.d.good.unique c.d.pos) hz hy i j
  with_reducible exact this

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Ancient
