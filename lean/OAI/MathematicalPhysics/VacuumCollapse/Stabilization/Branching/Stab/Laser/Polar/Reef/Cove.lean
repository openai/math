module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Amplify
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Seam
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Quart.API

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Edge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabCuspPush
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Cove

/-!
# Frozen engine

The linear part on a new inner field column is exactly the flat wave operator
times −factor. Through column three we can even freeze the equation (not only
its linearization), as geometry sees powers b⁴.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Shop Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open SmoothBranching.Stab.Laser.Columns Matrix

open SmoothBranching.Extensions Stabilization

variable {c : Cove} {d t : ℝ} {f : MeanFn}

def seat (c : Cove) (t : ℝ) : Mat 4 4 := jacmat c.chart (tx t 0)
def stage (t : ℝ) (x : V 4) : SiteT := (tx t (sp x), x 0)

lemma stage_cd (t : ℝ) : ContDiff ℝ ∞ (stage t) :=
  (contDiff_const.tx contDiff_id.sp).prodMk (contDiff_apply ..)

lemma stage_slab (ht : |t| < d) (x) : slab d (stage t x).1 := ht

lemma j2_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (x : V 4) :
    j2 (fun _ => v) x = ((v,0),0) := by
  refine Prod.ext (Prod.ext rfl (funext fun i => pd_const ..)) ?_
  funext i j
  change pd i (pd j _) x = 0
  rw [show pd j (fun _ => v) = _ from funext fun _ => pd_const .., pd_const]

namespace Shell

variable (g : c.Shell d) (ht : |t| < d)
include ht
lemma here : Polar.diamond d (tx t 0) := by simpa [Polar.diamond]

include g
lemma seat_det : (c.seat t).det ≠ 0 :=
  g.core.jacmat_chart_det (g.dia (here ht))

lemma jac_loc : jacmat c.toChart (c.chart (tx t 0)) = (c.seat t)⁻¹ := by
  have hz := g.dia (here ht)
  exact (g.core.jacmat_inverse ⟨_,hz,rfl⟩).trans
    (congrArg (fun z => (jacmat c.chart z)⁻¹) (g.core.left_inv hz))

lemma factor_pos : 0 < c.factor t := g.core.psScale_pos (g.zone (here ht))

lemma factor_cd : ContDiffAt ℝ ∞ c.factor t :=
 ((g.core.psScale_cd (g.zone (here ht))).comp _ (g.core.chart_cd (g.dia (here ht)))).laser_comp
    (contDiffAt_id.tx contDiffAt_const) rfl

lemma psym :
    (c.seat t)⁻¹ * Reduced.psym (c.frozen t) * ((c.seat t)⁻¹)ᵀ =
      c.factor t • eta 4 := by
  have ht' : |t| < c.maxT := dia_time (g.dia (here ht))
  have h := g.core.chart_psym t ht'
  rw [← g.core.chart_center ht'] at h
  rw [← g.jac_loc ht]
  exact h

lemma central_ride (x v : V 4) :
    stage t x + c.diff (central t) v = stage t (x + (c.seat t)⁻¹ *ᵥ v) := by
  rw [diff_central, ← jacmat_mulVec, g.jac_loc ht]
  simp only [stage, ride, zero_mul, Prod.mk_add_mk, ← tx_add, add_zero, sp_add, Pi.add_apply]

end Shell

lemma spark_central [Reduced.ReducedAPI] (j : Jet2 (Ten ℝ)) :
    c.spark f (central t) j = Reduced.form.resid (0,j) := by
  simp [spark, central, Reduced.qform_zero_resid]

lemma Shell.engine_central [Reduced.ReducedAPI] (g : c.Shell d) (ht : |t| < d)
    {u : SiteT → Ten ℝ} {x}
    (hu : ContDiffAt ℝ 2 u (stage t x)) :
    c.engine f (central t, fullJet u (stage t x)) =
      Reduced.form.resid (0, j2 (fun v => u (stage t (x + (c.seat t)⁻¹ *ᵥ v))) 0) := by
  change c.fire f (central t) u (stage t x) = _
  rw [g.core.fire_eq (q := central t) (g.dia (Shell.here ht)) hu, spark_central]
  simp_rw [g.central_ride ht]

lemma box_through {u : V 4 → Ten ℝ} (hu : ContDiffAt ℝ 2 u 0) (a J : Mat 4 4) :
    boxJet a (j2 (fun v => u (J *ᵥ v)) 0).2 =
      boxJet (J * a * Jᵀ) (j2 u 0).2 := by
  let L := matCL 4 4 J
  have hJ : (j2 L 0).1.jac = J := by
    change jacmat _ _ = _
    apply (matCL 4 4).injective
    rw [matCL_jacmat, L.fderiv]
  have hz : (j2 L 0).2 = 0 := by
    funext i j
    change pd i (pd j L) 0 = 0
    rw [show pd j L = _ from funext fun x => pd_clm L, pd_const]
  change boxJet _ (j2 (u ∘ L) 0).2 = _
  rw [WJ.j2_comp (by simpa using hu) L.contDiff.contDiffAt, map_zero]
  have e := LC.resid_push (l := (a,0,0)) (j2 L 0) (j2 u 0)
  simpa [LC.resid, LC.lower, LC.a_push, LC.b_push, LC.c_push, hJ, hz,
    LC.a, LC.b, LC.c, ← boxJetL_apply] using e.symm

private lemma dflat [Reduced.ReducedAPI] {u : Ten ℝ} (hu : Reduced.Good u) (j : Jet2 (Ten ℝ)) :
    HasDerivAt (fun s : ℝ => Reduced.form.resid (0, ((u,0),0) + s • j))
      (-boxJet (Reduced.psym u) j.2) 0 := by
  let R (s : ℝ) := -(boxJetL _ (Reduced.psym (u+s • j.1.1)) j.2 -
    s • Reduced.quad (u+s • j.1.1) j.1.2 j.1.2)
  have hs : ContDiffAt ℝ ∞ (fun s : ℝ => u+s • j.1.1) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hc : ContDiffAt ℝ ∞ R 0 := by
    have h1 := ((boxJetL (Ten ℝ)).contDiff.contDiffAt.comp _ (Reduced.psym_cd hs (by simpa))).clm_apply
      (contDiffAt_const (c := j.2))
    have hq := (Reduced.quad_cd hu).laser_comp hs (by simp)
    have hd : ContDiffAt ℝ ∞ (fun _ : ℝ => j.1.2) 0 := contDiffAt_const
    have h := (h1.sub ((contDiffAt_id (x := (0:ℝ))).smul ((hq.clm_apply hd).clm_apply hd))).neg
    exact h
  have e (s : ℝ) : Reduced.form.resid (0, ((u,0),0) + s • j) = s • R s := by
    rcases j with ⟨⟨_,_⟩,_⟩
    simp [Form.resid, Prod.smul_mk, Reduced.form_a, Reduced.rhs_quad_zero,
      ← boxJetL_apply, R, smul_sub]
  simp_rw [e]
  have h := (hasDerivAt_id' (0:ℝ)).smul (hc.differentiableAt (by simp)).hasDerivAt
  simp only [zero_smul, one_smul, zero_add] at h
  have hr : R 0 = -boxJet (Reduced.psym u) j.2 := by simp [R, boxJetL_apply]
  rw [hr] at h
  exact h

def anchor (c : Cove) (y : SiteT) : Ten ℝ := c.frozen (y.1 0)

def start (c : Cove) (t : ℝ) : SetUp × FilmJet :=
  (central t, fullJet c.anchor (stage t 0))

lemma anchor_jet (x : V 4) : fullJet c.anchor (stage t x) = (c.start t).2 := by
  have h (x : V 4) : fullJet (fun y => c.anchor (y+stage t x)) 0 = fullJet c.anchor (stage t x) := by
    simp [fullJet, show fderiv ℝ (fun y => c.anchor (y+stage t x)) = _
      from funext fun y => fderiv_comp_add_right _, fderiv_comp_add_right]
  change _ = fullJet c.anchor _
  rw [← h, ← h 0]
  rfl

def surface {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : V 4 → E) (x : V 4) : E :=
  boxJet (eta 4) (j2 v x).2

namespace Shell

variable (g : c.Shell d) (hf : c.Oil d f) (ht : |t| < d)
include g ht

lemma anchor_cd (x : V 4) : ContDiffAt ℝ ∞ c.anchor (stage t x) :=
  ((g.core.base_cd (g.zone (here ht))).comp _ (g.core.chart_cd (g.dia (here ht)))).laser_comp
    (((contDiff_apply ..).comp contDiff_fst).contDiffAt.tx contDiffAt_const) rfl

include hf

lemma engine_start : ContDiffAt ℝ ∞ (c.engine f) (c.start t) :=
  g.engine_cd (q := central t) hf (here ht) (g.frozen_good (stage_slab ht 0))

lemma linear [Reduced.ReducedAPI] {u : SiteT → Ten ℝ} {x}
    (hu : ContDiffAt ℝ 2 u (stage t x)) :
    fderiv ℝ (c.engine f) (c.start t) (0, fullJet u (stage t x)) =
      (-c.factor t) • surface (u ∘ stage t) x := by
  let V (w : V 4) := u (stage t (x+w))
  let L := matCL 4 4 (c.seat t)⁻¹
  have hV0 : ContDiffAt ℝ 2 V 0 :=
    ContDiffAt.comp _ (by simpa using hu)
      (((stage_cd t).of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)).contDiffAt.comp _
        (contDiffAt_const.add contDiffAt_id))
  have hVL : ContDiffAt ℝ 2 (V ∘ L) 0 :=
    ContDiffAt.comp _ (by simpa using hV0) L.contDiff.contDiffAt
  have e (s : ℝ) :
      c.engine f (c.start t + s • (0,fullJet u (stage t x))) =
        Reduced.form.resid (0, ((c.frozen t,0),0) + s • j2 (V ∘ L) 0) := by
    have ha := (g.anchor_cd ht x).of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
    have hb : ContDiffAt ℝ 2 (s • u) _ := contDiffAt_const.smul hu
    rewrite [show c.start t = (central t,(c.start t).2) from rfl,
      ← anchor_jet x, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero,
      ← fullJet_smul, ← fullJet_add ha hb, g.engine_central (u := c.anchor + s • u) ht (ha.add hb)]
    rewrite [show (fun v => (c.anchor + s • u) (stage t (x + (c.seat t)⁻¹ *ᵥ v))) =
      ((fun _ => c.frozen t) + s • (V ∘ L)) from rfl]
    rw [reads_j2.add (g := s • (V ∘ L)) contDiffAt_const (contDiffAt_const.smul hVL),
      reads_j2.smul hVL, j2_const]
  have hz := (g.engine_start hf ht).differentiableAt (by simp)
  have hd := hz.hasFDerivAt.hasLineDerivAt (0, fullJet u (stage t x))
  simp only [HasLineDerivAt, e] at hd
  refine (hd.unique (dflat (g.frozen_good (stage_slab ht x)) _)).trans ?_
  rewrite [show (stage t x).1 0 = t from rfl,
    show V ∘ L = (fun v => V ((c.seat t)⁻¹ *ᵥ v)) from rfl]
  rw [box_through hV0, g.psym ht,
    show j2 V 0 = _ from j2_translate (u ∘ stage t) x,
    ← boxJetL_apply, map_smul, _root_.smul_apply, neg_smul]
  rfl

end Shell

/-! ### Some column lemmas -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {j : Bool}

lemma jetCol_pair {v : duo → E} {w : duo → F}
    (hv : ContDiffAt ℝ ∞ v 0) (hw : ContDiffAt ℝ ∞ w 0) :
    jetCol n (fun p => (v p, w p)) j = (jetCol n v j, jetCol n w j) :=
  Prod.ext (jetCol_clm (.fst ..) (hv.prodMk hw)).symm
    (jetCol_clm (.snd ..) (hv.prodMk hw)).symm

lemma jetCol_first_var {v : duo → E} {g : E → F}
    (hv : ContDiffAt ℝ ∞ v 0) (hg : ContDiffAt ℝ ∞ g (v 0)) :
    jetCol 0 (fun p => g (v p)) true = fderiv ℝ g (v 0) (jetCol 0 v true) := by
  rw [jetCol_comp_true hv hg]
  simp [jetCol_zero]

/-- Chain recurrence with top term isolated. If the zeroth column does not
vary, there is no extra top-order term even under variation. -/
lemma jetCol_comp_center {v : duo → E} {g : E → F}
    (hv : ContDiffAt ℝ ∞ v 0) (hg : ContDiffAt ℝ ∞ g (v 0))
    (hz : j = true → jetCol 0 v true = 0) :
    jetCol (n+1) (fun p => g (v p)) j =
      fderiv ℝ g (v 0) (jetCol (n+1) v j) +
      ((n : ℝ)+1)⁻¹ • ∑ a ∈ (Finset.antidiagonal n).erase (0,n),
        ((a.2 : ℝ)+1) • tangent (fun (h : E →L[ℝ] F) x => h x)
          (jetCol a.1 (fun p => fderiv ℝ g (v p))) (jetCol (a.2+1) v) j := by
  have h0 : (n : ℝ)+1 ≠ 0 := by positivity
  rw [jetCol_comp hv hg, ← Finset.add_sum_erase _ _ (show (0,n) ∈ Finset.antidiagonal n by simp),
    smul_add]
  congr 1
  rw [inv_smul_smul₀ h0]
  have hd := hg.fderiv_right (m := ∞) (by simp)
  cases j
  · simp [tangent, jetCol_zero]
  · rw [tangent, jetCol_first_var hv hd, hz rfl, map_zero]
    simp [jetCol_zero]

lemma jetCol_first {v : duo → E} {g : E → F}
    (hv : ContDiffAt ℝ ∞ v 0) (hg : ContDiffAt ℝ ∞ g (v 0))
    (hz : j = true → jetCol 0 v true = 0) :
    jetCol 1 (fun p => g (v p)) j = fderiv ℝ g (v 0) (jetCol 1 v j) := by
  simpa using jetCol_comp_center (n := 0) hv hg hz

lemma jetCol_comp_eq [CompleteSpace F] {v w : duo → E} {g : E → F}
    (hv : ContDiffAt ℝ ∞ v 0) (hw : ContDiffAt ℝ ∞ w 0) (hg : ContDiffAt ℝ ∞ g (v 0))
    (he : ∀ i, i ≤ n → jetCol i v = jetCol i w) :
    jetCol n (fun p => g (v p)) j = jetCol n (fun p => g (w p)) j := by
  have e : w 0 = v 0 := by simpa [jetCol_zero] using congrFun (he 0 (by omega)).symm false
  rw [← sub_eq_zero, ← jetCol_sub (hg.laser_comp hv rfl) (hg.laser_comp hw e)]
  have hc : ∀ z ∈ segment ℝ (v 0) (w 0), ContDiffAt ℝ 1 g z := by
    simpa [e] using hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
  have ee := (hv.prodMk hw).continuousAt.eventually (eventually_chord_apply_sub hc)
  refine (jetCol_congr (g := fun p => chord g (v p,w p) (v p - w p))
    (ee.mono fun _ h => h.symm)).trans ?_
  rw [jetCol_apply ((cd_chord_diag hg).laser_comp (hv.prodMk hw) (by simp [e])) (hv.sub hw)]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.mem_antidiagonal] at ha
  cases j <;> simp [tangent, jetCol_sub hv hw, he a.2 (by omega)]

section

variable {v : duo × F → E} {x : F}
def fieldJet (v : duo × F → E) (w : duo × F) := fullJet (fun y => v (w.1,y)) w.2

lemma fieldJet_cd (hv : ContDiffAt ℝ ∞ v (0,x)) :
    ContDiffAt ℝ ∞ (fieldJet v) (0,x) :=
  jet_family ReadsJet.fullJet hv

lemma fieldDiff_col (hv : ContDiffAt ℝ ∞ v (0,x)) :
    column (fun w => fderiv ℝ (fun y => v (w.1,y)) w.2) j n x =
      fderiv ℝ (column v j n) x := by
  refine ContinuousLinearMap.ext fun w => ?_
  rw [column_fderiv hv]
  exact (jetCol_clm (ContinuousLinearMap.apply ℝ E w)
    (cd_fix (fieldJet_cd hv).snd.fst)).symm

lemma fieldJet_col (hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v (0,y)) :
    column (fieldJet v) j n x = fullJet (column v j n) x := by
  let dv : duo × F → _ := fun w => fderiv ℝ (fun y => v (w.1,y)) w.2
  have hv := hev.self_of_nhds
  have he : column dv j n =ᶠ[𝓝 x] fderiv ℝ (column v j n) :=
    hev.mono fun _ h => fieldDiff_col h
  have hd : ContDiffAt ℝ ∞ dv (0,x) := (fieldJet_cd hv).snd.fst
  unfold fullJet
  rw [← he.fderiv_eq, ← fieldDiff_col hd, ← fieldDiff_col hv]
  have h := cd_fix (fieldJet_cd hv)
  refine (jetCol_pair h.fst h.snd).trans ?_
  have hh := jetCol_pair (n := n) (j := j) h.snd.fst h.snd.snd
  exact Prod.ext rfl hh

end

def fourthCoeff (n : ℕ) := coeffD n (fun b => b^4)

private lemma coeffD_mon (v : E) :
    coeffD n (fun b => b^4 • v) = fourthCoeff n • v :=
  coeffD_clm (ContinuousLinearMap.toSpanSingleton ℝ v) (contDiffAt_id.pow 4)

lemma setup_jetCol (z : V 4) :
    jetCol n (fun p => setup p.1 p.2 z) j =
      jetCol n (fun _ => central (z 0)) j + fourthCoeff n •
        (if j then (0,1,0) else (1,0,tx 0 (sp z))) := by
  let v : SetUp := (1,0,tx 0 (sp z))
  let w : SetUp := (0,1,0)
  have e (p : duo) : setup p.1 p.2 z = central (z 0) + p.1^4 • (v + p.2 • w) := by
    simp [v, w, central, setup, sh, Prod.smul_mk, ← tx_smul, ← tx_add]
  simp_rw [e]
  rw [jetCol_add (g := fun p => p.1^4 • (v+p.2 • w)) contDiffAt_const ((contDiffAt_fst.pow 4).smul
    (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)))]
  congr 1
  cases j
  · rw [jetCol_false]
    simp only [zero_smul, add_zero]
    exact coeffD_mon v
  · have hd (b : ℝ) : deriv (fun t : ℝ => b^4 • (v + t • w)) 0 = b^4 • w := by
      have h := (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v).const_smul (b^4)
      rw [one_smul] at h
      exact h.deriv
    rw [jetCol_true]
    simp only [hd]
    exact coeffD_mon w

lemma setup_jetCol_low (z : V 4) (hn : n < 4) :
    jetCol n (fun p => setup p.1 p.2 z) j =
      jetCol n (fun _ => central (z 0)) j := by
  have h : fourthCoeff n = 0 := by
    simpa [fourthCoeff, coeffD_const] using coeffD_freeze contDiffAt_fst hn 1
  rw [setup_jetCol, h, zero_smul, add_zero]

/-! ### Columns at fixed slow time -/

def Roll.probe (r : Roll duo) (t : ℝ) : Quart.Probe :=
  fun w => r.U (w.1,stage t w.2)

def Roll.asset (r : Roll duo) (t : ℝ) (x : V 4) (p : duo) : SetUp × FilmJet :=
  (setup p.1 p.2 (stage t x).1, fieldJet r.U (p,stage t x))

namespace Free

variable {m : ℕ} {r : Roll duo} (h : c.Free d m r)
  (g : c.Shell d) (hf : c.Oil d f) (ht : |t| < d) (x : V 4)
include h

lemma U_anchor : (fun y => r.U (0,y)) = c.anchor :=
  funext fun _ => h.Uz ..

lemma asset_start (t : ℝ) : r.asset t x 0 = c.start t := by
  simp only [Roll.asset, Prod.fst_zero, Prod.snd_zero, setup_zero, fieldJet]
  rw [h.U_anchor, anchor_jet]
  rfl

include ht

lemma at_stage : ContDiffAt ℝ ∞ r.U (0,stage t x) := h.Us (stage_slab ht x) _

lemma probe_cd : ContDiffAt ℝ ∞ (r.probe t) (0,x) :=
  (h.at_stage ht x).laser_comp (contDiffAt_fst.prodMk
    ((stage_cd t).contDiffAt.comp _ contDiffAt_snd)) rfl

lemma asset_cd : ContDiffAt ℝ ∞ (r.asset t x) 0 :=
  (setup_plane _).prodMk (cd_fix (fieldJet_cd (h.at_stage ht x)))

lemma asset_col :
    jetCol n (r.asset t x) j = (jetCol n (fun p => setup p.1 p.2 (stage t x).1) j,
      fullJet (column r.U j n) (stage t x)) := by
  have hev := continuous_fst.continuousAt (x := stage t x) |>.eventually
    (stage_slab ht x).eventually
  rewrite [← fieldJet_col (hev.mono fun _ hz => h.Us hz _)]
  exact jetCol_pair (setup_plane _) (cd_fix (fieldJet_cd (h.at_stage ht x)))

include g hf

lemma engine_at : ContDiffAt ℝ ∞ (c.engine f) (r.asset t x 0) :=
  (h.asset_start x t).symm ▸ g.engine_start hf ht

variable [Reduced.ReducedAPI]

lemma frozen_col (hn : n < 4) :
    column (Quart.frResidual (c.seat t) (r.probe t)) j n x =
      column (c.loud f r) j n (stage t x) := by
  have hu := h.at_stage ht x
  have hv := cd_fix (fieldJet_cd hu)
  have e : jetCol n (fun p => c.engine f (central t,fieldJet r.U (p,stage t x))) j =
      jetCol n (fun p => c.engine f (r.asset t x p)) j := by
    refine (jetCol_comp_eq (h.asset_cd ht x) (contDiffAt_const.prodMk hv)
      (h.engine_at g hf ht x) fun i hi => funext fun _ => ?_).symm
    unfold Roll.asset
    rw [jetCol_pair (setup_plane _) hv, jetCol_pair contDiffAt_const hv,
      setup_jetCol_low _ (hi.trans_lt hn)]
    rfl
  refine Eq.trans (jetCol_congr ?_) e
  have h2 := hu.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)
  filter_upwards [(continuousAt_id.prodMk_nhds tendsto_const_nhds).eventually
    (h2.eventually (by decide))] with p hp
  have hy : ContDiffAt ℝ 2 (fun y => r.U (p,y)) (stage t x) :=
    hp.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  refine Eq.trans ?_ (g.engine_central ht hy).symm
  simp only [Quart.frResidual, Roll.probe]
  rewrite [← j2_translate]
  simp_rw [mulVec_add, inv_mv (g.seat_det ht)]

lemma variation_col :
    column (c.loud f r) true 0 (stage t x) =
      (-c.factor t) • surface (column (r.probe t) true 0) x := by
  refine (jetCol_first_var (h.asset_cd ht x) (h.engine_at g hf ht x)).trans ?_
  rw [h.asset_start, h.asset_col ht, setup_jetCol_low _ (by decide),
    jetCol_const, ite_eq_right (by simp)]
  exact g.linear hf ht ((column_cd (h.at_stage ht x)).of_le (by decide))

lemma first_col (hz : j = true → jetCol 0 (r.asset t x) true = 0) :
    column (c.loud f r) j 1 (stage t x) =
      (-c.factor t) • surface (column (r.probe t) j 1) x := by
  refine (jetCol_first (h.asset_cd ht x) (h.engine_at g hf ht x) hz).trans ?_
  rw [h.asset_start, h.asset_col ht, setup_jetCol_low _ (by decide),
    jetCol_const, ite_eq_right (by simp)]
  exact g.linear hf ht ((column_cd (h.at_stage ht x)).of_le (by decide))

end Free

/-! ### The eikonal equation on the Shop.guard -/

variable {z : V 4}

lemma Shell.fringe_small (g : c.Shell d) (hz : fringeZone d z) :
    (kap 1 z)⁻¹ < 7/10 := hz.2.trans (by unfold Shop.guard; linarith [g.small])

lemma Shell.fringe_gt (g : c.Shell d) (hz : fringeZone d z) :
    1 < rz z := by
  have h := g.fringe_small hz
  rw [inv_lt_comm₀ (lt_of_lt_of_le zero_lt_one (le_kap ..)) (by norm_num)] at h
  nlinarith [kap_sq 1 z, rz_nonneg z]

def tip (i : Half) (z : V 4) := tx 1 (-i.sign • dir (sp z))
def needle (c : Cove) (i : Half) (z : V 4) :=
  ((c.seat (z 0))⁻¹)ᵀ *ᵥ tip i z

def innerTilt (c : Cove) (i : Half) (z : V 4) (v : Ten ℝ) :=
  symb (fderiv ℝ Reduced.psym (c.frozen (z 0)) v) (c.needle i z)

lemma Shell.needle_vec (g : c.Shell d) (hz : fringeZone d z) (i : Half) :
    Reduced.psym (c.frozen (z 0)) *ᵥ c.needle i z =
      c.seat (z 0) *ᵥ (c.factor (z 0) • (eta 4 *ᵥ tip i z)) := by
  rw [needle, ← mv_inv (g.seat_det hz.1)
    (Reduced.psym _ *ᵥ _)]
  congr 1
  rw [mulVec_mulVec, mulVec_mulVec, g.psym hz.1, smul_mulVec]

lemma Shell.needle_null (g : c.Shell d) (hz : fringeZone d z) (i : Half) :
    symb (Reduced.psym (c.frozen (z 0))) (c.needle i z) = 0 := by
  have he : tip i z ⬝ᵥ eta 4 *ᵥ tip i z = 0 := by
    rw [← bil, tip, bil_eta_tx, smul_dotProduct, dotProduct_smul, ← rad_sq,
      rad_dir (rz_pos_iff.mp (zero_lt_one.trans (g.fringe_gt hz)))]
    cases i <;> norm_num [Half.sign]
  rw [GlobalK.symb_eq, g.needle_vec hz, needle, ← dot_mv,
    inv_mv (g.seat_det hz.1), dotProduct_smul, he, smul_zero]

lemma gradient_dot (φ : V 4 → ℝ) (v : V 4) :
    grad φ z ⬝ᵥ v = fderiv ℝ φ z v := by
  rw [fderiv_apply_eq_sum_pd, dotProduct_comm]
  rfl

def echoCov (c : Cove) (r : Roll duo) (i : Half) (z : V 4) (p : duo) :=
  grad (c.scan r i (central (z 0)) p z) 0

namespace Free

variable {m : ℕ} {r : Roll duo} (h : c.Free d m r)
  (g : c.Shell d) (hz : fringeZone d z) (i : Half)
include h g hz

lemma echoCov_cd : ContDiffAt ℝ ∞ (c.echoCov r i z) 0 :=
  cd_fix (jet_family reads_j2 (h.scan_cd g hz.1 contDiffAt_const rfl i)).fst.snd

lemma echoCov_germ (v : V 4) :
    ∀ᶠ p in 𝓝 (0 : duo),
      let w := (c.seat (z 0))⁻¹ *ᵥ v
      c.echoCov r i z p ⬝ᵥ v =
        w 0 + fderiv ℝ (fun y => r.o i (p,y)) z (tx 0 (sp w)) := by
  let w := (c.seat (z 0))⁻¹ *ᵥ v
  have ev {a : V 4} {u : duo × V 4 → ℝ} (hu : ContDiffAt ℝ ∞ u (0,a)) :
      ∀ᶠ p in 𝓝 (0 : duo), DifferentiableAt ℝ (fun y => u (p,y)) a := by
    filter_upwards [(continuousAt_id.prodMk_nhds tendsto_const_nhds).eventually
      ((hu.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by decide))] with p hp
    exact (hp.differentiableAt one_ne_zero).comp a ((differentiableAt_const _).prodMk differentiableAt_id)
  filter_upwards [ev (h.os hz.1 i), ev (h.scan_cd g hz.1 contDiffAt_const rfl i)] with p ho hs
  rw [echoCov, gradient_dot]
  have ha := hs.hasFDerivAt.hasLineDerivAt v
  have hb := ho.hasFDerivAt.hasLineDerivAt (tx 0 (sp w))
  have ht : HasDerivAt (fun s : ℝ => s • w 0) (w 0) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (w 0)
  unfold HasLineDerivAt at ha hb
  refine ha.unique ((ht.add hb).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp only [zero_add, scan, diff_central, ← jacmat_mulVec, g.jac_loc hz.1,
    mulVec_smul, ride, sp_smul, Pi.smul_apply, zero_mul, Pi.add_apply, ← tx_smul, mul_zero, w]

lemma echoCov_z : c.echoCov r i z 0 = c.needle i z := by
  have hc : ContinuousAt (fun y => (kap 1 y)⁻¹) z :=
    (continuous_kap.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).inv₀ (lt_of_lt_of_le zero_lt_one (le_kap ..)).ne'
  have he : (fun y => r.o i (0,y)) =ᶠ[𝓝 z] (fun y => -i.sign • rad (sp y)) := by
    filter_upwards [hc.eventually (gt_mem_nhds (g.fringe_small hz))] with y hy
    simp [h.oz, slope, ratio, fringe_eq_one hy.le, rz]
  have hsp := rz_pos_iff.mp (zero_lt_one.trans (g.fringe_gt hz))
  have eq (v : V 4) : c.echoCov r i z 0 ⬝ᵥ v = c.needle i z ⬝ᵥ v := by
    rw [(h.echoCov_germ g hz i v).self_of_nhds, he.fderiv_eq, needle, ← dot_mv]
    generalize (c.seat (z 0))⁻¹ *ᵥ v = w
    have hd := (((differentiableAt_rad hsp).hasFDerivAt.comp z
      (spCLM 3).hasFDerivAt).const_smul (-i.sign)).fderiv
    change fderiv ℝ (fun y => -i.sign • rad (sp y)) z = _ at hd
    rewrite [hd]
    change w 0 + -i.sign • fderiv ℝ rad (sp z) (sp (tx 0 (sp w))) = _
    rw [sp_tx, fderiv_rad hsp, ← smul_dotProduct, tip]
    conv_rhs => rw [dotProduct, Fin.sum_univ_succ]
    simp only [tx_zero, tx_succ, one_mul]
    rfl
  ext j
  simpa using eq (Pi.single j 1)

lemma echoCov_line (v : V 4) :
    jetCol 0 (c.echoCov r i z) true ⬝ᵥ v =
      fderiv ℝ (column (r.o i) true 0) z (tx 0 (sp ((c.seat (z 0))⁻¹ *ᵥ v))) := by
  let w := (c.seat (z 0))⁻¹ *ᵥ v
  let y := tx 0 (sp w)
  rw [dotProduct_comm]
  refine (jetCol_clm ((dotProductBilin ℝ ℝ) v).toContinuousLinearMap
    (h.echoCov_cd g hz i)).symm.trans ?_
  refine (jetCol_congr ((h.echoCov_germ g hz i v).mono fun p e =>
    (dotProduct_comm v _).trans e)).trans ?_
  have hd : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (fun z => r.o i (p,z)) z y) 0 :=
    (cd_fix (fieldJet_cd (h.os hz.1 i)).snd.fst).clm_apply contDiffAt_const
  rw [jetCol_add contDiffAt_const hd, jetCol_const, ite_eq_right (by simp), zero_add,
    column_fderiv (h.os hz.1 i)]
  rfl

lemma fork_z : jetCol 0 (c.forkSong r i z) false = 0 := by
  simp only [jetCol_zero, Bool.false_eq_true, ↓reduceIte, forkSong, ringTest, Prod.fst_zero,
    setup_zero, h.Mz]
  rw [← echoCov, h.echoCov_z g hz i]
  exact g.needle_null hz i

lemma fork_var : jetCol 0 (c.forkSong r i z) true =
    (-2 * i.sign * c.factor (z 0)) *
      fderiv ℝ (column (r.o i) true 0) z (tx 0 (dir (sp z))) +
    c.innerTilt i z (column r.M true 0 z) := by
  let u (p : duo) := (r.M (p,z),c.echoCov r i z p)
  have e : jetCol 0 (c.forkSong r i z) true =
      jetCol 0 (fun p => GlobalK.eik (u p)) true := by
    simp only [jetCol_true, coeffD_zero, forkSong, setup_zero]
    rfl
  have hM := cd_fix (h.Ms hz.1)
  have hC := h.echoCov_cd g hz i
  have hu : ContDiffAt ℝ ∞ u 0 := hM.prodMk hC
  have uz : u 0 = (c.frozen (z 0), c.needle i z) := Prod.ext (h.Mz _) (h.echoCov_z g hz i)
  have hu0 := g.frozen_good hz.1
  rw [e, jetCol_first_var hu (GlobalK.eik_cd (by rw [uz]; exact hu0)), uz]
  unfold u
  rw [jetCol_pair hM hC, ← GlobalK.dEik, GlobalK.dEik_formula hu0, Reduced.psym_sym,
    Matrix.add_mulVec, add_dotProduct]
  refine congrArg₂ (· + ·) ?_ rfl
  have het : sp (eta 4 *ᵥ tip i z) = -i.sign • dir (sp z) := by
    ext k
    simp [sp_apply, eta_mulVec_apply, tip]
  rw [dotProduct_comm, h.echoCov_line g hz i, g.needle_vec hz, inv_mv (g.seat_det hz.1),
    sp_smul, het, smul_smul,
    show tx 0 ((c.factor (z 0) * -i.sign) • dir (sp z)) =
      (c.factor (z 0) * -i.sign) • tx 0 (dir (sp z)) by rw [← tx_smul, mul_zero],
    map_smul, smul_eq_mul]
  ring

end Free

/-- Zeroth order solvability on the inner face is automatic. -/
lemma Free.loud_z [Reduced.ReducedAPI] {m : ℕ} {r : Roll duo} (h : c.Free d m r)
    (g : c.Shell d) (ht : |t| < d) (x : V 4) :
    column (c.loud f r) false 0 (stage t x) = 0 := by
  simp only [column, jetCol_zero, Bool.false_eq_true, ↓reduceIte]
  change c.engine f (r.asset t x 0) = _
  rw [h.asset_start, start, g.engine_central ht ((g.anchor_cd ht _).of_le (by decide))]
  change Reduced.form.resid (0,j2 (fun _ => c.frozen t) 0) = 0
  simp [Form.resid, j2_const, Reduced.rhs_quad_zero, ← boxJetL_apply]

namespace ShowTime

variable {m k : ℕ} {H D : Story} {r : Roll (Panel k)} (h : c.ShowTime d m f H D r)
include h

lemma safe_base [Reduced.ReducedAPI] : At d .int 1 (c.reaction f H D false) where
  eik i z hz := (h.eik hz.site false i).leading.eq_zero_iff.mp
    (funext fun L => (h.toFree.slice L).fork_z h.room hz i)
  wave z θ hz := by
    have ht := h.full_trace hz (h.safe false) (by simp) (θ-innerPhase (sp z))
    rw [sub_add_cancel] at ht
    refine ht.eq_zero_iff.mp (funext fun L => ?_)
    simpa only [stage, sp_tx, tx_sp, tx_zero] using
      (h.toFree.slice L).loud_z (f := f) h.room hz (tx (θ-innerPhase (sp z)) (sp z))

lemma normal_eik (hz : fringeZone d z) (i) :
    Trace 0 (fun b => (c.reaction f H D true b).1 i (sh (b^4) z))
      (fun L => (-2 * i.sign * c.factor (z 0)) *
        fderiv ℝ (column ((r.slice L).o i) true 0) z (tx 0 (dir (sp z))) +
        c.innerTilt i z (column (r.slice L).M true 0 z)) :=
  (h.eik hz.1 true i).leading.congr' (fun _ => rfl)
    (fun L => (h.toFree.slice L).fork_var h.room hz i)

lemma normal_wave [Reduced.ReducedAPI] (ht : |t| < d) (x : V 4) :
    Trace 0 (fun b => Face.int.sample (tx t (sp x)) (x 0 + innerPhase (sp x)) b
        (c.reaction f H D true b))
      (fun L => (-c.factor t) • surface (column ((r.slice L).probe t) true 0) x) := by
  have hz : slab d (tx t (sp x)) := ht
  have hs := h.full_trace hz (h.safe true) (fun _ => h.safe_base) (x 0)
  rw [sp_tx] at hs
  exact hs.congr' (fun _ => rfl) (fun L => (h.toFree.slice L).variation_col h.room h.oil ht x)

end ShowTime

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Reef.Cove
