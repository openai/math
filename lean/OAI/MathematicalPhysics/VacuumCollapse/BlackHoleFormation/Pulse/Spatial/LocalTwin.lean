module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.WingBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Support
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AuxJet
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchAction
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Local paired estimates

A conversion from weighted estimates to bounds in a neighborhood of
an ordinary point. In the past the bounds include conormal jets as
one approaches scri.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

noncomputable section
open SmoothBranching

open SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open AP Set AuxJet

variable {a : V 3} {w : Wing} {k : ℕ} {d : Hy ℝ}
    {p : Hy Pt} {p₀ : Pt} {s : Hy (Bool → Raw)} {H : Hy (Bool → Crit)}

private theorem zoom_jet (hp : Near (𝓝 p₀) p) :
    JetAt .base k 1 p.zoom p := by
  refine near_param (f := fun x : Pt × Pt => x.1.zoom x.2) hp hp ?_
  have hx := (contDiffAt_fst (𝕜 := ℝ) (p := (p₀,p₀)) (n := k)).fst.snd
  exact (contDiffAt_snd.fst.fst.prodMk
    (hx.mul ((contDiffAt_const.add contDiffAt_snd.fst.snd).sub hx))).prodMk contDiffAt_snd.snd

private theorem tw_zoom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : Near (𝓝 p₀) p) {f : Hy (Bool → Pt → E)} (hf : Twin d k 1 f p) :
    Twin d k 1 (fun i q => f i (p.zoom q)) p :=
  precomp hf (.of_forall (by intro; rw [Pt.zoom, add_sub_cancel_right, mul_one]))
    (centered (zoom_jet hp))

private theorem cd_model [KP.ModelTheory] (a : V 3) (hq : p₀.q ≠ 0) :
    ContDiffAt ℝ k (cyl (lk a)) p₀ := by
  have h : ContDiffAt ℝ k (lk a) p₀.ap :=
    ((KP.ModelTheory.smooth 1 ((-3:ℝ) • a) p₀.ap hq).of_le
      (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp p₀.ap
        (f := fun z => ((1:ℝ), (-3:ℝ) • a, z))
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have r : ContDiffAt ℝ k (fun p : Pt => Real.exp p.t) p₀ := contDiffAt_fst.fst.exp
  exact (State.contDiffAt_zoom (p := (Real.exp p₀.t,_)) (Real.exp_ne_zero _)).comp
    (f := fun p => (Real.exp p.t,lk a p.ap)) p₀
    (r.prodMk (h.comp p₀ (contDiffAt_ap _)))

private theorem recover_raw [KP.ModelTheory] (hp : Near (𝓝 p₀) p) (hq : p₀.q ≠ 0)
    (hc : Twin d k 1 (fun i y => connErr a (s i) (p.zoom y)) p)
    (hw : Twin d k 1 (fun i y => weylErr a (H i) (s i) (p.zoom y)) p)
    (hh : Twin d k 1 H p) :
    Twin d k 1 (fun i y => s i (p.zoom y).ap) p := by
  have r : ContDiffAt ℝ k (fun p : Pt => Real.exp (-p.t)) p₀ :=
    contDiffAt_fst.fst.neg.exp
  have tw := (Twin.single (.of_near r hp)).smul hh
  simp only [mul_one] at tw
  have we := hw.add (tw_zoom hp tw)
  simp only [weylErr, sub_add_cancel] at we
  have pair : Twin d k 1 (fun i y => cyl (s i) (p.zoom y) - cyl (lk a) (p.zoom y)) p :=
    hc.prodMk we
  have cy := pair.add (tw_zoom hp (.single (.of_near (cd_model a hq) hp)))
  simp only [sub_add_cancel] at cy
  have cz := (State.contDiffAt_zoomL (Real.exp_ne_zero _)).comp p₀ r
  have result := (tw_zoom hp (.single (.of_near cz hp))).clm_apply cy
  simpa only [mul_one, Function.comp_apply, cyl, State.zoomL_apply, ← State.zoom_mul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, State.zoom_one] using result

/-- Convert interior estimates and local bounds on the profile to local
paired estimates. -/
public theorem twin_local_regular [KP.ModelTheory] (hp : Near (𝓝 p₀) p) (hq : p₀.q ≠ 0)
    {P : Hy (Pt → Prop)} (hc : Estimate.O 1 (interiorCost w P a d k H s))
    (hh : Twin d k 1 H p) (h : Ev (P p ∧ p.Regular ∧ 0 < p.x))
    (hx : w = .future → 0 < p₀.x) :
    Twin d k 1 (fun i y => s i (p.zoom y).ap) p := by
  obtain ⟨c,v⟩ := interiorCost_iff.mp hc p h.left h.right.left h.right.right
  have sc : Near (𝓝 (σ p₀.t)) (σ p.t) :=
    hp.fst.fst.map_nhds (f := σ) ((Real.continuous_exp.comp (continuous_id.neg.div_const 16)).continuousAt)
  have dx : Near (𝓝 (p₀.x ^ w.maxVPower)) (p.x ^ w.maxVPower) :=
    hp.fst.snd.map_nhds (continuousAt_id.rpow_const (by
      cases w
      · exact .inr le_rfl
      · exact .inl (hx rfl).ne'))
  simp only [one_mul] at c v
  exact recover_raw hp hq (c.mono (near_real (sc.pow _)))
    (v.mono (near_real ((sc.pow _).mul dx))) hh

private theorem within : w.range ⊆ Icc (0:ℝ) (7/5) := by
  cases w
  · exact subset_rfl
  · exact fun _ h => ⟨h.1.le, h.2.trans (by norm_num)⟩

/-- Local conormal bounds; no normalization restriction on the limiting
nonzero angle. -/
public theorem twin_local_gen [KP.ModelTheory] {P : Hy (Pt → Prop)}
    (hc : Estimate.O 1 (interiorCost w P a d k H s))
    (hh : Estimate.O 1 (critCost d k H))
    (eqv : Ev (∀ i, AP.IsEquiv (s i)))
    (hp : Near (𝓝 p₀) p) (hq : p₀.q ≠ 0)
    (h : Ev p.Work) (lift : Ev (∀ u, u ≠ 0 → P (p.1,u))) (hxp : Ev (0 < p.x))
    (hx : w = .future → 0 < p₀.x) :
    Twin d k 1 (fun i y => s i (p.zoom y).ap) p := by
  let r := ‖p₀.q‖⁻¹
  let g : Pt → Pt := AP.Pt.turn r
  have cg : ContDiff ℝ k g :=
    contDiff_fst.prodMk ((contDiff_const (c := (r:ℂ))).smul contDiff_snd)
  have ng := hp.map_nhds cg.continuous.continuousAt
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hq)
  have u : ‖(g p₀).q‖ = 1 := by
    change ‖(r:ℂ) • p₀.q‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)
  have gn : (g p₀).q ≠ 0 := norm_pos_iff.mp (u.symm ▸ zero_lt_one)
  have reg : Ev (g p).Regular :=
    ng.snd.norm.mem (Icc_mem_nhds (by rw [u]; norm_num) (by rw [u]; norm_num))
  have ne := ng.snd.ev (eventually_ne_nhds gn)
  have dom : Ev (P (g p)) := (lift.and ne).mono fun h => h.1 _ h.2
  have work : Ev (g p).Work := (h.and ne).mono fun h => ⟨h.1.1,h.2⟩
  have tw := twin_local_regular ng gn hc (critCost_iff.mp hh _ work reg)
    (dom.and (reg.and hxp)) hx
  refine (tw.comp_right (centered (.of_near cg.contDiffAt hp))).congr fun i => ?_
  filter_upwards [eqv,h] with _ eqv h
  filter_upwards [continuous_snd.continuousAt.eventually_ne h.2] with y hy
  exact ((eqv i).radialSpin (p.zoom y).ap hy r hr).symm

public theorem twin_local [KP.ModelTheory] {A : ℝ}
    (hc : Estimate.O 1 (interiorCost w (w.domain A) a d k H s))
    (hh : Estimate.O 1 (critCost d k H))
    (eqv : Ev (∀ i, AP.IsEquiv (s i)))
    (hp : Near (𝓝 p₀) p) (hq : p₀.q ≠ 0)
    (h : Ev (w.domain A p ∧ 0 < p.x))
    (hx : w = .future → 0 < p₀.x) :
    Twin d k 1 (fun i y => s i (p.zoom y).ap) p := by
  exact twin_local_gen hc hh eqv hp hq (h.left.mono fun h => ⟨within h.2.1, h.2.2⟩)
    (h.left.mono fun h _ hu => ⟨h.1,h.2.1,hu⟩) h.right hx

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
