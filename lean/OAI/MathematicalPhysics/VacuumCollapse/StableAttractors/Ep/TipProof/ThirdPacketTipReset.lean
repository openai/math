module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TipProof.ThirdPacketTipTaylor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRenew
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Action
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.SubDil

/-!
# Reset, generator, and projection at the normalized north pole

Proofs for `Tip`.

* Estimates near the normalized pole: regular optics, principal and
  subprincipal symbols. Directly from `TipGlass` (`Ready`), not via
  a high-frequency patch.
* Reset coefficients `FVec.back`. The stamp: use the crossed trace from
  the low slots to convert left to Weyl; bounds and linearity.
* Application on the window: build a patch there, then estimate by the
  two-term expansion, with the Taylor estimate for the principal term
  and freezing the subprincipal.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TipProof

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Est Price VDom

open Packet PS Source Filter Topology
open scoped Matrix.Norms.Elementwise EstAuto

variable [Epoch]

open Packet.Glass Packet.PolarCalc ER
open scoped SymbolEst.Linear

variable {d e m : ℝ} {o : ℋ (X 4)} {G : ℋ Glass} {z : ℋ Z4} {W : ℋ Change}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Estimates at normalized frequencies

On the ball around the pole, the view remains asymptotically good by
small variation. Hence symbol bounds for point symbols (`pt`, size zero).
For symbols on one more jet, linear in that part (`first`),
lose only one derivative charge `d`, by evaluation of a controlled CLM. -/

def Ball (o : ℋ (X 4)) (z : ℋ Z4) := K.Bd belt (z - (o, north))

lemma Ball.base (hz : Ball o z) : tipNear o z.1 := Scale.Bd.fst hz

lemma center : Ball o (o, north) := by unfold Ball; vdom

omit [Epoch] in
lemma north_norm : ‖north‖ = 1 := by simp [north, X.norm_cons]

/-- Alias for dot notation in these internals. -/
abbrev Ready := TipGlass

omit [Epoch] in
lemma pull {f : ℋ (X 4 → F)} (hf : K.Sym d m f z.1) : K.Sym d m (fun y => f y.1) z :=
  Gauge.Drift.kthen (f := Prod.fst) (by est) hf

namespace Ready

variable (hg : Ready d o G)
include hg

lemma tight_d : tight d := ⟨hg.lower, hg.upper⟩

lemma optic_sym (hz : Ball o z) : K.Sym d 0 G.optic z.1 :=
  (hg.field _ hz.base).fst

lemma aux_sym (hz : Ball o z) : K.Sym d 0 G.fr.a z.1 :=
  (hg.field _ hz.base).snd.fst

variable [lad : Ladder]
include lad

lemma view_sym (hz : Ball o z) : K.Sym d 0 G.view z := by
  have hd := hg.tight_d
  have hb : K.Bd 0 z.2 := by vdom [Scale.Bd.snd hz]
  have hz' : K.Sym d 0 (fun y => y.2) z := Gauge.Drift.ksym (by est) hb
  exact (pull (hg.optic_sym hz)).prodMk hz'

lemma view_cv (hz : Ball o z) : ∃ s, Cv (G.view z) s ∧ good s := by
  obtain ⟨s, hs, gs⟩ := hg.valid
  change Cv (G.view (o, ‖north‖⁻¹ • north)) s at hs
  simp only [north_norm, inv_one, one_smul] at hs
  have bd := Patch.sym_spread (fun t ht => hg.view_sym ht) hz
  exact ⟨s, Cv.perturb_bd hs bd (by price [hg.tight_d, slack_eq]), gs⟩

lemma reg (hz : Ball o z) : Ev (G.Reg z) := by
  have hrow : Ev (∀ᶠ y in 𝓝 z.1, G.j y 0 = dtCov) :=
    Patch.ev_nhds fun y hy => hg.time y ((Patch.recenter hz.base).mp hy)
  obtain ⟨_, hs, gs⟩ := hg.view_cv hz
  evt [hrow, hs.eventually (good_near gs), (hg.optic_sym hz).uc 1 le_top] with hr gh h
  exact ⟨good_view.mp (gh hr.self_of_nhds), h, hr⟩

lemma smooth {f : View → F}
    (hf : ∀ s, good s → CAt ⊤ f s) (hz : Ball o z) :
    K.Sym d 0 (fun y => f (G.view y)) z := by
  obtain ⟨s, hs, gs⟩ := hg.view_cv hz
  exact Patch.asym_cv (hg.view_sym hz) hs (hf s gs)

variable {w : ℝ} {f : Glass → Z4 → F}

lemma pt (hf : OfPoint w f) (hz : Ball o z) : K.Sym d 0 (f G) z :=
  (hg.smooth (fun _ => hf.reg) hz).congr (.all (.of_forall fun _ => hf.raw))

lemma first (hf : OfJet w f) (hz : Ball o z) : K.Sym d d (f G) z := by
  have hd := hg.tight_d
  have hj : K.Sym d d (fun y => (G.jet y).2) z := by
    refine pull (f := fun x => (grad4 G.optic x, G.fr.a x)) ?_
    unfold grad4
    est [hg.optic_sym hz, hg.aux_sym hz]
  have hl := hg.smooth (Patch.jetL_reg hf) hz
  refine ((hl.keval hj).kmono (zero_add _).le).congr ?_
  evt [hg.reg hz] with h
  refine h.eventually.mono fun y hy => (hf.eq hy).trans ?_
  exact Patch.linear_at (hf.linear (good_view.mpr hy.toGood)) _

end Ready

/-! ### The backward phase and order-zero symbol

Allow the input change `W` a larger derivative charge `e ≥ d`;
needed for renewal (`Ready.control`). -/

section
open VacuumCollapse.Extensions
omit [Epoch]

-- Matrix rewrites for estimation via CLMs.

variable {I J M N : Type} [Fintype I] [Fintype J] [Fintype M] [Fintype N]

private lemma mul_apply (x : Matrix I J ℝ) (y : Matrix J M ℝ) :
    x * y = Matrix.mulRealCLM x y := rfl

private lemma mulVec_apply (x : Matrix I J ℝ) (y : J → ℝ) :
    x.mulVec y = Matrix.mulVecRealCLM (m := I) (n := J) (R := ℝ) x y := rfl

private lemma slice_apply (x : Matrix I J ℝ) (r : M → I) (c : N → J) :
    x.submatrix r c = PolarCalc.slice r c x := rfl

variable {x : ℋ (X 4)}

set_option backward.isDefEq.respectTransparency.types false in
lemma action_sym (ha : K.Sym e 0 G.fr.a x)
    (he : 0 ≤ e) (hw : K.Sym e m W x) :
    K.Sym e (m+e) (G.action0 W) x := by
  change K.Sym _ _ (fun y => G.action0 W y) x
  simp only [action0_eq, actionScale]
  unfold grad4 Change.v Change.l Raw.z
  est

set_option backward.isDefEq.respectTransparency.types false in
lemma act_sym (ha : K.Sym e 0 G.fr.a x) (hg : K.Sym e 0 G.g x)
    (he : 0 ≤ e) (hw : K.Sym e m W x) :
    K.Sym e (m+e) (G.act W G.g) x := by
  have ha' := action_sym ha he hw
  have hv : K.Sym e m W.v x := hw.fst
  change K.Sym _ _ (fun y => G.act W G.g y) x
  simp only [act_eq, mulVec_apply]
  est

end

namespace Ready

variable [lad : Ladder] (hg : Ready d o G) (he : d ≤ e) (hw : tipField e o m W)
include lad hg he hw

lemma phase_sym (hz : Ball o z) : K.Sym e m (G.phase W) z := by
  unfold phase Change.v
  est [pull (hw _ hz.base), (hg.pt cov_ofPoint hz).kcost he]

lemma var_sym (hz : Ball o z) : K.Sym e (m+e) (G.varTT W) z := by
  have ha := (hg.aux_sym hz).kcost he
  have hb : K.Sym e 0 G.g z.1 := (hg.optic_sym hz).fst.kcost he
  have huv := pull (act_sym ha hb (hg.lower.trans he) (hw _ hz.base))
  have v : K.Sym e (m+e) (fun y => (((G.act W G.g y.1, 0), 0) : View)) z :=
    (huv.prodMk .zero).prodMk .zero
  have hl := hg.smooth (fun _ gs => (tt_ofPoint.reg gs).fderiv_right (by simp)) hz
  exact ((hl.kcost he).keval v).kmono (zero_add _).le

set_option backward.isDefEq.respectTransparency.types false in
lemma left_sym (hz : Ball o z) : K.Sym e (m+2*e) (G.subLeft W) z := by
  have he' := hg.lower.trans he
  have hu := hw _ hz.base
  have ha := (hg.aux_sym hz).kcost he
  have ht := (hg.pt tt_ofPoint hz).kcost he
  have hc := (hg.pt cov_ofPoint hz).kcost he
  have hv : K.Sym e m W.v z.1 := hu.fst
  have hd (i : Fin 4) := pull (hv.kpd i)
  unfold subLeft commTT
  simp only [mul_apply, slice_apply]
  est [(hg.first turnLeft_ofJet hz).kcost he,
    (hg.pt topLift_ofPoint hz).kcost he, pull hv,
    hg.var_sym he hw hz, pull (action_sym ha he' hu)]

end Ready

/-! ### Reduction to Slice, and crossed trace -/

variable {P : ℋ (Z4 → ℝ)}

/-- Both the Hamiltonian and the backward phase. -/
structure SymbolPhase (d m : ℝ) (o : ℋ (X 4)) (P : ℋ (Z4 → ℝ)) : Prop where
  homog : Ev (Homog P)
  sym : ∀ z : ℋ Z4, Ball o z → K.Sym d m P z

lemma Ready.phase_symbol [Ladder] (hg : Ready d o G) (he : d ≤ e) (hw : tipField e o m W) :
    SymbolPhase e m o (G.phase W) :=
  ⟨Ev.all (fun z _ => phase_dil G W z), fun _ => hg.phase_sym he hw⟩

lemma Ready.ham_symbol [Ladder] (hg : Ready d o G) : SymbolPhase d 0 o G.ham :=
  ⟨Ev.all (fun z _ => ham_dil G z), fun _ => hg.pt ham_ofPoint⟩

omit [Epoch] in
lemma test_map (u : ℋ Stage) : K.Wander d (-d) (FVec.testAt o) u := by
  unfold FVec.testAt Source.lift
  est

lemma test_ball {u : ℋ Stage} (hu : K.Bd belt (u - pole)) :
    Ball o (FVec.testAt o u) := by
  unfold Ball
  simp only [← test_pole]
  exact (hu.wander_lip (fun _ _ => test_map (d := 0) _)).mono (by price)

lemma SymbolPhase.slice (hp : SymbolPhase d m o P) : Slice d m (reduce o P) :=
  fun u hu => ((test_map u).kthen (hp.sym _ (test_ball hu))).neg

lemma SymbolPhase.trace (hp : SymbolPhase d m o P) :
    Ev (cross P (o, north) = traceRow (read cfg (reduce o P))) := by
  evt [hp.homog, (hp.sym _ center).uc (cfg.N+1) le_top] with hd hr
  exact (trace_reduction (by simpa using hr) hd).symm

/-! ## Reset via the Weyl correction -/

/-- Record a pose and first column. -/
def engrave : Pose cfg × TwoMat →L[ℝ] FVec := LinearMap.toContinuousLinearMap {
  toFun p := FVec.record (p.1, p.2 1 0 / 2) (p.2 0 0)
  map_add' _ _ := by
    funext i
    cases i with
    | spin => exact add_div ..
    | _ => rfl
  map_smul' r p := by
    funext i
    cases i with
    | spin => exact mul_div_assoc ..
    | _ => rfl
}

def weyl : Pose cfg × TwoMat →L[ℝ] TwoMat := LinearMap.toContinuousLinearMap {
  toFun p := p.2 + (traceRow p.1 / 2) • 1
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_div, add_smul]
    rw [add_add_add_comm]
  map_smul' _ _ := by simp [mul_div_assoc, smul_add, smul_smul]
}

/-- Record in terms of left symbol. -/
def stamp : Pose cfg × TwoMat →L[ℝ] FVec :=
  engrave.comp ((ContinuousLinearMap.fst ..).prod weyl)

section

variable (G : Glass) (W : Change) (o : X 4)

def pose : Pose cfg := read cfg (reduce o (G.phase W))

lemma back_apply : FVec.back G W o = engrave (pose G W o, G.sub W (o, north)) := by
  rw [FVec.back, FVec.project, test_pole]
  rfl

lemma back_stamp (ht : cross (G.phase W) (o, north) = traceRow (pose G W o)) :
    FVec.back G W o = stamp (pose G W o, G.subLeft W (o, north)) := by
  rw [back_apply, Glass.sub, ht]
  rfl

/-- Left symbol at center reproduced by the low frame: uses polarization
(so the Weyl column suffices), and the same trace to undo the correction. -/
lemma back_left (ht : cross (G.phase W) (o, north) = traceRow (pose G W o))
    (hg : G.Reg (o, north)) :
    leftRow (FVec.back G W o) = G.subLeft W (o, north) := by
  obtain ⟨a, b, hab⟩ := sub_pol hg W
  rw [back_apply, hab]
  rw [Glass.sub, ht] at hab
  have heng : engrave (pose G W o, pol a b) = FVec.record (pose G W o, b) a := by
    change FVec.record (_, pol a b 1 0 / 2) (pol a b 0 0) = _
    simp [pol_form]
  rw [heng, left_eq, trace_record]
  apply add_right_cancel (b := (traceRow (pose G W o) / 2) • 1)
  rw [hab, ← pol_scalar, ← pol_add, sub_add_cancel, add_zero]
  rfl

end

set_option backward.isDefEq.respectTransparency.types false in
lemma Ready.reset_bd [Ladder] (hg : Ready d o G)
    (he : d ≤ e) (hw : tipField e o m W) :
    K.Bd (m+(cfg.N+3)*e) (FVec.back G W o) := by
  have hp := hg.phase_symbol he hw
  have ha : K.Bd (m+(cfg.N+1)*e) (pose G W o) := read_bd (hg.lower.trans he) hp.slice
  have hb := (hg.left_sym he hw center).kval
  have he' := hg.lower.trans he
  have hh : K.Bd (m+(cfg.N+3)*e) (stamp (pose G W o, G.subLeft W (o, north))) := by est
  refine hh.congr ?_
  evt [hp.trace] with h
  exact (back_stamp G W o h).symm

/-! ### Linearity -/

section

variable (G : Glass) (z : Z4) (o : X 4)
variable {A B : Change} (r s : ℝ)

omit [Epoch] in
lemma phase_mix : G.phase (r • A + s • B) = r • G.phase A + s • G.phase B := by
  funext y
  simp only [phase, Change.v_mix, Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct]

omit [Epoch] in
lemma subLeft_mix (ha : CAt 1 A.v z.1) (hb : CAt 1 B.v z.1) :
    G.subLeft (r • A + s • B) z = r • G.subLeft A z + s • G.subLeft B z := by
  let C := r • A + s • B
  have hpd (i) : pd i C.v z.1 = r • pd i A.v z.1 + s • pd i B.v z.1 :=
    congrFun (grad_mix ha hb r s) i
  have hv : G.varTT C z = r • G.varTT A z + s • G.varTT B z := by
    unfold varTT
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg _ (Prod.ext (Prod.ext (act_mix G ha hb r s G.g) (by simp)) (by simp))
  have hc : G.commTT C z = r • G.commTT A z + s • G.commTT B z := by
    unfold commTT
    simp only [hpd]
    simp only [C, Change.v_mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_dotProduct, smul_dotProduct,
      add_smul, ← smul_smul, smul_sub, Finset.sum_add_distrib, Finset.smul_sum]
    abel
  change G.subLeft C _ = _
  unfold subLeft
  rw [hv, hc]
  unfold C
  rw [action0_mix G ha hb, Change.v_mix]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, ← smul_smul, smul_neg, smul_add,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
  abel

def Admissible (A : Change) : Prop :=
  CAt 1 A.v o ∧ CAt ((cfg.N : ℕ∞)+1) (G.phase A) (o, north)

/-- Under regularity at center, projection respects mixing. Stamp
expresses it in terms of left and phase readings, both linear. -/
lemma back_mix (ha : Admissible G o A) (hb : Admissible G o B) :
    FVec.back G (r • A + s • B) o = r • FVec.back G A o + s • FVec.back G B o := by
  let n := (cfg.N : ℕ∞)+1
  let h (W) := reduce o (G.phase W)
  have ht (W) (hw : CAt n (G.phase W) (o, north)) :=
    back_stamp G W o (trace_reduction hw (fun _ _ => phase_dil G W _)).symm
  have hc : CAt n (G.phase (r • A + s • B)) (o, north) := by
    rw [phase_mix]
    exact (ha.2.const_smul r).add (hb.2.const_smul s)
  have hp : pose G (r • A + s • B) o = r • pose G A o + s • pose G B o := by
    have hh : h (r • A + s • B) = r • h A + s • h B := by
      funext u
      simp only [h, reduce, phase_mix, Pi.add_apply, Pi.smul_apply, smul_neg, neg_add]
    have hu : CAt n (h A) pole := reduce_reg _ ha.2
    have hv : CAt n (h B) pole := reduce_reg _ hb.2
    change read cfg (h _) = _
    rw [hh, read_add (h := r • h A) (k := s • h B) _ (hu.const_smul r) (hv.const_smul s),
      read_smul _ hu, read_smul _ hv]
    rfl
  rw [ht _ hc, ht _ ha.2, ht _ hb.2, hp,
    subLeft_mix G (o, north) r s ha.1 hb.1, ← map_smul, ← map_smul, ← map_add]
  rfl

end

namespace Ready
open scoped Sat.Tactic

variable [lad : Ladder] (hg : Ready d o G)
include lad hg

lemma admissible (hw : tipField d o m W) : Ev (Admissible G o W) := by
  have ha : K.Sym d m W.v o := (hw o center.base).fst
  have hp := hg.phase_sym le_rfl hw center
  evt [ha.uc 1 le_top, hp.uc (cfg.N+1) le_top] with ha hp
  exact ⟨ha, by simpa using hp⟩

lemma add (hw : tipField d o m W) {m' : ℝ} {W' : ℋ Change}
    (hw' : tipField d o m' W') :
    Ev (FVec.back G (W+W') o = FVec.back G W o + FVec.back G W' o) := by
  evt [hg.admissible hw, hg.admissible hw'] with ha hb
  simpa using back_mix G o 1 1 ha hb

lemma smul (hw : tipField d o m W) (r : ℋ ℝ) :
    Ev (FVec.back G (r • W) o = r • FVec.back G W o) := by
  evt [hg.admissible hw] with ha
  simpa using back_mix G o r 0 ha ha

/-! ### Uniform control and plotting of reset

By renewal on the belt itself (cost `-belt`),
pointwise bounds suffice to bound the reset given a priori symbol bounds.
Hence also reset preserves plots in the input change: use this control on
linear combinations. -/

lemma control {b : ℝ} (hw : tipField d o m W)
    (hb : ∀ x : ℋ (X 4), tipNear o x → K.Bd (b-(cfg.N+3)*(-belt)) (W x)) :
    K.Bd b (FVec.back G W o) := by
  let a := b-(cfg.N+3)*(-belt)
  have he : d ≤ -belt := by price [hg.tight_d, slack_eq]
  suffices tipField (-belt) o a W from (hg.reset_bd he this).mono (sub_add_cancel ..).le
  intro x hx
  refine K.renew_ball (a := m) fun y hy => ?_
  rw [neg_neg] at hy
  have hz : tipNear o y := (Patch.recenter hx).mp hy
  exact ⟨(hw y hz).kcost he, hb y hz⟩

lemma negl (hw : tipField d o m W)
    (hb : ∀ x : ℋ (X 4), tipNear o x → K.Negl (W x)) :
    K.Negl (FVec.back G W o) :=
  fun _ => hg.control hw (fun x hx => hb x hx _)

lemma plot {V : ℋ (ℝ → Change)}
    (hv : ∀ t : ℋ ℝ, K.Bd 0 t → tipField d o m (V t))
    (hp : ∀ x : ℋ (X 4), tipNear o x → K.Plot .arc (fun t => V t x)) :
    K.Plot .arc (fun t => FVec.back G (V t) o) := by
  have hs : Sat (tipNear o) := by unfold tipNear; sati
  refine PowerBall.Plot.normed (PowerBall.plot_of_control hs (fun x t => V t x) hp
    (fun b => ⟨b-(cfg.N+3)*(-belt), ?_⟩))
  intro n t r ht hr hb
  have hv' (i) := hv _ (ht i)
  have single (i) : tipField d o m (r i • V (t i)) :=
    fun x hx => (Gauge.Sym.kconst (hr i)).ksmul₀ (hv' i x hx)
  have sum (s : Finset (Fin n)) : tipField d o m (∑ i ∈ s, r i • V (t i)) := by
    intro x hx
    change K.Sym _ _ (fun y => (∑ i ∈ s, r i • V (t i)) y) x
    simp only [Finset.sum_apply]
    exact Gauge.Sym.sum _ fun i _ => single i x hx
  have he (s : Finset (Fin n)) :
      Ev (FVec.back G (∑ i ∈ s, r i • V (t i)) o = ∑ i ∈ s, r i • FVec.back G (V (t i)) o) := by
    induction s using Finset.induction_on with
    | empty => simpa using hg.smul (hv 0 .zero) 0
    | @insert i s hi ih =>
      evt [hg.add (single i) (sum s), hg.smul (hv' i) (r i), ih] with ha hm h
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ha, hm, h]
  refine (hg.control (sum .univ) ?_).congr (he _)
  intro x hx
  simpa only [Finset.sum_apply, Pi.smul_apply] using hb x hx

end Ready

/-! ## Passing to the actual frequency -/

lemma at_one [Ladder] : K.Bd (0.03*p) (1 : ℋ ℝ) := by dominance

variable [lad : Ladder] {ℓ : ℝ} {w : ℋ Z4} {v : Cyl.Rates}

namespace Window
open scoped EvRW

variable (hw : Window v o ℓ w)
include hw lad

lemma ball : Ball o (w.1, (-rate w)⁻¹ • w.2) := by
  refine Scale.Bd.congr (test_ball (o := o) hw.near_loc) ?_
  evt [hw.base_eq, hw.freq_scale, hw.pos_scale] with hx hξ hp
  rw [← hx, ← hξ, inv_smul_smul₀ hp.ne']

lemma norm : Ev (‖w.2‖ = -rate w) := by
  have h : Cv (loc o w) pole := cv_belt cv_const hw.near_loc
  have h' : Cv (loc o w).2 0 := (continuous_snd.tendsto _).comp h
  have hu := h'.norm.eventually (ge_mem_nhds (by simp : ‖(0 : X 2)‖ < 1))
  evt [hw.freq_scale, hw.pos_scale, hu] with h ht hu
  rw [← h, norm_smul, Real.norm_of_nonneg ht.le]
  simp [FVec.testAt, Source.lift, X.norm_cons, hu]

lemma patch_freq : K.Mag ℓ w.2 :=
  .of_norm (hw.mag.neg.congr (hw.norm.mono Eq.symm))

lemma valid (hg : Ready d o G) : Glass.Valid G w := by
  obtain ⟨_, hs, gs⟩ := hg.view_cv hw.ball
  refine ⟨_, hs.congr' ?_, gs⟩
  evt [hw.norm] with h
  rw [h]

variable (hg : Ready d o G)
include hg

def patch : Patch pScope where
  z := w
  ℓ := ℓ
  d := d
  pos := show 0 < p by price
  freq := hw.patch_freq
  lower := hw.lower
  upper := hw.upper
  nonneg := hg.lower
  small := show d ≤ 0.005*p by price [hg.tight_d, slack_eq]

lemma patch_near {x : ℋ (X 4)} (hx : (hw.patch hg).near x) : tipNear o x := by
  change K.Bd belt (x-o)
  change K.Bd (-0.02*p) (x-w.1) at hx
  vdom [hx, show K.Bd belt (w.1-o) from hw.ball.base]

lemma fits : (hw.patch hg).Fits G :=
  ⟨hw.valid hg, fun _ hx => hg.field _ (hw.patch_near hg hx),
    fun _ hx => hg.time _ (hw.patch_near hg hx)⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Assemble the two-term approximation from principal and subprincipal estimates. -/
lemma combine {I : Type} [Fintype I] [DecidableEq I] {r : ℝ}
    {A : ℋ (ℝ → Symbol I I)} {b : ℋ (Z4 → ℝ)} {c : ℋ (Z4 → Matrix I I ℝ)}
    {b' : ℋ ℝ} {c' : ℋ (Matrix I I ℝ)}
    (ha : (hw.patch hg).TwoTerm r A (Packet.root I b) (fun z => cx (c z)))
    (hb : K.Bd m (b w - b')) (hc : K.Bd m (c w - c')) (hr : r - 1.58*p ≤ m) :
    K.Bd m (A 1 w - (ip b' + cxL c')) := by
  have ha : K.Bd (r-1.58*p) (A 1 w - (ip (b w) + cxL (c w))) := by
    simpa only [one_smul] using! (ha.error2 at_one).bd
  have h : K.Bd m (ip (b w - b') + cxL (c w - c')) := by est
  simp only [map_sub, ← add_sub_add_comm] at h
  simpa only [sub_add_sub_cancel] using (ha.mono hr).add h

/-- Freezing a degree-zero term at the normalized center. -/
lemma zeroth {f : ℋ (Z4 → F)}
    (hf : ∀ z : ℋ Z4, Ball o z → K.Sym d (m+2*d) f z)
    (hd : Ev (∀ z, G.Reg z → ∀ t : ℝ, 0 < t → f (z.1, t • z.2) = f z)) :
    K.Bd (m-gap) (f w - f (o, north)) := by
  refine ((Patch.sym_spread hf hw.ball).mono (by price [hg.tight_d, slack_eq])).congr ?_
  evt [hd, hg.reg hw.ball, hw.pos_scale] with hd hr ht
  rw [← hd _ hr _ ht]
  dsimp only
  rw [smul_inv_smul₀ ht.ne']

/-! ### Aligned applications: velocity and generator

Agreement with targeted slots (`ha`) handles the Hamiltonian; also lets
us replace its crossed trace by target trace. -/

variable (ha : K.Bd (-2*p) (read cfg (reduce o G.ham) - (target cfg v).1))
include ha

lemma ham_error : K.Bd (-gap) (G.ham w - leading v o w) :=
  hw.leading_error hg.tight_d hg.ham_symbol.homog hg.ham_symbol.slice ha

set_option backward.isDefEq.respectTransparency.types false in
lemma vel : K.Bd (0.3*p) (pScope.vel G 1 w) := by
  have h : K.Bd (ℓ - 0.79*p) (pScope.vel G 1 w - ip (G.ham w)) :=
    ((hw.fits hg).lead_vel.error at_one).bd
  have hb := hw.band_w
  have h' : K.Bd (0.3*p) (G.ham w) := by vdom [hw.ham_error hg ha, hw.leading_bd]
  have hi : K.Bd (0.3*p) (ip (ι := IdS) (G.ham w)) := by est
  simpa only [sub_add_cancel] using (h.mono (by price)).add hi

omit hw in
lemma div_error : K.Bd (-gap) (G.div (o, north) - targetTrace v) := by
  have h : K.Bd (-gap) (traceRow (read cfg (reduce o G.ham) - (target cfg v).1)) := by est
  simp only [map_sub, trace_target] at h
  exact h.congr (hg.ham_symbol.trace.mono fun he => congrArg (· - targetTrace v) he.symm)

lemma left_error :
    K.Bd (-gap) (G.turnLeft w - (G.turn (o, north) - (targetTrace v / 2) • 1)) := by
  have hd := hg.lower
  have h := hw.zeroth hg (m := 0)
    (fun _ hz => (hg.first turnLeft_ofJet hz).kmono (by price))
    (Ev.all fun _ h _ => turnLeft_ofJet.dil₀ h)
  have he := div_error hg ha
  have hs : K.Bd (-gap) (((G.div (o, north) - targetTrace v) / 2) •
      (1 : Matrix BIndex BIndex ℝ)) := by est
  rw [zero_sub] at h
  refine (h.sub hs).congr ?_
  evt []
  rw [turnLeft, turnLeft, sub_div, sub_smul]
  abel

lemma gen :
    K.Bd (-0.3*α*p) (pScope.gen G 1 w - (ip (leading v o w) +
      cxL (G.turn (o, north)) - (targetTrace v / 2) • 1)) := by
  rw [show -0.3*α*p = -gap by unfold gap; ring]
  simp only [add_sub_assoc, ← cxL_one, ← map_smul, ← map_sub]
  exact hw.combine hg (r := ℓ) (hw.fits hg).lead_gen
    (hw.ham_error hg ha) (hw.left_error hg ha) (by price [hw.band_w])

omit ha

/-! ### Backward action -/

lemma back (hm : m < pScope.maxChange) (hf : tipField d o m W) :
    K.Bd (m-gap) (pScope.back G W 1 w -
      (FVec.back G W o).lo (X.tail o) (X.tail w.1, w.2)) := by
  have h := (hw.fits hg).lead_back hm (W := W) (fun _ hx => hf _ (hw.patch_near hg hx))
  have hp := hg.phase_symbol le_rfl hf
  simp only [lo_apply]
  refine hw.combine hg (r := m+ℓ) h ?_ ?_ (by price [hw.band_w])
  · evrw [hw.lift_eq hp.homog]
    simp only [back_apply]
    let L : ℋ TwoMat := G.sub W (o, north)
    exact hw.lifted_error hg.tight_d hp.slice (L 1 0 / 2) (L 0 0)
  · refine (hw.zeroth hg (fun _ => hg.left_sym le_rfl hf)
      (Ev.all (fun _ hr _ => hr.subLeft_dil W))).congr ?_
    evt [hp.trace, hg.reg center] with ht hr
    rw [back_left G W o ht hr]

end Window

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TipProof
