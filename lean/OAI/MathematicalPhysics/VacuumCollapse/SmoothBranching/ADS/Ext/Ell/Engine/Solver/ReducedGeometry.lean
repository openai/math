module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllKerrBLAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedWeak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Atlas: Compactifying the background states

These are the coordinates for using the smooth arrays of local formulas
from `Core`. On the exterior chart we normalize on fixed spatial-radius
annuli; the time coordinate may also be shifted, using stationarity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section

open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise _root_.ContDiff Topology
open scoped InjectiveBox.Fast
sb_fix_matrix
set_option synthInstance.maxSize 512 -- large spaces of arrays and jets

open Ax Chart Reduced _root_.Filter

open scoped Hot

variable {E F A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-! ## Jet module action -/

def operate (L : JetTwo (E →L[ℝ] F)) (x : JetTwo E) : JetTwo F :=
  (L.1 x.1, fun i => L.2.1 i x.1 + L.1 (x.2.1 i),
    fun i j => (L.2.2 i j x.1 + L.2.1 j (x.2.1 i)) +
      (L.2.1 i (x.2.1 j) + L.1 (x.2.2 i j)))

lemma jetTwo_operate {g : V 4 → E} {L : V 4 → E →L[ℝ] F} {p}
    (h : ContDiffAt ℝ 2 L p) (c : ContDiffAt ℝ 2 g p) :
    jetTwo (fun x => L x (g x)) p = operate (jetTwo L p) (jetTwo g p) := by
  have d := h.differentiableAt two_ne_zero
  have e := c.differentiableAt two_ne_zero
  refine Prod.ext rfl (Prod.ext (funext fun i => pd_clm_apply d e)
    (funext fun i => funext fun j => ?_))
  have ev : pd j (fun x => L x (g x)) =ᶠ[𝓝 p]
      (fun x => pd j L x (g x)) + fun x => L x (pd j g x) := by
    filter_upwards [h.eventually (by decide),c.eventually (by decide)] with _ h c
    exact pd_clm_apply (h.differentiableAt two_ne_zero) (c.differentiableAt two_ne_zero)
  have d2 := (h.pd (m := 1) j le_rfl).differentiableAt one_ne_zero
  have e2 := (c.pd (m := 1) j le_rfl).differentiableAt one_ne_zero
  refine ev.pd_eq.trans ((pd_add (d2.clm_apply e) (d.clm_apply e2)).trans ?_)
  rw [pd_clm_apply d2 e,pd_clm_apply d e2]; rfl

def operateL [FiniteDimensional ℝ E] (L : JetTwo (E →L[ℝ] F)) :
    JetTwo E →L[ℝ] JetTwo F :=
  LinearMap.toContinuousLinearMap {
    toFun := operate L
    map_add' := by
      intro x y
      simp only [operate, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      refine Prod.ext rfl (Prod.ext (funext fun i => add_add_add_comm ..)
        (funext fun i => funext fun j => ?_))
      simp; abel
    map_smul' := by
      intro c x
      simp only [operate, Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,← smul_add]
      rfl }

lemma operate_level (L : JetTwo (E →L[ℝ] F)) {x y} (h : Level x y) :
    Level (operate L x) (operate L y) := by
  simp [Level,operate,h.1,h.2]

lemma operate_scale (L : JetTwo (E →L[ℝ] F)) (x : JetTwo E) (r : ℝ) :
    operate (scale r L) (scale r x) = scale r (operate L x) := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_))
  all_goals simp only [scale,operate,Pi.smul_apply, smul_apply, map_smul,
    smul_smul, pow_two,smul_add]

lemma operate_id (x : JetTwo E) :
    operate (.id ℝ E,0,0) x = x := by simp [operate]

lemma smooth_clm {a : A} {L : A → E →L[ℝ] F}
    (h : ContDiffAt ℝ ∞ (fun x : A × E => L x.1 x.2) (a,0)) :
    ContDiffAt ℝ ∞ L a := by
  simpa only [ContinuousLinearMap.fderiv] using h.fderiv (m := ∞)
    (f := fun a e => L a e) (g := fun _ => 0) contDiffAt_const le_rfl

lemma smooth_operate [FiniteDimensional ℝ E] (L : JetTwo (E →L[ℝ] F)) :
    ContDiffAt ℝ ∞ operateL L := by
  apply smooth_clm
  change ContDiffAt ℝ ∞ (fun x : JetTwo (E →L[ℝ] F) × JetTwo E => operate x.1 x.2) _
  unfold operate
  fun_prop

lemma smooth_prodMap {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {L : A → E →L[ℝ] F} {M : A → G →L[ℝ] H}
    {a : A} (l : ContDiffAt ℝ ∞ L a) (m : ContDiffAt ℝ ∞ M a) :
    ContDiffAt ℝ ∞ (fun t => (L t).prodMap (M t)) a := by
  apply smooth_clm
  exact ((l.comp (a,0) contDiffAt_fst).clm_apply contDiffAt_snd.fst).prodMk
    ((m.comp (a,0) contDiffAt_fst).clm_apply contDiffAt_snd.snd)

lemma smooth_jet {g : A → V 4 → E} {x : A} {q : A → V 4}
    (g' : ContDiffAt ℝ ∞ (Function.uncurry g) (x,q x)) (q' : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (fun x => jetTwo (g x) (q x)) x := by
  have d (i) : ContDiffAt ℝ ∞ (Function.uncurry (fun x => pd i (g x))) (x,q x) := by
    have c := g'.comp ((x,q x),q x) (f := fun z => (z.1.1,z.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (c.fderiv (m := ∞) (f := fun y => g y.1) contDiffAt_snd le_rfl).clm_apply
      contDiffAt_const
  exact (g'.comp x (f := fun x => (x,q x)) (contDiffAt_id.prodMk q')).prodMk
    ((contDiffAt_pi.mpr fun i => (g'.fderiv (m := ∞) q' le_rfl).clm_apply contDiffAt_const).prodMk
      (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
        ((d j).fderiv (m := ∞) q' le_rfl).clm_apply contDiffAt_const))

/-! ## Coefficients for the exterior patch -/

def rotL (k : Rank) (J : M₄) : k.R →L[ℝ] k.R :=
  (k.pullL J).toContinuousLinearMap

lemma rotL_one (k : Rank) : rotL k 1 = .id ℝ _ :=
  ContinuousLinearMap.ext fun _ => k.pull_one _

lemma smooth_rotL (k : Rank) (J) : ContDiffAt ℝ ∞ (rotL k) J :=
  smooth_clm (k.contDiffAt_pull contDiffAt_fst contDiffAt_snd)

def giveJet (J : V 4 → M₄) (p : V 4) : TwoX ℝ →L[ℝ] TwoX ℝ :=
  (operateL (jetTwo (rotL .m ∘ J) p)).prodMap (operateL (jetTwo (rotL .v ∘ J) p))

def saveEq (J : M₄) : TwoY ℝ →L[ℝ] TwoY ℝ :=
  weights.comp ((rotL .m J).prodMap (rotL .v J))

lemma saveEq_apply (J : M₄) (x) :
    saveEq J x = ((2:ℝ) • Rank.m.pull J x.1, -Rank.v.pull J x.2) := rfl

lemma giveJet_id {J : V 4 → M₄} {p} (h : J =ᶠ[𝓝 p] fun _ => 1) :
    giveJet J p = .id ℝ _ := by
  have e (k : Rank) : rotL k ∘ J =ᶠ[𝓝 p] fun _ => .id ℝ _ :=
    h.mono fun _ hx => by rw [Function.comp_apply,hx,rotL_one]
  rw [giveJet, jetTwo_congr (e .m),jetTwo_congr (e .v),jetTwo_const,jetTwo_const]
  exact ContinuousLinearMap.ext fun _ => Prod.ext (operate_id _) (operate_id _)

lemma saveEq_id : saveEq 1 = weights := by
  rw [saveEq,rotL_one,rotL_one]; rfl

def rawExt (a : ℝ) (x : V 4) : Coef ℝ :=
  ((jetTwo (Kerr.bl 0) x, jetTwo (base a) x),1,
    giveJet (fun y => (frame a y)⁻¹) x, saveEq (frame a x))

def rawWick (a : ℝ) (x : V 4) : Coef ℂ :=
  ((jetTwo (model 0).2 x, jetTwo (model a).2 x),1,.id ℝ _,weights)

lemma jetTwo_out {a} (ha : |a| < 1) {p} (hp : p ∈ extDom)
    (k : Rank) {u : V 4 → k.R} (hu : ContDiffAt ℝ 2 u p) :
    jetTwo (out k a u) p =
      operate (jetTwo (fun y => rotL k (frame a y)⁻¹) p) (jetTwo u p) :=
  jetTwo_operate (((smooth_rotL k _).comp p
    ((cd_frame_inv ha hp).comp p (f := fun y => (a,y))
      (contDiffAt_const.prodMk contDiffAt_id))).of_le (by decide)) hu

lemma rawExt_give {a} (ha : |a| < 1) {p} (hp : p ∈ extDom)
    {u : FieldM} {v : FieldV} (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    (rawExt a p).give (jetTwo u p,jetTwo v p) =
      (jetTwo (out .m a u) p,jetTwo (out .v a v) p) := by
  rw [jetTwo_out ha hp _ hu,jetTwo_out ha hp _ hv]; rfl

/-! ## Wick patch -/

lemma Slot.dist_gap {p : Patch} {α : Exp} (i : Slot p α) :
    dist i.y i.x / i.r ≤ (p.grid α).gap i := by
  refine (div_le_div_of_nonneg_left dist_nonneg i.lp (i.ok.le i.hx)).trans ?_
  have h : dist i.y i.x / i.l ≤ 1 :=
    (div_le_one i.lp).mpr (i.near.trans (div_le_self i.lp.le (by norm_num)))
  change _ ≤ if _ then _ else _
  split
  · exact h
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos (dist_pos.mpr (by assumption)) i.lp) h
      (α.property.2.trans (by norm_num : (0.01:ℝ) ≤ 1))

lemma norm_point {x : V 4} {R : ℝ} (ht : |x 0| ≤ R) (hr : srad x ≤ R) : ‖x‖ ≤ R := by
  rw [← tx_sp x,norm_tx]; exact max_le ht ((norm_le_rad _).trans hr)

lemma wick_norm {x : V 4} (hx : x ∈ wickDom) : ‖x‖ ≤ 2 := by
  change (x 0)^2 + _ < _ at hx
  apply norm_point
  · rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (srad x - 1)]
  · nlinarith

variable {α : Exp}

def seat (α : Exp) : inner.Array α (V 4) := (inner.grid α).embed Slot.pt

lemma read_seat (i : Slot inner α) (b) : read i b (seat α) = i.pt b := by
  refine (inner.grid α).test_embed ?_ i b
  refine ⟨2, fun i => (GapGrid.norm_pack_le ..).mpr ⟨wick_norm (wickTrim_sub i.hx),?_⟩⟩
  rw [← dist_eq_norm]
  have := i.dist_gap
  rw [show i.r = 1 from rfl,div_one] at this
  exact this.trans (le_mul_of_one_le_left (dist_nonneg.trans this) (by norm_num))

lemma support_seat {y} (hy : y ∈ (inner.grid α).support (seat α)) : y ∈ wickTrim := by
  have h : IsClosed wickTrim := isClosed_le continuous_rho continuous_const
  refine h.closure_subset_iff.mpr ?_ hy
  rintro _ ⟨i,b,rfl⟩
  exact (read_seat i b) ▸ i.mem b

private lemma wick_dilation (d : Coef ℂ) (h : d.rate = 1) : Dilation 1 d d where
  bg0 := (scale_one _).symm
  bg := (scale_one _).symm
  give x := by simp only [zoomX,scale_one,Prod.mk.eta]
  save := rfl
  rate := h
  scaled := h.trans inv_one.symm

lemma smooth_rawWick [ChartTheory] {a : ℝ} {x} (ha : |a| < 1) (hx : x ∈ wickDom) :
    ContDiffAt ℝ ∞ (fun y : V 4 × ℝ => rawWick y.2 y.1) (x,a) := by
  refine ((smooth_jet ?_ contDiffAt_fst).prodMk (smooth_jet ?_ contDiffAt_fst)).prodMk
    contDiffAt_const
  · exact ((wick_cd (by norm_num) hx).of_le le_top).comp _ contDiffAt_snd
  · exact ((wick_analytic ha hx).of_le le_top).comp (f := fun y : (V 4 × ℝ) × V 4 => (y.1.2,y.2)) ((x,a),x)
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)

def wickCard [ChartTheory] (α : Exp) : Card inner α rawWick (V 4) where
  places := seat α
  readOut y := (rawWick y.2 y.1,1,1)
  good y hy := by
    have hw := wickTrim_sub (support_seat hy)
    have z : |(0:ℝ)| < 1 := by norm_num
    exact ⟨(smooth_rawWick z hw).prodMk contDiffAt_const,
      ⟨wick_nonzero z hw,wick_nonzero z hw⟩,rfl,rfl,rfl⟩
  realizes a i b _ := by
    rw [read_seat]
    refine ⟨wick_dilation _ rfl,fun _ _ h => h,?_⟩
    simp [Slot.w,Slot.σ, Zone.w,Zone.σ, Slot.z,inner,wickZ]

/-! ## Spatial compactification -/

lemma shiftT_eq (t : ℝ) (x : V 4) : shiftT t x = tx t 0 + x := by
  funext i; fin_cases i
  · exact add_comm ..
  all_goals exact (zero_add _).symm

/-- Closed condition on a normalized spatial position. -/
def AtEnd (z : ℝ) (y : V 4) :=
  0 ≤ z ∧ 2.1*z ≤ srad y ∧ 1/2 ≤ srad y

namespace Slot

variable (i : Slot outer α)

def zeta := i.r⁻¹
def centerY (b : Bool) := i.zeta • shiftT (-i.x 0) (i.pt b)
def cap := min i.w 10

lemma zp : 0 < i.zeta := inv_pos.mpr i.rp

lemma one_r : 1 ≤ i.r := le_trans (by norm_num : (1:ℝ) ≤ 2.1) i.hx.1

lemma center_norm : ‖i.centerY false‖ ≤ 1 := by
  rw [centerY,norm_smul,Real.norm_of_nonneg i.zp.le,zeta,inv_mul_le_iff₀ i.rp,mul_one]
  apply norm_point
  · change |i.x 0 + -i.x 0| ≤ _
    rw [add_neg_cancel,abs_zero]; exact i.rp.le
  · rw [srad_shiftT]; exact le_rfl

lemma center_diff : ‖i.centerY true - i.centerY false‖ ≤ (outer.grid α).gap i := by
  rw [centerY,centerY,← smul_sub,norm_smul,Real.norm_of_nonneg i.zp.le,
    shiftT_eq,shiftT_eq,add_sub_add_left_eq_sub,← dist_eq_norm,zeta,← div_eq_inv_mul]
  exact i.dist_gap

lemma atEnd (b) : AtEnd i.zeta (i.centerY b) := by
  unfold AtEnd
  rw [centerY,srad_smul,abs_of_pos i.zp,srad_shiftT,mul_comm 2.1]
  refine ⟨i.zp.le, mul_le_mul_of_nonneg_left (i.mem b).1 i.zp.le, ?_⟩
  rw [zeta,le_inv_mul_iff₀ i.rp]
  have d : i.r ≤ 2 * srad (i.pt b) := by
    cases b
    · exact le_mul_of_one_le_left i.rp.le (by norm_num)
    · exact i.ok.r_near i.hx i.near
  linarith only [d]

lemma one_w : 1 ≤ i.w := Real.one_le_rpow i.one_r (by norm_num : (0:ℝ) ≤ 0.8)

lemma σ_le : i.σ ≤ 1 :=
  Real.sqrt_le_one.mpr ((div_le_one i.rp).mpr (i.ok.le i.hx))

end Slot

abbrev W := V 4 × ℝ × (ℝ × ℝ) × ℝ

def rack (α : Exp) : outer.Array α W :=
  (outer.grid α).embed fun i b => (i.centerY b,i.zeta,(i.w⁻¹,i.σ),i.cap)

lemma read_rack (i : Slot outer α) (b) :
    read i b (rack α) = (i.centerY b,i.zeta,(i.w⁻¹,i.σ),i.cap) := by
  unfold rack read
  rw [GapGrid.test_embed]
  refine ⟨10,fun i => (GapGrid.norm_pack_le ..).mpr ⟨?_,?_⟩⟩
  · simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
    have o : (1:ℝ) ≤ 10 := by norm_num
    rw [abs_of_pos i.zp,abs_of_pos (inv_pos.mpr i.wp),abs_of_pos i.σp,
      Slot.cap, abs_of_pos (lt_min i.wp (by norm_num) : 0 < i.cap)]
    exact ⟨i.center_norm.trans o, (inv_le_one_of_one_le₀ i.one_r).trans o,
      ⟨(inv_le_one_of_one_le₀ i.one_w).trans o,i.σ_le.trans o⟩, min_le_right ..⟩
  · rw [Prod.mk_sub_mk,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact i.center_diff.trans (le_mul_of_one_le_left ((outer.grid α).good i).1.le (by norm_num))

lemma support_rack {w} (hw : w ∈ (outer.grid α).support (rack α)) :
    AtEnd w.2.1 w.1 := by
  have h : IsClosed {w : W | AtEnd w.2.1 w.1} := by
    have c := continuous_srad.comp (continuous_fst (Y := ℝ × (ℝ × ℝ) × ℝ))
    exact (isClosed_le continuous_const continuous_snd.fst).inter
      ((isClosed_le (continuous_const.mul continuous_snd.fst) c).inter
        (isClosed_le continuous_const c))
  refine h.closure_subset_iff.mpr ?_ hw
  rintro _ ⟨i,b,rfl⟩
  change read i b (rack α) ∈ _
  rw [read_rack]
  exact i.atEnd b

/-! ## Compactified coefficients

At inverse radius z and normalized point y the fields for dilation are read
at y/z, extended smoothly to z=0 using asymptotic flatness.
-/

def correction : ℝ × ℝ × V 4 → M₄ :=
  Classical.epsilon fun f => ∀ a z y, |a| < 1 → 2*|z| < srad y →
    ContDiffAt ℝ ω f (a,z,y) ∧
    (0 < z → Kerr.bl a (z⁻¹ • y) = eta 4 + z • f (a,z,y))

def spaceBase (a z : ℝ) (y : V 4) :=
  if 0 < z then base a (z⁻¹ • y) else eta 4 + z • correction (a,z,y)

def spaceFrame (a z : ℝ) (y : V 4) :=
  if 0 < z then frame a (z⁻¹ • y) else 1

lemma spaceFrame_ne {a} (ha : |a| < 1) (z y) : (spaceFrame a z y).det ≠ 0 := by
  unfold spaceFrame; split
  · exact frame_ne ha _
  · simp

lemma spaceFrame_zero (z y) : spaceFrame 0 z y = 1 := by
  unfold spaceFrame; split
  · exact frame_zero _
  · rfl

lemma space_rad {z c : ℝ} {y : V 4} (hz : 0 < z) (hy : c*z < srad y) :
    c < srad (z⁻¹ • y) := by
  rw [srad_smul,abs_of_pos (inv_pos.mpr hz),lt_inv_mul_iff₀ hz,mul_comm z]
  exact hy

section
variable [Kerr.BLTheory] [Kerr.BLExtraTheory] {a z : ℝ} {y : V 4}

lemma smooth_space (ha : |a| < 1) (hz : 0 ≤ z) (hy : 2*z < srad y) :
    ContDiffAt ℝ ∞ (fun t : ℝ × ℝ × V 4 => spaceBase t.1 t.2.1 t.2.2) (a,z,y) ∧
    ContDiffAt ℝ ∞ (fun t : ℝ × ℝ × V 4 => spaceFrame t.1 t.2.1 t.2.2) (a,z,y) := by
  rcases lt_or_eq_of_le hz with hp | rfl
  · have p : ∀ᶠ t : ℝ × ℝ × V 4 in 𝓝 (a,z,y), 0 < t.2.1 :=
      continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hp)
    have d : ContDiffAt ℝ ∞ (fun t : ℝ × ℝ × V 4 => (t.1,t.2.1⁻¹ • t.2.2)) (a,z,y) :=
      contDiffAt_fst.prodMk ((contDiffAt_snd.fst.inv hp.ne').smul contDiffAt_snd.snd)
    let l (t : ℝ × ℝ × V 4) := (t.1,t.2.1⁻¹ • t.2.2)
    have e := space_rad hp hy
    exact ⟨((cd_base_joint ha e).comp (f := l) (a,z,y) d).congr_of_eventuallyEq
        (p.mono fun _ h => ite_eq_left h),
      ((cd_frame ha e).comp (f := l) (a,z,y) d).congr_of_eventuallyEq (p.mono fun _ h => ite_eq_left h)⟩
  · have p : ∀ᶠ t : ℝ × ℝ × V 4 in 𝓝 (a,0,y),
        |t.1| < 1 ∧ 2.25 * |t.2.1| < srad t.2.2 :=
      (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds ha)).and
        ((isOpen_lt (continuous_const.mul continuous_snd.fst.abs : Continuous
          (fun t : ℝ × ℝ × V 4 => 2.25 * |t.2.1|))
          (continuous_srad.comp continuous_snd.snd)).eventually_mem (by simpa using hy))
    have c : ContDiffAt ℝ ω correction (a,0,y) :=
      (Classical.epsilon_spec Kerr.normalised _ _ _ ha (by simpa using hy)).1
    constructor
    · refine (contDiffAt_const (c := eta 4) |>.add
        (contDiffAt_snd.fst.smul (c.of_le le_top))).congr_of_eventuallyEq ?_
      filter_upwards [p] with t ht
      unfold spaceBase; split
      · rename_i h
        have q := space_rad h (by rw [← abs_of_pos h]; exact ht.2 : 2.25*t.2.1 < srad t.2.2)
        exact (base_far _ q).self_of_nhds.trans
          ((Classical.epsilon_spec Kerr.normalised _ _ _ ht.1
            ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 2.25)
              (abs_nonneg _)).trans_lt ht.2)).2 h)
      · rfl
    · refine (contDiffAt_const (c := (1:M₄))).congr_of_eventuallyEq ?_
      filter_upwards [p] with t ht
      unfold spaceFrame; split
      · rename_i h
        exact frame_far (space_rad h (by rw [← abs_of_pos h]; exact ht.2)).le
      · rfl

end

lemma AtEnd.good {z y} (h : AtEnd z y) : 2*z < srad y := by
  linarith only [h.1,h.2.1,h.2.2]

lemma spaceBase_zero (a y) : spaceBase a 0 y = eta 4 := by simp [spaceBase]

lemma spaceBase_ne [Kerr.BLTheory] {a z y} (ha : |a| < 1) (h : AtEnd z y) :
    (spaceBase a z y).det ≠ 0 := by
  rcases lt_or_eq_of_le h.1 with hp | rfl
  · rw [spaceBase,ite_eq_left hp]
    exact (metric_base ha (space_rad hp h.good)).det_ne
  · rw [spaceBase_zero,eta,Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> simp

def spaceCoef (a z : ℝ) (y : V 4) : Coef ℝ :=
  ((jetTwo (spaceBase 0 z) y, jetTwo (spaceBase a z) y),z,
    giveJet (fun p => (spaceFrame a z p)⁻¹) y,saveEq (spaceFrame a z y))

lemma spaceCoef_filtered (a z y) : Filtered (spaceCoef a z y) :=
  fun _ _ h => ⟨operate_level _ h.1,operate_level _ h.2⟩

lemma spaceCoef_flat [Kerr.BLTheory] {z y} (h : AtEnd z y) :
    Flat (spaceCoef 0 z y) := by
  have d := spaceBase_ne (show |(0:ℝ)| < 1 by norm_num) h
  refine ⟨⟨d,d⟩,rfl,giveJet_id (.of_forall fun _ => by simp [spaceFrame_zero]), ?_⟩
  change saveEq (spaceFrame 0 z y) = _
  rw [spaceFrame_zero,saveEq_id]

lemma smooth_spaceCoef [Kerr.BLTheory] [Kerr.BLExtraTheory]
    {t : A} {a z : A → ℝ} {y : A → V 4} (a' : ContDiffAt ℝ ∞ a t)
    (z' : ContDiffAt ℝ ∞ z t) (y' : ContDiffAt ℝ ∞ y t)
    (ha : |a t| < 1) (h : AtEnd (z t) (y t)) :
    ContDiffAt ℝ ∞ (fun t => spaceCoef (a t) (z t) (y t)) t := by
  have baseCd (f : A → ℝ) (f' : ContDiffAt ℝ ∞ f t) (hf : |f t| < 1) :
      ContDiffAt ℝ ∞ (fun t => jetTwo (spaceBase (f t) (z t)) (y t)) t :=
    smooth_jet ((smooth_space hf h.1 h.good).1.comp
      (f := fun x => (f x.1,z x.1,x.2)) (t,y t)
      ((f'.comp _ contDiffAt_fst).prodMk ((z'.comp _ contDiffAt_fst).prodMk contDiffAt_snd))) y'
  have frameCd : ContDiffAt ℝ ∞ (fun x : A × V 4 => spaceFrame (a x.1) (z x.1) x.2)
      (t,y t) :=
    (smooth_space ha h.1 h.good).2.comp (f := fun x => (a x.1,z x.1,x.2)) (t,y t)
      ((a'.comp _ contDiffAt_fst).prodMk ((z'.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
  have giveCd (k : Rank) : ContDiffAt ℝ ∞
      (fun t => operateL (jetTwo (fun x => rotL k (spaceFrame (a t) (z t) x)⁻¹) (y t))) t :=
    (smooth_operate _).comp t (smooth_jet
      ((smooth_rotL k _).comp _ (contDiffAt_inv_mx frameCd (spaceFrame_ne ha _ _))) y')
  have saveCd (k : Rank) : ContDiffAt ℝ ∞
      (fun t => rotL k (spaceFrame (a t) (z t) (y t))) t :=
    (smooth_rotL k _).comp _ (frameCd.comp t (f := fun t => (t,y t))
      (contDiffAt_id.prodMk y'))
  exact ((baseCd (fun _ => 0) contDiffAt_const (by norm_num)).prodMk
    (baseCd a a' ha)).prodMk (z'.prodMk
      ((smooth_prodMap (giveCd .m) (giveCd .v)).prodMk
       (contDiffAt_const.clm_comp (smooth_prodMap (saveCd .m) (saveCd .v)))))

section
variable {a z : ℝ} {b : ℝ} {p y : V 4}

lemma spaceFrame_loc (a y b) (hz : 0 < z) :
    spaceFrame a z y = frame a (tx b 0 + z⁻¹ • y) := by
  rw [spaceFrame, ite_eq_left hz,← shiftT_eq,frame_shift]

variable [Kerr.BLTheory]

lemma spaceBase_loc (a b) (hz : 0 < z) (hy : 2*z < srad y) :
    spaceBase a z y = base a (tx b 0 + z⁻¹ • y) := by
  rw [spaceBase,ite_eq_left hz,← shiftT_eq]
  exact ((both_base a (space_rad hz hy)).time b).symm

lemma spaceBase_zoom (a) (hz : 0 < z) (hy : 2*z < srad y)
    (e : tx b 0 + z⁻¹ • y = p) :
    jetTwo (spaceBase a z) y = scale z⁻¹ (jetTwo (base a) p) := by
  subst p
  rw [← jetTwo_zoom]
  exact jetTwo_congr ((continuous_srad.continuousAt.eventually (lt_mem_nhds hy)).mono
    (fun _ => spaceBase_loc a b hz))

lemma space_dilation (a) (hz : 0 < z) (hy : 2*z < srad y)
    (e : tx b 0 + z⁻¹ • y = p) :
    Dilation z⁻¹ (rawExt a p) (spaceCoef a z y) := by
  refine ⟨?_,spaceBase_zoom a hz hy e,?_,?_,rfl,(inv_inv z).symm⟩
  · change jetTwo (spaceBase 0 z) y = scale _ (jetTwo (Kerr.bl 0) p)
    rw [spaceBase_zoom _ hz hy e, base_zero]
  · have q (k : Rank) : jetTwo (fun x => rotL k (spaceFrame a z x)⁻¹) y =
        scale z⁻¹ (jetTwo (fun x => rotL k (frame a x)⁻¹) p) := by
      rw [← e, ← jetTwo_zoom]
      simp only [spaceFrame_loc a _ b hz]
    have l (k : Rank) (x) :
        operate (jetTwo (fun x => rotL k (spaceFrame a z x)⁻¹) y) (scale z⁻¹ x) =
        scale z⁻¹ (operate (jetTwo (fun x => rotL k (frame a x)⁻¹) p) x) := by
      rw [q,operate_scale]
    intro x; exact Prod.ext (l .m x.1) (l .v x.2)
  · change saveEq (spaceFrame _ _ _) = _
    rw [spaceFrame_loc _ _ b hz,e]; rfl

end

lemma Slot.centerY_eq (i : Slot outer α) (b) :
    tx (i.x 0) 0 + i.zeta⁻¹ • i.centerY b = i.pt b := by
  rw [Slot.centerY,inv_smul_smul₀ i.zp.ne',← shiftT_eq]
  simp [shiftT]

lemma Slot.dilate [Kerr.BLTheory] (i : Slot outer α) (a b) :
    Dilation i.r (rawExt a (i.pt b)) (spaceCoef a i.zeta (i.centerY b)) := by
  simpa only [Slot.zeta,inv_inv] using
    space_dilation a i.zp (i.atEnd b).good (i.centerY_eq b)

def extCard [Kerr.BLTheory] [Kerr.BLExtraTheory] (α : Exp) :
    Card outer α rawExt W where
  places := rack α
  readOut x := (spaceCoef x.2 x.1.2.1 x.1.1,x.1.2.2.1)
  good w hw :=
    let h := support_rack hw
    ⟨(smooth_spaceCoef contDiffAt_snd contDiffAt_fst.snd.fst contDiffAt_fst.fst
      (by norm_num) h).prodMk contDiffAt_fst.snd.snd.fst, spaceCoef_flat h⟩
  realizes a i b _ := by rw [read_rack]; exact ⟨i.dilate .., spaceCoef_filtered .., rfl⟩

lemma belt_trim : belt ⊆ boltTrim 0 :=
  fun _ hx => ⟨(show (2.1:ℝ) ≤ 2.35 by norm_num).trans hx.1,Or.inl rfl⟩

lemma Slot.belt_cap (i : Slot outer α) (hx : i.x ∈ belt) :
    i.cap = i.w := by
  have h : i.w ≤ i.r := by
    simpa only [Real.rpow_one] using! Real.rpow_le_rpow_of_exponent_le i.one_r
      (show (0.8:ℝ) ≤ 1 by norm_num)
  exact min_eq_left (h.trans (hx.2.trans (by norm_num)))

/-- A readout of weighted background jets near the belt, smooth in spin. -/
theorem belt_background [Kerr.BLTheory] [Kerr.BLExtraTheory] (α : Exp) :
    ∃ g : ℝ → outer.Array α (MJ ℝ), ContDiffAt ℝ ∞ g 0 ∧
      ∀ᶠ a in 𝓝 0, ∀ i : Slot outer α, i.x ∈ belt → ∀ b,
        read i b (g a) = i.z.xQty (base a) i.x (i.pt b) := by
  let f (x : W × ℝ) :=
    x.1.2.2.2 • damp x.1.2.2.1.2 (spaceCoef x.2 x.1.2.1 x.1.1).bg
  have hf (w) (hw : w ∈ (outer.grid α).support (rack α)) :
      ContDiffAt ℝ ∞ f (w,0) := by
    have hc : ContDiffAt ℝ ∞
        (fun x : W × ℝ => (spaceCoef x.2 x.1.2.1 x.1.1).bg) (w,0) :=
      (smooth_spaceCoef contDiffAt_snd contDiffAt_fst.snd.fst contDiffAt_fst.fst
        (by norm_num) (support_rack hw)).fst.snd
    refine contDiffAt_fst.snd.snd.snd.smul (ContDiffAt.clm_apply ?_ hc)
    unfold damp blend
    fun_prop
  obtain ⟨g,s,r⟩ := above _ hf (outer.grid α).constant
  refine ⟨g,s,?_⟩
  filter_upwards [r] with a ha i hx b
  rw [ha,read_rack]
  rw [show read i b ((outer.grid α).constant a) = a from (outer.grid α).test_constant ..]
  dsimp only [f]
  rw [(i.dilate a b).bg,i.belt_cap hx,i.damp_scale]; rfl

/-! ## Uniform safety tests on the measurements -/

open _root_.Set

def realField (a : ℝ) (u : Pair .m) := base a + out .m a u.1

def wickField (a : ℝ) (u : Pair .m) := (model a).2 + u.2

lemma tube {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {K : Set Y} (hc : IsCompact K) {P : X × Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (x,y), P z) :
    ∀ᶠ x' in 𝓝 x, ∀ y ∈ K, P (x',y) := by
  obtain ⟨U,V,o,-,a,b,g⟩ := generalized_tube_lemma
    (s := {x}) isCompact_singleton hc (isOpen_interior (s := {z | P z}))
    (by rintro ⟨_,y⟩ ⟨rfl : _ = _,hy⟩; exact mem_interior_iff_mem_nhds.mpr (h y hy))
  filter_upwards [o.eventually_mem (a rfl)] with z hz y hy
  exact interior_subset (g ⟨hz,b hy⟩)

lemma compact_wickTrim : IsCompact wickTrim :=
  (isCompact_closedBall (0 : V 4) 2).of_isClosed_subset
    (isClosed_le continuous_rho continuous_const)
    fun _ hx => by simpa only [Metric.mem_closedBall,dist_zero_right] using wick_norm (wickTrim_sub hx)

private def sphereK : Set (ℝ × V 4) :=
  Icc 0 (1/2.1) ×ˢ ({y | srad y = 1} ∩ Metric.closedBall 0 1)

private lemma sphere_end {z y} (h : (z,y) ∈ sphereK) : AtEnd z y := by
  have e : srad y = 1 := h.2.1
  have j : z ≤ _ := h.1.2
  exact ⟨h.1.1,by linarith,by linarith⟩

private lemma safe_points [Kerr.BLTheory] [Kerr.BLExtraTheory] {P : ℝ × M₄ → Prop}
    (inf : ∀ᶠ m in 𝓝 (0,eta 4), P m)
    (finite : ∀ x ∈ boltTrim 0, ∀ᶠ m in 𝓝 ((srad x)⁻¹,Kerr.bl 0 x), P m) :
    ∀ᶠ t : ℝ × M₄ in 𝓝 0, ∀ x ∈ boltTrim 0,
      P ((srad x)⁻¹, base t.1 x + Rank.m.pull (frame t.1 x)⁻¹ t.2) := by
  let f (s : (ℝ × M₄) × ℝ × V 4) := (s.2.1, spaceBase s.1.1 s.2.1 s.2.2 +
    Rank.m.pull (spaceFrame s.1.1 s.2.1 s.2.2)⁻¹ s.1.2)
  have h (w) (hw : w ∈ sphereK) : ∀ᶠ s in 𝓝 (0,w), P (f s) := by
    have q := sphere_end hw
    have a : |(0:ℝ)| < 1 := by norm_num
    obtain ⟨b,c⟩ := smooth_space a q.1 q.good
    have pc : ContDiffAt ℝ ∞ (fun s : (ℝ × M₄) × ℝ × V 4 => (s.1.1,s.2)) (0,w) := by
      fun_prop
    let l (s : (ℝ × M₄) × ℝ × V 4) := (s.1.1,s.2)
    have d : ContDiffAt ℝ ∞ f (0,w) :=
      contDiffAt_snd.fst.prodMk ((b.comp (f := l) (0,w) pc).add
        (Rank.m.contDiffAt_pull ((contDiffAt_inv_mx c (spaceFrame_ne a _ _)).comp (f := l) (0,w) pc)
          contDiffAt_fst.snd))
    apply d.continuousAt.eventually
    rcases w with ⟨z,y⟩
    simp only [f, Prod.fst_zero,Prod.snd_zero,Rank.pull_zero,add_zero]
    rcases lt_or_eq_of_le (show 0 ≤ z from q.1) with hp|rfl
    · rw [spaceBase,ite_eq_left hp,base_zero]
      have r : srad (z⁻¹ • y) = z⁻¹ := by
        rw [srad_smul, abs_of_pos (inv_pos.mpr hp), show srad y = 1 from hw.2.1,mul_one]
      have m : z⁻¹ • y ∈ boltTrim 0 :=
        ⟨by rw [r,← one_div, le_div_iff₀ hp]
            exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2.1)).mp hw.1.2,Or.inl rfl⟩
      simpa only [r,inv_inv] using finite _ m
    · simpa only [spaceBase_zero]
  have k : IsCompact sphereK := isCompact_Icc.prod ((isCompact_closedBall ..).inter_left
    (isClosed_eq continuous_srad continuous_const))
  filter_upwards [tube k h] with t ht x hx
  let z := (srad x)⁻¹
  let y := z • shiftT (-x 0) x
  have hr : 0 < srad x := lt_of_lt_of_le (by norm_num) hx.1
  have zp : 0 < z := inv_pos.mpr hr
  have yr : srad y = 1 := by rw [srad_smul,abs_of_pos zp,srad_shiftT,inv_mul_cancel₀ hr.ne']
  have m : (z,y) ∈ sphereK := by
    refine ⟨⟨zp.le,?_⟩,yr,?_⟩
    · simpa only [z,one_div] using one_div_le_one_div_of_le (by norm_num) hx.1
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact norm_point (by simp [y,shiftT]) yr.le
  specialize ht _ m
  have e : tx (x 0) 0 + z⁻¹ • y = x := by
    rw [inv_smul_smul₀ zp.ne',← shiftT_eq]
    simp [shiftT]
  dsimp only [f] at ht
  rw [spaceBase_loc _ (x 0) zp (sphere_end m).good, spaceFrame_loc _ _ (x 0) zp,e] at ht
  exact ht

private lemma x_val {Z : Zone} {u : V 4 → E} {α C} (h : Z.BdX α C u)
    {x} (hx : x ∈ Z.set) (hw : 1 ≤ Z.w x) : ‖u x‖ ≤ C := by
  have e := (norm_fst_le _).trans (h.bound _ hx)
  change ‖Z.w x • u x‖ ≤ _ at e
  rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hw)] at e
  exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans e

theorem safe_tests [Kerr.BLTheory] [Kerr.BLExtraTheory] [ChartTheory]
    {P : ℝ × M₄ → Prop} {Q : CM₄ → Prop}
    (inf : ∀ᶠ m in 𝓝 (0,eta 4), P m)
    (finite : ∀ x ∈ boltTrim 0, ∀ᶠ m in 𝓝 ((srad x)⁻¹,Kerr.bl 0 x), P m)
    (wick : ∀ y ∈ wickTrim, ∀ᶠ m in 𝓝 ((model 0).2 y), Q m) :
    ∃ δ > 0, ∀ {a : ℝ}, |a| ≤ δ → ∀ {α h} {u : Pair .m}, BBdX α h 0 δ u →
      (∀ x ∈ boltTrim 0, P ((srad x)⁻¹,realField a u x)) ∧
      (∀ y ∈ wickTrim, Q (wickField a u y)) := by
  obtain ⟨d,D,U⟩ := small_of_eventually (safe_points inf finite)
  have l : ∀ᶠ t : ℝ × CM₄ in 𝓝 0, ∀ y ∈ wickTrim, Q ((model t.1).2 y + t.2) := by
    refine tube (x := (0 : ℝ × CM₄)) compact_wickTrim (P := fun w => Q ((model w.1.1).2 w.2+w.1.2)) ?_
    intro y hy
    have c : ContinuousAt (fun w : (ℝ × CM₄) × V 4 => (model w.1.1).2 w.2+w.1.2) (0,y) :=
      ((wick_analytic (show |(0:ℝ)| < 1 by norm_num) (wickTrim_sub hy)).continuousAt.comp
        (x := (0,y)) (f := fun w : (ℝ × CM₄) × V 4 => (w.1.1,w.2)) (continuousAt_fst.fst.prodMk continuousAt_snd)).add
        continuousAt_fst.snd
    apply c.eventually; simpa only [Prod.fst_zero,Prod.snd_zero,add_zero] using wick _ hy
  obtain ⟨e,F,V⟩ := small_of_eventually l
  refine ⟨min d e, lt_min D F, fun {a} ha {α h u} hu => ⟨fun x hx => ?_,fun y hy => ?_⟩⟩
  · have o : 1 ≤ (boltZ h 0).w x :=
      Real.one_le_rpow (le_trans (by norm_num : (1:ℝ) ≤ 2.1) hx.1)
        (by norm_num : (0:ℝ) ≤ 0.8)
    exact U (a,u.1 x) ((max_le ha (x_val hu.fst hx o)).trans (min_le_left ..)) x hx
  · have o : 1 ≤ wickZ.w y := by simp [Zone.w,wickZ]
    exact V (a,u.2 y) ((max_le ha (x_val hu.snd hy o)).trans (min_le_right ..)) y hy

end

/-!
# Source: The source terms

A cosmological term is needed on the belt, but we wish to turn it
off towards infinity. To preserve the gauge constraint we include extra
terms in the outer region which turn the cutoff into a compatible source.
Thus in `sky`, `climate`, an outer cutoff as a function of g(K,K) (where K
is the stationary Killing vector) locally gives the divergence-free
modification of a cosmological term. `extraDen` shows this in density form;
the divergence cancellation comes from K being Killing.

`vector_law` uses this cancellation with Bianchi to deduce the vector equation
with source the divergence of the supplied matter. `red_iff` shows the equation
near the belt will have the desired form.

The file collects the source expressions into `Load`s for the two patches.
-/

section

open scoped Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise _root_.ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced _root_.Filter

open Cal EE.Spot

/-! ## Cosmological term -/

/-- Lower both indices and trace-reverse. -/
def tak (g s : M₄) : M₄ :=
  EE.raise g s - (EE.half * EE.pair g s) • g

def ttBlock : M₄ := Matrix.single 0 0 1

/-- A compact-supported modification of a cosmological term will be used;
this local recipe allows a profile depending on the norm of the Killing field.
Here we include the trace reversal as used in the reduced equation. -/
def climate (f : ℝ → ℝ) (g : M₄) :=
  f (g 0 0) • (-g) + (2 * deriv f (g 0 0)) • tak g ttBlock

def turn (t : ℝ) := Real.smoothTransition ((t + 0.7) / 0.07)

/-- Independent coefficients for a constant profile and for a profile in
the length of the Killing field. -/
def sky (g : M₄) (p : V 2) : M₄ :=
  p 0 • (-g) + p 1 • climate turn g

lemma sky_linear (g) : IsLinearMap ℝ (sky g) := by
  constructor
  · intro x y; simp only [sky, Pi.add_apply, add_smul, add_add_add_comm]
  · intro t x; simp only [sky, smul_add, smul_smul, Pi.smul_apply, smul_eq_mul]

lemma cd_turn : ContDiff ℝ ∞ turn :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

lemma turn_high {t : ℝ} (h : -0.63 < t) : turn t = 1 ∧ deriv turn t = 0 := by
  have e : turn =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [lt_mem_nhds h] with x hx
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  exact ⟨e.eq_of_nhds, by rw [e.deriv_eq,deriv_const]⟩

lemma turn_low {t : ℝ} (h : t < -0.7) : turn t = 0 ∧ deriv turn t = 0 := by
  have e : turn =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h] with x hx
    exact Real.smoothTransition.zero_of_nonpos (by rw [div_le_iff₀ (by norm_num)]; linarith)
  exact ⟨e.eq_of_nhds, by rw [e.deriv_eq,deriv_const]⟩

lemma tak_linear (g) : IsLinearMap ℝ (tak g) where
  map_add := by
    intros
    rw [tak, EE.raise_add, EE.pair_add, mul_add, add_smul, add_sub_add_comm]; rfl
  map_smul := by
    intros
    rw [tak, EE.raise_smul, EE.pair_smul, mul_left_comm,mul_smul,← smul_sub]; rfl

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {t : A} {g s : A → M₄} {p : A → V 2}

lemma cda_tak (hg : ContDiffAt ℝ ∞ g t) (hs : ContDiffAt ℝ ∞ s t) :
    ContDiffAt ℝ ∞ (fun x => tak (g x) (s x)) t :=
  ((hg.matrix_mul hs).matrix_mul hg).sub ((contDiffAt_const.mul
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
     (contDiffAt_matrix.mp hg i j).mul (contDiffAt_matrix.mp hs i j))).smul hg)

lemma cda_sky (hg : ContDiffAt ℝ ∞ g t) (hp : ContDiffAt ℝ ∞ p t) :
    ContDiffAt ℝ ∞ (fun x => sky (g x) (p x)) t :=
  let b := contDiffAt_matrix.mp hg 0 0
  ((contDiffAt_pi.mp hp 0).smul hg.neg).add ((contDiffAt_pi.mp hp 1).smul

    (((cd_turn.contDiffAt.comp t b).smul hg.neg).add ((contDiffAt_const.mul
      (((contDiff_infty_iff_deriv.mp cd_turn).2.contDiffAt.comp t b))).smul (cda_tak hg contDiffAt_const))))

/-! ## Sources -/

def volm (g : M₄) : ℝ := √|g.det|

lemma vol_volm (g : FieldM) (x) : vol g x = volm (g x) := rfl

lemma volm_ne {g : M₄} (d : g.det ≠ 0) : volm g ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr d)).ne'

lemma cda_volm (hg : ContDiffAt ℝ ∞ g t) (d : (g t).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => volm (g x)) t := by
  refine ContDiffAt.sqrt ?_ (abs_ne_zero.mpr d)
  have h := hg.matrix_det
  rcases lt_or_gt_of_ne d with h' | h'
  · exact h.neg.congr_of_eventuallyEq
      ((h.continuousAt.eventually (gt_mem_nhds h')).mono fun _ => abs_of_neg)
  · exact h.congr_of_eventuallyEq
      ((h.continuousAt.eventually (lt_mem_nhds h')).mono fun _ => abs_of_pos)

/-- Zeroth-order matter terms. -/
def matter (g : M₄) (p : V 2) (s : M₄) :=
  sky g p - (2 * volm g)⁻¹ • tak g s

lemma cda_matter (hg : ContDiffAt ℝ ∞ g t) (d : (g t).det ≠ 0)
    (hp : ContDiffAt ℝ ∞ p t) (hs : ContDiffAt ℝ ∞ s t) :
    ContDiffAt ℝ ∞ (fun x => matter (g x) (p x) (s x)) t :=

  (cda_sky hg hp).sub (((contDiffAt_const.mul (cda_volm hg d)).inv
    (mul_ne_zero (by norm_num) (volm_ne d))).smul (cda_tak hg hs))

abbrev HH := V 4 × (Fin 4 → V 4)
abbrev Zout := V 2 × M₄ × HH × V 4

def gload (r : ℝ) (h : HH) : VJ ℝ :=
  (r • h.1,h.2,0)

def vecForce (g : M₄) (j : V 4) :=
  (volm g)⁻¹ • (g *ᵥ j)

def load (r : ℝ) (m : MJ ℝ) (z : Zout) : TwoY ℝ :=
  (symForm m (gload r z.2.2.1) + matter m.1 z.1 z.2.1, vecForce m.1 z.2.2.2)

lemma linear_gload (r) : IsLinearMap ℝ (gload r) where
  map_add := by intros; simp [gload]
  map_smul := by intros; simp [gload, smul_comm r]

lemma linear_load (r m) : IsLinearMap ℝ (load r m) where
  map_add := by
    intros
    simp only [load,matter,vecForce,Prod.fst_add,Prod.snd_add,
      (linear_gload _).map_add,(linear_symForm _).map_add,(sky_linear _).map_add,
      (tak_linear _).map_add,Matrix.mulVec_add,smul_add,add_sub_add_comm]
    rw [add_add_add_comm]
    rfl
  map_smul := by
    intro c z
    simp only [load,matter,vecForce,Prod.smul_fst,Prod.smul_snd,
      (linear_gload _).map_smul,(linear_symForm _).map_smul,(sky_linear _).map_smul,
      (tak_linear _).map_smul,Matrix.mulVec_smul,Prod.smul_mk,smul_add,smul_sub]
    rw [smul_comm _ c, smul_comm (volm _)⁻¹ c]

def outLoad : Load ℝ Zout where
  get := load
  linear := linear_load
  level _ := by
    rintro ⟨a,b,c⟩ ⟨e,f,g⟩ ⟨(rfl : a=e),(rfl : b=f)⟩
    rfl
  smooth r m z d := by
    let x := (r,m,z)
    have g := (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := x)).fst
    have p := (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := x)).snd
    exact ((contDiffAt_symForm g d ((contDiffAt_fst.smul p.snd.snd.fst.fst).prodMk
      (p.snd.snd.fst.snd.prodMk contDiffAt_const))).add
      (cda_matter g.fst d p.fst p.snd.fst)).prodMk
      (((cda_volm g.fst d).inv (volm_ne d)).smul (g.fst.matrix_mulVec p.snd.snd.snd))
  dilation := by
    intro r hr m z
    have h (v) : gload r⁻¹ v = r⁻¹ • scale r (gload 1 v) := by
      simp only [gload,Reduced.scale,one_smul,Prod.smul_mk,smul_zero,inv_smul_smul₀ hr]
    rw [load, h, (linear_symForm _).map_smul, symForm_scale, inv_smul_smul₀ hr]
    rfl

def wickLoad : Load ℂ ℝ where
  get _ m z := (-(z • m.1),0)
  linear _ _ :=
    ⟨by intros; simp [add_smul,add_comm], by intros; simp [smul_smul]⟩
  level _ := by intro m n l; rw [l.1]
  smooth _ _ _ _ := by fun_prop
  dilation := by intros; rfl

end

/-! ## The radial cut -/

def cover (r : ℝ) : V 2 :=
  let a := Real.smoothTransition (10 * (r - 5.1))
  let b := Real.smoothTransition (2 * (r - 7.5))
  ![1-a,a-b]

lemma cd_cover : ContDiff ℝ ∞ cover := by
  have h (a b : ℝ) : ContDiff ℝ ∞ (fun r => Real.smoothTransition (a*(r-b))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact contDiff_const.sub (h 10 5.1)
  · exact (h 10 5.1).sub (h 2 7.5)

lemma cover_zero {r} (h : 8 ≤ r) : cover r = 0 := by
  rw [cover, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  funext i; fin_cases i <;> exact sub_self 1

lemma sky_inner (g) {r} (h : r ≤ 5.1) : sky g (cover r) = -g := by
  rw [cover, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp [sky]

structure Gate (r : ℝ) (g : M₄) : Prop where
  high : 5 ≤ r → r ≤ 5.2 → -0.63 < g 0 0
  low : 7.5 ≤ r → r ≤ 8.1 → g 0 0 < -0.7

lemma sky_middle {g r} (h : Gate r g) (l : 5 ≤ r) (u : r ≤ 8.1) :

    sky g (cover r) = climate turn g := by
  simp only [sky,cover,Matrix.cons_val_zero,Matrix.cons_val_one]
  rcases le_total r 5.2 with hr|hr
  · obtain ⟨e,d⟩ := turn_high (h.high l hr)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2*(r-7.5) ≤ 0),
      sub_zero, climate, e, d, mul_zero,zero_smul,one_smul,add_zero,← add_smul,
      sub_add_cancel,one_smul]
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 10*(r-5.1)),
    sub_self, zero_smul, zero_add]
  rcases le_total r 7.5 with hr|hr
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero,one_smul]
  obtain ⟨e,d⟩ := turn_low (h.low hr u)
  rw [climate,e,d,mul_zero,zero_smul,zero_smul,add_zero,smul_zero]

lemma sky_local (r : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ s in 𝓝 r, ∀ g, Gate s g → sky g (cover s) = climate f g := by
  rcases lt_or_ge r 5.1 with l|l
  · refine ⟨fun _ => 1, contDiff_const, ?_⟩
    filter_upwards [gt_mem_nhds l] with s hs g _
    simp [sky_inner g hs.le, climate]
  rcases lt_or_ge r 8.1 with u|u
  · refine ⟨turn, cd_turn, ?_⟩
    filter_upwards [lt_mem_nhds (by linarith : 5 < r), gt_mem_nhds u] with s ls us g h
    exact sky_middle h ls.le us.le

  refine ⟨fun _ => 0, contDiff_const, ?_⟩
  filter_upwards [lt_mem_nhds (by linarith : 8 < r)] with s hs g _
  rw [cover_zero hs.le,(sky_linear _).map_zero]
  simp [climate]

/-! ## Density algebra -/

attribute [local instance] laws_real

def toDen (g : M₄) : M₄ →ₗ[ℝ] M₄ where
  toFun a := (2 * volm g) • EE.raise g⁻¹ (EE.rev g g⁻¹ a)
  map_add' := by intros; rw [EE.rev_add,EE.raise_add,smul_add]
  map_smul' := by intros; rw [EE.rev_smul,EE.raise_smul,smul_comm]; rfl

def baseDen (g : M₄) := (2 * volm g) • g⁻¹

def extraDen (f : ℝ → ℝ) (g : M₄) :=
  f (g 0 0) • baseDen g + (2 * deriv f (g 0 0) * (2 * volm g)) • ttBlock

section

variable {g : M₄} (hg : EE.IsMetric g)
include hg

omit hg in
lemma toDen_apply (a) : toDen g a = (2 * volm g) • EE.raise g⁻¹ (EE.rev g g⁻¹ a) :=
  rfl

lemma toDen_inj : Function.Injective (toDen g) :=
  fun _ _ h => hg.rev_injective (by decide) (hg.raise_injective
    (smul_right_injective _ (mul_ne_zero (by norm_num) (volm_ne hg.isUnit_det.ne_zero)) h))

lemma toDen_g : toDen g (-g) = baseDen g := by
  rw [toDen_apply, EE.rev_neg,hg.rev_self (by decide),neg_neg,hg.raise_self]; rfl

lemma tak_eq (s) : tak g s = EE.rev g g⁻¹ (EE.raise g s) := by
  rw [tak, EE.rev, EE.pair_raise hg.isSymm, hg.lower_inv]

lemma toDen_tak (s) : toDen g (tak g s) = (2 * volm g) • s := by
  rw [tak_eq hg,toDen_apply,hg.rev_rev (by decide),hg.raise_lower]

lemma toDen_climate (f) : toDen g (climate f g) = extraDen f g := by
  rw [climate,map_add,map_smul,map_smul,toDen_tak hg,toDen_g hg,smul_smul]; rfl

lemma toDen_matter (p s) : toDen g (matter g p s) = toDen g (sky g p) - s := by
  rw [matter,map_sub,map_smul,toDen_tak hg,inv_smul_smul₀
    (mul_ne_zero (by norm_num) (volm_ne hg.isUnit_det.ne_zero))]

end

variable {g b : FieldM} {H : FieldV} {x : V 4}

lemma redDen_add [GaugeTheory] (hg : IsMetricAt g x) (b H) (Λ : ℝ) :
    DeT.redDen Λ (vol g) g b H x =
      toDen (g x) (DeT.red g b H x) + Λ • baseDen (g x) := by
  rw [hg.reduced.redDen_eq, EE.raise_add, EE.raise_smul,hg.isMetric.raise_self,
    smul_add,smul_comm _ Λ]; rfl

lemma red_iff [GaugeTheory] (hg : IsMetricAt g x) (hx : srad x ≤ 5.1) (b H Λ s) :
    DeT.red g b H x + matter (g x) (Λ • cover (srad x)) s = 0 ↔
      DeT.redDen Λ (vol g) g b H x = s := by
  rw [← (toDen_inj hg.isMetric).eq_iff, map_zero,map_add,toDen_matter hg.isMetric,
    (sky_linear _).map_smul, sky_inner _ hx,map_smul,toDen_g hg.isMetric,
    ← add_sub_assoc, sub_eq_zero,redDen_add hg]

/-! ## Divergence of the extra terms -/

lemma time_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (d : DifferentiableAt ℝ f x) (s : StationaryAt f x) : pd 0 f x = 0 := by
  have h : HasDerivAt (fun t => shiftT t x) dt 0 := by
    simp only [shiftT_eq_add_smul]
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const dt).const_add x
  have d : DifferentiableAt ℝ f (shiftT 0 x) := by simpa
  have q := d.hasFDerivAt.comp_hasDerivAt _ h
  have e : f ∘ (fun t => shiftT t x) = fun _ => f x := funext s
  rw [e,shiftT_zero,dt_eq] at q
  exact q.unique (hasDerivAt_const ..)

lemma D_time_zero {f : V 4 → ℝ} (d : nice f x) (s : StationaryAt f x) : D 0 f x = 0 :=
  time_zero ((nice_real.mp d).self_of_nhds.differentiableAt (by decide)) s

lemma nice_baseDen (hg : IsMetricAt g x) : niceM (fun y => baseDen (g y)) x :=
  (hg.nice.inv hg.det_ne).smul ((nice_const 2).mul hg.nice_vol)

lemma div_baseDen [GaugeTheory] [EE.Theory] (hg : IsMetricAt g x) :
    divDen g (fun y => baseDen (g y)) x = 0 := by
  have h : (fun y => baseDen (g y)) =ᶠ[hood x]
      fun y => density 1 (vol g) g y - density 0 (vol g) g y := by
    filter_upwards [hg.eventually] with y hy
    have e : baseDen (g y) =
        DeT.redDen 1 (vol g) g g 0 y - DeT.redDen 0 (vol g) g g 0 y := by
      rw [redDen_add hy,redDen_add hy,one_smul,zero_smul,add_zero,add_sub_cancel_left]
    rw [e,DeT.redDen,DeT.redDen,sub_sub_sub_cancel_right]
  rw [(divDen_linear g).congr (nice_baseDen hg) h,
    (divDen_linear g).sub (hg.nice_density _ hg.nice_vol) (hg.nice_density _ hg.nice_vol),
    hg.divDen_density _ hg.isVolumeAt, hg.divDen_density _ hg.isVolumeAt,sub_self]

lemma div_smul {f : V 4 → ℝ} {t : FieldM} (hf : nice f x) (ht : niceM t x) (g) (i) :
    divDen g (fun y => f y • t y) x i =
      (∑ j, D j f x * t x j i) + f x * divDen g t x i := by
  simp only [divDen, EE.divDen, dm, Matrix.of_apply, Matrix.smul_apply,smul_eq_mul,
    D_mul hf (ht _ _), mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_assoc,
    mul_left_comm _ (f x)]

lemma div_ttBlock {f : V 4 → ℝ} (hf : nice f x) (s : StationaryAt f x) (g) (i) :
    divDen g (fun y => f y • ttBlock) x i = f x * christ g x i 0 0 := by
  rw [div_smul hf (niceM.const _)]
  simp [divDen,EE.divDen,dm, D_const, ttBlock, Matrix.single, ite_and,
    Finset.sum_ite_irrel, D_time_zero hf s]

lemma christ_time (hg : IsMetricAt g x) (s : StationaryAt g x) (i) :
    christ g x i 0 0 = EE.half * ∑ j, (g x)⁻¹ i j * (-dm g x j 0 0) := by
  have z j : dm g x 0 0 j = 0 :=
    D_time_zero (hg.nice 0 j) (fun t => by rw [s t])
  simp only [christ, EE.christ,z,zero_add,zero_sub]

lemma inner_nice (hg : IsMetricAt g x) {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) :
    nice (fun y => f (g y 0 0)) x := by
  rw [nice_real]
  exact (nice_real.mp (hg.nice 0 0)).mono fun y hy => h.contDiffAt.comp y hy

lemma D_inner (hg : IsMetricAt g x) {f} (h : ContDiff ℝ ∞ f) (i) :
    D i (fun y => f (g y 0 0)) x = dm g x i 0 0 * deriv f (g x 0 0) := by
  have d := (nice_real.mp (hg.nice 0 0)).self_of_nhds.differentiableAt (by decide)
  rw [D_real,fderiv_fun_comp x (h.differentiable (by decide) _) d,
    ContinuousLinearMap.comp_apply, dm, Matrix.of_apply, D_real,
    fderiv_eq_smul_deriv, smul_eq_mul]

lemma extra [GaugeTheory] [EE.Theory] (hg : IsMetricAt g x) (s : StationaryAt g x)
    {f} (h : ContDiff ℝ ∞ f) :
    niceM (fun y => extraDen f (g y)) x ∧ divDen g (fun y => extraDen f (g y)) x = 0 := by
  let a y := f (g y 0 0)
  let b y := 2 * deriv f (g y 0 0) * (2 * volm (g y))
  have na : nice a x := inner_nice hg h
  have nb : nice b x :=
    ((nice_const _).mul (inner_nice hg (contDiff_infty_iff_deriv.mp h).2)).mul
      ((nice_const _).mul hg.nice_vol)
  have sb : StationaryAt b x := fun t => by unfold b; rw [s t]
  have n₁ := (nice_baseDen hg).smul na
  have n₂ := (niceM.const ttBlock).smul nb

  refine ⟨n₁.add n₂, ?_⟩
  change divDen g (fun y => a y • baseDen (g y) + b y • ttBlock) x = 0
  funext i
  rw [(divDen_linear g).add n₁ n₂, Pi.add_apply,div_smul na (nice_baseDen hg),
    div_baseDen hg, Pi.zero_apply,mul_zero,add_zero,
    div_ttBlock nb sb, christ_time hg s,Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold a b
  rw [D_inner hg h,baseDen,Matrix.smul_apply,smul_eq_mul,hg.isMetric.inv_isSymm.apply]
  norm_num [EE.half]
  ring

theorem vector_law [GaugeTheory] [EE.Theory] (hg : IsMetricAt g x)
    (hb : IsMetricAt b x) (nH : niceV H x) (s : StationaryAt g x)
    (gate : ∀ᶠ y in 𝓝 x, Gate (srad y) (g y)) {S : FieldM} (nS : niceM S x)
    (Λ : ℝ)
    (eq : ∀ᶠ y in 𝓝 x,
      DeT.red g b H y + matter (g y) (Λ • cover (srad y)) (S y) = 0) :
    L .v g (DeT.w g b - H) x + vecForce (g x) (divDen g S x) = 0 := by
  let v := DeT.w g b - H
  have nv : niceV v x := (hg.reduced.w_nice hb).sub nH
  obtain ⟨f,c,k⟩ := sky_local (srad x)
  obtain ⟨n,d⟩ := extra hg s c
  have e : S =ᶠ[hood x] (fun y =>
      DeT.redDen 0 (vol g) g b H y + Λ • extraDen f (g y)) := by
    filter_upwards [hg.eventually, gate, continuous_srad.continuousAt.eventually k,eq]
      with y hy gate ky eq
    have w := congrArg (toDen (g y)) eq
    rw [map_zero,map_add,toDen_matter hy.isMetric,(sky_linear _).map_smul,
      map_smul,ky _ gate,toDen_climate hy.isMetric,← add_sub_assoc,sub_eq_zero] at w
    rw [redDen_add hy, zero_smul,add_zero]
    exact w.symm
  have e' : (fun y => density 0 (vol g) g y + Λ • extraDen f (g y) - S y)
      =ᶠ[hood x] DeT.gaugeDen (vol g) g v := by

    filter_upwards [e] with y hy
    rw [hy,DeT.redDen,add_sub_add_right_eq_sub,sub_sub_cancel]
  have nd := hg.nice_density 0 hg.nice_vol
  have ne := n.smul (nice_const Λ)
  have h := (divDen_linear g).congr ((nd.add ne).sub nS) e'
  rw [(divDen_linear g).sub (nd.add ne) nS,(divDen_linear g).add nd ne,
    (divDen_linear g).smul Λ n,d, smul_zero,hg.divDen_density 0 hg.isVolumeAt,
    add_zero,zero_sub,hg.reduced.gauge_div hg.isVolumeAt nv] at h
  rw [L_Vect hg.nice nv, vecForce,add_eq_zero_iff_eq_neg,← smul_neg, ← Matrix.mulVec_neg,h,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec,hg.isMetric.mul_inv,Matrix.one_mulVec,
    vol_volm, inv_smul_smul₀ (volm_ne hg.det_ne)]

/-! ## Symmetries -/

lemma symm_matter {g s : M₄} (hg : g.IsSymm) (p) (hs : s.IsSymm) :
    (matter g p s).IsSymm :=
  have t {s} (hs : Matrix.IsSymm s) : (tak g s).IsSymm :=
    (EE.raise_isSymm hg hs).sub (hg.smul _)
  have b := t (s := ttBlock) (Matrix.transpose_single ..)
  ((hg.neg.smul _).add (((hg.neg.smul _).add (b.smul _)).smul _)).sub ((t hs).smul _)

section

variable {J : M₄} (h : J * Jᵀ = 1)

local notation "P" => Rank.m.pull J

include h

lemma pulled_mul (m n : M₄) : P m * P n = P (m*n) := by
  simp only [Rank.pull_m,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J Jᵀ,h,one_mul]

lemma pulled_pair (m n : M₄) : EE.pair (P m) (P n) = EE.pair m n := by
  have e (m n : M₄) : EE.pair m n = Matrix.trace (m * nᵀ) := rfl
  have t : (P n)ᵀ = P nᵀ := by simp [Rank.pull_m, Matrix.mul_assoc]
  rw [e,t,pulled_mul h,Rank.pull_m,Matrix.trace_mul_cycle,h,one_mul,e]

lemma pulled_tak (m n : M₄) : P (tak m n) = tak (P m) (P n) := by
  rw [tak,tak,Rank.pull_sub,Rank.pull_smul,pulled_pair h, EE.raise,EE.raise,pulled_mul h,pulled_mul h]

lemma pulled_volm (m) : volm (P m) = volm m := by
  have e : (P m).det = m.det := by
    rw [Rank.pull_m,Matrix.det_mul,Matrix.det_mul,mul_comm _ J.det,← mul_assoc,
      ← Matrix.det_mul,h,Matrix.det_one,one_mul]
  rw [volm,e]; rfl

lemma pulled_tt (b : P ttBlock = ttBlock) (m) : P m 0 0 = m 0 0 := by
  have e m : EE.pair m ttBlock = m 0 0 := by simp [EE.pair,ttBlock,Matrix.single,ite_and,
      Finset.sum_ite_irrel]
  have t := pulled_pair h m ttBlock
  rwa [b,e,e] at t

lemma pulled_matter (b : P ttBlock = ttBlock) (g p s) :
    P (matter g p s) = matter (P g) p (P s) := by
  unfold matter sky climate
  rw [Rank.pull_sub,Rank.pull_smul, pulled_tak h, Rank.pull_add,Rank.pull_smul,
    Rank.pull_smul,Rank.pull_add,Rank.pull_smul,Rank.pull_smul, Rank.pull_neg,
    pulled_tt h b, pulled_tak h,b,pulled_volm h]

omit h in
lemma tt_entry (i j) : P ttBlock i j = J 0 i * J 0 j := by
  simp [Rank.pull_m,Matrix.mul_apply,ttBlock,Matrix.single,ite_and]

end

lemma tt_rot (z) : Rank.m.pull (rotM z) ttBlock = ttBlock := by
  have a i : rotM z 0 i = if 0 = i then 1 else 0 := by fin_cases i <;> rfl
  refine Matrix.ext fun i j => ?_
  rw [tt_entry,a,a,ttBlock,Matrix.single]
  rw [Matrix.of_apply,ite_and]; split_ifs <;> norm_num

lemma tt_rev : Rank.m.pull revM ttBlock = ttBlock := by
  have a i : revM 0 i = if 0 = i then -1 else 0 := by fin_cases i <;> rfl
  refine Matrix.ext fun i j => ?_
  rw [tt_entry,a,a,ttBlock,Matrix.single]
  rw [Matrix.of_apply,ite_and]; split_ifs <;> norm_num

lemma both_matter (p : ℝ → V 2) {S}
    (hg : Rank.m.Both g x) (hs : Rank.m.Both S x) :
    Rank.m.Both (fun x => matter (g x) (p (srad x)) (S x)) x where
  time t := by dsimp only; rw [hg.time,hs.time,srad_shiftT]
  axial z := by
    rw [pulled_matter _ (tt_rot z),hg.axial,hs.axial,srad_rot]
    rw [transpose_rotM,← rotM_add,add_neg_cancel,rotM_zero]
  reverse := by
    rw [pulled_matter _ tt_rev,hg.reverse,hs.reverse,srad_rev]
    rw [transpose_revM,revM_mul_self]

lemma matter_inner {r} (h : r ≤ 5.1) (g) (Λ : ℝ) :
    matter g (Λ • cover r) 0 = -(Λ • g) := by
  rw [matter, (tak_linear _).map_zero, smul_zero, sub_zero,(sky_linear _).map_smul,
    sky_inner _ h, smul_neg]

end

/-!
# Geometry: The equations in the two charts
-/

open scoped Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise _root_.ContDiff Topology
sb_fix_matrix

open Ax Chart Reduced _root_.Filter

/-! ## Data and equations

A record `d : Seed` of spin, cosmological constant, source and forcing.
The unknown `u` is the (stored) metric perturbation. Its associated full
metric fields are `realField` and `wickField`. The field equations here are
given on each patch by formulas on the physical components. Only when
defining `defect` and `err` do we convert the result to stored components.
-/

abbrev Seed := ℝ × ℝ × FieldM × FieldV

abbrev Seed.a (d : Seed) := d.1
abbrev Seed.Λ (d : Seed) := d.2.1
abbrev Seed.s (d : Seed) := d.2.2.1
abbrev Seed.h (d : Seed) := d.2.2.2

def empty (a : ℝ) : Seed := (a,0,0,0)

structure Planted (d : Seed) : Prop where
  s : SourceM d.s
  h : SourceV d.h

def skyData (d : Seed) (x : V 4) := d.Λ • cover (srad x)

def feed (d : Seed) (J : FieldV) (x : V 4) : Zout :=
  (skyData d x, d.s x, (d.h x, fun i => pd i d.h x), J x)

def fieldEq (d : Seed) (g : FieldM) (x : V 4) :=
  ReducedRic g (base d.a) x +
    (SymD g d.h x + matter (g x) (skyData d x) (d.s x))

def realEq (d : Seed) (u : Pair .m) := fieldEq d (realField d.a u)

def wickEq (d : Seed) (u : Pair .m) (y : V 4) :=
  let g := wickField d.a u
  ReducedRic g (model d.a).2 y + (-(d.Λ • g y))

structure Solution (d : Seed) (u : Pair .m) : Prop where
  real : Set.EqOn (realEq d u) 0 extDom
  wick : Set.EqOn (wickEq d u) 0 wickDom

def vectorReal (a : ℝ) (u : Pair .m) (J : FieldV) (v : Pair .v) (x : V 4) :=
  L .v (realField a u) (out .v a v.1) x + vecForce (realField a u x) (J x)

def vectorWick (a : ℝ) (u : Pair .m) (v : Pair .v) :=
  L .v (wickField a u) v.2

structure VectorEq (a : ℝ) (u : Pair .m) (J : FieldV) (v : Pair .v) : Prop where
  real : Set.EqOn (vectorReal a u J v) 0 extDom
  wick : Set.EqOn (vectorWick a u v) 0 wickDom

def pack (k : Rank) (a : ℝ) (f : V 4 → k.R) (g : V 4 → k.C) : Pair k :=
  (center k a f,g)

def defect (d : Seed) (u : Pair .m) :=
  pack .m d.a (realEq d u) (wickEq d u)

def err (d : Seed) (u : Pair .m) :=
  boltOp .m u + (2:ℝ) • defect d u

def errV (a : ℝ) (u : Pair .m) (J : FieldV) (v : Pair .v) :=
  boltOp .v v + -pack .v a (vectorReal a u J v) (vectorWick a u v)

/-- Gauge field of a solution in stored components. -/
def drift (d : Seed) (u : Pair .m) :=
  pack .v d.a (GaugeW (realField d.a u) (base d.a) - d.h)
    (GaugeW (wickField d.a u) (model d.a).2)

/-! ## Pairs of physical fields -/

variable {k : Rank} {a : ℝ} {x : V 4}

/-- The regularity and symmetry class for pairs expressed in physical
components. This is the physical version of `BOK`. -/
structure Physical (k : Rank) (a : ℝ) (f : V 4 → k.R) (g : V 4 → k.C) : Prop where
  cd : ∀ x ∈ extDom, ContDiffAt ℝ ∞ f x
  wick_cd : ∀ y ∈ wickDom, ContDiffAt ℝ ∞ g y
  both : ∀ x ∈ extDom, k.Both f x
  symm : ∀ x ∈ extDom, k.Symm (f x)
  wick_symm : ∀ y ∈ wickDom, k.Symm (g y)
  linked : Linked (pack k a f g)

namespace Physical

variable {f f' : V 4 → k.R} {g g' : V 4 → k.C}

lemma out_pack (ha : |a| < 1) : out k a (pack k a f g).1 = f :=
  out_center _ _ ha

lemma stored (h : Physical k a f g) (ha : |a| < 1) : BOK k 0 (pack k a f g) :=
  BRegular.zero_iff.mpr
    ⟨⟨fun _ hx => (both_center _ ha).mpr (h.both _ hx),
      fun _ hx => (h.symm _ hx).pull _,h.wick_symm,h.linked⟩,
     ⟨fun _ hx => cd_center _ ha hx (h.cd _ hx), h.wick_cd⟩⟩

lemma of_stored (ha : |a| < 1) {u} (h : BOK k 0 u) :
    Physical k a (out k a u.1) u.2 := by
  obtain ⟨v,r⟩ := BRegular.zero_iff.mp h
  refine ⟨fun _ hx => cd_out _ ha hx (r.cd _ hx),r.wick_cd,
    fun _ hx => (both_out _ ha).mpr (v.both _ hx),
    fun _ hx => (v.symm _ hx).pull _, v.wick_symm, ?_⟩
  rw [pack,center_out _ _ ha]
  exact v.linked

lemma input (h : Physical k a f g) (ha : |a| < 1) {m : Bool}
    (r : ∀ x ∈ extDom, Usable k m (f x)) (w : ∀ y ∈ wickDom, Usable k m (g y)) :
    Input m (pack k a f g) extDom :=
  let u := BRegular.zero_iff.mp (h.stored ha).weak
  u.1.input u.2 ⟨fun x hx => (r x hx).pull (frame_ne ha x),w⟩

lemma stored_iff (ha : |a| < 1) : BOK k 0 (pack k a f g) ↔ Physical k a f g :=
  ⟨fun h => by simpa only [out_pack ha] using! of_stored ha h, fun h => h.stored ha⟩

lemma add (h : Physical k a f g) (h' : Physical k a f' g') : Physical k a (f+f') (g+g') where
  cd _ hx := (h.cd _ hx).add (h'.cd _ hx)
  wick_cd _ hx := (h.wick_cd _ hx).add (h'.wick_cd _ hx)
  both _ hx := (h.both _ hx).add (h'.both _ hx)
  symm _ hx := (h.symm _ hx).add (h'.symm _ hx)
  wick_symm _ hx := (h.wick_symm _ hx).add (h'.wick_symm _ hx)
  linked := by
    convert h.linked.add h'.linked using 1
    exact Prod.ext (funext fun _ => k.pull_add ..) rfl

lemma natural {l : Rank} {m : Bool} {F : FieldM} {G : V 4 → CM₄}
    (ha : |a| < 1) {R C form} (N : Natural k l m R C form)
    (h : Input true (pack .m a F G) extDom)
    (u : Input m (pack k a f g) extDom)
    (r : ∀ x ∈ extDom, ContDiffAt ℝ ∞ (R F f) x)
    (w : ∀ y ∈ wickDom, ContDiffAt ℝ ∞ (C G g) y) :
    Physical l a (R F f) (C G g) := by
  have v := N.valid ha h u
  rw [pairOp, out_pack ha,out_pack ha] at v
  exact (stored_iff ha).mp (BRegular.zero_iff.mpr ⟨v, ⟨fun _ hx =>
    cd_center _ ha hx (r _ hx), w⟩⟩)

lemma wick_zero (h : Physical k a f g) (z : Set.EqOn f 0 overlap) :
    Set.EqOn g 0 wickDom :=
  h.linked.eq_on .zero (fun _ hy => (h.wick_cd _ hy).continuousAt.continuousWithinAt)
    continuousOn_const (fun p hp => by
      change k.pull _ (f p) = _
      rw [z hp, Pi.zero_apply, k.pull_zero]
      rfl)

end Physical

open Cal EE.Spot
attribute [local instance] laws_real

structure Background (a : ℝ) (f : FieldM) (g : V 4 → CM₄) : Prop extends Physical .m a f g where
  ne : ∀ x ∈ extDom, (f x).det ≠ 0
  wick_ne : ∀ y ∈ wickDom, (g y).det ≠ 0

namespace Background

variable {f f' : FieldM} {g g' : V 4 → CM₄}

lemma input (h : Background a f g) (ha : |a| < 1) :
    Input true (pack .m a f g) extDom :=
  h.toPhysical.input ha h.ne h.wick_ne

lemma metric (h : Background a f g) (hx : x ∈ extDom) : IsMetricAt f x :=
  ⟨niceM_real.mpr ((isOpen_extDom.eventually_mem hx).mono h.cd),
   (isOpen_extDom.eventually_mem hx).mono h.symm,h.ne _ hx⟩

lemma wick_metric (h : Background a f g) (hx : x ∈ wickDom) : IsMetricAt g x :=
  ⟨niceM_real.mpr ((isOpen_wickDom.eventually_mem hx).mono h.wick_cd),
   (isOpen_wickDom.eventually_mem hx).mono h.wick_symm,h.wick_ne _ hx⟩

variable [ReductionTheory] (ha : |a| < 1)
include ha

lemma reduced (h : Background a f g) (i : Background a f' g') :
    Physical .m a (ReducedRic f f') (ReducedRic g g') :=
  Physical.natural ha ReductionTheory.natural_red (h.input ha) (i.input ha)
    (fun _ hx => contDiffAt_redForm (cd_jetTwo (h.cd _ hx) le_rfl) (h.ne _ hx)
      (cd_jetTwo (i.cd _ hx) le_rfl) (i.ne _ hx))
    (fun _ hx => contDiffAt_redForm (cd_jetTwo (h.wick_cd _ hx) le_rfl) (h.wick_ne _ hx)
      (cd_jetTwo (i.wick_cd _ hx) le_rfl) (i.wick_ne _ hx))

lemma gauge (h : Background a f g) (i : Background a f' g') :
    Physical .v a (GaugeW f f') (GaugeW g g') :=
  Physical.natural ha ReductionTheory.natural_w (h.input ha) (i.input ha)
    (fun _ hx => contDiffAt_wForm (cd_jetTwo (h.cd _ hx) le_rfl) (h.ne _ hx)
      (cd_jetTwo (i.cd _ hx) le_rfl) (i.ne _ hx))
    (fun _ hx => contDiffAt_wForm (cd_jetTwo (h.wick_cd _ hx) le_rfl) (h.wick_ne _ hx)
      (cd_jetTwo (i.wick_cd _ hx) le_rfl) (i.wick_ne _ hx))

variable {r : FieldV} {v : V 4 → Rank.v.C}

lemma sym (h : Background a f g) (i : Physical .v a r v) :
    Physical .m a (SymD f r) (SymD g v) :=
  Physical.natural ha ReductionTheory.natural_sym (h.input ha)
    (i.input ha (fun _ _ => trivial) (fun _ _ => trivial))
    (fun _ hx => contDiffAt_symForm (cd_jetTwo (h.cd _ hx) le_rfl) (h.ne _ hx)
      (cd_jetTwo (i.cd _ hx) le_rfl))
    (fun _ hx => contDiffAt_symForm (cd_jetTwo (h.wick_cd _ hx) le_rfl) (h.wick_ne _ hx)
      (cd_jetTwo (i.wick_cd _ hx) le_rfl))

lemma vector (h : Background a f g) (i : Physical .v a r v) :
    Physical .v a (L .v f r) (L .v g v) :=
  Physical.natural ha (ReductionTheory.natural_L .v) (h.input ha)
    (i.input ha (fun _ _ => trivial) (fun _ _ => trivial))
    (fun _ hx => contDiffAt_vecForm (cd_jetTwo (h.cd _ hx) le_rfl) (h.ne _ hx)
      (cd_jetTwo (i.cd _ hx) le_rfl))
    (fun _ hx => contDiffAt_vecForm (cd_jetTwo (h.wick_cd _ hx) le_rfl) (h.wick_ne _ hx)
      (cd_jetTwo (i.wick_cd _ hx) le_rfl))

end Background

/-! ## Localized fields -/

abbrev Here {E : Type} [Zero E] (f : V 4 → E) :=
  Function.support f ⊆ sourceAnn

variable {E : Type}

lemma off_overlap (hx : x ∈ overlap) : x ∉ sourceAnn :=
  fun h => (not_le.mpr (hx.2.trans (by norm_num))) h.1

lemma on_belt : sourceAnn ⊆ belt := by
  rintro x ⟨l,r⟩
  exact ⟨le_trans (by norm_num) l, r.trans (by norm_num)⟩

lemma on_ext : belt ⊆ extDom :=
  fun _ hx => lt_of_lt_of_le (by norm_num) hx.1

lemma closed_source : IsClosed sourceAnn :=
  isClosed_Icc.preimage continuous_srad

lemma here_of_off [Zero E] {f : V 4 → E} (h : ∀ x, x ∉ sourceAnn → f x = 0) :
    Here f :=
  fun x hx => by_contra fun n => hx (h x n)

lemma off [Zero E] {f : V 4 → E} (h : Here f) (hx : x ∉ sourceAnn) : f x = 0 :=
  by_contra fun n => hx (h n)

lemma near_off [Zero E] {f : V 4 → E} (h : Here f) (hx : x ∉ sourceAnn) : f =ᶠ[𝓝 x] 0 :=
  (closed_source.isOpen_compl.eventually_mem hx).mono fun _ => off h

lemma out_here {f : V 4 → k.R} (h : Here f) : out k a f = f := by
  funext x
  by_cases hx : x ∈ sourceAnn
  · exact out_far _ _ (le_trans (by norm_num) hx.1)
  · rw [out,off h hx,k.pull_zero]

lemma pack_here {f : V 4 → k.R} (h : Here f) : pack k a f 0 = (f,0) := by
  refine Prod.ext ?_ rfl
  funext x
  change center k a f x = f x
  by_cases hx : x ∈ sourceAnn
  · exact center_far _ _ (le_trans (by norm_num) hx.1)
  · rw [center,off h hx,k.pull_zero]

lemma linked_here {f : V 4 → k.R} (h : Here f) : Linked (pack k a f 0) := by
  rw [pack_here h]
  intro x hx
  simpa only [off h (off_overlap hx)] using! Linked.zero (k := k) x hx

lemma of_sourceV {f} (h : SourceV f) : Physical .v a f 0 :=
  ⟨fun _ _ => h.cd.contDiffAt, fun _ _ => contDiffAt_const,
    fun x _ => Rank.both_v.mpr ⟨h.time x,fun z => h.axial z x,h.rev x⟩,
    fun _ _ => trivial, fun _ _ => trivial, linked_here h.support⟩

lemma both_of_symM {f} (h : SymM f) (x) : Rank.m.Both f x :=
  Rank.both_m.mpr ⟨h.toric x,h.rev x⟩

lemma of_sourceM {f} (h : SourceM f) : Physical .m a f 0 :=
  ⟨fun _ _ => h.cd.contDiffAt, fun _ _ => contDiffAt_const,
    fun x _ => both_of_symM h.toSymM x,
    fun x _ => h.symm x, fun _ _ => Rank.m.symm_zero, linked_here h.support⟩

variable {d : Seed}

lemma cda_skyData (d) (hx : x ∈ extDom) : ContDiffAt ℝ ∞ (skyData d) x :=
  (contDiffAt_const (c := d.Λ)).smul (cd_cover.contDiffAt.comp x
    (contDiffAt_srad (Chart.srad_pos hx)))

lemma Physical.source {f g} (t : Background d.a f g) (h : Planted d) :
    Physical .m d.a (fun x => matter (f x) (skyData d x) (d.s x))
      (fun y => -(d.Λ • g y)) where
  cd _ hx := cda_matter (t.cd _ hx) (t.ne _ hx) (cda_skyData d hx) h.s.cd.contDiffAt
  wick_cd _ hx := ((contDiffAt_const (c := d.Λ)).smul (t.wick_cd _ hx)).neg
  both _ hx := both_matter (fun r => d.Λ • cover r) (t.both _ hx) (both_of_symM h.s.toSymM _)
  symm _ hx := symm_matter (t.symm _ hx) _ (h.s.symm _)
  wick_symm _ hx := ((t.wick_symm _ hx).smul_real _).neg
  linked x hx := by
    have e : matter (f x) (skyData d x) (d.s x) = -d.Λ • f x := by
      rw [off h.s.support (off_overlap hx), skyData,matter_inner (hx.2.le.trans (by norm_num)),
        neg_smul]
    unfold pack center
    dsimp only
    rw [e, Rank.pull_smul, ← neg_smul]
    exact (t.linked.smul (-d.Λ)) x hx

/-! ## Admissibility and defects -/

structure SoundField (a : ℝ) (u : Pair .m) : Prop where
  ne : ∀ x ∈ extDom, (realField a u x).det ≠ 0
  wick_ne : ∀ y ∈ wickDom, (wickField a u y).det ≠ 0
  gate : ∀ x ∈ extDom, Gate (srad x) (realField a u x)

structure Admissible (d : Seed) (u : Pair .m) : Prop extends Planted d, SoundField d.a u where
  spin : |d.a| < 1
  ok : BOK .m 0 u

structure Solves (d : Seed) (u : Pair .m) : Prop extends Admissible d u, Solution d u

variable {u : Pair .m}

section

variable [ChartTheory] [Kerr.BLTheory]

lemma model_background (ha : |a| < 1) :
    Background a (base a) (model a).2 where
  toPhysical := by
    rw [← model_out ha]
    exact Physical.of_stored ha (BRegular.zero_iff.mpr ⟨model_valid ha, model_regular ha⟩)
  ne _ hx := (metric_base ha hx).det_ne
  wick_ne _ := ChartTheory.wick_nonzero ha

lemma Admissible.background (h : Admissible d u) :
    Background d.a (realField d.a u) (wickField d.a u) where
  toPhysical := (model_background h.spin).toPhysical.add (Physical.of_stored h.spin h.ok)
  ne := h.ne
  wick_ne := h.wick_ne

variable [ReductionTheory]

namespace Admissible

lemma physical (h : Admissible d u) : Physical .m d.a (realEq d u) (wickEq d u) := by
  have r := h.background.reduced h.spin (model_background h.spin)
  have s := h.background.sym h.spin (of_sourceV h.h)
  have m := Physical.source h.background h.toPlanted
  have z : SymD (wickField d.a u) 0 = 0 := funext fun _ => symD_zero _
  rw [z] at s
  have w := s.add m
  rw [zero_add] at w
  exact r.add w

lemma ok_defect (h : Admissible d u) : BOK .m 0 (defect d u) :=
  h.physical.stored h.spin

lemma ok_err (h : Admissible d u) : BOK .m 0 (err d u) :=
  (ReductionTheory.bolt_regular (.inl rfl) h.ok).add (h.ok_defect.smul _)

lemma solves (h : Admissible d u) (r : Set.EqOn (realEq d u) 0 extDom) : Solves d u :=
  ⟨h, r, h.physical.wick_zero (r.mono overlap_sub)⟩

lemma ok_drift (h : Admissible d u) : BOK .v 0 (drift d u) := by
  have g := h.background.gauge h.spin (model_background h.spin)
  have e := g.add (of_sourceV h.h.neg)
  rw [add_zero,← sub_eq_add_neg] at e
  exact e.stored h.spin

end Admissible
end

lemma real_zero (a) : realField a 0 = base a := by
  have h : out .m a 0 = 0 := funext fun _ => Rank.m.pull_zero _
  rw [realField,Prod.fst_zero,h,add_zero]

lemma wick_zero (a) : wickField a 0 = (model a).2 := add_zero _

lemma Planted.nS (h : Planted d) (x) : niceM d.s x :=
  niceM_real.mpr (Eventually.of_forall fun _ => h.s.cd.contDiffAt)

lemma Planted.nH (h : Planted d) (x) : niceV d.h x :=
  niceV_real.mpr (Eventually.of_forall fun _ => h.h.cd.contDiffAt)

/-! ## Relation to the geometric formulas -/

lemma red_raw {g b : FieldM} {H : FieldV}
    (hg : IsMetricAt g x) (z : DeT.w g b - H =ᶠ[𝓝 x] 0) :
    DeT.red g b H x = Coord.ricci g x := by
  have n : niceV (DeT.w g b - H) x := (niceV.const 0).congr z.symm
  rw [DeT.red,← symD_eq hg.nice n, SymD, jetTwo_congr z,jetTwo_zero,
    (linear_symForm _).map_zero,sub_zero,ricci_real hg.nice hg.det_ne]

lemma w_self {g : FieldM} : DeT.w g g = 0 := by
  funext x
  have z : DeT.trace (g x)⁻¹ 0 = 0 := by funext i; simp [DeT.trace]
  rw [DeT.w,sub_self,z,Matrix.mulVec_zero]
  rfl

section
variable [GaugeTheory] [Kerr.BLTheory] [ChartTheory]

lemma fieldEq_DeT {g} (hg : IsMetricAt g x)
    (hx : x ∈ extDom) (ha : |d.a| < 1) (h : Planted d) :
    fieldEq d g x = DeT.red g (base d.a) d.h x + matter (g x) (skyData d x) (d.s x) := by
  rw [reducedRic_H hg ((model_background ha).metric hx) (h.nH x),add_assoc]
  rfl

section
variable [CurvatureAPI]

lemma reduced_base (ha : |a| < 1) :
    Set.EqOn (ReducedRic (base a) (base a)) 0 extDom := by
  intro x hx
  have h := (model_background ha).metric hx
  rw [reducedRic_eq h h, red_raw h (by rw [w_self,sub_self]), ricci_base ha hx]; rfl

lemma reduced_wick [ReductionTheory] (ha : |a| < 1) :
    Set.EqOn (ReducedRic (model a).2 (model a).2) 0 wickDom :=
  ((model_background ha).reduced ha (model_background ha)).wick_zero
    ((reduced_base ha).mono overlap_sub)

lemma solution_empty [ReductionTheory] (ha : |a| < 1) : Solution (empty a) 0 where
  real x hx := by
    change fieldEq _ (realField a 0) x = 0
    rw [real_zero,fieldEq]
    change ReducedRic _ (base a) x + (SymD _ 0 x + matter _ ((0:ℝ) • _) 0) = 0
    rw [reduced_base ha hx,symD_zero,zero_smul,matter,(tak_linear _).map_zero,smul_zero,
      (sky_linear _).map_zero,sub_zero,zero_add,add_zero]
    rfl
  wick x hx := by
    rw [wickEq,wick_zero]
    change ReducedRic (model a).2 (model a).2 x + -((0:ℝ) • _) = _
    rw [reduced_wick ha hx, zero_smul,neg_zero,add_zero]

end

lemma fieldEq_belt {g} (hg : IsMetricAt g x)
    (hx : x ∈ belt) (ha : |d.a| < 1) (h : Planted d) :
    fieldEq d g x = 0 ↔
      DeT.redDen d.Λ (vol g) g (Kerr.bl d.a) d.h x = d.s x := by
  have e := base_far d.a (lt_of_lt_of_le (by norm_num) hx.1)
  have b := (model_background ha).metric (on_ext hx)
  rw [← red_iff hg (hx.2.trans (by norm_num)),reducedRic_H hg (b.congr e) (h.nH x),
    fieldEq,add_assoc,ReducedRic,ReducedRic,jetTwo_congr e]
  rfl

lemma Solves.raw (h : Solves d u) :
    RawSol d.a d.Λ d.s d.h (realField d.a u) where
  metric _ hx := h.background.metric (on_ext hx)
  toric _ hx := (Rank.both_m.mp (h.background.both _ (on_ext hx))).1
  rev _ hx := (Rank.both_m.mp (h.background.both _ (on_ext hx))).2
  solves _ hx := (fieldEq_belt (h.background.metric (on_ext hx)) hx h.spin h.toPlanted).mp
    (h.real (on_ext hx))

namespace Admissible

lemma drift_eq (h : Admissible d u) :
    Set.EqOn (out .v d.a (drift d u).1)
      (DeT.w (realField d.a u) (base d.a) - d.h) extDom := by
  intro x hx
  rw [drift,Physical.out_pack h.spin,Pi.sub_apply, gaugeW_eq (h.background.metric hx)
    ((model_background h.spin).metric hx)]
  rfl

lemma drift_belt (h : Admissible d u) (hx : x ∈ belt) :
    (drift d u).1 =ᶠ[𝓝 x] (DeT.w (realField d.a u) (Kerr.bl d.a) - d.h) := by
  have b : 2.25 < srad x := lt_of_lt_of_le (by norm_num) hx.1
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds b),
    isOpen_extDom.eventually_mem (on_ext hx)] with y by' hy
  have e := base_far d.a by'
  have m := ((model_background h.spin).metric hy).congr e
  rw [Pi.sub_apply, ← gaugeW_eq (h.background.metric hy) m, drift,pack]
  dsimp only
  rw [center_far _ _ by'.le,
    Pi.sub_apply, GaugeW,GaugeW,jetTwo_congr e]

end Admissible

lemma Solves.geom (h : Solves d u) (hx : x ∈ extDom) :
    DeT.red (realField d.a u) (base d.a) d.h x +
      matter (realField d.a u x) (skyData d x) (d.s x) = 0 :=
  (fieldEq_DeT (h.background.metric hx) hx h.spin h.toPlanted).symm.trans (h.real hx)

lemma Solves.wick_red (h : Solves d u) (hx : x ∈ wickDom) :
    DeT.red (wickField d.a u) (model d.a).2 0 x = d.Λ • wickField d.a u x := by
  rw [← reducedRic_eq (h.background.wick_metric hx) ((model_background h.spin).wick_metric hx),
    ← sub_eq_zero,sub_eq_add_neg]
  exact h.wick hx

end

/-! ## The gauge equation -/

def current (d : Seed) (u : Pair .m) :=
  divDen (realField d.a u) d.s

lemma Planted.current_here (h : Planted d) : Here (current d u) := by
  refine here_of_off fun x hx => ?_
  rw [current, (divDen_linear _).congr (h.nS _) (near_off h.s.support hx)]
  exact (divDen_linear _).zero _

lemma current_zero {d : Seed} (h : Planted d) (z : Set.EqOn (current d u) 0 belt) :
    current d u = 0 := by
  funext x
  by_cases hx : x ∈ sourceAnn
  · exact z (on_belt hx)
  · exact off h.current_here hx

theorem Solves.vector [GaugeTheory] [EE.Theory] [Kerr.BLTheory] [ChartTheory] [ReductionTheory]
    (h : Solves d u) :
    VectorEq d.a u (current d u) (drift d u) := by
  have r : Set.EqOn (vectorReal d.a u (current d u) (drift d u)) 0 extDom := by
    intro x hx
    have e := isOpen_extDom.eventually_mem hx
    have l := vector_law (h.background.metric hx) ((model_background h.spin).metric hx)
      (h.nH x) (h.background.both x hx).time (e.mono h.gate) (h.nS x)
      d.Λ (e.mono fun _ => h.geom)
    have z := e.mono fun _ hy => h.drift_eq hy
    rw [vectorReal,L, jetTwo_congr z]
    exact l
  have p := h.background.vector h.spin (Physical.of_stored h.spin h.ok_drift)
  refine ⟨r, p.wick_zero fun x hx => ?_⟩
  have e := r (overlap_sub hx)
  rwa [vectorReal, off h.current_here (off_overlap hx), vecForce,Matrix.mulVec_zero,
    smul_zero,add_zero] at e

lemma vector_zero (a) (u) : VectorEq a u 0 0 where
  real x _ := by
    have h : out .v a 0 = 0 := funext fun _ => Rank.v.pull_zero _
    rw [vectorReal,L,Prod.fst_zero,h,jetTwo_zero,(linear_LForm _ _).map_zero,
      vecForce,Pi.zero_apply,Matrix.mulVec_zero,smul_zero,zero_add]
  wick x _ := by
    rw [vectorWick,L, Prod.snd_zero,jetTwo_zero,(linear_LForm _ _).map_zero,Pi.zero_apply]

variable {J : FieldV} {v : Pair .v}

lemma VectorEq.smul (h : VectorEq a u J v) (c : ℝ) : VectorEq a u (c • J) (c • v) where
  real x hx := by
    have t : out .v a (c • v.1) = c • out .v a v.1 := funext fun _ => Rank.v.pull_smul ..
    rw [vectorReal,L,Prod.smul_fst,t,jetTwo_smul,(linear_LForm _ _).map_smul,
      vecForce,Pi.smul_apply,Matrix.mulVec_smul,smul_comm _ c,← smul_add]
    change c • (vectorReal _ _ _ _ _) = _
    rw [h.real hx,Pi.zero_apply,smul_zero]
  wick x hx := by
    rw [vectorWick,L, Prod.smul_snd, jetTwo_smul]
    change LC .v _ (c • _) = _
    rw [map_smul]
    change c • (vectorWick _ _ _ _) = _
    rw [h.wick hx,Pi.zero_apply,smul_zero]

/-! ## Relation to residuals -/

lemma Solution.err (h : Solution d u) : BEq .m 0 u (Solver.err d u) := by
  constructor
  · intro x hx
    change _ = _ + (2:ℝ) • Rank.m.pull _ (realEq d u x)

    rw [h.real (boltDom_sub hx),Pi.zero_apply, Rank.pull_zero,smul_zero,add_zero]
  · intro x hx
    change _ = _ + (2:ℝ) • wickEq d u x
    rw [h.wick hx,Pi.zero_apply,smul_zero,add_zero]

lemma VectorEq.err (h : VectorEq a u J v) : BEq .v 0 v (errV a u J v) := by
  constructor
  · intro x hx
    change _ = _ + -Rank.v.pull _ (vectorReal a u J v x)
    rw [h.real (boltDom_sub hx),Pi.zero_apply, Rank.pull_zero,neg_zero,add_zero]
  · intro x hx
    change _ = _ + -vectorWick a u v x
    rw [h.wick hx,Pi.zero_apply,neg_zero,add_zero]

/-- Physical metric equation with load data (on states). -/
def lhs {𝕜 Z : Type} [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (s : Load 𝕜 Z) (r : ℝ) (b g : MJ 𝕜) (z : Z) :=
  redForm g b - redForm b b + (s.get r g z).1

lemma problem_eq {𝕜 Z : Type} [RCLike 𝕜] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (s : Load 𝕜 Z) (r : ℝ) (b) (x : TwoX 𝕜) (z : Z) :
    problem s r b x z =
      (lhs s r b (b+x.1) z, vecForm (b+x.1) x.2 + (s.get r (b+x.1) z).2) := rfl

section

variable [GaugeTheory] [ChartTheory] [Kerr.BLTheory] [CurvatureAPI]

lemma lhs_ext (ha : |d.a| < 1) (hx : x ∈ extDom) (g : FieldM) (J) :
    lhs outLoad 1 (jetTwo (base d.a) x) (jetTwo g x) (feed d J x) =
      fieldEq d g x := by
  rw [lhs,show redForm _ _ = (0 : M₄) from reduced_base ha hx,sub_zero]
  change _ + (symForm _ (gload 1 (d.h x,_)) + _) = _
  rw [gload]
  dsimp only
  rw [one_smul]; rfl

lemma core_ext (ha : |d.a| < 1) (hx : x ∈ extDom)
    (hu : ContDiffAt ℝ 2 u.1 x) (hv : ContDiffAt ℝ 2 v.1 x) (J) :
    localCore outLoad rawExt d.a u.1 v.1 (feed d J) x =
      ((err d u).1 x, (errV d.a u J v).1 x) := by
  have g : (rawExt d.a x).bg + jetTwo (out .m d.a u.1) x = jetTwo (realField d.a u) x :=
    (jetTwo_add (((metric_base ha hx).of_le (by decide)).contDiffAt)
      (cd_out _ ha hx hu)).symm
  rw [localCore,core,rawExt_give ha hx hu hv,problem_eq]
  dsimp only
  rw [g]
  change tangent _ _ + (rawExt d.a x).save
    (lhs outLoad 1 (jetTwo (base d.a) x) _ _,_) = _
  rw [lhs_ext ha hx]; rfl

variable [ReductionTheory]

lemma lhs_wick (ha : |d.a| < 1) (hx : x ∈ wickDom) (u) :
    lhs wickLoad 1 (jetTwo (model d.a).2 x) (jetTwo (wickField d.a u) x) d.Λ =
      wickEq d u x := by
  rw [lhs,show redForm _ _ = (0 : CM₄) from reduced_wick ha hx,sub_zero]; rfl

lemma core_wick (ha : |d.a| < 1) (hx : x ∈ wickDom)
    (hu : ContDiffAt ℝ 2 u.2 x) (v : Pair .v) (J) :
    localCore wickLoad rawWick d.a u.2 v.2 (fun _ => d.Λ) x =
      ((err d u).2 x, (errV d.a u J v).2 x) := by
  have g : jetTwo (model d.a).2 x + jetTwo u.2 x = jetTwo (wickField d.a u) x :=
    (jetTwo_add ((wick_cd ha hx).of_le le_top) hu).symm
  rw [localCore,core,problem_eq]
  change tangent _ _ + weights
    (lhs wickLoad 1 (jetTwo (model d.a).2 x) (jetTwo (model d.a).2 x + jetTwo u.2 x) d.Λ,
      vecForm (jetTwo (model d.a).2 x + jetTwo u.2 x) _ + 0) = _
  rw [g,add_zero,lhs_wick ha hx]; rfl

end

lemma cda_feed (h : Planted d) (hx : x ∈ extDom) :
    ContDiffAt ℝ ∞ (feed d 0) x :=
  (cda_skyData d hx).prodMk (h.s.cd.contDiffAt.prodMk
   ((h.h.cd.contDiffAt.prodMk (cd_jetTwo h.h.cd.contDiffAt le_rfl).snd.fst).prodMk
      contDiffAt_const))

lemma epi_diff (d) (J J' : FieldV) (x) :
    feed d J x - feed d J' x = (0,0,0,J x - J' x) := by simp [feed]

lemma plant_empty (a) : Planted (empty a) := ⟨.zero,.zero⟩

lemma feed_empty (a) : feed (empty a) 0 = 0 := by
  funext x
  have h := jetTwo_zero (E := V 4) (x := x)
  change ((0:ℝ) • _,0,(0,(jetTwo (0 : FieldV) x).2.1),0) = _
  rw [h,zero_smul]
  rfl

/-! ## Editing in the belt -/

lemma ok_plant {k} (s : SourceM k) : BOK .m 0 (k,0) := by
  rw [← pack_here (k := .m) (a := 0) s.support]
  exact (of_sourceM s).stored (by norm_num)

lemma real_add_here {k} (s : Here k) : realField a (u + (k,0)) = realField a u + k := by
  funext x
  change _ + Rank.m.pull _ (_ + k x) = _
  rw [Rank.pull_add,← add_assoc]
  change _ + out .m a k x = _
  rw [out_here s]
  rfl

lemma fieldEq_congr {d' : Seed} (a : d.a = d'.a) {g g'}
    (hg : g =ᶠ[𝓝 x] g') (hs : d.s x = d'.s x)
    (hv : d.h =ᶠ[𝓝 x] d'.h) (hp : skyData d x = skyData d' x) :
    fieldEq d g x = fieldEq d' g' x := by
  simp only [fieldEq, ReducedRic, SymD, a, hp, hs, hg.eq_of_nhds, jetTwo_congr hg,
    jetTwo_congr hv]

theorem replant [Kerr.BLTheory] [ChartTheory] [GaugeTheory] [ReductionTheory]
    (h : Solves d u) {d' : Seed} (a : d'.a = d.a) (l : d'.Λ = d.Λ)
    {k} (s : Here k)
    (edit : solves d'.a d'.Λ d'.s d'.h (realField d.a u + k))
    (new : Admissible d' (u + (k,0))) :
    Solves d' (u + (k,0)) := by
  have g : realField d'.a (u+(k,0)) = realField d.a u + k := by rw [a,real_add_here s]
  refine new.solves fun x hx => ?_
  by_cases b : x ∈ sourceAnn
  · refine (fieldEq_belt (new.background.metric hx) (on_belt b) new.spin new.toPlanted).mpr ?_
    rw [g]; exact edit (on_belt b)
  refine (fieldEq_congr a ?_ ?_ ?_ ?_).trans (h.real hx)
  · rw [g]
    filter_upwards [near_off s b] with y hy
    rw [Pi.add_apply, hy, Pi.zero_apply, add_zero]
  · rw [off new.s.support b,off h.s.support b]
  · exact (near_off new.h.support b).trans (near_off h.h.support b).symm
  · rw [skyData,l]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.Solver
