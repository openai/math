module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam.Bright

/-!
# Exact returns; time-circle version

Continue ADS Y setup for a metric in our aligned gauge:

* `Gauss`: Gauss identity implies exact short rays (in Hamiltonian form).
* `Song`: From exact sheet condition, get exact families of rays from
  pole to opposite pole. Hence global smooth marked returns. The
  wall chord data determines that map: the two spatial source covectors
  already give its input and output, up to common scaling.
* Hence repetition of the latter implies repetition of one-step returns.
* `Ringing`: circle version of the long yard, by fading to empty in
  inverse metric variables. We do not ask the wave/vacuum properties
  to extend into this cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix RealArith

open Set Filter Matrix Ultra DiskChart
open scoped Real Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Ray
open Yard (time)

/-! ## The radial Gauss identity and geodesic flow -/

namespace Gauss

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {A : E → Mat 4 4} {X : E → V 4} {b : E → ℝ} {x : E}

variable (ha : DifferentiableAt ℝ A x) (hx : DifferentiableAt ℝ X x)
  (hb : DifferentiableAt ℝ b x)
  (he : ∀ᶠ y in 𝓝 x, A y *ᵥ X y = b y • (ESU.eta *ᵥ X y))
include ha hx hb he

lemma deriv (v : E) :
    fderiv ℝ A x v *ᵥ X x + A x *ᵥ fderiv ℝ X x v =
    fderiv ℝ b x v • (ESU.eta *ᵥ X x) + b x • (ESU.eta *ᵥ fderiv ℝ X x v) := by
  simpa only [zero_mulVec,zero_add] using
    tan_eq ((HasTan.of_diff ha).mulVec (HasTan.of_diff hx))
      ((HasTan.of_diff hb).smul ((HasTan.const x v ESU.eta).mulVec (HasTan.of_diff hx))) he

lemma station (hs : RootReg (A x)) (hn : X x ⬝ᵥ (ESU.eta *ᵥ X x) = 0)
    (v : E) : X x ⬝ᵥ (fderiv ℝ A x v *ᵥ X x) = 0 := by
  have h := congrArg (dotProduct (X x)) (deriv ha hx hb he v)
  rw [dotProduct_add,swap_pair hs.symm, he.self_of_nhds,dotProduct_smul,
    dotProduct_add,dotProduct_smul,dotProduct_smul,hn,smul_zero,
    swap_pair eta_reg.symm] at h
  exact add_right_cancel h

lemma null_info (hs : RootReg (A x)) (hp : b x ≠ 0) {n : V 3} (hn : rad n = 1)
    {t : ℝ} (ht : t ≠ 0) (hd : X x = t • vecT 1 n) :
    space (rootRay (A x) .pos n) = n ∧
    ∀ v, readReal (A x) .pos n (fderiv ℝ A x v) = 0 := by
  have hn0 : vecT (-1) n ⬝ᵥ vecT 1 n = 0 := by
    rw [dot_vecT,vecT_zero,space_vecT,← rad_sq,hn]; norm_num
  have h := he.self_of_nhds
  rw [hd,mulVec_smul,mulVec_smul,eta_vecT,smul_comm (b x),smul_right_inj ht] at h
  have hi : (A x)⁻¹ *ᵥ vecT (-1) n = (b x)⁻¹ • vecT 1 n := by
    rw [← smul_right_inj hp,smul_inv_smul₀ hp,← mulVec_smul,← h,
      mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs.det_ne),one_mulVec]
  have hz : rootCov (A x) .pos n = vecT (-1) n := by
    symm
    exact hs.rootCov_of_sign _
      (by rw [hi,dotProduct_smul,hn0,smul_zero])
      (by rw [vecT_zero]; change (1:ℝ)* _ < _; norm_num)
  have hr : rootVec (A x) .pos n = (b x)⁻¹ • vecT 1 n := by rw [rootVec,hz,hi]
  constructor
  · rw [rootRay_eq,hr,Pi.smul_apply,vecT_zero,smul_eq_mul,mul_one,inv_inv,
      smul_inv_smul₀ hp,space_vecT]
  intro v
  have hn' : X x ⬝ᵥ (ESU.eta *ᵥ X x) = 0 := by
    rw [hd,mulVec_smul,eta_vecT,smul_dotProduct,dotProduct_smul,
      dotProduct_comm,hn0,smul_zero,smul_zero]
  have eq : vecT 1 n = t⁻¹ • X x := by rw [hd,inv_smul_smul₀ ht]
  simp only [readReal,hr,eq,smul_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,
    station ha hx hb he hs hn',smul_zero,zero_div]

end

open Align.Map (box)

/-- Hypotheses for the Gauss computation. -/
structure Fits (g : Rep) (a : V 4 → ℝ) : Prop where
  good : Good (doubled g)
  radial : Radial g a 0.24
  cd : ContDiff ℝ ∞ a
  pos (x) : 0 < a x
  axis (j : ℤ) : a (tick j) = 1

variable {g : Rep} {a : V 4 → ℝ} (h : Fits g a)

def B (a : V 4 → ℝ) (j : ℤ) (p : V 4) : ℝ := a (PD (tick j + p)) ^ 2

include h

lemma diffB {p : V 4} (j : ℤ) (hp : p ∈ PD.source) : DifferentiableAt ℝ (B a j) p :=
  ((h.cd.differentiable (by decide) _).comp p
    ((pdiff ((disk_tick_mem ..).mpr hp)).comp p ((differentiableAt_const _).add differentiableAt_id))).pow 2

lemma gauss (j : ℤ) {p : V 4} (hp : p ∈ box 0.24) :
    doubled g (ESU.exp (tick j + p)) *ᵥ p = B a j p • (ESU.eta *ᵥ p) := by
  have hz : 0 ≤ ESU.z (ESU.exp (tick j + p)) := by
    rw [ESU.z_exp,sp_row]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (le_trans (by rarith [Real.pi_pos]) (rad_nonneg _))
      (hp.1.trans (by linarith only [Real.pi_gt_three]))
  rw [doubled_pos hz,← time_eta]
  apply Gauss_frame _ _ _ _ (h.radial j _ hp)
  exact box_source ⟨hp.1.trans (by norm_num),hp.2.trans (by norm_num)⟩

omit h in
lemma start (j : ℤ) (t : ℝ) (v : V 3) :
    ESU.exp (tick j + vecT t v) = (time j + t,S3.exp v) := by
  rw [tick,vecT_eq_tx,← tx_add,zero_add]
  rfl

lemma vertex (j : ℤ) : doubled g (time j,1) = ESU.eta := by
  let A (p : V 4) := Ray.lift (doubled g) (incl (ESU.exp (tick j + p)))
  have hc : ContDiffAt ℝ 2 A 0 :=
    (h.good.cd _ (incl_ne _)).comp (f := fun p => incl (ESU.exp (tick j + p))) 0
      ((cmAt_flat_iff.mp ((cm_incl _).comp _ (ESU.cd_exp _))).comp _
        (contDiffAt_const.add contDiffAt_id))
  have hb : B a j 0 = 1 := by
    rw [B,disk_tick,polarToDisk_formula]
    simp [h.axis]
  have hn : box 0.24 ∈ 𝓝 0 :=
    box_near (by norm_num : (0:ℝ)<0.24) (by simp [box])
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have hd := deriv (hc.differentiableAt (by decide)) differentiableAt_id
    (diffB h j (box_source (by simp [box]))) (by
      filter_upwards [hn] with y hy
      dsimp only [A]
      rw [lift_incl]
      exact gauss h j hy)
    (Pi.single i 1)
  have e := start j 0 0
  rw [vecT_zero_zero,add_zero (time j),S3.exp_zero] at e
  simpa only [id_eq,mulVec_zero,smul_zero,zero_add,A,lift_incl,e,fderiv_id,
    ContinuousLinearMap.id_apply,hb,one_smul] using hd

lemma field_punct (j : ℤ) {t : ℝ} (ht : t ≠ 0) (hs : |t| ≤ 0.22)
    {n : V 3} (hn : rad n = 1) :
    let p : Point := (S3.exp (t • n), n)
    field (doubled g) .pos (time j + t) (pack p) = (Ray.frame p.1.1 n,0) := by
  intro p
  let r := t • vecT 1 n
  have er : r = vecT t (t • n) := by unfold r; rw [← vecT_smul,mul_one]
  have hr : r ∈ box 0.22 := by
    simpa only [er,box,mem_ofPred_eq,vecT_eq_tx,sp_tx,tx_zero,rad_smul,hn,mul_one,and_self] using hs
  have hm := box_source (p := r) ⟨hr.1.trans (by norm_num),hr.2.trans (by norm_num)⟩
  have hm' := mem_polarToDisk.mp ((disk_tick_mem j _).mpr hm)
  let x : ESU := (time j + t,p.1)
  have ex : x = ESU.exp (tick j + r) := (er.symm ▸ start j _ _).symm
  have hc : ESU.chi x < π := by rw [ex,ESU.chi_exp hm'.le]; exact hm'
  let X := fun y => Ray.lift ESU.log y - tick j
  have e : X (incl x) = r := by
    unfold X
    rw [lift_incl,ex,ESU.log_exp hm',add_sub_cancel_left]
  have hd := ((cd_lift_incl (ESU.cdAt_log (k := 1) hc).cmAt).sub
    (contDiffAt_const (c := tick j))).differentiableAt one_ne_zero
  change DifferentiableAt ℝ X _ at hd
  have hz : Tendsto (fun y : ℝ × V 4 => (y.1,unit y.2)) (𝓝 (incl x)) (𝓝 x) := by
    have hs : ContinuousAt (fun y : ℝ × V 4 => unit y.2) (incl x) :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        (cd_unit (k := 1) contDiffAt_snd (incl_ne x)).continuousAt
    simpa only [incl,unit_of_sphere] using (continuousAt_fst.prodMk hs).tendsto
  obtain ⟨hv,hq⟩ := null_info ((h.good.cd _ (incl_ne x)).differentiableAt (by decide)) hd
    ((diffB h j (e.symm ▸ hm)).comp _ hd)
    (by
      filter_upwards [hd.continuousAt (e.symm ▸ box_near (show (0.22:ℝ)<0.24 by norm_num) hr),
        hz (ESU.continuous_chi.continuousAt (gt_mem_nhds hc))] with y hy hz
      have eq : ESU.exp (tick j + X y) = (y.1,unit y.2) := by
        unfold X
        rw [add_sub_cancel]
        exact ESU.exp_log hz
      rw [Ray.lift, ← eq]
      exact gauss h j hy)
    (h.good.reg _) (pow_ne_zero _ (h.pos _).ne') hn ht e
  have hp : pack p ∈ valid := pack_valid (rad_pos_iff.mp (hn.symm ▸ zero_lt_one))
  have eq : gradQ (symbol (doubled g) .pos (time j + t)) (pack p) = 0 := by
    rw [h.good.gradQ_symbol _ _ hp]
    exact funext fun i => neg_eq_zero.mpr (hq _)
  rw [field_eq,vector,eq,h.good.velocity _ _ hp]
  change space (rootRay (Ray.lift (doubled g) (time j+t,(pack p).1)) .pos (pack p).2) =
    (pack p).2 at hv
  rw [hv,cross3_self,smul_zero,sub_zero]
  rfl

lemma short [FlowTheory] (j : ℤ) {t : ℝ} (ht : |t| ≤ 1 / 5) (n : S2) :
    flow (doubled g) .pos (time j) (time j + t) (1,n.1) = (S3.polar t n,n.1) := by
  let p (u : ℝ) := flow empty .pos (time j) u (1,n.1)
  have hn := rad_eq_one.mpr n.2
  have hp : ((1,n.1):Point).2 ≠ 0 := sph.incl_ne_zero n
  have hd : Sense.pos.val • dir n.1 = n.1 := by rw [dir_eq hn]; exact one_smul _ _
  have e (u) : p u = (S3.exp ((u-time j) • n.1),n.1) := by
    simp only [p,flow_empty _ _ _ hp,hd,mul_one]
  trans p (time j+t)
  swap; · rw [e,add_sub_cancel_left,Ray.exp_polar]
  symm
  apply empty_good.flow_congr_field h.good _ _ _ hp
  let F (G : Ray.Metric) (u : ℝ) := field G .pos u (pack (p u))
  have hv (u) : pack (p u) ∈ valid := pack_valid (empty_good.flow_ne _ _ _ hp)
  have he {u : ℝ} (hu : u ≠ time j) (hs : |u-time j| ≤ 0.22) :
      F empty u = F (doubled g) u := by
    unfold F
    have hd' : Sense.pos.val • dir (pack (p u)).2 = n.1 := by rw [e]; exact hd
    rw [field_empty _ _ (hv u),hd',e]
    simpa only [add_sub_cancel] using!
      (field_punct h j (sub_ne_zero.mpr hu) hs hn).symm
  intro u hu
  rcases ne_or_eq u (time j) with hx | rfl
  · apply he hx
    exact (abs_sub_left_of_mem_uIcc hu).trans
      (by rw [add_sub_cancel_left]; exact ht.trans (by norm_num))
  have hc {G} (hg : Good G) : ContinuousWithinAt (F G) {time j}ᶜ (time j) :=
    ((hg.cd_field .pos _ (hv _)).continuousAt.comp (f := fun u => (u,pack (p u)))
      (continuousAt_id.prodMk
        (empty_good.flow_deriv _ _ _ hp).continuousAt)).continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq (hc empty_good) (hc h.good) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (time j) (by norm_num : (0:ℝ)<0.22))]
    with u hu hs
  exact he hu (le_of_lt hs)

end Gauss

/-! ## The short chords come in pairs -/

lemma sneg_neg (y : S3) : - -y = y := Subtype.ext (neg_neg y.1)

def horn (g : Rep) (j : ℤ) (s : Sense) (y : S3) := -voice g j s y

structure Song (g : Rep) : Prop where
  silent : Silent (doubled g)
  opp (p : ESU) : doubled g (ESU.opposite p) = doubled g p
  cuts : ∃ ρ C, CutRadius ρ C ∧ Mild (doubled g) ρ

lemma wall_neg {y : S3} (hy : S3.z y = 0) : S3.z (-y) = 0 :=
  neg_eq_zero.mpr hy

lemma wall_hits {y : S3} (hy : S3.z y = 0) : S3.chi y ∈ Ioo 0 2.3 := by
  rw [(chi_wall _).mpr hy]
  exact ⟨Real.pi_div_two_pos,by linarith only [Real.pi_lt_four]⟩

namespace Song

variable {g : Rep} (h : Song g) (j : ℤ) (s : Sense) {y : S3}
include h

lemma good : Good (doubled g) := by obtain ⟨_,_,_,hg⟩ := h.cuts; exact hg.good

variable [FlowTheory]

lemma arrive (hy : S3.chi y ≤ 2.3) :
    arrival (doubled g) s (time j) 1 y = chime j s y := by
  obtain ⟨_,_,hc,hg⟩ := h.cuts
  exact h.silent.arrive hc hg _ _ (S3.chi_le_pi _) hy

lemma half (hy : S3.z y = 0) :
    Join (doubled g) (time j) 1 y (chime j s y) (horn g j s y) (pitch s y) := by
  obtain ⟨_,_,hc,hg⟩ := h.cuts
  have he : arrival (doubled g) s (time j) 1 =ᶠ[𝓝 y] chime j s :=
    (S3.continuous_chi.continuousAt.eventually (ge_mem_nhds (wall_hits hy).2)).mono
      fun _ => h.arrive j s
  rw [← he.self_of_nhds, ← target_nominal hc (wall_hits hy) he]
  exact ((hc.cuts hg s _ (wall_mid hy).2.le).canonical (apart_ne (wall_mid hy)) h.good).1

lemma cover {v : V 3} (hv : v ≠ 0) :
    ∃ y, S3.z y = 0 ∧ ∃ r : ℝ, 0 < r ∧ r • horn g j s y = v := by
  let b (u : ℝ) := time j + s.val * u
  let p (t : ℝ) := flow (doubled g) .pos (time j) t (1,v)
  let c (u : ℝ) := S3.chi (p (b u)).1
  have hp : ((1,v):Point).2 ≠ 0 := hv
  have hp' : Continuous (fun t => (p t).1) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_iff_continuousAt.mpr
      fun t => (h.good.flow_fst_deriv _ _ _ hp).continuousAt)
  have hc : Continuous c := S3.continuous_chi.comp (hp'.comp
    (continuous_const.add (continuous_const.mul continuous_id)))
  obtain ⟨_,_,hr,hg⟩ := h.cuts
  have hj (u) : Join (doubled g) (time j) 1 (p (b u)).1 (b u) v (p (b u)).2 :=
    ⟨hv,rfl⟩
  have hπ := Real.pi_div_two_pos.le
  have he {u} (hu : u ∈ Icc 0 (π/2)) (hl : c u ≤ π/2) :
      b u = arrival (doubled g) s (time j) 1 (p (b u)).1 ∧ u = c u := by
    have hm : S3.chi (p (b u)).1 ≤ 2.3 := hl.trans (by linarith only [Real.pi_lt_four])
    have eq := (hr.cuts hg s _ ((arc_one _).trans_le hm)).unique (hj u) (by
      rw [Short]
      unfold b
      rw [add_sub_cancel_left,← mul_assoc,← sq,val_sq,one_mul]
      exact ⟨hu.1,hu.2.trans (by linarith only [Real.pi_lt_four])⟩)
    refine ⟨eq,?_⟩
    exact mul_left_cancel₀ (val_ne s) (add_left_cancel
      (eq.trans (h.arrive j s hm)))
  have hb : π/2 ≤ c (π/2) := (le_total ..).elim id
    fun hl => (he ⟨hπ,le_rfl⟩ hl).2.le
  have h0 : c 0 = 0 := by
    simp only [c,b,p,mul_zero,add_zero,h.good.flow_self _ _ hp,← arc_one,arc_self]
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc hπ hc.continuousOn ⟨h0.trans_le hπ,hb⟩
  have hy := (chi_wall _).mp heq
  have hj' : Join (doubled g) (time j) 1 (p (b u)).1
      (arrival (doubled g) s (time j) 1 (p (b u)).1) v (p (b u)).2 := by
    rw [← (he hu heq.le).1]
    exact hj u
  refine ⟨_,hy,_,hj'.energy h.good,?_⟩
  rw [horn,voice,smul_neg,
    (hr.cuts hg s _ (wall_mid hy).2.le).source (apart_ne (wall_mid hy)) hj',neg_neg]

variable [Ray.GaugeTheory]

lemma leap (hy : S3.z y = 0) :
    Join (doubled g) (time j) 1 (-1) (time (j + stride s))
      (horn g j s y) (horn g (j + stride s) (-s) (-y)) := by
  have hl := h.half j s hy
  have hr := (h.half (j+stride s) (-s) (wall_neg hy)).symm h.good
  rw [chime_minus,pitch_minus _ ⟨(wall_hits hy).1,(wall_hits hy).2.trans
    ((show (2.3:ℝ)<3 by norm_num).trans Real.pi_gt_three)⟩] at hr
  refine ⟨hl.ne,?_⟩
  have ho := h.good.flow_opposite h.good h.opp .pos (chime j s y) (time (j + stride s))
    (p := (-y,pitch s y)) hr.ne
  rw [hr.flow] at ho
  rw [← h.good.flow_comp _ _ (chime j s y) _ hl.ne, hl.flow]
  have eq : Ray.opposite (-y,pitch s y) = (y,pitch s y) :=
    Prod.ext (sneg_neg y) rfl
  rw [eq] at ho
  exact ho

lemma hop {v : V 3} (hv : v ≠ 0) :
    (flow (doubled g) .pos (time j) (time (j + stride s)) (1,v)).1 = -1 := by
  obtain ⟨y,hy,r,hr,rfl⟩ := h.cover j s hv
  rw [((h.leap j s hy).smul h.good hr).flow]

lemma flip_flow (a b : ℝ) {v : V 3} (hv : v ≠ 0) :
    flow (doubled g) .pos a b (-1,v) =
      Ray.opposite (flow (doubled g) .pos a b (1,v)) :=
  h.good.flow_opposite h.good h.opp .pos a b (p := (1,v)) hv

end Song

lemma walk (P : ℤ → Prop) (i : ℤ) (hi : P i)
    (hs : ∀ j s, P j → P (j + stride s)) (k : ℤ) : P k := by
  rw [← add_sub_cancel i k]
  induction k - i using Int.induction_on with
  | zero => exact (add_zero i).symm ▸ hi
  | succ n ih =>
    rw [← add_assoc]
    exact hs _ .pos ih
  | pred n ih =>
    rw [sub_eq_add_neg,← add_assoc]
    exact hs _ .neg ih

namespace Song

variable {g : Rep} [FlowTheory] [Ray.GaugeTheory] (h : Song g)
include h

lemma north (i k : ℤ) {v : V 3} (hv : v ≠ 0) :
    (flow (doubled g) .pos (time i) (time k) (1,v)).1 =
      if (k-i)%2=0 then 1 else -1 := by
  induction k using walk (i := i) with
  | hi => rw [h.good.flow_self _ _ hv,sub_self,ite_eq_left (by decide)]
  | hs j s ih =>
    rw [← h.good.flow_comp _ _ (time j) _ hv]
    have hw := h.good.flow_ne .pos (time i) (time j) (p := (1,v)) hv
    rw [← Prod.eta (flow _ _ (time i) _ _),ih]
    have hs : stride s = 1 ∨ stride s = -1 := by cases s <;> decide
    split
    · rw [h.hop j s hw, ite_eq_right (by omega)]
    · rw [h.flip_flow _ _ hw, ite_eq_left (by omega)]
      change - (flow _ _ _ _ _).1 = _
      rw [h.hop j s hw,sneg_neg]

lemma poles (i k : ℤ) {q : S3} (hq : q = 1 ∨ q = -1) {v : V 3} (hv : v ≠ 0) :
    flow (doubled g) .pos (time i) (time k) (q,v) =
      (if (k-i)%2=0 then q else -q, mark (doubled g) i k v) := by
  have e := h.north i k hv
  rcases hq with rfl | rfl
  · exact Prod.ext e rfl
  rw [h.flip_flow _ _ hv,Ray.opposite,e]
  split <;> rfl

omit [Ray.GaugeTheory] in
lemma ne (i k : ℤ) {v : V 3} (hv : v ≠ 0) : mark (doubled g) i k v ≠ 0 :=
  h.good.flow_ne _ _ _ hv

lemma cocycle (i j k : ℤ) {v : V 3} (hv : v ≠ 0) :
    mark (doubled g) j k (mark (doubled g) i j v) = mark (doubled g) i k v := by
  have e := h.good.flow_comp .pos (time i) (time j) (time k) (p := (1,v)) hv
  rw [h.poles i j (.inl rfl) hv, h.poles j k _ (h.ne i j hv)] at e
  · have ee := congrArg Prod.snd e
    exact ee
  · split; exact .inl rfl; exact .inr rfl

end Song

lemma mark_scale [FlowTheory] {g : Ray.Metric} (h : Good g) (i j : ℤ)
    {v : V 3} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    mark g i j (r • v) = r • mark g i j v :=
  congrArg Prod.snd (h.flow_smul .pos (time i) (time j) (p := (1,v)) hv hr)

/-! ### Smoothness (transverse crossing theorem) -/

def SmoothCross (g : Ray.Metric) : Prop :=
  ∀ x ∈ legs π 1 1, Ray.wall x ≠ 0 → 1 ≤ |reQ (joint g .pos x).1| →
    ContDiffAt ℝ ∞ (joint g .pos) x

lemma smooth_cross [CrossTheory] {g : Hy Ray.Metric} (h : Close g) : Ev (SmoothCross g) := by
  obtain ⟨_,_,hb⟩ := h.crossing 0 π 1 1 zero_lt_one 1 zero_lt_one
  exact hb.mono fun h _ hx hw hy => ((h .pos _ hx hy).off hw).1

lemma stride_dist (j : ℤ) (s : Sense) : |time (j+stride s)-time j| = π := by
  rw [time_add,time_stride,add_sub_cancel_left,abs_mul,Sense.abs_val,
    one_mul,abs_of_pos Real.pi_pos]

namespace Song

variable {g : Rep} [FlowTheory] [Ray.GaugeTheory] (h : Song g)
  (hc : SmoothCross (doubled g))
include h hc

lemma cd_hop (j : ℤ) (s : Sense) {p : V 3} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (mark (doubled g) j (j+stride s)) p := by
  let r := rad p
  have hr : 0 < r := rad_pos_iff.mpr hp
  have hu : rad (r⁻¹ • p) = 1 := rad_dir hp
  let x (v : V 3) : Args := (time j,time (j+stride s),pack (1,r⁻¹ • v))
  have hx : ContDiffAt ℝ ∞ x p := contDiffAt_const.prodMk (contDiffAt_const.prodMk
    (contDiffAt_const.prodMk ((contDiffAt_const (c := r⁻¹)).smul contDiffAt_id)))
  have hy : x p ∈ legs π 1 1 := ⟨(stride_dist j s).le,band_pack hu⟩
  have hz : 1 ≤ |reQ (joint (doubled g) .pos (x p)).1| := by
    simp only [joint,x,liftFlow_pack]
    simp only [pack,h.hop j s (smul_ne_zero (inv_ne_zero hr.ne') hp)]
    change 1 ≤ |-(1:ℝ)|
    norm_num
  apply ((contDiffAt_const (c := r)).smul
    ((hc (x p) hy one_ne_zero hz).comp p hx).snd).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hp] with v hv
  simp only [Function.comp_apply,joint,x,liftFlow_pack]
  change _ = r • mark _ _ _ _
  rw [mark_scale h.good _ _ hv (inv_pos.mpr hr),smul_inv_smul₀ hr.ne']

lemma cd (i k : ℤ) {p : V 3} (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (mark (doubled g) i k) p := by
  induction k using walk (i := i) with
  | hi =>
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hp] with v hv
    rw [mark,h.good.flow_self _ _ hv]
    rfl
  | hs j s ih =>
    apply ((h.cd_hop hc j s (h.ne i j hp)).comp p ih).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hp] with v hv using (h.cocycle i j _ hv).symm

lemma returns {a : V 4 → ℝ} (hg : Gauss.Fits g a) (T : ℝ) :
    Returns (doubled g) T where
  vertex {j} _ q hq := by
    rcases hq with rfl|rfl
    · exact Gauss.vertex hg j
    · exact (h.opp (time j,1)).trans (Gauss.vertex hg j)
  gauss {j} _ q hq t ht n := by
    rcases hq with rfl|rfl
    · rw [mul_one,Gauss.short hg j ht]
    · rw [h.flip_flow _ _ (show n.1 ≠ 0 from sph.incl_ne_zero n),Gauss.short hg j ht]
      suffices ∀ y : S3, y * -1 = -y from by rw [this]; rfl
      intro y
      trans -(y * 1)
      · exact Subtype.ext (map_neg (leftQ y.1) (1:S3).val)
      rw [mul_one]
  ray _ _ _ hq _ := h.poles _ _ hq
  smooth _ _ _ := h.cd hc _ _
  cocycle _ _ _ _ := h.cocycle _ _ _

end Song

/-! ## One-step repetition -/

namespace Song

variable {g : Rep} (h : Song g)
include h

lemma horn_rad (j : ℤ) (s : Sense) {y : S3} (hy : S3.z y = 0) :
    rad (horn g j s y) ∈ Icc (1/2) 2 := by
  obtain ⟨_,_,hc,hg⟩ := h.cuts
  have hd : ‖horn g j s y - pitch s y‖ ≤ 0.01 := by
    rw [pitch_heading,horn,← neg_add',norm_neg]
    exact ((hc.cuts hg s _ (wall_mid hy).2.le).source_err (apart_ne (wall_mid hy))).trans hc.fine
  have he : |rad (horn g j s y) - 1| ≤ 0.5 := by
    have hm := wall_hits hy
    rw [← pitch_unit s ⟨hm.1,hm.2.trans (lt_trans (by norm_num) Real.pi_gt_three)⟩]
    refine (abs_rad_sub_rad_le ..).trans ((rad_le _).trans ((mul_le_mul_of_nonneg_left hd
      (Real.sqrt_nonneg _)).trans ?_))
    norm_num
    have hb : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith only [hb]
  exact ⟨by linarith only [(abs_le.mp he).1], by linarith only [(abs_le.mp he).2]⟩

variable {L : ℝ} (hb : Bounds (joint (doubled g) .pos) 1 π (1/2) 2 L)
include hb

omit h in
lemma lip (j : ℤ) {v w : V 3} (hv : rad v ∈ Icc (1/2) 2) (hw : rad w ∈ Icc (1/2) 2) :
    ‖mark (doubled g) j (j+1) v - mark (doubled g) j (j+1) w‖ ≤ L * ‖v-w‖ := by
  have band1 {v : V 3} (hv : rad v ∈ Icc (1/2) 2) : band (1/2) 2 (pack (1,v)) :=
    ⟨(rad_eq_one.mpr (1:S3).2).symm ▸ (by norm_num : (1:ℝ) ∈ Icc (1/2) 2),hv⟩
  have hi := hb.leg_lip (stride_dist j .pos).le (band1 hv) (band1 hw)
  rw [joint,joint,liftFlow_pack,liftFlow_pack,
    pack_dist (1,v) (1,w),dist_self,max_eq_right dist_nonneg,dist_eq_norm] at hi
  exact (norm_snd_le _).trans hi

variable [FlowTheory] [Ray.GaugeTheory]

lemma repeat_bound (j : ℤ) (hL : 0 < L) {δ : ℝ}
    (hp : ∀ y, S3.z y = 0 →
      ‖horn g j .pos y - horn g (j+1) .pos y‖ ≤ δ)
    (hm : ∀ y, S3.z y = 0 →
      ‖horn g (j+1) .neg y - horn g (j+2) .neg y‖ ≤ δ)
    {v : V 3} (hv : rad v = 1) :
    ‖mark (doubled g) j (j+1) v - mark (doubled g) (j+1) (j+2) v‖ ≤
      2 * (1+L) * δ := by
  obtain ⟨y,hy,r,hr,rfl⟩ := h.cover j .pos (rad_pos_iff.mp (hv.symm ▸ zero_lt_one))
  have step (i : ℤ) : mark (doubled g) i (i+1) (horn g i .pos y) = horn g (i+1) .neg (-y) :=
    congrArg Prod.snd (h.leap i .pos hy).flow
  rw [rad_smul,abs_of_pos hr] at hv
  have h2 : r ≤ 2 := by rarith [hv,(h.horn_rad j .pos hy).1 * hr]
  have hn := (h.leap j .pos hy).ne
  have eq : j + 2 = j + 1 + 1 := by omega
  rw [eq] at hm ⊢
  rw [mark_scale h.good _ _ hn hr,mark_scale h.good _ _ hn hr,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_assoc]
  refine mul_le_mul h2 ?_ (norm_nonneg _) (by norm_num)
  rw [add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (mark (doubled g) (j+1) (j+1+1)
    (horn g (j+1) .pos y)) _).trans (add_le_add ?_ ?_)
  · rw [step,step]; exact hm _ (wall_neg hy)
  · rw [norm_sub_rev]
    exact (lip hb (j+1) (h.horn_rad _ _ hy) (h.horn_rad _ _ hy)).trans
      (mul_le_mul_of_nonneg_left (hp y hy) hL.le)

end Song

lemma z_axis {x : V 4} (hx : Yard.flip x = x) : defZ x = 1 := by
  have e : sp x = 0 := neg_eq_self.mp ((flip_sp x).symm.trans (congrArg sp hx))
  norm_num [defZ,e,sph.factor]

lemma Dress.tint_axis {φ ψ : Tran} (h : Dress φ ψ) (j : ℤ) : tint φ (tick j) = 1 := by
  have e : Yard.flip (φ (tick j)) = _ := (h.flip (tick j)).symm.trans (congrArg φ (flip_tick j))
  simpa only [z_axis (flip_tick j), z_axis e,mul_one] using (h.ratio (tick j)).symm

section

variable [Request] [Design] [Scene] [Sparse] {g g' : Hy Rep} {φ ψ : Hy Tran}

lemma Refrain.horn {j : Hy ℤ} (h : Refrain g) (hj : Room 5.1 (time j))
    (hj' : Room 5.1 (time (j+1))) (s : Sense) :
    Ev (∀ y, S3.z y = 0 → ‖horn g j s y - horn g (j+1) s y‖ ≤ m) := by
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  filter_upwards [(h j hj hj' s y hy).ev 1] with i hh
  simpa only [Seam.horn,← neg_sub',norm_neg,pow_one] using hh

lemma Room.le {r R : ℝ} {t : Hy ℝ} (h : Room r t) (hr : r < R) : Room R t :=
  h.more hr (by simp; exact .const _)

variable [DoubleTheory] [CutTheory]

lemma Settled.song (h : Settled g) : Ev (Song g) := by
  obtain ⟨_,_,hc⟩ := CutTheory.radius
  filter_upwards [h.silent_double,h.opposite,h.mild hc.pos] with i hs ho hm
  exact ⟨hs,ho,_,_,hc,hm⟩

namespace Bright

variable [Wave.Puffer] [FlowTheory] [Ray.GaugeTheory] (h : Bright g g' φ ψ)
include h

lemma returns [CrossTheory] : Ev (∀ T, Returns (doubled g) T) := by
  filter_upwards [h.song,smooth_cross h.ray,h.radial,h.change.dressed.1]
    with i hs hc hr hd
  exact hs.returns hc ⟨hs.good,hr,hd.smooth,hd.pos,hd.tint_axis⟩

lemma step [ShortTheory] :
    Ev (∀ j, |time j| ≤ Yard.reach → |time (j+2)| ≤ Yard.reach → ∀ p : V 3, rad p = 1 →
      ‖mark (doubled g) j (j+1) p - mark (doubled g) (j+1) (j+2) p‖ ≤ m ^ (0.7 : ℝ)) := by
  refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_imp.mpr fun hk => ?_
  change Room 5 _ at hj hk
  have hi : Room 5.1 (time (j+1)) := hj.more (by norm_num) (by
    simp only [time_add, add_sub_cancel_left]
    exact .const _)
  have hi' : Room 5.1 (time (j+1+1)) := by
    simp only [add_assoc]
    exact hk.le (by norm_num)
  obtain ⟨L,hL,hb⟩ := h.ray.short π (1/2) 2 (by norm_num)
  have hm : Ev (2 * (1 + L) * m ≤ m ^ (0.7:ℝ)) := by price []
  filter_upwards [hm,h.song,h.refrain.horn (hj.le (by norm_num)) hi .pos,
    h.refrain.horn hi hi' .neg,hb 1 zero_lt_one] with i hm hs hp hn hb p hu
  rw [add_assoc] at hn
  exact (hs.repeat_bound (hb.flow _) _ hL hp hn hu).trans hm

end Bright

end

/-! ## Fading by inverse-metric interpolation -/

namespace Ringing
open SmoothBranching.Extensions

open Years (Yradius Yperiod Yperiod_pos foldTime)

def fade (b : ℝ) (x : V 4) : ℝ := hood (b * x 0)

private lemma fin_le (k : ℕ) : (k:ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

lemma hood_bound (k : ℕ) : ∃ C, ∀ t, jnorm k hood t ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℝ) 1).bddAbove_image
    ((hood_CD.of_le (fin_le k)).continuous_jnorm.continuousOn)
  refine ⟨max C 0, fun t => ?_⟩
  rcases le_or_gt |t| 1 with ht|ht
  · exact le_max_of_le_left (hC ⟨t, by simpa using ht,rfl⟩)
  · have he : hood =ᶠ[𝓝 t] 0 := (continuous_abs.continuousAt.eventually
      (le_mem_nhds ((show (0.7:ℝ)<1 by norm_num).trans ht))).mono fun _ => hood_zero
    rw [jnorm_congr he,jnorm_zero_fun]
    exact le_max_right ..

lemma cd_fade (b : ℝ) : ContDiff ℝ ∞ (fade b) :=
  hood_CD.comp (contDiff_const.mul (contDiff_apply _ _ 0))

lemma bound_fade (k : ℕ) :
    ∃ C, ∀ (b : ℝ), |b| ≤ 1 → ∀ x, jnorm k (fade b) x ≤ C := by
  obtain ⟨C,hC⟩ := hood_bound k
  refine ⟨C, fun b hb x => ?_⟩
  let L : V 4 →L[ℝ] ℝ := b • ContinuousLinearMap.proj 0
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    change ‖b * y 0‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs b]
    exact mul_le_mul hb (norm_le_pi_norm y 0) (norm_nonneg _) zero_le_one
  refine (jnorm_comp_clm L (hood_CD.of_le (fin_le k)).contDiffAt).trans ?_
  rw [max_eq_left hL,one_pow,one_mul]
  exact hC _

lemma jump (b : ℝ) (j : ℤ) (x : V 4) {C : ℝ} (hc : ∀ t, jnorm 1 hood t ≤ C) :
    ‖row (fade b) (j+2) x - row (fade b) j x‖ ≤ C * ‖b * time 2‖ := by
  simp only [row,fade,time_row,time_add]
  rw [add_right_comm,mul_add]
  exact (norm_le_jnorm 0 (fun t => hood (t+b*time 2) - hood t) _).trans
    (jnorm_difference hood_CD hc ..)

/-- Inverse-metric interpolation. -/
def mix (a : ℝ) (g h : Mat 4 4) : Mat 4 4 :=
  (h⁻¹ + a • (g⁻¹ - h⁻¹))⁻¹

lemma pull_mix (a : ℝ) (g h : Mat 4 4) {A : Mat 4 4} (hA : A.det ≠ 0) :
    pull (mix a g h) A = mix a (pull g A) (pull h A) := by
  have e :
      pull (mix a g h) A =
      (A⁻¹ * ((h⁻¹ + a • (g⁻¹ - h⁻¹)) * Aᵀ⁻¹))⁻¹ := by
    have ha := isUnit_iff_ne_zero.mpr hA
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv A ha,
      nonsing_inv_nonsing_inv Aᵀ (by rwa [det_transpose])]
    rfl
  rw [e]
  simp only [pull,mix,Matrix.mul_inv_rev,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.smul_mul,Matrix.sub_mul]

lemma mix_inv {a : ℝ} {g h : Mat 4 4} (hd : (mix a g h).det ≠ 0) :
    (mix a g h)⁻¹ = a • g⁻¹ + (1-a) • h⁻¹ := by
  rw [mix,det_nonsing_inv,Ring.inverse_eq_inv,Ne,inv_eq_zero] at hd
  rw [mix,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),smul_sub,sub_smul,one_smul]
  abel

lemma mix_bil {a : ℝ} {g h : Mat 4 4} (hd : (mix a g h).det ≠ 0) (v : V 4) :
    bil (mix a g h)⁻¹ v v = a * bil g⁻¹ v v + (1-a) * bil h⁻¹ v v := by
  rw [mix_inv hd,bil,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_smul,dotProduct_smul]
  rfl

def hush (b : ℝ) (g : Rep) : Rep := fun x => mix (fade b x) (g x) (bg x)

section
variable [DoubleTheory] {g : Rep} (b : ℝ)

lemma modes (h : Modes g) : Modes (hush b g) where
  symm x := ((bg_symm x).inv.add (((h.symm x).inv.sub (bg_symm x).inv).smul _)).inv
  parity x := by
    rw [hush,pull_mix _ _ _ _,h.parity x,flip_bg]; swap
    · rw [time_eta,det_neg,eta_det]; simp
    rw [fade,flip_0]
    rfl
  south x hx := by
    rw [hush,h.south x hx,mix,sub_self,smul_zero,add_zero]
    exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_bg x))

lemma normal (h : Normal g) (hd : ∀ x, (hush b g x).det ≠ 0) :
    Normal (hush b g) := by
  intro x hx
  rw [hush,mix_bil (hd x),h x hx,unit_normal hx (det_bg x) (wall_radial hx)]
  ring

lemma silent (h : Silent (framed g)) (hn : Yard.Nice (hush b g)) :
    Silent (framed (hush b g)) := by
  intro j s y hy hl
  let p : ESU := (chime j s y,y)
  have hp : p ∈ ESU.stereo.source := by
    rw [ESU.mem_stereo]; intro he
    apply hy.2.ne
    rw [S3.chi,show S3.z y = -1 from eq_neg_of_add_eq_zero_right he,Real.arccos_neg_one]
  have e : framed (hush b g) p =
      mix (fade b (ESU.stereo p)) (framed g p) (framed bg p) := by
    rw [framed_eq hp,framed_eq hp,framed_eq hp,hush,pull_mix _ _ _ (det_diskFrame _)]
  have hd := det_sliced (hn.sliced_frame p)
  rw [e] at hd
  rw [tone,echo,e,mix_bil hd]
  change _ * tone _ _ _ _ + _ * tone _ _ _ _ = _
  rw [h j s y hy hl,Patch.silent_bg j s y hy hl,mul_zero,mul_zero,zero_add]

lemma even (h : EvenDisk g) (hd : ∀ x, (g x).det ≠ 0) (hn : Yard.Nice (hush b g)) :
    EvenDisk (hush b g) := by
  have hc : Cm ESU 2 (castFactor (fade b)) := by
    rw [show castFactor (fade b) = fun p => hood (b*p.1) by
      funext; rw [castFactor, Function.comp_apply,fade,foldDisk_time]]
    exact fun p => (ESU.cm_fst p).postcomp
      (((hood_CD.of_le (by decide)).comp (contDiff_const.mul contDiff_id)).contDiffAt)
  have hd' (x) := det_sliced (hn.sliced x)
  exact h.mix even_bg hc hn.halfDisk (fun x _ => hd x) (fun x _ => det_bg x)
    (fun x _ => hd' x) (fun x _ => mix_inv (hd' x))

omit [DoubleTheory] in
lemma core {x : V 4} (hx : |b * x 0| ≤ 0.5) (hd : (g x).det ≠ 0) :
    hush b g x = g x := by
  rw [hush,fade,hood_one hx,mix,one_smul,add_sub_cancel,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]

lemma off {x : V 4} (hx : 0.7 ≤ |b * x 0|) : hush b g x = bg x := by
  rw [hush,fade,hood_zero hx,mix,zero_smul,add_zero,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_bg x))]

end

section
open scoped Ultra.Auction

variable [Request] [Design]

/-- Fading speed. -/
def lead [Moment] : ℝ := M ^ (1.006:ℝ)

variable [Scene] [Sparse]

lemma fade_jet (j : Hy ℤ) (x : Hy (V 4)) :
    AllJetAt coin 1 (row (fade lead) j) x := by
  intro k
  obtain ⟨C,hC⟩ := bound_fade k
  have hl : Ev (|lead| ≤ 1) := by unfold lead; price []
  refine ⟨.of_forall (by
    intro
    exact (((cd_fade _).of_le (fin_le k)).comp (contDiff_const.add contDiff_id)).contDiffAt),
    Budget.Bound.trans (.of_le (.of_forall (jnorm_nonneg ..)) ?_) (.const C)⟩
  filter_upwards [hl] with i hi
  unfold row
  rw [jnorm_comp_add_left]
  exact hC _ hi _

lemma dim {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Hy (ℤ → V 4 → F)} {p : V 4} (h : Says p (fun _ => 0) f) :
    Says p (fun _ => 0) (fun j x => row (fade lead) j x • f j x) := by
  apply Says.zero
  intro j x hx
  have hplus := fade_jet (j+2) x
  have hf := h.zero_jet j hx
  refine ⟨(h.cd j hx).mono (fun hf => (((cd_fade _).comp
    (contDiff_const.add contDiff_id)).contDiffAt).smul hf),
    by simpa only [one_mul] using (fade_jet j x).smul hf,?_⟩
  intro r hr
  obtain ⟨C,hC⟩ := hood_bound 1
  have he : ‖row (fade lead) (j+2) x - row (fade lead) j x‖ ≲[coin] M :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (jump _ _ _ hC))).trans (by
      unfold lead
      simp only [Real.norm_eq_abs]
      aprice [show M ^ (1.006:ℝ) ≲[coin] M by price []])
  have hb := (h.echo j hx hr 0).val
  have e (a b : ℝ) (u v : F) :
      ‖a • u - b • v‖ ≤ ‖a‖*‖u-v‖+‖a-b‖*‖v‖ := by
    simpa only [← smul_sub, ← sub_smul,norm_smul] using
      norm_sub_le_norm_sub_add_norm_sub (a • u) (a • v) (b • v)
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (e ..))).trans ?_
  aprice [hb,he,hf.val,hplus.val,hr.2]

variable [DoubleTheory]

lemma hush_calm {g : Hy Rep} (h : Calm g) : Calm (hush lead g) := by
  apply Calm.make (h.modes.mono fun h => modes _ h)
  intro p
  have h₀ : Says p bg (row bg) :=
    (Says.standard cd_bg).as fun _ _ _ => .of_forall (bg_row ..)
  have hb := h₀.matInv (det_bg p)
  have hh := dim ((((h.read p).matInv (det_bg p)).sub hb).change
    (.of_forall fun _ => (sub_self _).symm))
  refine ((hb.add hh).matInv ?_).change (.of_forall ?_)
  · rw [add_zero,det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (det_bg _)
  · intro x
    dsimp only
    rw [add_zero,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_bg x))]

lemma hush_settled {g : Hy Rep} (h : Settled g) : Settled (hush lead g) := by
  have hc := hush_calm h.toCalm
  exact ⟨⟨hc,(h.normal.and hc.det).mono (fun h => normal _ h.1 h.2),
    (h.even.and (h.det.and hc.nice)).mono (fun h => even _ h.1 h.2.1 h.2.2)⟩,
    (h.silent.and hc.nice).mono fun h => silent _ h.1 h.2⟩

end

/-! ## Periodizing -/

section

variable [Request] [Design] [Moment]

def back (k : ℤ) : ℤ := -k * (2 * (⌈M ^ (-1.01 : ℝ)⌉₊ : ℤ))

lemma back_time (k : ℤ) : time (back k) = -(k * Yperiod) := by
  simp only [time,back,Yperiod,Yradius]
  push_cast; ring

def index (t : ℝ) := round (t/Yperiod)

def ticked (t : ℝ) := back (index t)

lemma close_tick (t : ℝ) : |time (ticked t) + t| ≤ Yperiod/2 := by
  have h := abs_sub_round (t/Yperiod)
  rw [div_sub' Yperiod_pos.ne', mul_comm Yperiod, abs_div, abs_of_pos Yperiod_pos,
    div_le_iff₀ Yperiod_pos,one_div,inv_mul_eq_div] at h
  rwa [ticked,back_time,index,add_comm,← sub_eq_add_neg]

def roll (g : Rep) : Rep :=
  fun x => g (tick (ticked (x 0)) + x)

lemma periodic (g : Rep) (x : V 4) : roll g (x + tx Yperiod 0) = roll g x := by
  rw [roll,roll,Pi.add_apply,tx_zero]
  congr 1
  simp only [ticked,index,add_div,div_self Yperiod_pos.ne',round_add_one,tick,back_time]
  rw [add_comm x,← add_assoc,← tx_add,zero_add]
  simp only [Int.cast_add,Int.cast_one,add_mul,one_mul,neg_add,add_assoc,
    neg_add_cancel,add_zero]

def Gap (g : Rep) : Prop :=
  ∀ x : V 4, Yperiod / 4 ≤ |x 0| → g x = bg x

lemma gap_dist {k l : ℤ} (hne : k ≠ l) (t : ℝ) :
    Yperiod ≤ |time (back k)+t| + |time (back l)+t| := by
  have hk : (1:ℝ) ≤ |(k:ℝ)-l| := by exact_mod_cast (show (1:ℤ) ≤ |k-l| from Int.add_one_le_of_lt (abs_pos.mpr (sub_ne_zero.mpr hne)))
  apply le_trans _ (abs_sub ..)
  rw [add_sub_add_right_eq_sub,back_time,back_time,← neg_sub',abs_neg,
    ← sub_mul,abs_mul,abs_of_pos Yperiod_pos]
  exact le_mul_of_one_le_left Yperiod_pos.le hk

lemma shift {g : Rep} (h : Gap g) {k : ℤ} {x : V 4}
    (hx : |time (back k) + x 0| ≤ 3/4 * Yperiod) :
    roll g x = g (tick (back k) + x) := by
  by_cases he : k = index (x 0)
  · subst k; rfl
  have hb : |time (back (index (x 0))) + x 0| ≤ Yperiod/2 := close_tick _
  rw [roll,ticked,h _,h (tick (back k) + x),bg_row,bg_row] <;>
    rw [time_row] <;> linarith only [hx,hb,Yperiod_pos,gap_dist he (x 0)]

lemma shift_germ {g : Rep} (h : Gap g) {k : ℤ} {x : V 4}
    (hx : |time (back k) + x 0| < 3/4 * Yperiod) :
    roll g =ᶠ[𝓝 x] fun y => g (tick (back k) + y) :=
  ((continuous_const.add (continuous_apply _)).abs.continuousAt.eventually
    (ge_mem_nhds hx)).mono fun _ => shift h

lemma roll_modes {g : Rep} (h : Modes g) : Modes (roll g) where
  symm _ := h.symm _
  parity x := by
    rw [roll,roll,flip_0,← flip_tick (ticked (x 0))]
    rw [← flip_add,h.parity,flip_tick]
  south x hx := by
    rw [roll,h.south _,bg_row]
    rwa [tick,z_add (sp_tx ..)]

lemma roll_normal {g : Rep} (h : Normal g) : Normal (roll g) := by
  intro x hx
  have hz : defZ (tick (ticked (x 0)) + x) = 0 := (z_add (sp_tx ..) _).trans hx
  have e := h _ hz
  rw [wall_dz hz,sp_row,← wall_dz hx] at e
  exact e

lemma roll_framed (g : Rep) (p : ESU) :
    framed (roll g) p = framed g (ESU.shift (time (ticked p.1)) p) := by
  rw [framed_shift,framed,framed,roll]
  have e : ESU.stereo p 0 = p.1 := by rw [ESU.stereo_apply]; rfl
  rw [e,add_comm _ (ESU.stereo p)]
  rfl

lemma roll_silent {g : Rep} (h : Silent (framed g)) : Silent (framed (roll g)) := by
  intro j s y hy hl
  rw [tone,roll_framed]
  let q := ticked (chime j s y)
  have e : ESU.shift (time q) (chime j s y,y) = (chime (q+j) s y,y) := by
    refine Prod.ext ?_ rfl
    change chime j s y + time q = chime (q+j) s y
    rw [add_comm,chime,chime,time_add,add_assoc]
  change echo (framed g (ESU.shift (time q) _)) _ = _
  rw [e]
  exact h _ _ _ hy hl

lemma gap_mid (t : ℝ) : |time (back (index t)) + t| < 3/4 * Yperiod :=
  (close_tick t).trans_lt (by linarith only [Yperiod_pos])

lemma roll_even {g : Rep} (h : Gap g) (he : EvenDisk g) (hn : Yard.Nice (roll g)) :
    EvenDisk (roll g) := by
  refine EvenDisk.of_cm hn.halfDisk fun p => ?_
  let k := index p.1
  apply ((he.cm _).comp p (ESU.cd_shift (time (back k)) p)).congr_of_eventuallyEq
  have hs : |time (back k) + foldDisk p 0| < 3/4 * Yperiod :=
    (foldDisk_time p).symm ▸ gap_mid p.1
  filter_upwards [continuous_foldDisk.continuousAt.eventually (shift_germ h hs)]
    with x hx
  rw [Function.comp_apply,doubled_shift,doubled_fold,doubled_fold,hx]
  rw [add_comm _ (foldDisk x)]
  rfl

end

variable [Request] [Design] [Scene] [Sparse]

omit [Sparse] in
lemma period_lower : Ev (M ^ (-1.01:ℝ) ≤ Yperiod) := by
  apply Filter.Eventually.of_forall
  intro
  exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by linarith only [Real.pi_gt_three]))

lemma period_big : Ev (4*|time 2| < Yperiod) := by price [period_lower]

lemma roll_calm {g : Hy Rep} (h : Calm g) (hp : Ev (Gap g)) : Calm (roll g) := by
  refine Calm.make (h.modes.mono roll_modes) fun p => Says.intro cd_bg.contDiffAt ?_
  intro j x hx
  let k : Hy ℤ := index ((tick j + x) 0)
  have e : Ev (row (roll g) j =ᶠ[𝓝 x] row g (back k+j)) := hp.mono fun hh =>
    ((continuousAt_const.add continuousAt_id).eventually
      (shift_germ hh (gap_mid _))).mono (by
        intro y hy
        rw [row,row,tick_add,add_assoc]
        exact hy)
  have hf := h.read p
  refine ⟨((hf.cd _ hx).and e).mono (fun hh => hh.1.congr_of_eventuallyEq hh.2),
    (hf.jet (back k+j) hx).congr (e.mono fun he => he.sub .rfl),?_⟩
  intro r hr
  refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans
    (hf.echo (back k+j) hx hr 0).val
  filter_upwards [e,hp,period_big] with i he hh hb
  have hb₁ : |time (back k) + (time j + x 0)| ≤ Yperiod/2 := by
    rw [← time_row]
    exact close_tick _
  have ha : |time (back k) + (tick (j+2) + x) 0| ≤ 3/4 * Yperiod := by
    rw [time_row,time_add,add_right_comm (time j),← add_assoc]
    exact (abs_add_le ..).trans (by linarith only [hb,hb₁])
  rw [he.self_of_nhds,row,shift hh ha,add_assoc (back k)]
  rw [← add_assoc,← tick_add]
  exact le_rfl

variable [DoubleTheory]

lemma roll_settled {g : Hy Rep} (h : Settled g) (hp : Ev (Gap g)) :
    Settled (roll g) := by
  have hc := roll_calm h.toCalm hp
  exact ⟨⟨hc,h.normal.mono roll_normal,
    (hp.and (h.even.and hc.nice)).mono fun h => roll_even h.1 h.2.1 h.2.2⟩,
    h.silent.mono roll_silent⟩

/-- Fade and periodize the long metric. -/
def circle [UIdx] (g : Rep) : Rep := roll (hush lead g)

lemma gap (g : Hy Rep) : Ev (Gap (hush lead g)) := by
  have he : Ev (0.7 ≤ |lead| * (Yperiod/4)) := by unfold lead; price [period_lower]
  filter_upwards [he] with i he x hx
  exact off _ (by rw [abs_mul]; exact he.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))

lemma settled {g : Hy Rep} (h : Settled g) : Settled (circle g) :=
  roll_settled (hush_settled h) (gap g)

lemma agrees {g : Hy Rep} (h : Settled g) :
    Ev (∀ x : V 4, |x 0| ≤ Yard.span + 1 → circle g x = g x) := by
  have hs : Ev (Yard.span + 1 ≤ 3/4 * Yperiod) := by
    unfold Yard.span
    price [period_lower]
  have hc : Ev (|lead| * (Yard.span + 1) ≤ 0.5) := by unfold Yard.span lead; price []
  filter_upwards [hs,hc,h.det,gap g] with i hs hc hd hg x hx
  have hb : time (back 0) = 0 := by simp [back_time]
  rw [circle,shift (k := 0) hg (by rw [hb,zero_add]; exact hx.trans hs),
    show tick (back 0) = 0 by simp [tick,hb],zero_add]
  apply core _ _ (hd x)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans hc

end Ringing

/-! ### Agreement of flows -/

structure Same (G H : Ray.Metric) (T : ℝ) : Prop where
  good₁ : Good G
  good₂ : Good H
  eq {t : ℝ} (ht : |t| ≤ T) (q : S3) : G (t,q) = H (t,q)

lemma same_doubled {g h : Rep} {T : ℝ} (hg : Good (doubled g)) (hh : Good (doubled h))
    (he : ∀ x : V 4, |x 0| ≤ T → g x = h x) : Same (doubled g) (doubled h) T :=
  ⟨hg,hh,fun ht _ => by rw [doubled_fold,doubled_fold,he _ (by rw [foldDisk_time]; exact ht)]⟩

namespace Same

variable [FlowTheory] {G H : Ray.Metric} {T : ℝ} (e : Same G H T)
include e

lemma flow_eq (s : Sense) {a b : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) {p : Point} (hp : p.2 ≠ 0) :
    flow G s a b p = flow H s a b p := by
  apply e.good₁.flow_congr e.good₂ _ _ _ hp
  intro t ht
  apply e.eq
  rw [abs_le]
  exact (ordConnected_Icc.uIcc_subset (abs_le.mp ha) (abs_le.mp hb)) ht

lemma mark_eq {j k : ℤ} (hj : |time j| ≤ T) (hk : |time k| ≤ T) {p : V 3} (hp : p ≠ 0) :
    mark G j k p = mark H j k p :=
  congrArg Prod.snd (e.flow_eq .pos hj hk (p := (1,p)) hp)

lemma returns {t : ℝ} (ht : t + 1 ≤ T) (hr : Returns H t) : Returns G t := by
  have hb : t ≤ T := by linarith only [ht]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun hj q hq => (e.eq (hj.trans hb) _).trans (hr.vertex hj q hq)
  · intro j hj q hq r hr' n
    have hj' : |time j + r| ≤ T := (abs_add_le ..).trans
      ((add_le_add hj (hr'.trans (by norm_num))).trans ht)
    rw [e.flow_eq .pos (hj.trans hb) hj' (p := (q,n.1)) (sph.incl_ne_zero n)]
    exact hr.gauss hj q hq _ hr' n
  · intro j k hj hk q hq p hp
    rw [e.flow_eq .pos (hj.trans hb) (hk.trans hb) hp,e.mark_eq (hj.trans hb) (hk.trans hb) hp]
    exact hr.ray hj hk q hq p hp
  · exact fun hj hk _ hp => (hr.smooth hj hk _ hp).congr_of_eventuallyEq
      ((eventually_ne_nhds hp).mono fun _ => e.mark_eq (hj.trans hb) (hk.trans hb))
  · intro i j k hi hj hk p hp
    rw [e.mark_eq (hj.trans hb) (hk.trans hb) _,e.mark_eq (hi.trans hb) (hj.trans hb) hp,
      e.mark_eq (hi.trans hb) (hk.trans hb) hp]
    · exact hr.cocycle hi hj hk _ hp
    · exact e.good₁.flow_ne _ _ _ hp

end Same

open Ringing

lemma Bright.circle_returns [Request] [Design] [Scene] [Sparse]
    [Wave.Puffer] [DoubleTheory] [CutTheory] [FlowTheory] [GaugeTheory] [CrossTheory]
    {g g' : Hy Rep} {φ ψ : Hy Tran} (h : Bright g g' φ ψ) :
    Ev (Returns (doubled (circle g)) Yard.span) := by
  filter_upwards [agrees h.toSettled,(settled h.toSettled).ray.good,h.ray.good,h.returns]
    with i he hg hh hr
  exact (same_doubled hg hh he).returns le_rfl (hr _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Seam
