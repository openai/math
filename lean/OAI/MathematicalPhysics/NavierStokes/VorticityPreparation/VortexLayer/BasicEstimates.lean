module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Price
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartTheory
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Geometry
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.IncompressibleFlow.Vorticity.Algebra
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Basic estimates for the schedule and the environment

* Strips and geometry of the scheduled reference chart.
* Admissibility `Run.OK` for single runs; `Line.RunsOK` also treats variation.
* Environment estimates for physical space: `GoodSeq.runs`.
* Bounds used in graph variables on the incident field and the defects:
  `Run.Forcing`, `Line.OK.force_pair`.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open Set
open scoped FastVector Topology ContDiff
open Analysis.AsymptoticField

/-! ## Strips -/

namespace Param

variable (p : Param) {a b : ℝ} {x : R3}

lemma sqrtκ_pos : 0 < Real.sqrt p.κ := Real.sqrt_pos.mpr p.κ_pos

lemma one_le_sqrtκ : 1 ≤ Real.sqrt p.κ := Real.one_le_sqrt.mpr (le_trans (by norm_num) p.two_κ)

lemma strip_mono (h : a ≤ b) : p.strip a ⊆ p.strip b :=
  fun _ hx => le_trans hx (mul_le_mul_of_nonneg_right h p.sqrtκ_pos.le)

lemma isClosed_strip (a : ℝ) : IsClosed (p.strip a) :=
  isClosed_le hor.continuous.norm continuous_const

lemma strip_mem_nhds (h : a < b) (hx : x ∈ p.strip a) : p.strip b ∈ 𝓝 x :=
  hor.continuous.norm.continuousAt
    (ge_mem_nhds (lt_of_le_of_lt hx (mul_lt_mul_of_pos_right h p.sqrtκ_pos)))

lemma strip_add {y : R3} (hx : x ∈ p.strip a) (hy : y ∈ p.strip b) :
    x + y ∈ p.strip (a + b) := by
  rw [strip, mem_ofPred, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

@[simp]
lemma strip_add_smul_ez (z : ℝ) : x + z • ez ∈ p.strip a ↔ x ∈ p.strip a := by
  simp [strip]

/-- Transverse cutoff, transitioning between strips. -/
def cut (a b : ℝ) (x : R3) : ℝ :=
  cutBall 0 (a * Real.sqrt p.κ) (b * Real.sqrt p.κ) (hor x)

lemma cut_nonneg (a b : ℝ) (x : R3) : 0 ≤ p.cut a b x := cutBall_nonneg

lemma cut_one (hb : a < b) (hx : x ∈ p.strip a) : p.cut a b x = 1 :=
  cutBall_one (mul_lt_mul_of_pos_right hb p.sqrtκ_pos)
    (by rw [dist_zero_right]; exact hx)

lemma cut_zero (ha : 0 ≤ a) (hb : a < b) (hx : x ∉ p.strip b) : p.cut a b x = 0 :=
  cutBall_zero (mul_nonneg ha p.sqrtκ_pos.le)
    (mul_lt_mul_of_pos_right hb p.sqrtκ_pos)
    (by rw [dist_zero_right]; exact le_of_not_ge hx)

@[simp] lemma cut_add_smul_ez (z : ℝ) : p.cut a b (x + z • ez) = p.cut a b x := by
  simp [cut]

lemma cut_descends (a b : ℝ) (c : Chart) : c.Descends (p.cut a b) := by
  rintro x _ _ _ ⟨k, rfl⟩
  exact p.cut_add_smul_ez _

lemma contDiff_cut (a b : ℝ) : ContDiff ℝ ∞ (p.cut a b) :=
  contDiff_cutBall.comp hor.contDiff

lemma jet_cut (ha : 0 ≤ a) (hb : a < b) (k : ℕ) (x : R3) :
    JetBoundAt k 2 ((b - a) * Real.sqrt p.κ / 8192) (p.cut a b) x 36 := by
  apply (jetAt_cutBall (mul_nonneg ha p.sqrtκ_pos.le)
    (mul_lt_mul_of_pos_right hb p.sqrtκ_pos)).precomp
  rw [← sub_mul]
  exact mul_le_of_le_one_left
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) p.sqrtκ_pos.le) (by norm_num))
    norm_hor_le_one

end Param

namespace Schedule.OK

variable {s : Schedule} {p : Param} {K prec : ℝ} (hs : s.OK p K prec)

include hs

lemma L_pos : 0 < s.L := by
  have := (le_div_iff₀ (show (0:ℝ) < 10 by norm_num)).mp (hs.r_one.trans hs.room)
  exact lt_of_lt_of_le (by norm_num) this

lemma fits : ChartFits s.c (Icc 0 1) s.L where
  toIsChart := hs.chart.toIsChart
  pos := hs.L_pos
  small t ht x hx := (hs.image t ht x hx).trans ((sub_le_self _ zero_le_one).trans hs.room)

lemma strip_subset_dom {a : ℝ} (ha : a < 100) : p.strip a ⊆ s.c.dom := by
  rw [hs.dom]
  exact fun _ hx => lt_of_le_of_lt hx (mul_lt_mul_of_pos_right ha p.sqrtκ_pos)

lemma interior {a : ℝ} (ha : a < 100) : s.c.Interior (p.strip a) where
  closed := p.isClosed_strip _
  periodic _ := propext (p.strip_add_smul_ez _)
  subset := hs.strip_subset_dom ha

/-- First variation of the moving label. -/
lemma DF {t : ℝ} (ht : t ∈ Icc 0 1) {x : R3} (hx : x ∈ s.c.dom) :
    HasDerivWithinAt (fun u => fderiv ℝ (s.c.F u) x)
      ((fderiv ℝ (s.H t) (s.c.F t x)).comp (fderiv ℝ (s.c.F t) x)) (Icc 0 1) t :=
  hs.chart.dt_fderiv (convex_Icc _ _) (hs.H_reg.toSpatialContDiffOn.of_le (by simp)) hs.motion ht hx

lemma jet_cut_ax {a b : ℝ} (ha : 0 ≤ a) (hb : a + 1 ≤ b)
    {t : ℝ} (ht : t ∈ Icc 0 1) (k : ℕ) (x : R3) :
    JetBoundAt k 2 ((p.R t)⁻¹ / 8192) (fun z => p.cut a b (x + s.c.ax t z)) 0 36 := by
  have hba : 1 ≤ b - a := (le_sub_iff_add_le').mpr hb
  refine (p.jet_cut ha (sub_pos.mp (zero_lt_one.trans_le hba)) k _).pull _ ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right (le_trans ?_ (one_le_mul_of_one_le_of_one_le hba
    p.one_le_sqrtκ)) (by norm_num)
  rw [← div_eq_mul_inv, div_le_one (p.R_pos t), ← hs.depth]
  exact hs.chart.norm_ax ht

end Schedule.OK

/-! ## Readout in a strip -/

lemma Schedule.OK.vertical {s : Schedule} {p : Param} {K prec : ℝ}
    (hs : s.OK p K prec) : Vertical s.c (p.strip 4) where
  sub := hs.strip_subset_dom (by norm_num)
  shift x hx a := (p.strip_add_smul_ez a).mpr hx
  meas := (p.isClosed_strip _).measurableSet

lemma Run.Graphed.readout {r : Run} {f : Fluid} {h : ℕ}
    (hg : r.Graphed f h) {K prec : ℝ} (hs : r.s.OK r.p K prec) {t : ℝ} (ht : t ∈ r.p.I f) :
    Readout (r.frame .visc) t (r.p.strip 4) (r.m f t) (r.ω f t)
      (r.θ f t) (r.g f t) := by
  refine Vertical.readout _ _ _ hs.chart.toIsChart (r.p.I_subset f ht) hs.vertical
    ?_ (hg.graphing t ht) rfl (fun _ _ => rfl)
  exact fun _ hx => mem_interior_iff_mem_nhds.mpr (r.p.strip_mem_nhds (by norm_num) hx)

/-! ## Admissibility -/

/-- Conditions for a single run, one fluid. Only through a fixed number of derivatives.
`K` may be a soft cost. -/
structure Run.OK (r : Run) (f : Fluid) (h : ℕ) (K : ℝ) : Prop where
  one : 1 ≤ K
  schedule : r.s.Good r.p
  init : GoodInit r.p r.s f h K (r.init f)
  ambient_reg : CxRPer (din h) r.s.L (r.ambient f) (r.p.I f)
  ambient_div : ∀ t ∈ r.p.I f, coordDivergence (r.ambient f t) = 0
  ambient_high : ∀ t ∈ r.p.I f, JetBoundOn (din h) 1 1 (r.ambient f t) univ (r.p.eps 1)⁻¹
  pert : ∀ t ∈ r.p.I f,
    JetBoundOn 5 1 1 (r.ambient f t - r.s.H t) univ (K * r.p.R t ^ (-1.3 : ℝ))
  source_reg : CxRPer (din h) r.s.L (r.source f) (r.p.I f)
  source_tiny : ∀ t ∈ r.p.I f, JetBoundOn (din h) 1 1 (r.source f t) univ (r.p.eps 30)

namespace Line

variable (l : Line)

def dsource : Fluid → Field
  | .visc => l.denv.src
  | .euler => 0

def dambient : Fluid → Field
  | .visc => l.denv.w + l.denv.defV
  | .euler => l.denv.w

lemma atPar_ambient (a : ℝ) (f : Fluid) :
    (l.atPar a).ambient f = l.ambient f + a • l.dambient f := by
  cases f
  · simp [Run.ambient, Run.defect, atPar, Env.addDirection, dambient, add_assoc]
  · simp only [Run.ambient, Run.defect, atPar, Env.addDirection, dambient, smul_add]
    abel

lemma atPar_source (a : ℝ) (f : Fluid) :
    (l.atPar a).source f = l.source f + a • l.dsource f := by
  cases f
  · simp [Run.source, dsource]
  · rfl

/-- Conditions for an affine family for chamber estimates. -/
structure RunsOK (h : ℕ) (K : ℝ) : Prop where
  run : ∀ a ∈ Icc (-1) 1, ∀ f, (l.atPar a).OK f h K
  dinit : ∀ f, GoodInit l.p l.s f h K (l.dinit f)
  dambient_reg : ∀ f, CxRPer (din h) l.s.L (l.dambient f) (l.p.I f)
  dambient : ∀ f, ∀ t ∈ l.p.I f,
    JetBoundOn 5 1 1 (l.dambient f t) univ (K * l.p.R t ^ (-1.3 : ℝ))
  dsource_reg : ∀ f, CxRPer (din h) l.s.L (l.dsource f) (l.p.I f)
  dsource : ∀ f, ∀ t ∈ l.p.I f, JetBoundOn (din h) 1 1 (l.dsource f t) univ (l.p.eps 30)

end Line

/-! ## Environment estimates -/

namespace Ambient

variable {p : Param} {s : Schedule} {e : Env} {h : ℕ} {σ : ℝ}

private structure Sol (s : Schedule) (h : ℕ) (w : Field) : Prop where
  reg : CxRPer (din h) s.L w (Icc 0 1)
  div : ∀ t ∈ Icc 0 1, coordDivergence (w t) = 0

variable {v w : Field}

private lemma Sol.zero : Sol s h 0 :=
  ⟨.zero, fun _ _ => coordDivergence_op.zero⟩

private lemma Sol.diff (hv : Sol s h v) {t : ℝ} (ht : t ∈ Icc 0 1) :
    Differentiable ℝ (v t) :=
  (hv.reg.slice t ht).smooth.differentiable (by
    norm_cast; unfold din; omega)

private lemma Sol.add (hv : Sol s h v) (hw : Sol s h w) (hL : 0 < s.L) :
    Sol s h (v + w) := by
  refine ⟨hv.reg.add hw.reg hL, fun t ht => ?_⟩
  rw [Pi.add_apply]
  funext x
  rw [coordDivergence_op.add_pi (hv.diff ht x) (hw.diff ht x), hv.div t ht, hw.div t ht]
  simp

private lemma Sol.smul (a : ℝ) (hv : Sol s h v) (hL : 0 < s.L) :
    Sol s h (a • v) := by
  refine ⟨hv.reg.smul_time (.const a) hL, fun t ht => ?_⟩
  rw [Pi.smul_apply, coordDivergence_op.const_smul_pi, hv.div t ht, smul_zero]

/-- Bounds after forming an affine line: budgets may double. -/
private structure Valid (p : Param) (s : Schedule) (h : ℕ) (σ : ℝ) (e : Env) : Prop where
  sol : Sol s h e.w
  w_global : ∀ t ∈ Icc 0 1,
    JetBoundOn 5 1 1 (e.w t) univ (2 * (p.P * p.R t ^ (-1.3 : ℝ)))
  w_crude : ∀ t ∈ Icc 0 1,
    JetBoundOn (din h) 1 1 (e.w t) univ (2 * ((p.eps 1)⁻¹ / 4))
  w_local : ∀ t ∈ Icc 0 1, ∀ j,
    JetBoundOn j σ p.P⁻¹ (e.w t) s.workspace (2 * (p.P * p.R t ^ (-1.3 : ℝ)))
  defect : Sol s h e.defV
  def_tiny : ∀ t ∈ Icc 0 1, JetBoundOn (din h) 1 1 (e.defV t) univ (2 * p.eps 40)
  reg : CxRPer (din h) s.L e.src (Icc 0 1)
  src_tiny : ∀ t ∈ Icc 0 1, JetBoundOn (din h) 1 1 (e.src t) univ (2 * p.eps 40)

variable {a : ℝ}

private lemma jet_affine {f g : R3 → R3} {j : ℕ} {r A : ℝ} {s : Set R3}
    (ha : a ∈ Icc (-1) 1) (hf : JetBoundOn j σ r f s A) (hg : JetBoundOn j σ r g s A) (hA : 0 ≤ A) :
    JetBoundOn j σ r (f + a • g) s (2 * A) :=
  (hf.add (hg.const_smul a)).weaken (by
    rw [two_mul]
    gcongr
    exact mul_le_of_le_one_left hA (by rw [Real.norm_eq_abs]; exact abs_le.mpr ha))

private lemma affine {d : Env} (hL : 0 < s.L) (he : e.Good p s h σ RightReg)
    (hd : d.Good p s h σ RightReg) (ha : a ∈ Icc (-1) 1) :
    Valid p s h σ (e.addDirection a d) where
  sol := Sol.add ⟨he.w_reg, he.w_div⟩ (Sol.smul a ⟨hd.w_reg, hd.w_div⟩ hL) hL
  w_global t ht := jet_affine ha (he.w_global t ht) (hd.w_global t ht) (by positivity)
  w_crude t ht := jet_affine ha (he.w_crude t ht) (hd.w_crude t ht) (by positivity)
  w_local t ht j := jet_affine ha (he.w_local t ht j) (hd.w_local t ht j) (by positivity)
  defect := Sol.add ⟨he.defV_reg, he.defV_div⟩ (Sol.smul a ⟨hd.defV_reg, hd.defV_div⟩ hL) hL
  def_tiny t ht := jet_affine ha (he.defV_tiny t ht) (hd.defV_tiny t ht) (by positivity)
  reg := he.src_reg.add (hd.src_reg.smul_time (.const a) hL) hL
  src_tiny t ht := jet_affine ha (he.src_tiny t ht) (hd.src_tiny t ht) (by positivity)

variable {r : Run}

private lemma Valid.def_sol (he : Valid r.p r.s h σ r.env) (f : Fluid) :
    Sol r.s h (r.defect f) := by
  cases f
  · exact Sol.zero
  · exact he.defect

private lemma Valid.def_jet (he : Valid r.p r.s h σ r.env) (f : Fluid) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    JetBoundOn (din h) 1 1 (r.defect f t) univ (2 * r.p.eps 40) := by
  cases f
  · exact (JetBoundOn.const 0).weaken (by rw [norm_zero]; positivity)
  · exact he.def_tiny t ht

private lemma Valid.src_reg (he : Valid r.p r.s h σ r.env) (f : Fluid) :
    CxRPer (din h) r.s.L (r.source f) (r.p.I f) := by
  cases f
  · exact CxRPer.zero
  · exact he.reg.mono (r.p.I_subset _)

private lemma Valid.src_jet (he : Valid r.p r.s h σ r.env) (f : Fluid) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    JetBoundOn (din h) 1 1 (r.source f t) univ (2 * r.p.eps 40) := by
  cases f
  · exact (JetBoundOn.const 0).weaken (by rw [norm_zero]; positivity)
  · exact he.src_tiny t ht

variable {M : ℝ}

/-- Fixed order conversion; used in high derivatives. -/
private lemma high {v : R3 → R3} {A : ℝ} [Rich p M] (hd : (din h : ℝ)+1 ≤ p.G)
    (hv : JetBoundOn (din h) 2 p.geom⁻¹ v univ A) :
    JetBoundOn (din h) 1 1 v univ (p.P ^ din h * A) :=
  ((hv.lower 1).scale (show 1 ≤ p.P by pay [])).shrink (by
    pay [hd, show 0 < (din h : ℝ)+1 by positivity])

section
variable [Rich r.p M]

private lemma Valid.ok (he : Valid r.p r.s h σ r.env) (hs : r.s.Good r.p)
    (hd : (din h : ℝ)+1 ≤ r.p.G)
    (hcost : r.p.P ^ din h ≤ M)
    (f : Fluid) (hi : GoodInit r.p r.s f h M (r.init f)) :
    r.OK f h M := by
  have hL := hs.L_pos
  have hh : Sol r.s h r.s.h :=
    ⟨(hs.h_reg.cxRPer hL isCompact_Icc).of_le (WithTop.coe_le_coe.mpr le_top), hs.h_div⟩
  have hv : Sol r.s h (r.ambient f) := (hh.add he.sol hL).add (he.def_sol f) hL
  refine ⟨by pay [r.p.cash], hs, hi, hv.reg.mono (r.p.I_subset _),
    fun t ht => hv.div t (r.p.I_subset _ ht),
    fun t ht => ?_, fun t ht => ?_, he.src_reg f, fun t ht => ?_⟩
  · have ht' := r.p.I_subset _ ht
    have j := (hs.error t ht' (din h)).add (hs.H_jet t ht' (din h))
    simp only [Pi.sub_apply, sub_add_cancel] at j
    refine (((high hd j).add (he.w_crude t ht')).add (he.def_jet f ht')).weaken ?_
    rw [add_right_comm]
    pay [hcost, pow_nonneg r.p.P_pos.le (din h)]
  · have ht' := r.p.I_subset _ ht
    have low : 5 ≤ din h := by unfold din; omega
    rw [Run.ambient, Pi.add_apply, Pi.add_apply, add_sub_right_comm,
      add_sub_right_comm _ (r.env.w t)]
    exact ((((high hd (hs.error t ht' _)).order low).add (he.w_global t ht')).add
      ((he.def_jet f ht').order low)).weaken (by pay [hcost, r.p.rangeI ht])
  · exact (he.src_jet f (r.p.I_subset _ ht)).weaken (by pay [])

end

variable {K : ℝ} {f : Fluid}

private lemma affine_support {f g : R3 → R3} {S : Set R3}
    (hf : Function.support f ⊆ S) (hg : Function.support g ⊆ S) :
    Function.support (f + a • g) ⊆ S :=
  (Function.support_add ..).trans (union_subset hf
    ((Function.support_smul_subset_right (fun _ => a) g).trans hg))

private lemma init {u v : R3 → R3} (hK : 1 ≤ K) (hM : 2*K ≤ M)
    (hu : GoodInit p s f h K u) (hv : GoodInit p s f h K v) (ha : a ∈ Icc (-1) 1) :
    GoodInit p s f h M (u + a • v) := by
  have hc : curl (u + a • v) = curl u + a • curl v := by
    funext x
    have nz : ((h+83 : ℕ) : ℕ∞ω) ≠ 0 := by norm_cast
    have du := (hu.crude x (mem_univ _)).smooth.differentiableAt nz
    have dv := (hv.crude x (mem_univ _)).smooth.differentiableAt nz
    rw [curl_op.add_pi du (dv.const_smul a), curl_op.const_smul_pi]
    rfl
  have bd {x y : R3} {B : ℝ} (hx : ‖x‖ ≤ K/B) (hy : ‖y‖ ≤ K/B) (hB : 0 < B) :
      ‖x + a • y‖ ≤ M/B := by
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    pay [hx, hy, hB, hK, hM, show ‖a‖ ≤ 1 from abs_le.mpr ha]
  exact {
    per := hu.per.add (hv.per.comp (a • ·))
    support := affine_support hu.support hv.support
    curl_support := hc.symm ▸ affine_support hu.curl_support hv.curl_support
    small := fun x => bd (hu.small x) (hv.small x) (by positivity)
    curl_small := hc.symm ▸ fun x => bd (hu.curl_small x) (hv.curl_small x) (by positivity)
    crude := (jet_affine ha hu.crude hv.crude (by positivity)).weaken (by pay [hK, hM])
  }

variable {l : Line}

private lemma runs [Rich l.p M] (hl : l.OK h σ K)
    (hd : (din h : ℝ)+1 ≤ l.p.G) (hcost : l.p.P ^ din h ≤ M) (hK : 2*K ≤ M) :
    l.RunsOK h M := by
  have hL := hl.schedule.L_pos
  have hd' := hl.denv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha f
    let : Rich (l.atPar a).p M := ‹Rich l.p M›
    exact Valid.ok (r := l.atPar a) (affine hL hl.env hd' ha) hl.schedule hd hcost f
      (init hl.one hK (hl.init f) (hl.dinit f) ha)
  · intro f
    simpa using init hl.one hK (hl.dinit f) (hl.dinit f) (a := 0) (by simp)
  · intro f
    cases f
    · exact hd'.w_reg.mono (l.p.I_subset _)
    · exact (hd'.w_reg.add hd'.defV_reg hL).mono (l.p.I_subset _)
  · intro f t ht
    have h1 := hd'.w_global t (l.p.I_subset _ ht)
    cases f
    · exact h1.weaken (by pay [l.p.rangeI ht])
    · have low : 5 ≤ din h := by unfold din; omega
      exact (h1.add ((hd'.defV_tiny t (l.p.I_subset _ ht)).order low)).weaken
        (by pay [l.p.rangeI ht])
  · intro f
    cases f
    · exact CxRPer.zero
    · exact hd'.src_reg.mono (l.p.I_subset _)
  · intro f t ht
    cases f
    · exact (JetBoundOn.const 0).weaken (by rw [norm_zero]; positivity)
    · exact (hd'.src_tiny t (l.p.I_subset _ ht)).weaken (by pay [])

end Ambient

open Ambient

theorem GoodSeq.runs [Scale] {l : RepresentativeSequence Line} {h : ℕ} {σ : ℝ} (hg : GoodSeq l h σ) :
    ∃ K : RepresentativeSequence ℝ, K ≼ 1 ∧ Ev i, Rich (l i).p (K i) ∧ (l i).RunsOK h (K i) := by
  obtain ⟨K, hK, hk⟩ := hg.ok
  have he := SoftCost.pow hg.scales.P (din h)
  obtain ⟨M, hM, hm⟩ := hg.scales.wallet (hK.add he)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hk, hg.scales.huge_G ((din h : ℝ)+1), hm] with i hl hd hb
  obtain ⟨hr, hb⟩ := hb
  replace hb := (le_abs_self _).trans hb
  rw [Pi.add_apply] at hb
  refine ⟨hr, ?_⟩
  apply Ambient.runs hl hd <;>
    pay [hl.one, hb, (l i).p.cash, show 0 < (l i).p.P ^ din h by positivity]

/-! ## For the graph analysis -/

/-- Smooth part of the external incident field, with local all-order bounds,
and the defect bounds needed in graph variables. -/
structure Run.Forcing (r : Run) (h : ℕ) (σ : ℝ) : Prop where
  inc_reg : CxRPer (din h) r.s.L r.inc (Icc 0 1)
  inc_jet : ∀ t ∈ Icc 0 1, ∀ j,
    JetBoundOn j σ r.p.P⁻¹ (r.inc t) r.s.workspace (4 * r.p.P * r.p.R t ^ (-1.3 : ℝ))
  defect : ∀ f, ∀ t ∈ Icc 0 1, JetBoundOn (din h) 1 1 (r.defect f t) univ (2 * r.p.eps 40)
  src : ∀ f, ∀ t ∈ Icc 0 1, JetBoundOn (din h) 1 1 (r.source f t) univ (2 * r.p.eps 40)

private lemma force {r : Run} {h : ℕ} {σ M : ℝ} [Rich r.p M]
    (hs : r.s.Good r.p) (he : Valid r.p r.s h σ r.env) (hσ : 2 ≤ σ) :
    r.Forcing h σ where
  defect f _ := he.def_jet f
  src f _ := he.src_jet f
  inc_reg :=
    (((hs.h_reg.sub hs.H_reg).cxRPer hs.L_pos isCompact_Icc).of_le
      (WithTop.coe_le_coe.mpr le_top)).add he.sol.reg hs.L_pos
  inc_jet t ht j x hx :=
    ((((hs.error t ht j).mono le_rfl hσ (by pay [])) x (mem_univ x)).add
      (he.w_local t ht j x hx)).weaken (by pay [r.p.range ht])

lemma Line.OK.force_pair {l : Line} {h : ℕ} {σ K M : ℝ} [Rich l.p M]
    (hl : l.OK h σ K) (hσ : 2 ≤ σ) (i : Bool) : (l.pair i).Forcing h σ := by
  let : Rich (l.pair i).p M := ‹Rich l.p M›
  apply force (r := l.pair i) hl.schedule _ hσ
  apply affine hl.schedule.L_pos hl.env hl.denv
  exact l.p.step_mem i

lemma Line.inc_pair (l : Line) (t : ℝ) :
    l.p.factor • ((l.pair true).inc t - (l.pair false).inc t) = l.denv.w t := by
  simp [pair, Run.inc, atPar, Env.addDirection, Param.step, Param.factor, (l.p.eps_pos _).ne']

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
