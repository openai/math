module

public import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegArc
public import OAI.MathematicalPhysics.NewtonianGravity.FlowDefs
public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Extra
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Flow
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# One chart step in extended phase space

Internal file for the regularized flow theory. We lift chart motion to
extended phase space (including the energy and physical time), giving
a Hamiltonian flow that also tracks the clock. A "step" consists of
reading a point in some chart, flowing in that chart and writing back the
result.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

open Set Filter Symp
open scoped RealInnerProductSpace Topology

variable {ι Z : Type} {d : ℕ}

open scoped FastNormed

namespace RegSys

abbrev ExtPt (ι Z : Type) := RegPoint ι Z × ℝ × ℝ

variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Fintype ι]
variable {R : RegSys ι d Z} {Ω : Bil Z} {c : Option ι}
variable {x y : ExtPt ι Z} {z : Z × ℝ × ℝ} {σ : ℝ}
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {F : A → RegSys ι d Z} {s : Set A} {a : A}

def Shell (R : RegSys ι d Z) (x : ExtPt ι Z) : Prop := R.Good x.2.1 x.1

def ExtPass (R : RegSys ι d Z) (x y : ExtPt ι Z) : Prop :=
  y.2.1 = x.2.1 ∧ R.Pass x.2.1 x.1 y.1 (y.2.2 - x.2.2)

def extRead (c : Option ι) (x : ExtPt ι Z) : Z × ℝ × ℝ :=
  (x.1.read c, x.2)

def extWrite (R : RegSys ι d Z) (c : Option ι) (z : Z × ℝ × ℝ) : ExtPt ι Z :=
  (R.write c z.1, z.2)

theorem ExtPass.shell_right (hp : R.ExtPass x y) : R.Shell y := by
  rw [Shell, hp.1]
  exact hp.2.good_right

theorem Shell.write_extRead (hx : R.Shell x) (hR : R.Valid) (hc : x.1.Has c) :
    R.extWrite c (extRead c x) = x :=
  Prod.ext (hx.write_read hR hc) rfl

variable [FiniteDimensional ℝ Z]

def chartVF (R : RegSys ι d Z) (c : Option ι) : VF (Z × ℝ × ℝ) where
  dom := {z | R.Valid ∧ z.1 ∈ R.chartDom c}
  vec := fun z => (R.XK c z.2.1 z.1, 0, R.clock c z.1)
  isOpen := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hR, hz⟩
    filter_upwards [continuousAt_fst ((hR.isOpen_chartDom c).mem_nhds hz)] with _ hy
    exact ⟨hR, hy⟩
  contDiff := by
    rintro z ⟨hR, hz⟩
    apply ContDiffAt.contDiffWithinAt
    cd [hR.analyticAt_XK_joint z.2.1 hz, analyticAt_clock hz]

def StepOK (R : RegSys ι d Z) (c : Option ι) (σ : ℝ) (x : ExtPt ι Z) : Prop :=
  x.1.Has c ∧ σ ∈ (R.chartVF c).times (extRead c x)

/-! ### Chart motion -/

def chartSol (R : RegSys ι d Z) (c : Option ι) (z : Z × ℝ × ℝ) (σ : ℝ) :=
  (R.chartVF c).flow σ z

theorem chartSol_zero : R.chartSol c z 0 = z :=
  (R.chartVF c).flow_zero z

theorem chartSol_mem (hσ : σ ∈ (R.chartVF c).times z) :
    (R.chartSol c z σ).1 ∈ R.chartDom c :=
  ((R.chartVF c).flow_mem hσ).2

theorem chartSol_deriv (hσ : σ ∈ (R.chartVF c).times z) :
    HasDerivAt (R.chartSol c z)
      (R.XK c (R.chartSol c z σ).2.1 (R.chartSol c z σ).1, 0,
        R.clock c (R.chartSol c z σ).1) σ :=
  (R.chartVF c).hasDerivAt_flow hσ

theorem chartSol_energy (hσ : σ ∈ (R.chartVF c).times z) :
    (R.chartSol c z σ).2.1 = z.2.1 := by
  have h0 := (R.chartVF c).zero_mem_times.mpr ((R.chartVF c).mem_dom hσ)
  have hd u (hu : u ∈ (R.chartVF c).times z) :
      HasDerivAt (fun s => (R.chartSol c z s).2.1) 0 u := by
    have h := chartSol_deriv hu
    exact (hasFDerivAt_fst.comp _ hasFDerivAt_snd).comp_hasDerivAt _ h
  have h := const_of_deriv_zero ((R.chartVF c).ordConnected_times z)
    (fun u hu => (hd u hu).hasDerivWithinAt) hσ h0
  rwa [chartSol_zero] at h

theorem chartSol_deriv_fst (hσ : σ ∈ (R.chartVF c).times z) :
    HasDerivAt (fun u => (R.chartSol c z u).1) (R.XK c z.2.1 (R.chartSol c z σ).1) σ := by
  rw [← chartSol_energy hσ]
  have h := chartSol_deriv hσ
  exact hasFDerivAt_fst.comp_hasDerivAt _ h

theorem chartSol_deriv_time (hσ : σ ∈ (R.chartVF c).times z) :
    HasDerivAt (fun u => (R.chartSol c z u).2.2) (R.clock c (R.chartSol c z σ).1) σ := by
  have h := chartSol_deriv hσ
  exact (hasFDerivAt_snd.comp _ hasFDerivAt_snd).comp_hasDerivAt _ h

def step (R : RegSys ι d Z) (c : Option ι) (σ : ℝ) (x : ExtPt ι Z) : ExtPt ι Z :=
  R.extWrite c (R.chartSol c (extRead c x) σ)

namespace StepOK

variable (hs : R.StepOK c σ x)
include hs

theorem valid : R.Valid := ((R.chartVF c).mem_dom hs.2).1

theorem zero : R.StepOK c 0 x :=
  ⟨hs.1, (R.chartVF c).zero_mem_times.mpr ((R.chartVF c).mem_dom hs.2)⟩

theorem has : (R.step c σ x).1.Has c :=
  hs.valid.has_write (chartSol_mem hs.2)

theorem read_step : extRead c (R.step c σ x) = R.chartSol c (extRead c x) σ :=
  Prod.ext (hs.valid.read_write (chartSol_mem hs.2)) rfl

theorem neg : R.StepOK c (-σ) (R.step c σ x) := by
  refine ⟨hs.has, ?_⟩
  rw [hs.read_step]
  exact ((R.chartVF c).neg_pair hs.2).1

theorem step_neg (hx : R.Shell x) :
    R.step c (-σ) (R.step c σ x) = x := by
  rw [step, hs.read_step, chartSol, chartSol, (R.chartVF c).flow_neg hs.2,
    hx.write_extRead hs.valid hs.1]

theorem pass (hx : R.Shell x) : R.ExtPass x (R.step c σ x) := by
  refine ⟨chartSol_energy hs.2, ?_⟩
  have hp := hs.valid.pass_of_chart ((R.chartVF c).ordConnected_times (extRead c x))
    (fun _ hu => chartSol_mem hu)
    (fun _ hu => (chartSol_deriv_fst hu).hasDerivWithinAt)
    (fun _ hu => (chartSol_deriv_time hu).hasDerivWithinAt)
    hs.zero.2 hs.2 (by rw [chartSol_zero]; exact hx.zero hs.valid hs.1)
  rw [chartSol_zero] at hp
  have he : R.write c (extRead c x).1 = x.1 := hx.write_read hs.valid hs.1
  rw [he] at hp
  exact hp

theorem strictMonoOn :
    StrictMonoOn (fun u => (R.step c u x).2.2) ((R.chartVF c).times (extRead c x)) :=
  hs.valid.strictMonoOn_clock ((R.chartVF c).ordConnected_times (extRead c x))
    (fun _ hu => chartSol_mem hu)
    (fun _ hu => (chartSol_deriv_fst hu).hasDerivWithinAt)
    (fun _ hu => (chartSol_deriv_time hu).hasDerivWithinAt)

theorem deriv :
    let y := R.step c σ x
    HasDerivAt (fun u => let v := R.step c u x; (v.1.read c, v.2.2))
      (R.XK c x.2.1 (y.1.read c), R.clock c (y.1.read c)) σ := by
  dsimp only
  have he {u} (hu : u ∈ (R.chartVF c).times (extRead c x)) :
      (R.step c u x).1.read c = (R.chartSol c (extRead c x) u).1 :=
    hs.valid.read_write (chartSol_mem hu)
  rw [he hs.2]
  apply HasDerivAt.prodMk _ (chartSol_deriv_time hs.2)
  apply (chartSol_deriv_fst hs.2).congr_of_eventuallyEq
  exact (((R.chartVF c).isOpen_times _).eventually_mem hs.2).mono fun _ hu => he hu

end StepOK

theorem StepOK.time_none (hs : R.StepOK none σ x) : (R.step none σ x).2.2 = σ + x.2.2 := by
  have hd u (hu : u ∈ (R.chartVF none).times (extRead none x)) :
      HasDerivAt (fun s => (R.step none s x).2.2 - s) 0 u := by
    rw [← sub_self (1 : ℝ)]
    exact (chartSol_deriv_time hu).sub (hasDerivAt_id' u)
  have he := const_of_deriv_zero ((R.chartVF none).ordConnected_times _)
    (fun u hu => (hd u hu).hasDerivWithinAt) hs.2 hs.zero.2
  rw [sub_zero, step, step, chartSol_zero] at he
  exact sub_eq_iff_eq_add'.mp he

theorem Shell.ok_zero (hx : R.Shell x) (hR : R.Valid) (hc : x.1.Has c) :
    R.StepOK c 0 x :=
  ⟨hc, (R.chartVF c).zero_mem_times.mpr ⟨hR, hx.mem hR hc⟩⟩

theorem Shell.step_zero (hx : R.Shell x) (hR : R.Valid) (hc : x.1.Has c) :
    R.step c 0 x = x := by
  rw [step, chartSol_zero, hx.write_extRead hR hc]

/-! ### Regularity and local persistence -/

theorem analyticAt_extRead (hc : x.1.Has c) : AnalyticAt ℝ (extRead c) x := by
  unfold extRead
  cd [RegPoint.analyticAt_read hc]

namespace FamilyOn

variable (hF : FamilyOn F s)
include hF

theorem isOpen_chartVF (c : Option ι) :
    IsOpen {p : A × Z × ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ ((F p.1).chartVF c).dom} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨a, z⟩ ⟨ha, _, hz⟩
  have hc : ContinuousAt (fun p => (p.1, p.2.1)) (a,z) :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  filter_upwards [hc ((hF.isOpen_chartDom c).mem_nhds ⟨ha, hz⟩)] with p hp
  exact ⟨hp.1, hF.valid _ hp.1, hp.2⟩

theorem analyticAt_chartVF (ha : a ∈ s) (hz : z ∈ ((F a).chartVF c).dom) :
    AnalyticAt ℝ (fun p : A × Z × ℝ × ℝ => ((F p.1).chartVF c).vec p.2) (a, z) := by
  simp only [chartVF]
  cd [hF.analyticAt_XK ha z.2.1 hz.2, hF.analyticAt_clock ha hz.2]

variable [FiniteDimensional ℝ A]

theorem chartSol_param (ha : a ∈ s) (hσ : σ ∈ ((F a).chartVF c).times z) :
    (∀ᶠ p in 𝓝 (a, σ, z), p.2.1 ∈ ((F p.1).chartVF c).times p.2.2) ∧
    AnalyticAt ℝ (fun p : A × ℝ × Z × ℝ × ℝ => (F p.1).chartSol c p.2.2 p.2.1)
      (a, σ, z) := by
  obtain ⟨ho, hf⟩ := VF.analyticOnNhd_flow_param (fun a => (F a).chartVF c)
    (hF.isOpen_chartVF c) (fun _ hp => hF.analyticAt_chartVF hp.1 hp.2)
  exact ⟨(ho.eventually_mem ⟨ha, hσ⟩).mono fun _ hp => hp.2, hf _ ⟨ha, hσ⟩⟩

theorem analyticAt_step (ha : a ∈ s) (hs : (F a).StepOK c σ x) :
    AnalyticAt ℝ (fun p : A × ℝ × ExtPt ι Z => (F p.1).step c p.2.1 p.2.2)
      (a, σ, x) := by
  unfold step extWrite
  cd [hF.analyticAt_write ha (chartSol_mem hs.2), (hF.chartSol_param ha hs.2).2,
    analyticAt_extRead hs.1]

theorem eventually_stepOK (ha : a ∈ s) (hs : (F a).StepOK c σ x) :
    ∀ᶠ p in 𝓝 (a, σ, x), (F p.1).StepOK c p.2.1 p.2.2 := by
  have hr : ContinuousAt (fun p => (p.1, p.2.1, extRead c p.2.2)) (a, σ, x) := by
    apply DifferentiableAt.continuousAt (𝕜 := ℝ)
    cd [analyticAt_extRead hs.1]
  filter_upwards [continuousAt_snd.snd.fst ((RegPoint.isOpen_has c).mem_nhds hs.1),
    hr.tendsto.eventually (hF.chartSol_param ha hs.2).1] with _ ho hm
  exact ⟨ho, hm⟩

end FamilyOn

theorem StepOK.analytic (hs : R.StepOK c σ x) :
    AnalyticAt ℝ (fun p : ℝ × ExtPt ι Z => R.step c p.1 p.2) (σ, x) := by
  exact (hs.valid.familyOn.analyticAt_step (mem_univ (0 : ℝ)) hs).comp
    (analyticAt_const.prod analyticAt_id)

theorem StepOK.eventually (hs : R.StepOK c σ x) :
    ∀ᶠ p in 𝓝 (σ, x), R.StepOK c p.1 p.2 := by
  have hc : ContinuousAt (fun p => ((0 : ℝ), p)) (σ, x) :=
    continuousAt_const.prodMk continuousAt_id
  exact hc.tendsto.eventually (hs.valid.familyOn.eventually_stepOK (mem_univ _) hs)

/-- IVT with parameters. Used to hit prescribed physical times. -/
theorem covers_of_strictMonoOn {E : Type*} [TopologicalSpace E] {x : E}
    {f : E × ℝ → ℝ} {s : Set (E × ℝ)} (hs : s ∈ 𝓝 (x, σ))
    (hc : ∀ p ∈ s, ContinuousAt f p)
    (hm : StrictMonoOn (fun u => f (x, u)) {u | (x, u) ∈ s}) :
    ∀ᶠ p in 𝓝 (x, f (x, σ)), ∃ u, (p.1, u) ∈ s ∧ f (p.1, u) = p.2 := by
  obtain ⟨U, hU, W, hW, h⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨b, c, hσ, hn, hw⟩ := exists_Icc_mem_subset_of_mem_nhds hW
  have hi := mem_interior_iff_mem_nhds.mpr hn
  rw [interior_Icc] at hi
  have hbc := hσ.1.trans hσ.2
  have hx := mem_of_mem_nhds hU
  have hb : (x, b) ∈ s := h ⟨hx, hw (left_mem_Icc.mpr hbc)⟩
  have hd : (x, c) ∈ s := h ⟨hx, hw (right_mem_Icc.mpr hbc)⟩
  have hxσ := mem_of_mem_nhds hs
  have tend {a} (ha : (x, a) ∈ s) :
      ContinuousAt (fun p => f (p.1, a)) (x, f (x, σ)) :=
    (hc _ ha).comp (f := fun p : E × ℝ => (p.1, a)) (x := (x, f (x, σ)))
      (continuousAt_fst.prodMk continuousAt_const)
  filter_upwards [continuousAt_fst hU,
    (tend hb).eventually_lt continuousAt_snd (hm hb hxσ hi.1),
    continuousAt_snd.eventually_lt (tend hd) (hm hxσ hd hi.2)] with p hp hl hr
  have hcont : ContinuousOn (fun u => f (p.1, u)) (Icc b c) :=
    fun u hu => ((hc (p.1, u) (h ⟨hp, hw hu⟩)).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hbc hcont ⟨hl.le, hr.le⟩
  exact ⟨u, h ⟨hp, hw hu⟩, he⟩

theorem StepOK.covers (hs : R.StepOK c σ x)
    {P : ℝ × ExtPt ι Z → Prop} (hP : ∀ᶠ p in 𝓝 (σ, x), P p) :
    ∀ᶠ p in 𝓝 (x, (R.step c σ x).2.2), ∃ u,
      (R.StepOK c u p.1 ∧ P (u, p.1)) ∧ (R.step c u p.1).2.2 = p.2 := by
  refine covers_of_strictMonoOn (f := fun p => (R.step c p.2 p.1).2.2)
    (s := {p | R.StepOK c p.2 p.1 ∧ P p.swap}) ?_ ?_ ?_
  · have ht : Tendsto Prod.swap (𝓝 (x, σ)) (𝓝 (σ, x)) := continuous_swap.continuousAt
    exact ht.eventually (hs.eventually.and hP)
  · exact fun p hp => (hp.1.analytic.continuousAt.comp (f := Prod.swap) (x := p)
      continuous_swap.continuousAt).snd.snd
  · exact hs.strictMonoOn.mono fun _ hp => hp.1.2

theorem StepOK.hits (hs : R.StepOK c σ x) {U : Set ℝ} (hU : U ∈ 𝓝 σ) :
    ∀ᶠ t in 𝓝 (R.step c σ x).2.2, ∃ u ∈ U, R.StepOK c u x ∧ (R.step c u x).2.2 = t := by
  have hP : ∀ᶠ p in 𝓝 (σ, x), p.1 ∈ U := continuousAt_fst hU
  have hc : ContinuousAt (fun t => (x, t)) (R.step c σ x).2.2 :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.tendsto.eventually (hs.covers hP)]
  rintro t ⟨u, ⟨ho, hu⟩, he⟩
  exact ⟨u, hu, ho, he⟩

theorem Shell.hits (hx : R.Shell x) (hR : R.Valid) (hc : x.1.Has c)
    {U : Set ℝ} (hU : U ∈ 𝓝 (0 : ℝ)) :
    ∀ᶠ t in 𝓝 x.2.2, ∃ u ∈ U, R.StepOK c u x ∧ (R.step c u x).2.2 = t := by
  simpa only [hx.step_zero hR hc] using (hx.ok_zero hR hc).hits hU

/-! ### Symplecticity -/

def extForm (Ω : Bil Z) (x : ExtPt ι Z) : Bil (ExtPt ι Z) :=
  prodForm (RegPoint.form Ω x.1) (canon ℝ)

namespace Valid

variable (hR : R.Valid) (hΩ : R.Compatible Ω)
include hR hΩ

private theorem chart_hamilton (c : Option ι) (z) (hz : z ∈ (R.chartVF c).dom) :
    HasFDerivAt (fun z => R.K c z.2.1 z.1)
      (prodForm Ω (canon ℝ) ((R.chartVF c).vec z)) z := by
  cd [hR.analyticAt_K_joint z.2.1 hz.2]
  intro v
  rw [hR.fderiv_K hz.2, prodForm_apply, canon_real_apply]
  simp only [chartVF, hΩ.apply_XK]
  rw [zero_mul, zero_sub, sub_eq_add_neg, mul_comm]

private theorem pull_extWrite {g : A → Z × ℝ × ℝ}
    (hd : DifferentiableAt ℝ g a) (hz : (g a).1 ∈ R.chartDom c) :
    pull2 (extForm Ω) (fun b => R.extWrite c (g b)) a =
      pull2 (fun _ => prodForm Ω (canon ℝ)) g a := by
  refine bil_ext fun u v => ?_
  rw [pull2_apply, pull2_apply]
  unfold extWrite extForm
  fd lhs [hd, hR.analyticAt_write hz]
  simp only [prodForm_apply, ← pull2_apply, hR.pull2_write hΩ hz]

theorem pull_step {g : A → ExtPt ι Z} {τ : A → ℝ} (hd : DifferentiableAt ℝ g a)
    (hg : ∀ᶠ b in 𝓝 a, R.Shell (g b)) (hτ : DifferentiableAt ℝ τ a)
    (hs : R.StepOK c (τ a) (g a)) :
    pull2 (extForm Ω) (fun b => R.step c (τ b) (g b)) a = pull2 (extForm Ω) g a := by
  let z b := extRead c (g b)
  let w b := (R.chartVF c).flow (τ b) (z b)
  have hz : DifferentiableAt ℝ z a := by
    unfold z; cd [analyticAt_extRead hs.1, hd]
  have hw : DifferentiableAt ℝ w a := by
    unfold w; cd [(R.chartVF c).differentiableAt_flow hs.2, hz, hτ]
  have hc : ∀ᶠ b in 𝓝 a, (g b).1.Has c :=
    hd.continuousAt.fst ((RegPoint.isOpen_has c).mem_nhds hs.1)
  have he : (fun b => R.extWrite c (z b)) =ᶠ[𝓝 a] g :=
    (hg.and hc).mono fun _ h => h.1.write_extRead hR h.2
  refine (hR.pull_extWrite hΩ hw (chartSol_mem hs.2)).trans ?_
  rw [← pull2_congr he, hR.pull_extWrite hΩ hz ((R.chartVF c).mem_dom hs.2).2]
  exact pull2_time_flow_energy (R.chartVF c)
    (fun _ _ => isClosedAt_const (hΩ.symp.prodForm (isSymp_canon ℝ)).skew _)
    (hR.chart_hamilton hΩ c) hτ hz hs.2
    ((hg.and hc).mono fun _ h => h.1.zero hR h.2)

end Valid

end RegSys
end OAI.MathematicalPhysics.NewtonianGravity
