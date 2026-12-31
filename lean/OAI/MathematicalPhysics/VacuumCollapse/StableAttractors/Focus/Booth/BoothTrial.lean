module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Booth.BoothPlot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

/-!
# Trial line

Internal to focused ports.

The increment model: perturb off silence by plotting along an actual
line in lab Run variables, without amplitudes or target. The output
is then just the actual port (as germs in the trial parameter).
Hence an input increment in the tangent direction gives the
linearized actual port as output increment, not just here but
even for other plots about silence, by the tripod blend (`Trial.increment`).

The diagonal law (`Trial.diagonal`): this increment contributes
to the wave equation precisely by linearizing the lab law, through
the base chart. Indeed the aligned acceleration involves varying the
chart as well, but the corresponding transport term vanishes since
the acceleration itself vanishes at base throughout the lab domain.
This is about the ordinary acceleration, not any oscillations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Booth

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

open Aug

open ER Veil
open Source (Config Slots)

open Set Filter Topology

variable {c : Config}
variable {j : Job c} {v : j.Venue}

/-! ### Scalar paths

Here we use one (true) variation variable. These helpers are also
convenient when we evaluate, to work with exact jets through the
variation. We usually only need the first derivative.
-/

open Function (uncurry)

section

variable {D E F : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint smoothness at parameter zero. -/
abbrev Joint (f : ℝ → D → E) (x : D) : Prop := CAt ⊤ (uncurry f) (0, x)

def vel (f : ℝ → D → E) (x : D) := deriv (fun t => f t x) 0

namespace Joint
variable {f : ℝ → D → E} {x : D}

lemma dials (h : Joint f x) {a : Plane → ℝ} (ha : CAt ⊤ a 0) (h0 : a 0 = 0) :
    CAt ⊤ (fun p => f (a p.1) p.2) (0, x) :=
  chain₂ (0, x) (g := uncurry f) ha.fst' contDiffAt_snd (by rw [h0]; exact h)

lemma velocity (h : Joint f x) : HasDerivAt (fun t => f t x) (vel f x) 0 :=
  (h.left.diff le_top).hasDerivAt

lemma along (h : Joint f x) {k : ℕ∞} (hk : k ≠ ⊤) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x), CAt k (f p.1) p.2 :=
  ((h.lower (le_top : k ≤ _)).ev hk).mono fun _ ha => ha.right

lemma static {g : D → E} (hg : CAt ⊤ g x) : Joint (fun _ => g) x :=
  hg.snd'

lemma post (h : Joint f x) (g : E → F) (hg : CAt ⊤ g (f 0 x)) :
    Joint (fun t y => g (f t y)) x :=
  hg.comp (0, x) h

lemma bind (h : Joint f x) {g : ℝ → E → F} (hg : Joint g (f 0 x)) :
    Joint (fun t y => g t (f t y)) x :=
  chain₂ (0, x) contDiffAt_fst h hg

lemma slope {ι : Type} [Axes D ι] (h : Joint f x) (i : ι) :
    Joint (fun t => pd i (f t)) x :=
  h.pd_snd i le_top

end Joint

variable {x : Pt} {f : ℝ → Pt → E}

lemma Joint.grad (h : Joint f x) : Joint (fun t => grad4 (f t)) x :=
  contDiffAt_pi.mpr fun i => h.slope i

lemma Joint.hes (h : Joint f x) : Joint (fun t => hes4 (f t)) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun l => (h.slope l).slope i

end

variable {x : Pt}

/-! ### Input packing and the local acceleration -/

section

variable {g : ℝ → TenF} {s : ℝ → Frozen}

/-- Regular frozen fields before including the auxiliary gradient. -/
abbrev Solid (s : ℝ → Frozen) (x : Pt) := Joint (fun t => lab (s t)) x

lemma Solid.aux (hs : Solid s x) : Joint (fun t => (s t).a) x := hs.fst

lemma Solid.data (hs : Solid s x) : Joint (fun t => (s t).data) x := by
  refine CAt.pi_iff.mpr ?_
  intro i; cases i with
  | a i => exact CAt.pi_iff.mp hs.aux i
  | da i l => exact CAt.pi_iff.mp (CAt.pi_iff.mp hs.aux.grad i) l
  | lam => exact hs.snd.fst
  | f i => exact CAt.pi_iff.mp hs.snd.snd i

lemma Solid.input (hs : Solid s x) (hg : Joint g x) : Joint (fun t => (s t).input (g t)) x := by
  refine CAt.pi_iff.mpr ?_
  intro i; cases i with
  | g i => exact CAt.pi_iff.mp hg i
  | p i l => exact CAt.pi_iff.mp (CAt.pi_iff.mp hg.grad i) l
  | q i l k => exact CAt.pi_iff.mp (CAt.pi_iff.mp (CAt.pi_iff.mp hg.hes i) l) k
  | data i => exact CAt.pi_iff.mp hs.data i

lemma Solid.F (hs : Solid s x) (hg : Joint g x)
    (ht : Temporal (tensor (g 0) x)) :
    Joint (fun t => (s t).F (g t)) x :=
  (hs.input hg).post Inp.localF (Inp.localF_cAt (Inp.good_of_temporal ht))

private def setting (s : Frozen) (x : Pt) := Ports.mk (s.data x) 0

private lemma Solid.settingJoint (hs : Solid s x) :
    Joint (fun t => setting (s t)) x := by
  refine CAt.pi_iff.mpr ?_
  intro i; cases i with
  | setting i => exact CAt.pi_iff.mp hs.data i
  | drive => exact contDiffAt_const

private lemma Solid.vel_setting (hs : Solid s x) :
    vel (fun t => setting (s t)) x =
      Ports.mk (vel (fun t => (s t).data) x) 0 := by
  refine HasDerivAt.deriv (hasDerivAt_pi.mpr ?_)
  intro i; cases i with
  | setting i => exact hasDerivAt_pi.mp hs.data.velocity i
  | drive => exact hasDerivAt_const _ _

/-- Aligned form of the acceleration variation. -/
private lemma Solid.acceleration (hs : Solid s x) (hg : Joint g x)
    (ht : Temporal (tensor (g 0) x)) :
    let q := (s 0).input (g 0) x
    let dp := vel (fun t => setting (s t)) x
    vel (fun t => (s t).F (g t)) x =
      q.linF q.u q.r (dp.input (vel g) x) - dp.drive := by
  have hp := Inp.good_of_temporal (j := (s 0).input (g 0) x) ht
  dsimp only
  rw [hs.vel_setting, show (Ports.mk _ 0).drive = 0 from rfl, sub_zero, ← Inp.fderiv_localF hp]
  exact (((Inp.localF_cAt hp).diff le_top).hasFDerivAt.comp_hasDerivAt 0
    (Aug.derivative_input (hg.lower le_top) (hs.data.lower le_top))).deriv

end

/-! ### Actual (not circle mean) readings -/

/-- Readings can be taken along the path. -/
structure Audible (j : Job c) (g : ℝ → TenF) : Prop where
  reg : ∀ y ∈ patch j, Joint g y
  temporal : ∀ y ∈ patch j, Temporal (tensor (g 0) y)

lemma Audible.freeze [c.Ready] {g : ℝ → TenF} (h : Audible j g) (hj : Base j)
    (hx : x ∈ Cyl.tube 1) :
    Solid (fun t => j.base.law.freeze (g t)) x := by
  have hf {y} (hy : y ∈ Cyl.tube 1) := Joint.static (hj.fixed_smooth y hy)
  have ha {y} (hy : y ∈ Cyl.tube 1) : Joint (fun t => gauge j (g t)) y :=
    (hf hy).fst.add (hj.ia.cAt (u := g) fun y hy => h.reg y hy.1)
  have hc (y) (hy : y ∈ patch j) : Joint (fun t => j.base.law.C (g t)) y := by
    simp only [funext (law_C j _)]
    exact chain₂ (0, y) (h.reg y hy)
      ((h.reg y hy).grad.prodMk (ha (hj.domain_small (hj.patch_domain hy))))
      (con_cat (h.temporal y hy).lorentz.det _)
  unfold Solid
  simp only [lab_freeze]
  exact (ha hx).prodMk ((hf hx).snd.fst.prodMk
    (((hf hx).snd.snd.add (hj.cap.cAt (u := g) fun y hy => h.reg y hy.1)).sub
      (hj.ic.cAt (u := fun t => j.base.law.C (g t)) fun y hy => hc y hy.1)))

/-! ### Chart and pullbacks -/

lemma Joint.jacobian {φ : ℝ → VecF} (h : Joint φ x) :
    Joint (fun t => jac (φ t)) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun l =>
    contDiffAt_pi.mp (h.slope l) i

structure Chart (φ : ℝ → VecF) (x : Pt) : Prop where
  reg : Joint φ x
  det : (jac (φ 0) x).det ≠ 0
  time (t) (x) : φ t x 0 = x 0

lemma chart_path (b : Bool) {s : ℝ → SlotPath c} (hs : Joint s (x 0))
    (hv : (s 0 (x 0)).pose.Valid) : Chart (fun t => path b (s t)) x where
  reg :=
    chain₂ (0, x) ((Joint.static (time_cat x)).bind hs) contDiffAt_snd (move_cat b hv x)
  det := path_det b (hs.right.lower le_top) hv
  time _ _ := rfl

namespace Chart

variable {φ : ℝ → VecF} {g : ℝ → TenF}
variable (h : Chart φ x)
include h

lemma pull (hg : Joint g (φ 0 x)) : Joint (fun t => pullTen (φ t) (g t)) x := by
  have eq ψ g := funext (carryTensor_eq ψ g)
  simp only [eq]
  exact (h.reg.jacobian.post _ (carryTensor_cat _)).clm_apply (h.reg.bind hg)

lemma aligned_reg {w : ℝ → Pt → Stack} (hw : Joint w (φ 0 x)) :
    Joint (fun t => aligned (φ t) (w t)) x :=
  (h.reg.jacobian.post _ (carry_cat h.det)).clm_apply
    (h.reg.hes.prodMk (h.reg.bind hw))

lemma ice {s : ℝ → Frozen} (hs : Solid s (φ 0 x)) :
    Solid (fun t => pullFrozen (φ t) (s t)) x := by
  have he : Joint (fun t y => ((0 : TenF) y, lab (s t) y)) (φ 0 x) :=
    (Joint.static contDiffAt_const).prodMk hs
  have hw := h.aligned_reg he
  simp only [funext (aligned_eq _ _ _)] at hw
  exact hw.snd

lemma send_reg {u : ℝ → Pt → Lab} {r : ℝ → Pt → Stack}
    (hu : Joint u (φ 0 x)) (hr : Joint r (φ 0 x)) :
    Joint (fun t => send (φ t) (u t) (r t)) x :=
  let w t y := mixTarget (u t y) (r t y)
  have hw := h.aligned_reg (w := w) (hr.fst.prodMk (hu.sub hr.snd))
  have ha : Joint (fun t y => (aligned (φ t) (w t) y).2.1) x := hw.snd.fst
  chain₂ (0, x) hw ha.grad encode.contDiff.contDiffAt

end Chart

/-- Conditions for applying naturality of F at a point. -/
structure Lands (φ : VecF) (g : TenF) (s : Frozen) (x : Pt) : Prop where
  chart : Ray.ChartAt 2 φ x
  lab : CAt 2 g (φ x)
  temporal : Temporal (tensor g (φ x))
  aux : CAt 1 s.a (φ x)

lemma Lands.natural {φ : VecF} {g : TenF} {s : Frozen} (h : Lands φ g s x) :
    (pullFrozen φ s).F (pullTen φ g) x = pullTen φ (s.F g) x :=
  F_pull h.chart.reg h.chart.det h.chart.jac_time h.lab h.temporal.lorentz.det h.aux

namespace Chart

variable {φ : ℝ → VecF} {g : ℝ → TenF}
variable (h : Chart φ x)
include h

lemma lands {s : ℝ → Frozen} (hg : Joint g (φ 0 x))
    (hs : Solid s (φ 0 x)) (ht : Temporal (tensor (g 0) (φ 0 x))) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), x), Lands (φ z.1) (g z.1) (s z.1) z.2 := by
  have hd := h.reg.jacobian.det.continuousAt.eventually_ne h.det
  have hn := (h.reg.bind hg).continuousAt.eventually (temporal_eventually ht)
  have hp := continuousAt_fst.prodMk h.reg.continuousAt
  filter_upwards [hd, hn, h.reg.along (k := 3) (by decide),
    hp.eventually (hg.along (k := 2) (by decide)),
    hp.eventually (hs.aux.along (k := 1) (by decide))] with z hd hn ha hb hc
  exact ⟨⟨ha, Eventually.of_forall (h.time z.1), hd⟩, hb, hn, hc⟩

/-- If the field vanishes to first order at the point, there's no
moving-point term. -/
lemma vel_pull (hg : Joint g (φ 0 x)) (hz : g 0 (φ 0 x) = 0)
    (hd : fderiv ℝ (g 0) (φ 0 x) = 0) :
    vel (fun t => pullTen (φ t) (g t)) x = pullTen (φ 0) (vel g) x := by
  have hv : HasDerivAt (fun t => g t (φ t x)) (vel g (φ 0 x)) 0 := by
    have he := pd_chain₂ g (a := fun t => t) (b := fun t => φ t x)
      (z := 0) (hg.diff le_top) differentiableAt_id (h.reg.left.diff le_top) ()
    rw [hd, zero_apply, add_zero, pd_id] at he
    change vel (fun t y => g t (φ t y)) x = vel g (φ 0 x) at he
    rw [← he]
    exact (h.reg.bind hg).velocity
  simp only [vel, carryTensor_eq]
  have ha := h.reg.jacobian.post _ (carryTensor_cat _)
  have hp := (ha.velocity.clm_apply hv).deriv
  rw [hz, map_zero, zero_add] at hp
  exact hp

end Chart

/-! ### The trial line -/

/-- The Play path for `Play.lin`, with zero feed perturbation. -/
def line (j : Job c) (u : Run c ℝ) (t : ℝ) :=
  j.base.withVars (j.base.feed + t • (0 : Aug.Feed ℝ)) (j.base.path + t • u)

structure Trial (j : Job c) (u : Run c ℝ) : Prop where
  base : Base j
  lab : COn ⊤ u.g (j.base.phi '' j.arena)
  slot : COn ⊤ u.slots univ

variable {u : Run c ℝ}

lemma line_zero : line j u 0 = j.base := by simp only [line, zero_smul, add_zero]; rfl

namespace Trial

variable [c.Ready] (h : Trial j u)
include h

lemma slots (y : ℝ) : Joint (fun t => (line j u t).slots) y :=
  (h.base.slots y trivial).snd'.add (contDiffAt_fst.smul (h.slot y trivial).snd')

lemma phi (x : Pt) : Chart (fun t => (line j u t).phi) x :=
  chart_path true (h.slots _) (by rw [line_zero]; exact h.base.charts.pose_valid _)

lemma g (hx : x ∈ j.base.phi '' j.arena) : Joint (fun t => (line j u t).g) x :=
  (h.base.lab _ hx).snd'.add (contDiffAt_fst.smul (h.lab _ hx).snd')

lemma pull (hx : x ∈ j.arena) : Joint (fun t => (line j u t).pull) x :=
  (h.phi x).pull (by rw [line_zero]; exact h.g ⟨x, hx, rfl⟩)

lemma audible : Audible j (fun t => (line j u t).g) where
  reg y hy := h.g (h.base.patch_lab hy)
  temporal y hy := by rw [line_zero]; exact h.base.lab_temporal (h.base.patch_domain hy)

lemma ice (hx : x ∈ Cyl.tube 1) : Solid (fun t => (line j u t).ice) x :=
  (h.phi x).ice (h.audible.freeze h.base
    (by rw [line_zero]; exact (h.base.charts.phi_tube (by norm_num)).mpr hx))

lemma mark_joint (hx : x ∈ Cyl.tube 1) : Joint (fun t => mark (line j u t)) x :=
  (h.ice hx).settingJoint

/-! ### Macroscopic acceleration -/

private abbrev zone (j : Job c) := j.base.phi '' j.arena

omit h [c.Ready] in
private lemma in_domain : zone j ⊆ j.base.domain := image_mono inter_subset_left

private lemma temporal (hx : x ∈ zone j) :
    Temporal (tensor (line j u 0).g x) := by
  rw [line_zero]
  exact h.base.lab_temporal (in_domain hx)

private def noise (j : Job c) (u : Run c ℝ) (t : ℝ) :=
  j.base.law.F (line j u t).g

private lemma zero (hx : x ∈ zone j) : noise j u 0 x = 0 := by
  rw [noise, line_zero]
  exact h.base.solves.sol.wave ((Play.Charts.lab _).mpr ⟨in_domain hx, trivial⟩)

private lemma zero_deriv (hx : x ∈ zone j) (hf : CAt ⊤ (noise j u 0) x) :
    fderiv ℝ (noise j u 0) x = 0 := by
  have hc : x ∈ closure (interior (h.base.charts.homeo '' j.arena)) := by
    rw [← Homeomorph.image_interior, ← Homeomorph.image_closure]
    exact image_mono h.base.dense hx
  have he : noise j u 0 =ᶠ[𝓝[zone j] x] fun _ => 0 :=
    eventually_mem_nhdsWithin.mono fun _ => h.zero
  refine ContinuousLinearMap.ext fun v => ?_
  rw [fderiv_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pd_eq_boundary hc he i (hf.lower le_top) contDiffAt_const, pd_const, smul_zero]

private lemma velocity (hx : x ∈ zone j) :
    vel (noise j u) x = j.base.law.linF j.base.g u.g x := by
  -- We can differentiate the law on the lab zone: though the trial
  -- needn't be smooth everywhere, all inside reads stay in the zone.
  have hd := Play.derivative_law (f := fun t => (line j u t).g) (D := zone j)
    h.base.valid h.base.settings
    (fun _ hy => h.base.domain_small (in_domain hy))
    (fun y hy => ⟨_, interior_subset (h.base.psi_all hy), h.base.charts.phi_psi y⟩)
    (fun _ hy => (h.g hy).lower le_top) (fun _ => h.temporal) hx
  refine hd.deriv.trans ?_
  rw [line_zero]
  exact congrFun (congrArg _ (funext fun y => (hasDerivAt_affine _ (u.g y) 0).deriv)) x

private lemma natural (hx : x ∈ j.arena) :
    vel (fun t => (line j u t).ice.F (line j u t).pull) x =
      pullTen j.base.phi (j.base.law.linF j.base.g u.g) x := by
  have hy : (line j u 0).phi x ∈ zone j := by rw [line_zero]; exact ⟨_, hx, rfl⟩
  have hs := h.audible.freeze h.base (h.base.domain_small (in_domain hy))
  have hf : Joint (noise j u) ((line j u 0).phi x) := hs.F (h.g hy) (h.temporal hy)
  have he : (fun t => (line j u t).ice.F (line j u t).pull x) =ᶠ[𝓝 0]
      fun t => pullTen (line j u t).phi (noise j u t) x :=
    ((continuousAt_id.prodMk continuousAt_const).eventually
      ((h.phi x).lands (h.g hy) hs (h.temporal hy))).mono fun _ h => h.natural
  refine he.deriv_eq.trans (((h.phi x).vel_pull hf (h.zero hy) (h.zero_deriv hy hf.right)).trans ?_)
  rw [carryTensor_eq, h.velocity hy, line_zero, carryTensor_eq]

/-- Same velocity viewed in the aligned and the lab frame. -/
lemma diagonal (hx : x ∈ j.arena) :
    let q := j.base.ice.input j.base.pull x
    let g := fun t => (line j u t).pull
    let dp := vel (fun t => mark (line j u t)) x
    q.linF q.u q.r (dp.input (vel g) x) - dp.drive =
      pullTen j.base.phi (j.base.law.linF j.base.g u.g) x := by
  have ht : Temporal (tensor (line j u 0).pull x) := by
    rw [line_zero]; exact h.base.temporal hx.1
  have hd := (h.ice (h.base.big hx.1)).acceleration (h.pull hx) ht
  rw [line_zero] at hd
  exact hd.symm.trans (h.natural hx)

end Trial

/-! ### Model plots

For an increment at tick z, compare a silent feed with the same one
on a trial line at parameter `z.mono e`. -/

private lemma GermAt.send {u v : ℝ → Pt → Lab} {φ : ℝ → VecF}
    (hp : Joint φ x) (h : GermAt (φ 0 x) u v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), send (φ t) (u t) 0 x = send (φ t) (v t) 0 x := by
  have he : ∀ᶠ p in 𝓝 ((0 : ℝ), x),
      u p.1 (φ p.1 p.2) = v p.1 (φ p.1 p.2) :=
    (continuousAt_fst.prodMk hp.continuousAt).eventually h
  rw [nhds_prod_eq] at he
  exact he.curry.mono fun t ht => send_congr _ ht (Filter.EventuallyEq.refl ..)

/-- On a trial line there is no difference between plotted output
and actual ports. Two chart changes cancel, but we must work as germs
since the chart may not be defined smoothly and invertibly everywhere. -/
lemma Trial.solo_output [c.Ready] (h : Trial j u)
    (x : Pt) (phase : ScalF) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ δ,
      (solo (line j u t) phase).output j δ x = mark (line j u t) x := by
  have hg (y) : GermAt y (fun t => (solo (line j u t) phase).g)
      (fun t => (line j u t).g) := by
    have hs := h.slots (y 0)
    have ht : Tendsto (fun p : ℝ × Pt => (p.1, p.2 0)) (𝓝 (0, y)) (𝓝 (0, y 0)) :=
      continuousAt_fst.prodMk ((time_cat y).continuousAt.comp (g := fun y : Pt => y 0) continuousAt_snd)
    have hv : ((line j u 0).slots (y 0)).pose.Valid := by
      rw [line_zero]; exact h.base.charts.pose_valid _
    filter_upwards [ht.eventually (hs.along (k := 1) (by decide)),
      ht.eventually (hs.continuousAt.eventually (valid_near hv))]
      with ⟨t, x⟩ he hv using pull_cancel false (x := x) he hv (line j u t).g
  filter_upwards [GermAt.send (h.phi x).reg
    (h.base.echoes isLowerSet_univ (fun y _ _ => hg y) (mem_univ _))] with t he
  intro δ
  rw [Sample.output, Monitor.settings_zero_amp rfl]
  exact he.trans (congrFun (send_zero ..) x)

variable {z t : Tick}

private lemma vanish (hz : 0 < z) : z.mono 0 = 0 := by simp [hz.ne']

private lemma spike {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hz : 0 < z) (ht : t ≤ z) (f : ℝ → E) (hf : CAt ⊤ f 0) :
    plotCoeff t (fun e => f (z.mono e)) - plotCoeff t (fun _ => f 0) =
      if t = z then deriv f 0 else 0 := by
  have hs : CAt ⊤ (fun e => slopeAt f 0 1 (z.mono e)) 0 := by
    apply contDiffAt_slopeAt contDiffAt_const contDiffAt_const z.mono_c.contDiffAt
      (hf.of_le (by simp))
    rw [vanish hz, zero_smul, add_zero]
    exact hf.of_le (by simp)
  have hg : CAt ⊤ (fun e => f (z.mono e)) 0 :=
    (show CAt ⊤ f (z.mono 0) by rw [vanish hz]; exact hf).comp 0 z.mono_c.contDiffAt
  have he (e) : f (z.mono e) - f 0 = z.mono e • slopeAt f 0 1 (z.mono e) := by
    rw [smul_slopeAt, smul_eq_mul, mul_one, zero_add]
  rw [← plotCoeff_sub t hg contDiffAt_const, funext he, plotCoeff_mono_smul t z hs]
  rcases ht.lt_or_eq with h | rfl
  · rw [ite_eq_right h.not_ge, ite_eq_right h.ne]
  · rw [ite_eq_left le_rfl, ite_eq_left rfl, (Tick.mix_zero_right.mpr rfl).less_eq,
      plotCoeff_origin, vanish hz, slopeAt_zero]
    rfl

/-- The input increment corresponding to u. -/
def tangent (j : Job c) (u : Run c ℝ) : Sample c where
  slots := u.slots
  metric := vel (fun y => (line j u y).pull)
  amp := 0
  phase := 0
  target := 0

namespace Trial

variable [c.Ready] (h : Trial j u) (hz : 0 < z)
include h hz

private lemma model_delta (phase : ScalF) (ht : t ≤ z)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Sample c → E} (hl : Tap v full z t L) :
    L (record (fun e => solo (line j u (z.mono e)) phase) t) -
      L (record (fun _ => solo (line j u 0) phase) t) =
      if t = z then L (tangent j u) else 0 := by
  rw [hl.record, hl.record]
  cases hl with
  | slot y =>
    change _ = if t = z then u.slots y else 0
    rw [← (hasDerivAt_affine (j.base.slots y) (u.slots y) 0).deriv]
    exact spike hz ht (fun a => (line j u a).slots y) (h.slots y).left
  | metric x hx =>
    exact spike hz ht (fun a => (line j u a).pull x) (h.pull hx.1).left
  | amp | phase | target =>
    simp only [solo, tangent, Pi.zero_apply, sub_self, ite_self]

omit hz in
private lemma model_fit (hv : v.Sound) (phase : ScalF) (hp : COn ⊤ phase v.exterior)
    {f : Plane → ℝ} (hf : CAt ⊤ f 0) (h0 : f 0 = 0) :
    Fit v (fun e => solo (line j u (f e)) phase) where
  base := h.base
  sound := hv
  slots y := (h.slots y).dials hf h0
  metric x hx := (h.pull hx.1).dials hf h0
  phase x hx := (hp x hx).snd'
  amp _ _ _ := contDiffAt_const
  target _ := contDiffAt_const
  shape := by rw [h0, line_zero]; rfl
  pull := by rw [h0, line_zero]; exact fun _ _ => rfl

private lemma model_tick (phase : ScalF) (hx : x ∈ Cyl.tube 1) :
    quotePort j (fun e => solo (line j u (z.mono e)) phase) z x -
      quotePort j (fun _ => solo (line j u 0) phase) z x =
      vel (fun t => mark (line j u t)) x := by
  have hc (f : Plane → ℝ) (hf : Tendsto f (𝓝 0) (𝓝 0)) :
      quotePort j (fun e => solo (line j u (f e)) phase) z x =
        plotCoeff z (fun e => mark (line j u (f e)) x) :=
    plotCoeff_congr _ ((hf.eventually (h.solo_output x phase)).mono fun _ he => he _)
  have ht : Tendsto z.mono (𝓝 0) (𝓝 0) := by
    have hm := (z.mono_c (k := 0)).continuous.continuousAt (x := 0)
    rwa [ContinuousAt, vanish hz] at hm
  rw [hc _ ht, hc (fun _ => 0) tendsto_const_nhds,
    spike hz le_rfl (fun a => mark (line j u a) x) (h.mark_joint hx).left, ite_eq_left rfl]
  rfl

/-- If plotted input coefficients agree up to a given tick payload
(only a tangent difference at the tick itself, lag allowed as usual),
output difference there is the velocity of actual ports. -/
lemma increment {a b : Feed c} (ha : Fit v a) (hb : Fit v b)
    (phase : ScalF) (ha0 : a 0 = solo j.base phase)
    (change_in : ∀ t ≤ z, ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : Sample c → E), Tap v full z t L →
      L (record a t) - L (record b t) = if t = z then L (tangent j u) else 0)
    (hx : x ∈ Cyl.tube 0.8) :
    quotePort j a z x - quotePort j b z x = vel (fun t => mark (line j u t)) x := by
  have hp : COn ⊤ phase v.exterior := by
    have h0 : phase = (a 0).phase := by rw [ha0]; rfl
    rw [h0]
    exact fun _ hx => (ha.phase _ hx).right
  -- Compare the two given plots plus the two explicit models.
  let base : Feed c := fun _ => solo (line j u 0) phase
  let tip : Feed c := fun e => solo (line j u (z.mono e)) phase
  let q : Option (Fin 3) → Feed c := fun i =>
    i.elim tip (Fin.cases a (Fin.cases b (fun _ => base)))
  have hfit (i) : Fit v (q i) := by
    cases i with
    | none => exact h.model_fit ha.sound phase hp z.mono_c.contDiffAt (vanish hz)
    | some i =>
      refine Fin.cases ?_ ?_ i
      · exact ha
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact hb
        · exact fun _ => h.model_fit ha.sound phase hp (CAt.const 0) rfl
  have band : Band v (Blend.tripod z hz) full z q := by
    refine ⟨hfit, ?_⟩
    intro t ht _ _ _ L hl
    refine (Blend.tripod_rel ..).mpr ⟨fun hlt => ?_, fun he => ?_, ?_⟩
    · exact sub_eq_zero.mp ((change_in t ht L hl).trans (ite_eq_right hlt.ne))
    · change L (record a t) = L (record base t)
      rw [he, record_zero, record_zero, ha0]
      simp only [base, line_zero]
    · exact (change_in t ht L hl).trans (h.model_delta hz phase ht hl).symm
  have hx' : Room full x := room hx trivial
  have delta := ((Blend.tripod_rel ..).mp (band.quotePort le_rfl hx')).2.2
  exact delta.trans (h.model_tick hz phase (interior_subset hx'.int))

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Booth
