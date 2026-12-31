module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelPort
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RRays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RecoveryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalCap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WideNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.ModelCottonDivision
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Recovery: spacetime and Wide estimates

This finishes recovery (last step of incoming realization). For an input
as in `RecoveryIn`, we have the perturbed section and estimates by
`Recovery.Base`. The conformal Cartan equations give a physical solution in
the cap. By the results of `Global.Cap` this results in the desired
retarded property. We also show that the recovered data lie in the
desired neighborhood with respect to Wide topology.

The Wide estimates use the late-end coordinates: on a scaled annulus of
the marked slice the marking then reduces to one fixed marking. The
estimates for scaled Cartan fields pass directly to the data (given the
natural scaling transformation of the induced data and their description
as smooth functions of finite jets).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter _root_.Matrix Cartan Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {r : Rig}

def physical (A : Conn) (I : V 4 → V 6) := phys (toMetric A) (omegaOf I)

def sliceData (g : V 4 → Mat 4 4) (σ : V 3 → V 4) : Data := (Lor.ofSlice g).data σ

/-- Recovered datum. -/
def datum (r : Rig) (A : Conn) (I : V 4 → V 6) : Data := sliceData (physical A I) r.σ

/-! ## Obtaining the physical cap -/

section
variable {A : Conn} {I : V 4 → V 6}

namespace CapSolution
variable (h : CapSolution r A I)
include h

lemma vertex : metric (A 0) = eta 4 := (h.metric_eq origin_scri).trans h.rig.g_tip

lemma tip [GeometryAPI] :
    fderiv ℝ (omegaOf I) 0 = 0 ∧ ∃ c : ℝ, c < 0 ∧ ∀ i j : Fin 4,
      pd i (pd j (omegaOf I)) 0 = c * eta 4 i j := by
  have hr := h.rig
  have hz := hr.lower origin_scri
  have ha := h.reg hz
  have hi := h.sectionAt hz
  obtain ⟨c, hc, hc'⟩ := hr.I_tip
  have hI := (h.trace origin_scri).trans hc'
  have hp (i : Fin 4) : pd i (omegaOf I) 0 = 0 := by
    rw [hi.pd_eq, hI, pair_smul_left, ha.good.basis.orth, mul_zero]
  constructor
  · ext v
    rw [← grad_dot, show grad (omegaOf I) 0 = 0 from funext hp, zero_dotProduct]
    rfl
  have hx : 0 ∈ closure (interior {z | Vac A I 0 z}) :=
    closure_mono (interior_mono (fun _ hy => h.vac hy)) (hr.dense_interior hz)
  have he := (vac_boundary (ha.of_le (by decide))
    (hi.cd.of_le (by decide)) hx).2.2.2.1
  rw [hI, pair_smul_left, ha.good.basis.unit, mul_one, h.vertex, h.zero origin_scri,
    zero_smul, add_zero, ← neg_smul] at he
  refine ⟨-c, neg_neg_of_pos hc, fun i j => ?_⟩
  simpa [Coord.hessian, hp] using congrArg (fun g : Mat 4 4 => g i j) he

end CapSolution

open News G

lemma Rig.Good.seal [IntegralAPI] {k : Reference} (hr : r.Good) (h : k.Valid r) :
    Alt.Seal r k k.f r.A0 r.I0 := by
  have d := HasDecay.of_four h.smooth h.control
  obtain ⟨ha, hp, hs, hd⟩ := IntegralAPI.integrate d
  exact ⟨hr.cap, h, d, fun p hm => (h.reference ha hp hs hd p hm).1,
    fun p hm => (h.reference ha hp hs hd p hm).2⟩

namespace Alt.Seal

def collar (r : Rig) (k : Reference) (A : Conn) (I : V 4 → V 6) : News.Collar where
  g := toMetric A
  Ω := omegaOf I
  z := k.z
  U := interior {z | ContDiffAt ℝ ∞ (toMetric A) z ∧ Sliced (toMetric A z) ∧
    ContDiffAt ℝ ∞ (omegaOf I) z ∧ (z ∈ inside → z ∈ interior r.K)}

variable [GAPI] {f : News} {k : Reference} (h : Seal r k f A I)
include h

lemma round :
    Round (toMetric A) (omegaOf I) k.z k.w k.v ∧ Shear (toMetric A) k.z k.w k.v (dataS f) := by
  suffices ∀ p ∈ cyl, RoundAt (toMetric A) (omegaOf I) k.z k.w k.v p ∧
      ShearAt (toMetric A) k.z k.w k.v (dataS f) p from
    ⟨fun p hp => (this p hp).1, fun p hp => (this p hp).2⟩
  intro p hp
  have hz := (h.ref.parametrizes.bij.1 hp).1
  have a := h.rig.lower hz
  refine GAPI.mark_of_config hp (mem_of_superset self_mem_nhdsWithin h.config) (h.normal _ a).k ?_
  rw [h.ref.L_eq _ hp, ← h.trace hz]
  exact ⟨rfl, rfl, scale_deriv (h.reg a).good (h.sectionAt a).diff (h.parallel _ a)⟩

lemma cap [GeometryAPI] : (collar r k A I).Cap f r.K r.F r.σ r.wall := by
  let C := collar r k A I
  have hr := h.rig
  have hpos : ∀ z ∈ r.K, z ∈ inside → 0 < omegaOf I z :=
    fun _ hz hi => h.positive _ ⟨hz, hi⟩
  have hU {z} (hz : z ∈ r.K) (hi : ∀ᶠ x in 𝓝 z, x ∈ inside → x ∈ interior r.K) : z ∈ C.U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h.regular _ hz, h.cd _ hz, hi] with x ha hi hx
    exact ⟨cd_metric ha.1.cd, ha.2, cd_omegaOf hi, hx⟩
  have hin : C.body ⊆ interior r.K := fun _ hz => (interior_subset hz.1).2.2.2 hz.2
  have sub := hin.trans interior_subset
  have hout : interior r.K ⊆ C.body := by
    intro z hz
    refine ⟨hU (interior_subset hz) ?_, (hr.interior_iff.mp hz).2.1⟩
    filter_upwards [isOpen_interior.mem_nhds hz] with _ hy _ using hy
  have valid : C.Valid f := {
    isOpen := isOpen_interior
    sub := fun _ hz => hU (hr.lower hz) (hr.scri_interior hz)
    cdG := fun _ hz => (interior_subset hz).1.contDiffWithinAt
    sliced := fun _ hz => (interior_subset hz).2.1
    cdΩ := fun _ hz => (interior_subset hz).2.2.1.contDiffWithinAt
    positive := fun _ hz => hpos _ (sub hz) hz.2
    zero := fun _ hz => h.zero hz
    flat := h.vertex
    critical := h.tip.1
    hessian := h.tip.2
    parametrizes := h.ref.parametrizes
    mark := ⟨_, _, _, h.round.1, h.round.2, h.decay.shear_spec.2⟩
    vacuum _ hz := h.ricci (hin hz)
  }
  change C.Cap _ _ _ _ _
  refine {
    toValid := valid
    lower := hr.lower
    body_sub := sub
    compact := hr.compact
    cont := fun _ hz => (cd_metric (h.reg hz).cd).continuousAt.continuousWithinAt
    sliced_cap := fun _ hz => h.sliced hz
    wall := hr.wall_pos
    cdF := fun _ hz => (hr.cd_F _ (hr.sub hz)).of_le (by simp)
    before := fun _ hz => (hr.interior_iff.mp (hin hz)).2.2
    F_pos := hr.F_pos
    boundary := fun _ hz hF => (hr.scri_or_inside hz).imp_right fun hi =>
      hout (hr.interior_iff.mpr ⟨hz, hi, hF⟩)
    temporal z hz hf v hv ne := by
      simpa [grad_dot] using h.temporal _ hz hf v hv ne
    end_barrier := ?_
    surface := hr.surface
    cd := hr.cd_σ
    embedding := hr.embedding
    rank := hr.rank
  }
  obtain ⟨B, u, hu, hb⟩ := h.barrier
  refine ⟨B, u, hu, fun z hz ht => ?_, fun ε hε => ?_⟩
  · obtain ⟨hbz, -, cd, ht⟩ := hb _ (sub hz) hz.2 ht
    exact ⟨hbz, valid.temporalAt hz (cd.of_le (by simp)) (fun v hv ne => grad_dot .. ▸ ht v hv ne)⟩
  · refine ⟨max u (topTime - ε / 100), max_lt hu (by linarith only [hε]), fun z hz ht => ?_⟩
    rw [max_lt_iff] at ht
    exact (hb _ (sub hz) hz.2 ht.1).2.1.trans (by linarith only [ht.2])

end Alt.Seal
end

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

lemma smoothVac_dev [SurfaceAPI] {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}
    (h : g.Dev M σ) : (g.data σ).SmoothVac where
  cd := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (h.toRegular.contDiffAt_first (h.cd.cdAt univ_mem) (h.mem x)).prodMk
      (h.toRegular.contDiffAt_dataK (h.cd.cdAt univ_mem) (h.mem x) (h.spacelike x))
  vac x := by
    have hx := h.mem x
    have cd := h.cd.cdAt (x := x) univ_mem
    have hp := h.spacelike x
    obtain ⟨hc, hd⟩ := (h.toRegular.of_le (by decide)).constraints
      (cd.of_le (by decide)) hx hp (h.ricci _ hx)
    exact ⟨⟨hp, (h.toRegular.of_le (by decide)).second_symm (cd.of_le (by decide)) hx _⟩, hc, hd⟩

/-! ## Data as a smooth profile

Freeze a marking σ. As a function of position, A,I at marked position and
physical metric derivative at marked position, the data are smooth near
any good inputs. We will apply this at bulk points and on scaled shells.
-/

lemma data_eq [SurfaceAPI] (g : V 4 → Mat 4 4) (σ : V 3 → V 4) (x : V 3) :
    sliceData g σ x = (Coord.pullback σ g x,
      Coord.second g σ x ((Cone.ofSlice (g (σ x))).normal (jacmat σ x))) := by
  rw [sliceData, Lor.data, Lor.dataK, Lor.flat_second, Lor.flat_first, jacmat_eq_jac]
  rfl

def physicalAt (v : Fiber × V 6) : Mat 4 4 := (v.2 0)⁻¹ ^ 2 • metric v.1

lemma cd_physicalAt (v : Fiber × V 6) (hv : v.2 0 ≠ 0) :
    ContDiffAt ℝ ∞ physicalAt v := by
  have hc : ContDiffAt ℝ ∞ (fun x => x.2 0) v := contDiffAt_pi.mp contDiffAt_id.snd 0
  exact ((hc.inv hv).pow 2).smul (cd_metric contDiffAt_id.fst)

namespace Profile

abbrev Dg := V 4 →L[ℝ] Mat 4 4

def gamma (g : Mat 4 4) (d : Dg) (v w : V 4) : V 4 :=
  let p := fun i => d (Pi.single i 1)
  let Γ := fun i j k =>
    2⁻¹ * ∑ l, g⁻¹ i l * (p j k l + p k j l - p l j k)
  fun i => ∑ j, ∑ k, Γ i j k * v j * w k

lemma cd_gamma {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {g : E → Mat 4 4} {d : E → Dg} {v w : E → V 4}
    (hg : ContDiffAt ℝ ∞ g x) (hne : (g x).det ≠ 0) (hd : ContDiffAt ℝ ∞ d x)
    (hv : ContDiffAt ℝ ∞ v x) (hw : ContDiffAt ℝ ∞ w x) :
    ContDiffAt ℝ ∞ (fun z => gamma (g z) (d z) (v z) (w z)) x := by
  have hp (i j k : Fin 4) : ContDiffAt ℝ ∞ (fun z => d z (Pi.single i 1) j k) x :=
    contDiffAt_matrix.mp (hd.clm_apply contDiffAt_const) j k
  refine contDiffAt_pi.mpr (fun i => ContDiffAt.sum (fun j _ => ContDiffAt.sum (fun k _ =>
    ContDiffAt.mul (ContDiffAt.mul ?_ (contDiffAt_pi.mp hv j)) (contDiffAt_pi.mp hw k))))
  exact contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
    (contDiffAt_matrix.mp (hg.matrix_inv hne) i l).mul
      (((hp j k l).add (hp k j l)).sub (hp l j k)))

abbrev Params := ((Fiber × V 6) × Dg) × V 3

def read (σ : V 3 → V 4) (p : Params) : Mat 3 3 × Mat 3 3 :=
  let g := physicalAt p.1.1
  let x := p.2
  let J := jacmat σ x
  let n := (Cone.ofSlice g).normal J
  (pull g J, of fun i j => -bil g n
    (pd i (pd j σ) x + gamma g p.1.2 (pd i σ x) (pd j σ x)))

lemma cd_read {p : Params} {σ : V 3 → V 4} (hc : ContDiffAt ℝ ∞ σ p.2)
    (hne : p.1.1.2 0 ≠ 0) (hs : Sliced (physicalAt p.1.1))
    (hp : (pull (physicalAt p.1.1) (jacmat σ p.2)).PosDef) :
    ContDiffAt ℝ ∞ (read σ) p := by
  have hg : ContDiffAt ℝ ∞ (fun q => physicalAt q.1.1) p :=
    (cd_physicalAt _ hne).comp (f := fun q => q.1.1) p contDiffAt_id.fst.fst
  have hj : ContDiffAt ℝ ∞ (fun q => jacmat σ q.2) p :=
    (hc.jacmat le_rfl).comp _ contDiffAt_id.snd
  have hn := Cone.contDiffAt_normal (hg.continuousAt.tendsto.cone_ofSlice hs
    (.of_forall fun _ => (isSymm_metric _).smul _)) hg hj hs.good hp
  refine (hg.pull hj).prodMk (contDiffAt_matrix.mpr fun i j => (hg.bil hn ?_).neg)
  exact (((hc.pd j le_rfl).pd i le_rfl).comp _ contDiffAt_id.snd).add
    (cd_gamma hg hs.det_ne contDiffAt_id.fst.snd
      ((hc.pd i le_rfl).comp _ contDiffAt_id.snd) ((hc.pd j le_rfl).comp _ contDiffAt_id.snd))

lemma data_read [SurfaceAPI] (σ : V 3 → V 4) (A : Conn) (I : V 4 → V 6) (x : V 3) :
    sliceData (physical A I) σ x =
      read σ (((A (σ x), I (σ x)), fderiv ℝ (physical A I) (σ x)), x) := by
  rw [data_eq]
  rfl

lemma data_jet [SurfaceAPI] {x : Hy (V 3)} {x₀ : V 3} {ε : Hy ℝ}
    {σ : V 3 → V 4} {A B : Hy Conn} {I J : Hy (V 4 → V 6)} {a : Fiber} {i : V 6}
    (hx : Near (𝓝 x₀) x) (hc : ContDiffAt ℝ ∞ σ x₀)
    (ha : CloseJet ε A B (σ x) a) (hi : CloseJet ε I J (σ x) i)
    (hne : i 0 ≠ 0) (hs : Sliced (physicalAt (a, i)))
    (hp : (pull (physicalAt (a, i)) (jacmat σ x₀)).PosDef) :
    AllJetAt .base ε (sliceData (physical A I) σ - sliceData (physical B J) σ) x := by
  have h := ha.prodMk hi
  obtain ⟨w, hw⟩ := (h.map (cd_physicalAt (a, i) hne)).with_fderiv
  have hx' := CloseJet.refl h.tiny (JetShadow.of_std hx contDiffAt_id)
  have hpair := ((h.prodMk hw).precomp (JetShadow.of_std hx hc).jet).prodMk hx'
  have hread := hpair.map (cd_read (p := (((a, i), w), x₀)) hc hne hs hp)
  refine (hread.congr ?_ ?_).diff <;>
    exact .of_forall (.of_forall fun z => data_read σ _ _ z)

end Profile

/-! ## Constant scaling of the data -/

def dil (s : ℝ) (x : V 3) : V 3 := s • x

lemma jac_dil (s : ℝ) (x : V 3) : jacmat (dil s) x = s • (1 : Mat 3 3) := by
  rw [← jacmat_id (z := x)]
  ext i j
  have hd : fderiv ℝ (dil s) x = s • ContinuousLinearMap.id ℝ _ :=
    ((hasFDerivAt_id x).const_smul s).fderiv
  simp [jacmat, pd, hd]

lemma cd_dil (s : ℝ) (x : V 3) (k : ℕ∞ω) : ContDiffAt ℝ k (dil s) x :=
  contDiffAt_id.const_smul s

/-- Data in units of s (≫1). -/
def zoomData (s : ℝ) (D : Data) : Data :=
  fun x => ((D (dil s x)).1, s • (D (dil s x)).2)

section

variable [SurfaceAPI] {g g' : V 4 → Mat 4 4} {σ μ : V 3 → V 4} {x : V 3}

lemma data_positive (h : (sliceData g σ).SmoothVac) (x : V 3) :
    (pull (g (σ x)) (jacmat σ x)).PosDef := by
  have : (sliceData g σ x).1.PosDef := (h.vac x).pos
  rw [data_eq] at this
  exact this

lemma data_congr (he : σ =ᶠ[𝓝 x] μ) : sliceData g σ x = sliceData g μ x := by
  exact Prod.ext (Lor.first_congr (.refl ..) he) (Lor.dataK_congr (.refl ..) he)

lemma data_scale {d : ℝ} (hd : 0 < d) (hs : Sliced (g (σ x)))
    (hp : (pull (g (σ x)) (jacmat σ x)).PosDef) :
    sliceData ((d ^ 2) • g) σ x = ((d ^ 2) • (sliceData g σ x).1, d • (sliceData g σ x).2) := by
  have hd' := sq_pos_of_pos hd
  rw [data_eq, data_eq]
  simp only [Coord.pullback, Pi.smul_apply, smul_pull, Cone.ofSlice_smul hd',
    hs.good.normal_scale hp hd', Real.sqrt_sq hd.le]
  congr 1
  ext
  simp only [Coord.second, Coord.acc, Coord.along, Coord.christApply_smul hd'.ne',
    of_apply, Pi.smul_apply, smul_bil, bil_smul_left, Matrix.smul_apply, smul_eq_mul]
  field_simp

variable [SecondAPI]

lemma data_dil {s : ℝ} (hs : 0 < s)
    (hg : Coord.IsMetricAt 1 g (σ (dil s x))) (h : Sliced (g (σ (dil s x))))
    (hc : ContDiffAt ℝ 2 σ (dil s x))
    (hp : (pull (g (σ (dil s x))) (jacmat σ (dil s x))).PosDef) :
    sliceData g (σ ∘ dil s) x = (s ^ 2) • sliceData g σ (dil s x) := by
  have he := cd_dil s x 2
  have hd : (jacmat (dil s) x).det ≠ 0 := by
    rw [jac_dil, det_smul, det_one]
    positivity
  rw [data_eq, data_eq, Coord.pullback, Coord.pullback, Function.comp_apply,
    jacmat_comp (hc.differentiableAt (by decide)) (he.differentiableAt (by decide)),
    pull_mul, h.good.normal_precomp hp hd,
    Coord.second_precomp hg hc he (h.good.normal_spec hp).2.2, jac_dil,
    pull_smul, pull_one, pull_smul, pull_one]
  rfl

lemma data_ambient {Φ : V 4 → V 4} (hg : Coord.IsMetricAt 1 g (Φ (μ x)))
    (hs : Sliced (g (Φ (μ x))))
    (hc : ContDiffAt ℝ 2 μ x) (hΦ : ContDiffAt ℝ 2 Φ (μ x))
    (hd : (jacmat Φ (μ x)).det ≠ 0)
    (he : g' =ᶠ[𝓝 (μ x)] Coord.pullback Φ g)
    (ho : Cone.ofSlice (g' (μ x)) =
      (Cone.ofSlice (g (Φ (μ x)))).pull (jacmat Φ (μ x)))
    (hp : (sliceData g (Φ ∘ μ) x).1.PosDef) :
    sliceData g' μ x = sliceData g (Φ ∘ μ) x := by
  have hj := jacmat_comp (hΦ.differentiableAt (by decide)) (hc.differentiableAt (by decide))
  rw [data_eq, Coord.pullback, Function.comp_apply, hj] at hp
  rw [data_eq, data_eq, ← Coord.second_postcomp hg hc hΦ hd he, ho,
    hs.good.normal_pull hd hp, Coord.pullback, Coord.pullback, Function.comp_apply, hj,
    pull_mul, he.eq_of_nhds, Coord.pullback]

/-- Zoom lemma: `μ` marks the same surface as `σ` after an ambient diffeomorphism
and a dilation. If `g'` is the appropriately scaled metric in the new ambient
coordinates, its data at `μ` give exactly the zoomed data at `σ`. -/
lemma data_zoom {Φ : V 4 → V 4} {d : ℝ} (hd : 0 < d)
    (hg : Coord.IsMetricAt 1 g (Φ (μ x))) (hs : Sliced (g (Φ (μ x))))
    (hv : (sliceData g σ).SmoothVac) (hc : ContDiff ℝ ∞ σ)
    (hm : ContDiffAt ℝ 2 μ x) (hΦ : ContDiffAt ℝ 2 Φ (μ x))
    (hj : (jacmat Φ (μ x)).det ≠ 0)
    (hcomp : Φ ∘ μ =ᶠ[𝓝 x] σ ∘ dil d⁻¹)
    (he : g' =ᶠ[𝓝 (μ x)] Coord.pullback Φ ((d ^ 2) • g))
    (ho : Cone.ofSlice (g' (μ x)) =
      (Cone.ofSlice ((d ^ 2) • g (Φ (μ x)))).pull (jacmat Φ (μ x))) :
    zoomData d⁻¹ (sliceData g σ) x = sliceData g' μ x := by
  have hz : σ (dil d⁻¹ x) = Φ (μ x) := hcomp.eq_of_nhds.symm
  have hd' := sq_pos_of_pos hd
  have hg' := hg.smul hd'.ne'
  have hs' := hs.smul hd'
  have hp := data_positive hv (dil d⁻¹ x)
  have eq : sliceData ((d ^ 2) • g) (Φ ∘ μ) x = zoomData d⁻¹ (sliceData g σ) x := by
    rw [data_congr hcomp, data_dil (by positivity) (hz.symm ▸ hg') (hz.symm ▸ hs')
      (hc.contDiffAt.of_le (by decide)), data_scale hd (hz.symm ▸ hs) hp]
    · ext <;> simp [zoomData] <;> field_simp
    · rw [Pi.smul_apply, smul_pull]; exact hp.smul hd'
  rw [data_ambient hg' hs' hm hΦ hj he ho, eq]
  rw [eq]; exact (hv.vac _).pos

end

/-! ## Bulk and tail data estimates -/

namespace Annulus

def inv (x : V 3) := (2 / rad x ^ 2) • x

/-- The fixed marking on scaled shells. -/
def μ : V 3 → V 4 := tx 0 ∘ inv

variable {x : V 3}

lemma μ_time (x : V 3) : μ x 0 = 0 := rfl

lemma cd_inv (hx : x ≠ 0) : ContDiffAt ℝ ∞ inv x :=
  (contDiffAt_const.div ((contDiffAt_rad hx).pow 2)
    (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')).smul contDiffAt_id

lemma cd (hx : x ≠ 0) : ContDiffAt ℝ ∞ μ x :=
  contDiffAt_const.tx (cd_inv hx)

lemma inv_ne (hx : x ≠ 0) : inv x ≠ 0 := by
  have := rad_pos_iff.mpr hx
  exact smul_ne_zero (by positivity) hx

lemma rad_pos (hx : x ≠ 0) : 0 < rad (sp (μ x)) := by
  simpa [μ] using rad_pos_iff.mpr (inv_ne hx)

lemma involutive (hx : x ≠ 0) : inv (inv x) = x := by
  have := rad_pos_iff.mpr hx
  unfold inv
  rw [smul_smul, rad_smul, abs_of_pos (by positivity)]
  convert one_smul ℝ x using 2
  field_simp

lemma μ_dil {d : ℝ} (hd : 0 < d) (x : V 3) :
    μ (dil d⁻¹ x) = d • μ x := by
  simp only [μ, dil, Function.comp_apply, inv, ← tx_smul, mul_zero, smul_smul,
    rad_smul, abs_of_pos (inv_pos.mpr hd), mul_pow, div_eq_mul_inv, mul_inv,
    ← inv_pow]
  congr 2
  field_simp

lemma spacelike (hx : x ≠ 0) {g : Mat 4 4} (hs : Sliced g) :
    (pull g (jacmat μ x)).PosDef := by
  have he : inv ∘ inv =ᶠ[𝓝 x] id :=
    (eventually_ne_nhds hx).mono fun _ hy => involutive hy
  have hd := (cd_inv hx).differentiableAt (by decide)
  have hj := he.jacmat_eq
  rw [jacmat_comp ((cd_inv (inv_ne hx)).differentiableAt (by decide)) hd, jacmat_id] at hj
  have ht : DifferentiableAt ℝ (tx 0) (inv x) := differentiableAt_const _ |>.tx differentiableAt_id
  rw [μ, jacmat_comp ht hd, jacmat_tx_eq_sliceIncl, pull_mul]
  apply hs.sliceIncl_posDef.pull
  intro a b hab
  simpa only [mulVec_mulVec, hj, one_mulVec] using congrArg ((jacmat inv (inv x)).mulVec) hab

end Annulus
open Annulus (μ)

variable {d : Hy ℝ} {x : Hy (V 3)} {x₀ : V 3}

/-- Point on a scaled shell for d infinitesimal. -/
structure Far (d : Hy ℝ) (x : Hy (V 3)) (x₀ : V 3) : Prop where
  pos : Ev (0 < d)
  tiny : d ≺ 1
  near : Near (𝓝 x₀) x
  ne : x₀ ≠ 0

namespace Far

variable (p : Far d x x₀)
include p

lemma ev_ne : Ev (x ≠ 0) := p.near.ev_ne (.const _) p.ne

lemma lower : -rad (sp (μ x₀)) < μ x₀ 0 := by simpa [Annulus.μ_time] using Annulus.rad_pos p.ne

lemma upper (hr : r.Good) : μ x₀ 0 < r.wall * rad (sp (μ x₀)) :=
  mul_pos hr.wall_pos (Annulus.rad_pos p.ne)

lemma tail (hr : r.Good) : TailPoint r d (μ x) (μ x₀) := by
  refine ⟨p.pos, p.tiny, p.ev_ne.mono (fun hx => ?_),
    ⟨Annulus.rad_pos p.ne, p.lower.le, (p.upper hr).le⟩,
    p.near.map_nhds (Annulus.cd p.ne).continuousAt⟩
  have h := Annulus.rad_pos hx
  exact ⟨h, (neg_neg_of_pos h).le, (mul_pos hr.wall_pos h).le⟩

/-- To check germs on scaled shells, just check values. -/
lemma germ {P : Hy (V 3 → Prop)} (h : ∀ y : Hy (V 3), Far d y x₀ → Ev (P y)) :
    Ev (∀ᶠ y in 𝓝 x, P y) := by
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp
    ((eventually_prod_near (l := 𝓝 x₀) P).mpr (fun y hy => h y ⟨p.pos, p.tiny, hy, p.ne⟩))
  filter_upwards [hs, p.near.ev (eventually_eventually_nhds.mpr ht)] with i hi hx
  filter_upwards [hx] with y hy using hst (show (i, y) ∈ s ×ˢ t from ⟨hi, hy⟩)

lemma comp (hr : r.Good) : Ev (r.ζ d ∘ μ =ᶠ[𝓝 x] r.σ ∘ dil d⁻¹) := by
  apply p.germ
  intro y q
  obtain ⟨R, hR⟩ := hr.σ_tail
  have hlt : Ev (d * R < rad y) :=
    ((near_zero_iff.mpr q.tiny).mul (.const R)).ev_lt
      (q.near.map (continuous_rad.tendsto _)) (by simpa using rad_pos_iff.mpr q.ne)
  filter_upwards [q.pos, hlt] with _ hd hy
  have hy' : R < rad (dil d⁻¹ y) := by
    rw [dil, rad_smul, abs_of_pos (by positivity)]
    exact (lt_inv_mul_iff₀ hd).mpr hy
  rw [Function.comp_apply, Function.comp_apply, Rig.ζ, hR _ hy', ← Annulus.μ_dil hd]
  rfl

end Far

section

variable {A : Conn} {I : V 4 → V 6} {d : ℝ}

lemma scale_tail (I : V 4 → V 6) (hd : 0 < d) (y : V 4) :
    (omegaOf (r.tailI I d) y)⁻¹ ^ 2 * d⁻¹ ^ 2 =
      d ^ 2 * (omegaOf I (r.ζ d y))⁻¹ ^ 2 := by
  rw [r.omega_tailI I hd, mul_inv, mul_pow, ← mul_assoc]
  field_simp

lemma physical_pull (hd : 0 < d) (hr : r.Good) {y : V 4} (hy : d • y ∈ r.buffer) :
    physical (r.tailA A d) (r.tailI I d) =ᶠ[𝓝 y]
      Coord.pullback (r.ζ d) ((d ^ 2) • physical A I) := by
  filter_upwards [(continuousAt_id.const_smul d)
    (r.isOpen_buffer.mem_nhds hy)] with x hx
  change d • x ∈ r.buffer at hx
  rw [physical, Coord.pullback, Pi.smul_apply, physical, phys, phys, toMetric, toMetric,
    r.metric_tailA A hd (hr.cd_YZ _ hx), smul_smul, smul_smul, smul_pull, scale_tail I hd]

lemma tail_zoom [SurfaceAPI] [SecondAPI] (hd : 0 < d) (hr : r.Good)
    {x : V 3} (hx : x ≠ 0) (hy : d • μ x ∈ r.buffer)
    (hc : ContDiffAt ℝ ∞ (r.ζ d) (μ x))
    (ha : ContDiffAt ℝ ∞ A (r.ζ d (μ x))) (hi : ContDiffAt ℝ ∞ I (r.ζ d (μ x)))
    (hp : 0 < omegaOf I (r.ζ d (μ x)))
    (ht : SliceTransfer (metric (A (r.ζ d (μ x)))) (metric (r.tailA A d (μ x)))
      (jacmat (r.ζ d) (μ x)) (d⁻¹ ^ 2))
    (hv : (datum r A I).SmoothVac) (he : r.ζ d ∘ μ =ᶠ[𝓝 x] r.σ ∘ dil d⁻¹) :
    zoomData d⁻¹ (datum r A I) x =
      sliceData (physical (r.tailA A d) (r.tailI I d)) μ x := by
  have hs := ht.sliced.smul (sq_pos_of_pos (inv_pos.mpr hp))
  have hg := (((cd_omegaOf hi).inv hp.ne').pow 2).smul (cd_metric ha)
  refine data_zoom hd ⟨hg.of_le (by decide), .of_forall fun _ =>
    (isSymm_metric _).smul _, hs.det_ne⟩ hs hv hr.cd_σ
    ((Annulus.cd hx).of_le (by decide)) (hc.of_le (by decide)) ht.det_ne he
    (physical_pull hd hr hy) ?_
  rw [physical, physical, phys, phys, toMetric, toMetric]
  have hp' : 0 < omegaOf (r.tailI I d) (μ x) := by
    rw [r.omega_tailI I hd] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  rw [smul_smul, Cone.ofSlice_smul (show 0 < d ^ 2 * _ by positivity),
    Cone.ofSlice_smul (sq_pos_of_pos (inv_pos.mpr hp')), ht.cone_eq,
    Cone.scale_scale, Cone.pull_scale, scale_tail I hd]

end

variable {A : Hy Conn} {I : Hy (V 4 → V 6)} {ε : Hy ℝ}

lemma Far.zoom [SurfaceAPI] [SecondAPI] (p : Far d x x₀) (hr : r.Good)
    (hv : Ev ((datum r A I).SmoothVac))
    (hc : Ev (∀ z ∈ r.K, z ∈ inside →
      ContDiffAt ℝ ∞ A z ∧ ContDiffAt ℝ ∞ I z ∧ 0 < omegaOf I z))
    (h : ∀ (y : Hy (V 4)) (y₀ : V 4), TailPoint r d y y₀ →
      Near (𝓝 r.flat) (r.tailA A d y)) :
    Ev (zoomData d⁻¹ (datum r A I) =ᶠ[𝓝 x]
      sliceData (physical (r.tailA A d) (r.tailI I d)) μ) := by
  apply p.germ
  intro x q
  have t := q.tail hr
  filter_upwards [q.pos, q.ev_ne, t.buffer hr, t.cd_ζ hr, t.interior hr q.lower (q.upper hr),
    hc, t.transfer_of_near hr (h _ _ t), hv, q.comp hr] with _ hd hx hy hζ hz hc ht hv he
  obtain ⟨hz, hi, -⟩ := hr.interior_iff.mp hz
  obtain ⟨ha, hi, hp⟩ := hc _ hz hi
  exact tail_zoom hd hr hx hy hζ ha hi hp ht hv he

namespace Perturb

variable [SurfaceAPI] (h : Perturb r A ε I)
include h

lemma datum_bulk (hx : Near (𝓝 x₀) x) (hv : r.data.SmoothVac) :
    AllJetAt .base ε (datum r A I - r.data) x := by
  have hz := (h.σ_mem x₀).1
  have p : CapPoint r (r.σ x) (r.σ x₀) :=
    ⟨.of_forall (h.σ_mem _).1, hz, hx.map_nhds h.cd_σ.continuous.continuousAt⟩
  have hp := h.positive _ ⟨hz, h.σ_inside _⟩
  have hs := (h.sliced _ (h.sub hz)).smul (sq_pos_of_pos (inv_pos.mpr hp))
  have hi := h.σ_interior x₀
  exact Profile.data_jet hx h.cd_σ.contDiffAt (h.close_A p hi) (h.close_I p hi) hp.ne' hs
    (data_positive (g := physical r.A0 r.I0) hv x₀)

/-- Perturbation estimate on scaled shells. Here the scaled reference fields
may also depend on d, but have bounded jets and shadows that give regular
physical and spacelike slice data. -/
lemma datum_tail [SecondAPI] (p : Far d x x₀) (hv : r.data.SmoothVac)
    (hv' : Ev ((datum r A I).SmoothVac)) :
    AllJetAt .base (ε * d ^ (0.62 : ℝ))
      (zoomData d⁻¹ (datum r A I) - zoomData d⁻¹ r.data) x := by
  have hr := h.toGood
  have t := p.tail hr
  have hp : 0 < r.flatI (μ x₀) 0 := by
    rw [Rig.flatI_top, Annulus.μ_time, zero_pow (by decide), sub_zero]
    exact half_pos (sq_pos_of_pos (Annulus.rad_pos p.ne))
  have hs : Sliced (metric r.flat) := hr.flat_metric.symm ▸ sliced_eta _
  have hs' := hs.smul (sq_pos_of_pos (inv_pos.mpr hp))
  apply (Profile.data_jet p.near (Annulus.cd p.ne) (h.close_tailA t p.lower (p.upper hr))
    (h.close_tailI t p.lower (p.upper hr)) hp.ne' hs' (Annulus.spacelike p.ne hs')).congr
  have h₁ := p.zoom (A := r.A0) (I := r.I0) hr (.of_forall hv) (.of_forall fun _ hz hi =>
    ⟨(hr.regular _ (hr.sub hz)).cd, hr.cd_I0 _ (hr.sub hz), hr.positive _ ⟨hz, hi⟩⟩)
    (fun _ _ q => (hr.shadow_tailA q).near)
  have h₂ := p.zoom hr hv' (by
    filter_upwards [h.sol, h.positive_K] with _ s hp z hz hi
    exact ⟨(s.reg hz).cd, (s.sectionAt hz).cd, hp _ hz hi⟩)
    (fun _ _ q => h.near_tailA q)
  filter_upwards [h₂, h₁] with _ h₂ h₁ using h₂.sub h₁

end Perturb

/-! ## Wide summability

We adapt the argument with decay exponent 0.6.
For wide norm smallness, it suffices to have data estimates on all zooms
(`wide_of_zoom`), which in turn follow from estimating in two regimes —
the bulk and the scaled shells in the tail (`wide_small`).
-/

namespace Decay
open Ultra.Extensions

open MeasureTheory WideNorm
open scoped ENNReal

-- Keep zones distinct from NP.zone.

local notation "shell" => WideNorm.zone

def weight (q n : ℕ) : ℝ :=
  (scale n)⁻¹ ^ q * (scale n)⁻¹ ^ (0.6 : ℝ)

lemma weight_pos (q n : ℕ) : 0 < weight q n := by
  have := scale_pos n
  unfold weight
  positivity

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma wt_le {f : V 3 → F} {q j : ℕ} {b : ℝ}
    (h : ∀ n, ∀ x ∈ shell n, jnorm j (f ∘ dil (scale n)) x ≤ b * weight q n) :
    wtSq j (1 + 2 * q) f ≤ decayConst j * ENNReal.ofReal b ^ 2 := by
  refine wtSq_profile fun n x hx i hi => ?_
  have hp := scale_pos n
  have hq : decayRate (1 + 2 * q) = q + 0.6 := by
    unfold decayRate
    push_cast; ring
  rw [hq, ← le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp _), mul_comm _ b,
    ← Real.inv_rpow hp.le, Real.rpow_add (inv_pos.mpr hp), Real.rpow_natCast]
  exact (iteratedFDeriv_le_jnorm hi).trans (h n x hx)

lemma wt_small (j : ℕ) {q : ℕ} {f : Hy (V 3 → F)} (he : ε ≺ 1)
    (h : ∀ (n : Hy ℕ) (x : Hy (V 3)), Ev (x ∈ shell n) →
      AllJetAt .base (ε * weight q n) (f ∘ dil (scale n)) x) :
    Near (𝓝 0) (wtSq j (1 + 2 * q) f) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, fun a ha => ?_⟩
  have hc : Tendsto (fun b => decayConst j * ENNReal.ofReal b ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc := ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.pow (n := 2) (ENNReal.tendsto_ofReal
        (tendsto_id.mono_left (show 𝓝[>] (0 : ℝ) ≤ _ from nhdsWithin_le_nhds))))
      (.inr (const_finite j).ne)
    simpa using hc
  obtain ⟨b, hb, hba⟩ := ((show ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b from self_mem_nhdsWithin).and
    (hc.eventually (gt_mem_nhds ha))).exists
  have hsmall : Ev (∀ n, ∀ x ∈ shell n, jnorm j (f ∘ dil (scale n)) x ≤ b * weight q n) := by
    refine ev_forall.mpr fun n => ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    have ht := (Budget.bound_base.mp (h n x hx j).bound).trans_strict
      (he.mul_bound .rfl (.of_forall (weight_pos q n).ne'))
    filter_upwards [ht.lt_mul hb] with _ hi
    rw [one_mul, abs_of_pos (weight_pos q n)] at hi
    exact (le_abs_self _).trans hi.le
  filter_upwards [hsmall] with _ hi using (wt_le hi).trans_lt hba

variable {D : Hy Data}

lemma wide_of_zoom (he : ε ≺ 1)
    (h : ∀ (n : Hy ℕ) (x : Hy (V 3)), Ev (x ∈ shell n) →
      AllJetAt .base (ε * (scale n)⁻¹ ^ (0.6 : ℝ)) (zoomData (scale n) D) x)
    (j : ℕ) : Near (𝓝 0) (wideSq j D) := by
  rw [← zero_add (0 : ℝ≥0∞)]
  refine (wt_small j (q := 0) (f := D.h) he (fun n x hx => ?_)).add
    (wt_small (j-1) (q := 1) (f := D.k) he (fun n x hx => ?_))
  · simp only [weight, pow_zero, one_mul]
    exact (h n x hx).fst
  · have hd : AllJetAt .base (scale n)⁻¹ (fun _ => (scale n)⁻¹) x :=
      AllJetAt.const (Budget.bound_base.mpr (by simpa [Real.norm_eq_abs] using
        (abs_same (scale n)⁻¹).1))
    refine ((hd.smul (h n x hx).snd).congr ?_).mono (.of_ev_eq ?_)
    · exact .of_forall (.of_forall fun _ => (inv_smul_smul₀ (scale_pos n).ne' _).symm)
    · exact .of_forall (by simp [weight, mul_left_comm])

lemma bounded_zoom {s : Hy ℝ} {a : ℝ}
    (hs : Near (𝓝 a) s) (hx : Near (𝓝 x₀) x)
    (h : AllJetAt .base ε D (dil s x)) :
    AllJetAt .base ε (zoomData s D) x := by
  obtain ⟨c, -, hc⟩ := hs.bounded
  have hs' : AllJetAt .base 1 (fun _ => s) x :=
    .const (Budget.bound_base.mpr (bound_one_iff.mpr
      ⟨c, hc.mono fun hi => by rw [abs_norm]; exact hi.le⟩))
  have hd : AllJetAt .base 1 (dil s) x :=
    (hs'.smul (JetShadow.of_std hx contDiffAt_id).jet).mono (.of_ev_eq (.of_forall (one_mul _)))
  have hh := hd.comp_left h
  exact hh.fst.prodMk ((hs'.smul hh.snd).mono (.of_ev_eq (.of_forall (one_mul _))))

lemma wide_small (he : ε ≺ 1)
    (bulk : ∀ (x : Hy (V 3)) (x₀ : V 3), Near (𝓝 x₀) x → AllJetAt .base ε D x)
    (tail : ∀ (d : Hy ℝ) (x : Hy (V 3)) (x₀ : V 3), Far d x x₀ →
      AllJetAt .base (ε * d ^ (0.6 : ℝ)) (zoomData d⁻¹ D) x)
    (j : ℕ) : Near (𝓝 0) (wideSq j D) := by
  refine wide_of_zoom he (fun n x hx => ?_) j
  obtain ⟨x₀, -, hn⟩ := (isCompact_rad_le 2).exists_near
    (hx.mono fun h => (rad_lt h).le)
  have hp : Ev (0 < (scale n)⁻¹) := .of_forall (inv_pos.mpr (scale_pos _))
  obtain ⟨b, hb, hd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_near
    (x := (scale n)⁻¹)
    (.of_forall ⟨(inv_pos.mpr (scale_pos _)).le, inv_le_one_of_one_le₀ (scale_one_le _)⟩)
  rcases hb.1.eq_or_lt with hz | hz
  · subst b
    have hr : 1 / 2 ≤ rad x₀ := by
      apply (Near.const _).le (hn.map (continuous_rad.tendsto _))
      filter_upwards [hx, hd.ev_lt (.const 1) zero_lt_one] with _ hx hs
      cases heq : n with
      | zero => simp [heq, scale] at hs
      | succ _ =>
        rw [heq] at hx
        exact le_of_lt hx.1
    simpa using tail (scale n)⁻¹ x x₀ ⟨hp, near_zero_iff.mp hd, hn,
      rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hr)⟩
  · have hs : Near (𝓝 b⁻¹) (scale n) := by simpa using hd.inv hz.ne'
    have hl : 1 ≲ (scale n)⁻¹ ^ (0.6 : ℝ) := by
      by_contra h
      exact (Real.rpow_pos_of_pos hz (0.6 : ℝ)).ne' ((hd.map_nhds
        (continuousAt_id.rpow_const (.inl hz.ne'))).unique (near_zero_iff.mpr h))
    apply (bounded_zoom hs hn (bulk _ _ (hs.smul hn))).mono
    exact Budget.bound_base.mpr (by simpa using (Bound.refl ε).mul hl)

end Decay

lemma zoom_sub (s : ℝ) (D D' : Data) :
    zoomData s (D - D') = zoomData s D - zoomData s D' := by
  funext x
  simp [zoomData, smul_sub]

lemma Perturb.wide [SurfaceAPI] [SecondAPI]
    (h : Perturb r A ε I) (hv : Ev ((datum r A I).SmoothVac))
    (hd : r.data.SmoothVac) (j : ℕ) :
    Near (𝓝 0) (wideSq j (datum r A I - r.data)) :=
  Decay.wide_small h.tiny
    (fun _ _ hx => h.datum_bulk hx hd)
    (fun d x x₀ p => by
      simp only [zoom_sub]
      apply (h.datum_tail p hd hv).mono
      refine Budget.bound_base.mpr ((Bound.refl ε).mul ?_)
      apply Bound.of_le (p.pos.mono fun h => Real.rpow_nonneg h.le _)
      filter_upwards [p.pos, (near_zero_iff.mpr p.tiny).ev_lt (.const 1) zero_lt_one] with _ hp hs
      exact Real.rpow_le_rpow_of_exponent_ge hp hs.le (by norm_num)) j

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
