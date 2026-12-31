module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.LaunchSliceData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Reading and recovering curvature tags

For VI §21.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish

set_option autoImplicit false

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology

/-!
## Tag

Marker specification for VI §21.
-/

/-- Line along which we read curvature derivatives. -/
def axis (c : V 3) (t : ℝ) : V 3 := c + t • Pi.single 0 1

lemma axis_zero (c : V 3) : axis c 0 = c := by simp [axis]

lemma axis_tendsto (c : V 3) : Tendsto (axis c) (𝓝 0) (𝓝 c) := by
  nth_rw 2 [← axis_zero c]
  exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt

/-- Near the center `c` the slice metric is Euclidean, the second form has zero
row 0, and the tags are high derivatives of its (1,2) entry along direction 0. -/
structure Tagged {n : ℕ} (c : V 3) (a : V n) (d : Data) : Prop where
  special : ∀ᶠ x in 𝓝 c, d.h x = 1 ∧ d.k x 0 = 0
  tag (i : Fin n) : iteratedDeriv (i.val+1) (fun t => d.k (axis c t) 1 2) 0 = a i

lemma Tagged.congr {n : ℕ} {c : V 3} {a : V n} {d d' : Data} (h : Tagged c a d)
    (e : d' =ᶠ[𝓝 c] d) : Tagged c a d' where
  special := by
    filter_upwards [e,h.special] with x hx s
    simpa only [Data.h, Data.k, hx] using s
  tag i := by
    rw [← h.tag]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [(axis_tendsto c).eventually e] with t ht
    simp only [Data.k,ht]

/-!
## Lip

Local Lipschitz utilities.
-/

section
variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]
  {x : E} {f f' : E → F}

/-- Lipschitz on a neighborhood. -/
def Lip (f : E → F) (x : E) := ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t

lemma Lip.continuousAt (h : Lip f x) : ContinuousAt f x := by
  obtain ⟨_, _, m, l⟩ := h
  exact l.continuousOn.continuousAt m

@[elab_without_expected_type]
lemma Lip.andThen {g : F → G} (hf : Lip f x) (hg : Lip g (f x)) :
    Lip (fun y => g (f y)) x := by
  obtain ⟨_, s, m, l⟩ := hg
  obtain ⟨_, t, n, e⟩ := hf
  exact ⟨_, t ∩ f ⁻¹' s, inter_mem n (e.continuousOn.continuousAt n m),
    l.comp (e.mono inter_subset_left) inter_subset_right⟩

lemma Lip.prodMk {g : E → G} (hf : Lip f x) (hg : Lip g x) :
    Lip (fun y => (f y, g y)) x := by
  obtain ⟨_, _, m, l⟩ := hf
  obtain ⟨_, _, n, e⟩ := hg
  exact ⟨_, _, inter_mem m n, (l.mono inter_subset_left).prodMk (e.mono inter_subset_right)⟩

lemma Lip.congr (hf : Lip f x) (h : f =ᶠ[𝓝 x] f') : Lip f' x := by
  obtain ⟨C, _, m, l⟩ := hf
  refine ⟨C, _, inter_mem m h, ?_⟩
  intro y hy z hz
  rw [← show _ = f' y from hy.2, ← show _ = f' z from hz.2]
  exact l hy.1 hz.1

lemma Lip.pi {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, PseudoMetricSpace (Y i)]
    {g : E → ∀ i, Y i} (h : ∀ i, Lip (fun y => g y i) x) : Lip g x := by
  choose C s m l using h
  refine ⟨Finset.univ.sup C, _, iInter_mem.mpr m, ?_⟩
  intro y hy z hz
  refine edist_pi_le_iff.mpr fun i => ?_
  exact (l i).weaken (Finset.le_sup (f := C) (Finset.mem_univ i))
    (mem_iInter.mp hy i) (mem_iInter.mp hz i)

end

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f : E → F} {g : F → G} {x : E}

lemma lip (h : ContDiffAt ℝ 1 f x) : Lip f x := h.exists_lipschitzOnWith

omit [NormedSpace ℝ E] in
@[elab_without_expected_type]
lemma Lip.post (hf : Lip f x) (hg : ContDiffAt ℝ 1 g (f x)) : Lip (fun y => g (f y)) x :=
  hf.andThen (lip hg)

end

/-!
## Family

Families with locally Lipschitz spatial jets.
Operations needed to evaluate the marker decoder.
Similar to `Man.TendsJet` (`TendsJet`) for plain convergence.
-/

section

open scoped SmoothBranching.FastInstances

variable {P E F G : Type}
  [NormedAddCommGroup P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Jets in the E-variable, Lipschitz in E-variable and P-parameter together
on neighborhoods (germ version; the neighborhoods can depend on order). -/
structure Family (f : P → E → F) (a : P) (x : E) : Prop where
  smooth (n : ℕ) : ∀ᶠ p in 𝓝 (a,x), ContDiffAt ℝ n (f p.1) p.2
  iter (n : ℕ) : Lip (fun p => iteratedFDeriv ℝ n (f p.1) p.2) (a,x)

namespace Family

variable {f : P → E → F} {a : P} {x : E}

lemma fixed [NormedSpace ℝ P] {g : E → F} (h : ContDiffAt ℝ ∞ g x) :
    Family (fun _ => g) a x where
  smooth n := continuous_snd.continuousAt.eventually
    ((contDiffAt_infty.mp h n).eventually (by simp))
  iter n := lip (((contDiffAt_infty.mp h (1+n)).iteratedFDeriv_right
    (i := n) (m := 1) (by simp)).comp _ contDiffAt_snd)

lemma cd (h : Family f a x) : ContDiffAt ℝ ∞ (f a) x :=
  contDiffAt_infty.mpr fun n => (h.smooth n).self_of_nhds

lemma value (h : Family f a x) : Lip (fun p => f p.1 p.2) (a,x) := by
  have := (h.iter 0).post (continuousMultilinearCurryFin0 ℝ E F).contDiff.contDiffAt
  simpa [iteratedFDeriv_zero_eq_comp] using this

lemma deriv (h : Family f a x) :
    Family (fun a => fderiv ℝ (f a)) a x where
  smooth n := (h.smooth (n+1)).mono fun _ hp => hp.fderiv_right (by simp)
  iter n := by
    have := (h.iter (n+1)).post
      (continuousMultilinearCurryRightEquiv' ℝ n E F).contDiff.contDiffAt
    simpa [iteratedFDeriv_succ_eq_comp_right] using this

lemma prodMk {g : P → E → G} (hf : Family f a x) (hg : Family g a x) :
    Family (fun p y => (f p y, g p y)) a x where
  smooth n := ((hf.smooth n).and (hg.smooth n)).mono fun _ h => h.1.prodMk h.2
  iter n :=
    (((hf.iter n).prodMk (hg.iter n)).post
      (ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) F G).contDiff.contDiffAt).congr
      (((hf.smooth n).and (hg.smooth n)).mono fun _ h =>
        (iteratedFDeriv_prodMk h.1 h.2 le_rfl).symm)

private lemma lip_sum {ι : Type} [Fintype ι] {g : P → ι → G}
    (h : ∀ i, Lip (fun p => g p i) a) : Lip (fun p => ∑ i, g p i) a :=
  (Lip.pi h).post (ContDiffAt.sum fun i _ => (contDiff_apply ℝ G i).contDiffAt)

private lemma lip_taylorComp {p : P → FormalMultilinearSeries ℝ E F}
    {q : P → FormalMultilinearSeries ℝ F G}
    (hp : ∀ n, Lip (fun x => p x n) a) (hq : ∀ n, Lip (fun x => q x n) a)
    (n : ℕ) : Lip (fun x => (q x).taylorComp (p x) n) a := by
  apply lip_sum
  intro c
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  have hl := (hq c.length).prodMk (Lip.pi fun i => hp (c.partSize i))
  exact hl.post B.analyticOnNhd_uncurry_of_multilinear.contDiff.contDiffAt

variable [NormedSpace ℝ P]

@[elab_without_expected_type]
lemma andThen {g : P → F → G} (hf : Family f a x) (hg : Family g a (f a x)) :
    Family (fun p y => g p (f p y)) a x := by
  have hl : Lip (fun z => (z.1,f z.1 z.2)) (a,x) :=
    (lip contDiffAt_fst).prodMk hf.value
  have hs (n : ℕ) : ∀ᶠ z in 𝓝 (a,x), ContDiffAt ℝ n (f z.1) z.2 ∧ ContDiffAt ℝ n (g z.1) (f z.1 z.2) :=
    (hf.smooth n).and (hl.continuousAt.eventually (hg.smooth n))
  refine ⟨fun n => (hs n).mono fun z h => h.2.comp _ h.1, fun n => ?_⟩
  have l := lip_taylorComp (a := (a,x))
    (p := fun z => ftaylorSeries ℝ (f z.1) z.2)
    (q := fun z => ftaylorSeries ℝ (g z.1) (f z.1 z.2))
    hf.iter (fun i => hl.andThen (hg.iter i)) n
  apply l.congr
  filter_upwards [hs n] with z h
  exact (iteratedFDeriv_comp h.2 h.1 le_rfl).symm

@[elab_without_expected_type]
lemma post {g : F → G} (hf : Family f a x) (hg : ContDiffAt ℝ ∞ g (f a x)) :
    Family (fun p y => g (f p y)) a x :=
  hf.andThen (fixed hg)

end Family

/-- Iterate differentiation along `X`. -/
noncomputable def thread (X : E → E) (f : E → F) : ℕ → E → F
  | 0 => f
  | n + 1 => fun x => fderiv ℝ (thread X f n) x (X x)

variable [NormedSpace ℝ P] {a : P} {X : P → E → E} {f : P → E → F}

lemma thread_family {x : E} (hX : Family X a x) (hf : Family f a x) (n : ℕ) :
    Family (fun p => thread (X p) (f p) n) a x := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact (ih.deriv.prodMk hX).post (contDiffAt_fst.clm_apply contDiffAt_snd)

lemma thread_curve {c : ℝ → E} (hX : Family X a (c 0)) (hf : Family f a (c 0))
    (hc : ∀ᶠ t in 𝓝 0, HasDerivAt c (X a (c t)) t) (n : ℕ) :
    iteratedDeriv n (f a ∘ c) =ᶠ[𝓝 0] thread (X a) (f a) n ∘ c := by
  induction n with
  | zero => rw [thread, iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    apply ih.deriv.trans
    have s := contDiffAt_infty.mp (thread_family hX hf n).cd 1
    filter_upwards [hc, hc.self_of_nhds.continuousAt.eventually
      (s.eventually (by simp))] with t ht hs
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ ht).deriv

end

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Cartan _root_.Matrix

/-!
## Conn

The canonical tractor connection in local vacuum coordinates, the
lift of a local conformal diffeomorphism, and the Cartan ODE.
Based on `Cartan`.
-/

section

abbrev Field := V 4 → Mat 4 4

def Live (g : Field) (x : V 4) : Prop :=
  ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z ∧ Sliced (g z) ∧ Coord.ricci g z = 0

def tetrad (g : Field) : Field := fun z => sliceCoframe (g z)

/-- Recipe equal to the canonical normal tractor connection in slice coframe
in a Ricci-flat region (Schouten slot replaced by zero). -/
def tractor (g : Field) : Conn := build g (tetrad g) (fun _ => 0)

variable {g : Field} {x : V 4}

namespace Live

variable (h : Live g x)
include h

lemma eventually : ∀ᶠ z in 𝓝 x, Live g z := eventually_eventually_nhds.mpr h

lemma cd : ContDiffAt ℝ ∞ g x := h.self_of_nhds.1
lemma sliced : Sliced (g x) := h.self_of_nhds.2.1

lemma framed : Framed g (tetrad g) ∞ x :=
  Framed.slice h.cd (h.mono fun _ hz => hz.2.1)

lemma metric : Cartan.metric (tractor g x) = g x := h.framed.build_metric _

variable [GeometryAPI]

lemma reg : Regular (tractor g) ∞ x :=
  GeometryAPI.regular_build (h.framed.of_le (by simp)) contDiffAt_const

lemma good : Good (tractor g x) := h.reg.good

lemma da : DifferentiableAt ℝ (tractor g) x := h.reg.cd.differentiableAt (by decide)

lemma normal : Normal (tractor g) x := by
  apply (GeometryAPI.normal_canon (h.framed.of_le (by decide))).congr
  filter_upwards [h] with z hz
  have e : Coord.schouten g z = 0 := by
    simp [Coord.schouten, Coord.scalar, hz.2.2]
  unfold tractor canon build
  rw [e]

end Live

/-! ### Dependence on parameters -/

private def gamma (p : Mat 4 4 × (Fin 4 → Mat 4 4)) : T3 4 :=
  fun i j k => 2⁻¹ * ∑ l, (p.1)⁻¹ i l * (p.2 j k l + p.2 k j l - p.2 l j k)

private lemma cd_gamma {p : Mat 4 4 × (Fin 4 → Mat 4 4)} (h : p.1.det ≠ 0) :
    ContDiffAt ℝ ∞ gamma p := by
  have e := contDiffAt_pi.mp (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := p))
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    contDiffAt_pi.mpr fun k => contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  exact ((contDiffAt_fst.matrix_inv h).matrix_elem i l).mul
    ((((e j).matrix_elem k l).add ((e k).matrix_elem j l)).sub ((e l).matrix_elem j k))

section

variable {n : ℕ} {g : V n → Field} {b : V n}

lemma Family.grad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V n → V 4 → E} (h : Family f b x) :
    Family (fun a z i => pd i (f a) z) b x :=
  h.deriv.post (contDiffAt_pi.mpr fun _ => contDiffAt_id.clm_apply contDiffAt_const)

lemma Family.tractor (h : Family g b x) (hg : Live (g b) x) :
    Family (fun a => Distinguish.tractor (g a)) b x := by
  have hd := hg.framed.isMetricAt.det_ne
  have m : Family (fun a => tetrad (g a)) b x :=
    h.post hg.sliced.contDiffAt_sliceCoframe
  have gma : Family (fun a => Coord.christ (g a)) b x :=
    (h.prodMk h.grad).post (cd_gamma hd)
  exact ((h.prodMk m).prodMk (gma.prodMk m.grad)).post
    (cd_buildSlot contDiffAt_fst.fst hd contDiffAt_fst.snd hg.framed.det
      contDiffAt_const contDiffAt_snd.fst contDiffAt_snd.snd)

end

/-! ### Lift of conformal embedding -/

/-- Conformal map near x (between live metrics). -/
structure Germ (g k : Field) (f : V 4 → V 4) (x : V 4) : Prop where
  src : Live g x
  tgt : Live k (f x)
  rel : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z ∧ (jacmat f z).det ≠ 0 ∧
    ∃ c : ℝ, 0 < c ∧ Coord.pullback f k z = c ^ 2 • g z

def scale (g k : Field) (f : V 4 → V 4) (x : V 4) : ℝ :=
  (√(Coord.pullback f k x 1 1 / g x 1 1))⁻¹

def gauge (g k : Field) (f : V 4 → V 4) :=
  gaugeLift (pullback (tractor k) f) (tractor g) (scale g k f)

namespace Germ

variable {k : Field} {f : V 4 → V 4} (h : Germ g k f x)
include h

lemma cd : ContDiffAt ℝ ∞ f x := h.rel.self_of_nhds.1
lemma det : (jacmat f x).det ≠ 0 := h.rel.self_of_nhds.2.1
lemma df : DifferentiableAt ℝ f x := h.cd.differentiableAt (by decide)

lemma eventually : ∀ᶠ z in 𝓝 x, Germ g k f z := by
  filter_upwards [h.src.eventually, h.cd.continuousAt.eventually h.tgt.eventually,
    eventually_eventually_nhds.mpr h.rel]
  exact fun _ => Germ.mk

private lemma scaling :
    ContDiffAt ℝ ∞ (scale g k f) x ∧ scale g k f x ≠ 0 ∧
    metric (tractor g x) = scale g k f x ^ 2 • metric (pullback (tractor k) f x) := by
  obtain ⟨c,hc,he⟩ := h.rel.self_of_nhds.2.2
  have hd : 0 < g x 1 1 := h.src.sliced.sliceMetric_posDef.diag_pos (i := 0)
  have eq : Coord.pullback f k x 1 1 / g x 1 1 = c ^ 2 := by
    rw [he, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hd.ne']
  refine ⟨?_, ?_⟩
  · have s : ContDiffAt ℝ ∞ (Coord.pullback f k) x :=
      (h.tgt.cd.comp _ h.cd).pull (h.cd.jacmat (by simp))
    have hp : 0 < Coord.pullback f k x 1 1 / g x 1 1 := by rw [eq]; positivity
    exact (((s.matrix_elem 1 1).div (h.src.cd.matrix_elem 1 1) hd.ne').sqrt hp.ne').inv
      (Real.sqrt_pos.2 hp).ne'
  · rw [h.src.metric, metric_pullback, h.tgt.metric, ← Coord.pullback, scale, eq,
      Real.sqrt_sq hc.le, inv_pow, he, inv_smul_smul₀ (pow_ne_zero _ hc.ne')]
    exact ⟨inv_ne_zero hc.ne', rfl⟩

variable [GeometryAPI]

lemma reg : Regular (pullback (tractor k) f) ∞ x :=
  h.tgt.reg.pullback (h.cd.of_le (by simp)) h.det

lemma isGauge : IsGauge (gauge g k f x) :=
  liftPoint_isGauge h.reg.good h.scaling.2.1 h.src.good h.scaling.2.2 _

lemma gauge_cd : ContDiffAt ℝ ∞ (gauge g k f) x :=
  cd_gaugeLift h.reg h.src.reg (h.scaling.1.of_le (by simp)) h.scaling.2.1

variable [GaugeAPI]

lemma normal : Normal (pullback (tractor k) f) x :=
  normal_pullback (h.tgt.reg.of_le (by decide)) (h.cd.of_le (by decide)) h.det h.tgt.normal

lemma intertwine :
    changeGauge (pullback (tractor k) f) (gauge g k f) x = tractor g x :=
  lift_normal (h.reg.of_le (by decide)) (h.src.reg.of_le (by decide))
    (h.scaling.1.of_le (by decide)) h.scaling.2.1
    (h.eventually.mono fun _ h => h.normal)
    (h.eventually.mono fun _ h => h.src.normal)
    (h.eventually.mono fun _ h => h.scaling.2.2)

/-- Read source curvature from target curvature, first derivatives and gauge. -/
lemma curvature (i j : Fin 4) :
    F (tractor g) x i j =
      gauge g k f x *
        (∑ a, ∑ b, (pd i f x a * pd j f x b) • F (tractor k) (f x) a b) *
      adj (gauge g k f x) := by
  rw [← F_congr (h.eventually.mono fun _ h => h.intertwine),
    F_changeGauge (h.reg.cd.differentiableAt (by decide)) (h.gauge_cd.of_le (by decide))
      h.isGauge.det_ne,
    F_pullback h.tgt.da (h.cd.of_le (by decide)), h.isGauge.ortho.adj_eq]
  rfl

lemma velocity (i : Fin 4) {B : Mat 6 6} (hs : skew B)
    (he : e (tractor g x) i = B *ᵥ X) :
    pd i f x = cartanVel (tractor k (f x)) B (gauge g k f x) := by
  rw [cartanVel_iff h.tgt.good hs h.isGauge, ← he, ← h.intertwine,
    e_changeGauge (h.gauge_cd.differentiableAt (by decide))
      (h.eventually.mono fun _ h => h.isGauge),
    mulVec_add, mulVec_smul, mulVec_smul, h.isGauge.map_X, middle_add,
    middle_smul, middle_smul, middle_smul, middle_X, smul_zero, smul_zero, add_zero,
    e_pullback]
  rfl

lemma field (i : Fin 4) :
    (pd i f x, pd i (gauge g k f) x) =
      cartanField (tractor k (f x)) (tractor g x i) (gauge g k f x) := by
  rw [cartanField, ← h.velocity i (h.src.good.sk i) rfl, ← h.intertwine,
    changeGauge_mul h.isGauge.det_ne]
  exact Prod.ext rfl (sub_sub_cancel _ _).symm

end Germ

end

/-!
## Source

Marker reading in the source development.

Along the Euclidean slice patch, spatial tractor directions `basis i.succ`
are fixed. The spatial connection is translation `transvection i` plus
boost (second fundamental form). Hence the connection along the axis is
constant, and a curvature component reads off exactly a directional
derivative of the second fundamental form.
-/

section

def basis : Frame := frameMid 1

/-- Elementary translation in spatial direction i. -/
def transvection (i : Fin 3) : Mat 6 6 := wedge (basis i.succ) Y₀

/-- One boost component. -/
def signal : Mat 6 6 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => -pair (basis 0) (m *ᵥ basis 3)
      map_add' := by intros; rw [add_mulVec, pair_add_right, neg_add]
      map_smul' := by intros; rw [smul_mulVec, pair_smul_right, smul_neg]; rfl }

lemma signal_apply (m : Mat 6 6) : signal m = -pair (basis 0) (m *ᵥ basis 3) := rfl

structure Source (g : Field) (x : V 3) : Prop where
  live : Live g (tx 0 x)
  special : ∀ᶠ z in 𝓝 x, (Coord.sliceData g 0).h z = 1 ∧ (Coord.sliceData g 0).k z 0 = 0

lemma skew_transvection (i : Fin 3) : skew (transvection i) := skew_wedge ..

namespace Source

private lemma column {n : ℕ} (i : Fin n) : (1 : Mat n n).col i = Pi.single i 1 := by
  ext j
  simp [col, one_apply, Pi.single_apply]

private lemma eval (m : Mat 4 4) (x : V 4) :
    evalOne (frameMid m) x = ofMiddle (m *ᵥ x) := by
  let L : V 4 →ₗ[ℝ] V 6 := ⟨⟨ofMiddle, ofMiddle_add⟩, ofMiddle_smul⟩
  change ∑ i, x i • L (m.col i) = L _
  have e : m *ᵥ x = ∑ i, x i • m.col i := by
    ext k
    rw [Finset.sum_apply]
    simp [mulVec, dotProduct, col, mul_comm]
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun _ _ => (map_smul L _ _).symm

private lemma translate (i : Fin 3) (j : Fin 4) :
    transvection i *ᵥ basis j = -(pair (basis i.succ) (basis j) • Y₀) := by
  rw [transvection, wedge_mulVec, pair_Y₀_left, basis, frameMid, ofMiddle_one,
    zero_smul, zero_sub]

private lemma trans_X (i : Fin 3) : transvection i *ᵥ X = basis i.succ := by
  rw [transvection, wedge_mulVec, pair_X_right, pair_X_right, Y₀_zero,
    basis, frameMid, ofMiddle_zero, zero_smul, sub_zero, one_smul]

variable {g : Field} {x : V 3} (h : Source g x)
include h

lemma eventually : ∀ᶠ z in 𝓝 x, Source g z := by
  filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually h.live.eventually,
    eventually_eventually_nhds.mpr h.special] with z hz he
  exact ⟨hz,he⟩

private lemma spatial (i : Fin 3) : (tetrad g (tx 0 x)).col i.succ = Pi.single i.succ 1 := by
  have hh : sliceMetric (g (tx 0 x)) = 1 := h.special.self_of_nhds.1
  rw [tetrad, sliceCoframe_spatial, hh, cholesky_one, column, tx_single_succ]

private lemma frame (i : Fin 3) :
    frameMid (tetrad g (tx 0 x)) i.succ = basis i.succ := by
  simp only [frameMid, h.spatial, basis, column]

lemma solder (i : Fin 3) : e (tractor g (tx 0 x)) i.succ = transvection i *ᵥ X := by
  rw [trans_X, tractor, h.live.framed.build_e, h.frame]

private lemma dm (i j : Fin 3) :
    frameMid (pd i.succ (tetrad g) (tx 0 x)) j.succ = 0 := by
  have d := h.live.framed.cd.differentiableAt (by decide)
  have he : (pd i.succ (tetrad g) (tx 0 x)).col j.succ = 0 := by
    funext k
    change pd i.succ (tetrad g) (tx 0 x) k j.succ = 0
    rw [← pd_matrix_elem d, ← pd_tx_right (d.matrix_elem k j.succ)]
    have e : (fun y => tetrad g (tx 0 y) k j.succ) =ᶠ[𝓝 x]
        fun _ => (Pi.single j.succ 1 : V 4) k :=
      h.eventually.mono fun _ h => congrFun (h.spatial j) k
    rw [e.pd_eq, pd_const]
  simp [frameMid, he, ofMiddle]

private def boost (g : Field) (x : V 3) (i : Fin 3) :=
  tractor g (tx 0 x) i.succ - transvection i

private lemma act (i j : Fin 3) :
    boost g x i *ᵥ basis j.succ =
      evalOne (frameMid (tetrad g (tx 0 x)))
        (fun k => Coord.christ g (tx 0 x) k i.succ j.succ) := by
  rw [boost, sub_mulVec, translate, ← h.frame i, ← h.frame j, ← gram_apply, gram_frameMid,
    h.live.framed.pull.self_of_nhds]
  unfold tractor build buildSlot
  dsimp only
  rw [(basis_frameMid h.live.framed.det).byBasis_frame, Matrix.zero_apply, zero_smul,
    sub_zero, h.dm, sub_zero, sub_neg_eq_add, sub_add_cancel]

private lemma annihilate_Y (i : Fin 3) :
    tractor g (tx 0 x) i.succ *ᵥ Y₀ = 0 := by
  unfold tractor build buildSlot
  dsimp only
  rw [(basis_frameMid h.live.framed.det).byBasis_y]
  change evalOne _ (_ *ᵥ 0) = 0
  rw [mulVec_zero, evalOne_zero]

private lemma boost_X (i : Fin 3) : boost g x i *ᵥ X = 0 :=
  (sub_mulVec ..).trans (sub_eq_zero.mpr (h.solder i))

private lemma boost_Y (i : Fin 3) : boost g x i *ᵥ Y₀ = 0 := by
  rw [boost, sub_mulVec, h.annihilate_Y, transvection, wedge_mulVec,
    pair_Y₀_right, pair_Y₀_right]
  simp [basis, frameMid]

variable [SecondAPI]

private lemma boost_symm (i j : Fin 3) :
    boost g x i *ᵥ basis j.succ = boost g x j *ᵥ basis i.succ := by
  rw [h.act, h.act, ← SecondAPI.acc_tx, ← SecondAPI.acc_tx]
  exact congrArg _ (SecondAPI.acc_symm (h.live.framed.isMetricAt.of_le (by decide))
    (contDiffAt_const.tx contDiffAt_id) i j)

private lemma boost_eq_k (i j : Fin 3) :
    -pair (basis 0) (boost g x i *ᵥ basis j.succ) = (Coord.sliceData g 0).k x i j := by
  have e : evalOne (frameMid (tetrad g (tx 0 x))) (sliceNormal (g (tx 0 x))) = basis 0 := by
    rw [eval, tetrad, h.live.sliced.sliceCoframe_normal, basis, frameMid, column]
  rw [h.act, ← e, pair_evalOne, gram_frameMid, h.live.framed.pull.self_of_nhds,
    ← SecondAPI.acc_tx]
  rfl

lemma reading (i : Fin 3) :
    signal (tractor g (tx 0 x) i.succ) = (Coord.sliceData g 0).k x i 2 := by
  rw [← h.boost_eq_k, boost, sub_mulVec, translate, pair_sub_right, pair_neg_right,
    pair_smul_right, pair_Y₀_right]
  simp only [signal_apply, basis, frameMid, ofMiddle_one, mul_zero, neg_zero, sub_zero]
  rfl

variable [GeometryAPI]

omit [SecondAPI] in
private lemma sk (i : Fin 3) : skew (boost g x i) := (h.live.good.sk _).sub (skew_transvection _)

private lemma alternating (i j k : Fin 3) :
    pair (basis k.succ) (boost g x i *ᵥ basis j.succ) = 0 := by
  rw [← neg_eq_self]
  conv_lhs =>
    rw [h.boost_symm, (h.sk j).pair_right, Cartan.pair_comm,
      h.boost_symm, (h.sk k).pair_right, Cartan.pair_comm,
      h.boost_symm, (h.sk i).pair_right, Cartan.pair_comm, neg_neg, neg_neg]

private lemma axis_entry (i j : Fin 4) :
    pair (basis i) (boost g x 0 *ᵥ basis j) = 0 := by
  have e (j : Fin 3) : pair (basis 0) (boost g x 0 *ᵥ basis j.succ) = 0 := by
    rw [← neg_eq_zero, h.boost_eq_k, h.special.self_of_nhds.2]
    rfl
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (h.sk 0).pair_self_right _
  · exact e _
  · rw [(h.sk 0).pair_right, Cartan.pair_comm, e, neg_zero]
  · exact h.alternating ..

lemma axial : tractor g (tx 0 x) 1 = transvection 0 := by
  apply sub_eq_zero.mp
  change boost g x 0 = 0
  have b : IsBasis X basis Y₀ := basis_frameMid (by simp)
  apply b.skew_ext (h.sk 0) skew_zero
  · rw [h.boost_X, zero_mulVec]
  intro j
  rw [zero_mulVec]
  apply b.ext_pair
  · rw [(h.sk 0).pair_right, h.boost_X, pair_zero_left, neg_zero, pair_zero_right]
  · rw [(h.sk 0).pair_right, h.boost_Y, pair_zero_left, neg_zero, pair_zero_right]
  · exact fun _ => by rw [h.axis_entry, pair_zero_right]

private lemma axial_pd :
    pd 2 (tractor g) (tx 0 x) 1 = 0 := by
  have e : (fun z => tractor g (tx 0 z) 1) =ᶠ[𝓝 x] (fun _ => transvection 0) :=
    h.eventually.mono fun _ h => h.axial
  have de := e.pd_eq (i := 1)
  rw [pd_const, pd_tx_right (differentiableAt_pi.mp h.live.da 1), pd_apply h.live.da] at de
  exact de

private lemma comm_right (i : Fin 3) :
    signal (tractor g (tx 0 x) i.succ * tractor g (tx 0 x) 1) = 0 := by
  rw [signal_apply, ← mulVec_mulVec, h.axial, translate, mulVec_neg, mulVec_smul,
    h.annihilate_Y, smul_zero, neg_zero, pair_zero_right, neg_zero]

private lemma comm_left (i : Fin 3) :
    signal (tractor g (tx 0 x) 1 * tractor g (tx 0 x) i.succ) = 0 := by
  rw [signal_apply, ← mulVec_mulVec, (h.live.good.sk 1).pair_right,
    (h.live.good.sk i.succ).pair_right, h.axial, translate, mulVec_neg, mulVec_smul,
    h.annihilate_Y, smul_zero, neg_zero, pair_zero_left, neg_zero, neg_zero, neg_zero]

lemma axial_curvature : signal (F (tractor g) (tx 0 x) 1 2) =
    signal (pd 1 (tractor g) (tx 0 x) 2) := by
  have l := h.comm_left 1
  have r := h.comm_right 1
  rw [show Fin.succ (1 : Fin 3) = 2 from rfl] at l r
  rw [F, h.axial_pd, sub_zero, map_sub, map_add, r, l, add_zero, sub_zero]

end Source

lemma axis_deriv (c : V 3) (t : ℝ) : HasDerivAt (axis c) (Pi.single 0 1) t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (Pi.single 0 1 : V 3)).const_add c

lemma axis_tx_deriv (c : V 3) (t : ℝ) :
    HasDerivAt (fun r => tx 0 (axis c r)) (Pi.single 1 1) t := by
  have := (hasDerivAt_const t (0 : ℝ)).tx (axis_deriv c t)
  rw [tx_single_succ] at this
  exact this

lemma axis_pd {c : V 3} {t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (d : DifferentiableAt ℝ f (tx 0 (axis c t))) :
    HasDerivAt (fun r => f (tx 0 (axis c r))) (pd 1 f (tx 0 (axis c t))) t :=
  d.hasFDerivAt.comp_hasDerivAt _ (axis_tx_deriv c t)

private lemma along {c : V 3} {t : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (d : DifferentiableAt ℝ f (tx 0 (axis c t))) (L : E →L[ℝ] ℝ) :
    deriv (fun r => L (f (tx 0 (axis c r)))) t = L (pd 1 f (tx 0 (axis c t))) :=
  (L.hasFDerivAt.comp_hasDerivAt _ (axis_pd d)).deriv

lemma Source.curvature [SecondAPI] [GeometryAPI] {g : Field} {c : V 3} {t : ℝ}
    (h : Source g (axis c t)) :
    deriv (fun r => (Coord.sliceData g 0).k (axis c r) 1 2) t =
      signal (F (tractor g) (tx 0 (axis c t)) 1 2) := by
  have e : (fun r => signal (tractor g (tx 0 (axis c r)) 2)) =ᶠ[𝓝 t]
      fun r => (Coord.sliceData g 0).k (axis c r) 1 2 := by
    filter_upwards [(axis_deriv c t).continuousAt.eventually h.eventually]
    exact fun _ h => h.reading 1
  rw [← e.deriv_eq, h.axial_curvature, ← pd_apply h.live.da]
  have d := differentiableAt_pi.mp h.live.da 2
  exact along d signal

end

/-!
## Decoder

Recover marker parameters from a target chart, one target point, and
one 6×6 gauge, in the presence of a conformal embedding.
-/

section

abbrev State := V 4 × Mat 6 6

/-- ODE along the source marker axis. -/
def drive (g : Field) (w : State) : State :=
  cartanField (tractor g w.1) (transvection 0) w.2

/-- Source curvature computed by gauge and coordinate changes. -/
def detect (g : Field) (w : State) : ℝ :=
  let v := fun i => cartanVel (tractor g w.1) (transvection i) w.2
  signal (w.2 * (∑ a, ∑ b, (v 0 a * v 1 b) • F (tractor g) w.1 a b) * adj w.2)

/-- Predict tags using a metric from a family and an initial state. -/
def decode {n : ℕ} (g : V n → Field) (p : V n × State) : V n :=
  fun i => thread (drive (g p.1)) (detect (g p.1)) i.val p.2

private lemma family_F {n : ℕ} {A : V n → Conn} {b : V n} {x : V 4}
    (h : Family A b x) : Family (fun c => F (A c)) b x := by
  let p := (A b x, fun i => pd i (A b) x)
  have a := contDiffAt_pi.mp (contDiffAt_fst (p := p) (𝕜 := ℝ) (n := ∞))
  have d i := contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_snd (p := p) (𝕜 := ℝ) (n := ∞)) i)
  exact (h.prodMk h.grad).post <| contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (((d i j).sub (d j i)).add ((a i).matrix_mul (a j))).sub ((a j).matrix_mul (a i))

private lemma cd_detect {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {a : S → Fiber} {d : S → Fin 4 → Fiber} {H : S → Mat 6 6} {x : S}
    (ha : ContDiffAt ℝ ∞ a x) (hg : Good (a x))
    (hd : ContDiffAt ℝ ∞ d x) (hh : ContDiffAt ℝ ∞ H x) :
    let v := fun i z => cartanVel (a z) (transvection i) (H z)
    ContDiffAt ℝ ∞ (fun z => signal (H z *
      (∑ i, ∑ j, (v 0 z i * v 1 z j) • d z i j) * adj (H z))) x := by
  intro v
  have hv (i) : ContDiffAt ℝ ∞ (v i) x :=
    cd_cartanVel ha hg.det_coframe contDiffAt_const hh
  rw [contDiffAt_pi] at hd
  exact signal.contDiff.contDiffAt.comp x
    ((hh.matrix_mul (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      ((contDiffAt_pi.mp (hv 0) i).mul (contDiffAt_pi.mp (hv 1) j)).smul
        (contDiffAt_pi.mp (hd i) j))).matrix_mul (cd_adj hh))

variable [GeometryAPI]

private lemma families {n : ℕ} {g : V n → Field} {b : V n} {w : State}
    (h : Family g b w.1) (l : Live (g b) w.1) :
    Family (fun a => drive (g a)) b w ∧ Family (fun a => detect (g a)) b w := by
  have fst := Family.fixed (a := b) (x := w) contDiffAt_fst
  have snd := Family.fixed (a := b) (x := w) contDiffAt_snd
  have A := h.tractor l
  constructor
  · exact ((fst.andThen A).prodMk snd).post
      (cd_cartanField contDiffAt_fst l.good.det_coframe contDiffAt_const contDiffAt_snd)
  · exact ((fst.andThen (A.prodMk (family_F A))).prodMk snd).post
      (cd_detect contDiffAt_fst.fst l.good contDiffAt_fst.snd contDiffAt_snd)

variable [SecondAPI] [GaugeAPI]

private def path (g k : Field) (f : V 4 → V 4) (c : V 3) (t : ℝ) : State :=
  (f (tx 0 (axis c t)), gauge g k f (tx 0 (axis c t)))

private lemma ode {g k : Field} {f : V 4 → V 4} {c : V 3} {t : ℝ}
    (h : Germ g k f (tx 0 (axis c t))) (s : Source g (axis c t)) :
    HasDerivAt (path g k f c) (drive k (path g k f c t)) t := by
  rw [drive, path, ← s.axial]
  rw [← h.field 1]
  exact (axis_pd h.df).prodMk (axis_pd (h.gauge_cd.differentiableAt (by decide)))

private lemma reading {g k : Field} {f : V 4 → V 4} {c : V 3} {t : ℝ}
    (h : Germ g k f (tx 0 (axis c t))) (s : Source g (axis c t)) :
    deriv (fun r => (Coord.sliceData g 0).k (axis c r) 1 2) t =
      detect k (path g k f c t) := by
  rw [s.curvature, h.curvature,
    h.velocity 1 (skew_transvection 0) (s.solder 0),
    h.velocity 2 (skew_transvection 1) (s.solder 1)]
  rfl

/-- A conformal germ from a tagged spacetime forces successful prediction at a
local Lipschitz point of the decoder. -/
lemma recover {n : ℕ} {g : Field} {c : V 3} {a : V n} (ht : Tagged c a (Coord.sliceData g 0))
    {k : V n → Field} {b : V n} {f : V 4 → V 4} (h : Germ g (k b) f (tx 0 c))
    (hk : Family k b (f (tx 0 c))) :
    ∃ w, Lip (decode k) (b,w) ∧ a = decode k (b,w) := by
  let p := path g (k b) f c
  have p0 : (p 0).1 = f (tx 0 c) := by simp only [p, path, axis_zero]
  obtain ⟨hd,hr⟩ := families (w := p 0) (g := k) (b := b)
    (by rwa [p0]) (by rw [p0]; exact h.tgt)
  refine ⟨p 0, Lip.pi (fun i => (thread_family hd hr i.val).value), ?_⟩
  have s : Source g c := ⟨h.src, ht.special⟩
  have e : ∀ᶠ t in 𝓝 0, Germ g (k b) f (tx 0 (axis c t)) ∧ Source g (axis c t) :=
    (axis_tendsto c).eventually
      (((continuous_const.tx continuous_id).continuousAt.eventually h.eventually).and s.eventually)
  have dp : ∀ᶠ t in 𝓝 0, HasDerivAt p (drive (k b) (p t)) t :=
    e.mono fun _ h => ode h.1 h.2
  have r : deriv (fun r => (Coord.sliceData g 0).k (axis c r) 1 2) =ᶠ[𝓝 0] detect (k b) ∘ p :=
    e.mono fun _ h => reading h.1 h.2
  funext i
  rw [← ht.tag, iteratedDeriv_succ', r.iteratedDeriv_eq]
  exact (thread_curve hd hr dp i.val).self_of_nhds

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish
