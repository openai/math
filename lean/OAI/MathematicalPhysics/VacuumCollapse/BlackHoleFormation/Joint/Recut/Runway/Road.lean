module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway.Wedge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.VIJointMiddleWorkspace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GlueLayout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The runway construction: hypotheses and staging

Package the relevant outputs of the creased SB construction, plus
black wedges, as a sequence (`Road`). For prescribed angular cap
coefficient and number of strips, choose a `Design` (a pair of ramps)
at the reference geometry alone. It will work eventually on every
road (`Clear`), with room for alignment between the strips and the
launch marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology

/-!
## Spacelike graphs with inverse angular estimate

Use stereo coordinates `(Y, t, a)` for both the middle and the far
tile. The desired surface will run from a target in the far chart,
through the seam, out to the spatial end in the middle chart. The
two pieces are graphs `Y = ψ(t)`. Ask the plane of given slope to be
spacelike with metric dominating a multiple of the angular metric:
an open condition. At the spatial end we need only the tangential
block corresponding to the original slice.
-/

section
open scoped _root_.Matrix Matrix.Norms.Elementwise

def slope (d : ℝ) (v : V 3) : V 4 := tx (d * v 0) v

def Tilt (q d : ℝ) (m : Mat 4 4) : Prop :=
  ∀ v : V 3, v ≠ 0 →
    q * ‖sp v‖ ^ 2 < bil m (slope d v) (slope d v)

namespace Tilt

variable {q d : ℝ} {m : Mat 4 4}

lemma mono (h : Tilt q d m) {q' : ℝ} (hq : q' ≤ q) : Tilt q' d m :=
  fun v hv => lt_of_le_of_lt (by gcongr) (h v hv)

lemma smul (h : Tilt q d m) {a : ℝ} (ha : 0 < a) :
    Tilt (a * q) d (a • m) := by
  intro v hv
  rw [mul_assoc, smul_bil]
  exact mul_lt_mul_of_pos_left (h v hv) ha

lemma of_unit
    (h : ∀ v : V 3, ‖v‖ = 1 →
      q * ‖sp v‖ ^ 2 < bil m (slope d v) (slope d v)) : Tilt q d m := by
  intro v hv
  obtain ⟨r, hr, hv⟩ := exists_pos_smul_unit hv
  have he : slope d (r • v) = r • slope d v := by
    rw [slope, slope, Pi.smul_apply, smul_eq_mul, mul_left_comm, tx_smul]
  simpa only [he, bil_smul_smul, sp_smul, norm_smul_of_nonneg hr.le, mul_pow,
    mul_left_comm q (r ^ 2), mul_lt_mul_iff_right₀ (pow_pos hr 2)] using h _ hv

lemma eventually {ι : Type*} {l : Filter ι}
    {Q D : ι → ℝ} {M : ι → Mat 4 4}
    (h : Tilt q d m)
    (hQ : Tendsto Q l (𝓝 q)) (hD : Tendsto D l (𝓝 d)) (hM : Tendsto M l (𝓝 m)) :
    ∀ᶠ i in l, Tilt (Q i) (D i) (M i) := by
  refine (eventually_forall_unit ?_).mono fun _ hv => of_unit hv
  intro v hv
  have c : Continuous (fun p : ℝ × V 3 => slope p.1 p.2) := by
    exact Continuous.tx (by fun_prop) continuous_snd
  have e := (c.tendsto (d, v)).comp ((hD.comp tendsto_fst).prodMk_nhds tendsto_snd)
  exact ((hQ.comp tendsto_fst).mul (((continuous_sp.tendsto v).comp tendsto_snd).norm.pow 2))
    |>.eventually_lt ((hM.comp tendsto_fst).bil e e) (h _ (ne_zero_of_norm_one hv))

variable {g : V 4 → Mat 4 4} {b : Bool} {z : V 4}

lemma zero (hg : Sliced (g (Far.stereo b z))) :
    Tilt 0 0 (Far.localMetric b g z) := by
  intro v hv
  rw [zero_mul, Far.localMetric, Coord.pullback, bil_pull]
  refine hg.bil_pos (by simp [Far.zero_jac_stereo, slope])
    (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (Far.det_stereo_ne b z)) ?_)
  intro he
  exact hv (by simpa [slope] using congrArg sp he)

lemma eventually_local {ι : Type*} {l : Filter ι}
    {Q D : ι → ℝ} {G : ι → V 4 → Mat 4 4} {Z : ι → V 4}
    (h : Tilt q d (Far.localMetric b g z))
    (hQ : Tendsto Q l (𝓝 q)) (hD : Tendsto D l (𝓝 d)) (hZ : Tendsto Z l (𝓝 z))
    (hG : Tendsto (fun i => G i (Far.stereo b (Z i))) l (𝓝 (g (Far.stereo b z)))) :
    ∀ᶠ i in l, Tilt (Q i) (D i) (Far.localMetric b (G i) (Z i)) :=
  h.eventually hQ hD (hG.pull
    (((Far.contDiff_stereo b).contDiffAt.jacmat (le_refl (0+1))).continuousAt.tendsto.comp hZ))

/-- Interpolate between slope zero and the slope of the graph; no
intermediate plane can contain a nonzero causal vector. Hence the
graph-defining function is temporal. -/
lemma clock
    (hq : 0 ≤ q) {δ : ℝ} (hd : |d| ≤ δ)
    (ht : ∀ d', |d'| ≤ δ → Tilt q d' (Far.localMetric b g z))
    {v : V 4} (hv : 0 < v 0) (hc : bil (g (Far.stereo b z)) v v ≤ 0) :
    d * fderiv ℝ Far.t (Far.stereo b z) v < v 0 := by
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_det_ne.mpr (Far.det_stereo_ne b z) v
  rw [Far.zero_jac_stereo] at hv ⊢
  rw [Far.fderiv_t, Far.dt_jac_stereo]
  by_contra! hh
  have hn : w 1 ≠ 0 := right_ne_zero_of_mul (hv.trans_le hh).ne'
  let d' := w 0 / w 1
  have hd' : |d'| ≤ δ := by
    refine le_trans ?_ hd
    rw [abs_div, abs_of_pos hv, div_le_iff₀ (abs_pos.mpr hn), ← abs_mul]
    exact hh.trans (le_abs_self _)
  have e : slope d' (sp w) = w := by
    change tx (w 0 / w 1 * w 1) _ = _
    rw [div_mul_cancel₀ _ hn, tx_sp]
  have h := ht d' hd' (sp w) fun he => hn (congrFun he 0)
  rw [e, Far.localMetric, Coord.pullback, bil_pull] at h
  exact (h.trans_le hc).not_ge (by positivity)

lemma trace {g' : V 4 → Mat 4 4}
    (h : Tilt q 0 (Far.localMetric b g z))
    (he : sliceMetric (g (Far.stereo b z)) = sliceMetric (g' (Far.stereo b z))) :
    Tilt q 0 (Far.localMetric b g' z) := by
  intro v hv
  refine (h v hv).trans_eq ?_
  simp only [Far.localMetric, Coord.pullback, bil_pull]
  set w : V 4 := jacmat (Far.stereo b) z *ᵥ slope 0 v
  have hw : w 0 = 0 := by simp [w, Far.zero_jac_stereo, slope]
  rw [← tx_sp w, hw, ← bil_sliceMetric, ← bil_sliceMetric, he]

end Tilt

def graph (b : Bool) (ψ : ℝ → ℝ) (p : V 3) : V 4 :=
  Far.stereo b (tx (ψ (p 0)) p)

namespace graph

variable {ψ : ℝ → ℝ} {b : Bool}

lemma cd (hc : ContDiff ℝ 1 ψ) : ContDiff ℝ 1 (graph b ψ) :=
  (Far.contDiff_stereo _).comp ((hc.comp (contDiff_apply ..)).tx contDiff_id)

lemma injective : Function.Injective (graph b ψ) :=
  Function.LeftInverse.injective (g := sp ∘ Far.toStereo b)
    fun p => by simp [graph]

lemma tangent {p : V 3} (hc : ContDiff ℝ 1 ψ) (v : V 3) :
    fderiv ℝ (graph b ψ) p v =
    jacmat (Far.stereo b) (tx (ψ (p 0)) p) *ᵥ slope (deriv ψ (p 0)) v := by
  have h := (hc.differentiable one_ne_zero (p 0)).hasDerivAt.hasFDerivAt.comp p
    (hasFDerivAt_apply (𝕜 := ℝ) 0 p)
  have e := (((Far.differentiableAt_stereo b _).hasFDerivAt).comp p
    ((txCLE 3).hasFDerivAt.comp p (h.prodMk (hasFDerivAt_id _)))).fderiv
  change fderiv ℝ (graph b ψ) p = _ at e
  rw [e, jacmat_mulVec, slope, mul_comm]
  rfl

lemma angle {q : ℝ} {p : V 3} (hc : ContDiff ℝ 1 ψ) {g : V 4 → Mat 4 4}
    (h : Tilt q (deriv ψ (p 0)) (Far.localMetric b g (tx (ψ (p 0)) p)))
    {v : V 3} (hv : v ≠ 0) :
    q * ‖sp v‖ ^ 2 < bil (g (graph b ψ p))
      (fderiv ℝ (graph b ψ) p v) (fderiv ℝ (graph b ψ) p v) := by
  rw [tangent hc, ← bil_pull]
  exact h v hv

variable (b ψ) (p : V 3)

@[simp] lemma t : Far.t (graph b ψ p) = p 0 := Far.t_stereo b _

@[simp] lemma zero : graph b ψ p 0 = ψ (p 0) := rfl

lemma sp_ne : sp (graph b ψ p) ≠ 0 := Far.sp_stereo_ne_zero _ _

end graph

end

/-!
## Ramps

Two slow transitions. Going outwards with parameter `t` decreasing,
first bring Y up from ε to G, switch on a plateau, then bring u down
from 1 to 0. There is freedom to do both activities arbitrarily far out
and arbitrarily slowly; in particular `exp(t) Y` increases strictly with
`t`.
-/

structure Ramp where
  /-- Switch threshold. -/
  s : ℝ
  /-- Launch tail threshold. -/
  e : ℝ
  Y : ℝ → ℝ
  u : ℝ → ℝ

namespace Ramp

structure Ok (p : Ramp) (G ε T δ : ℝ) : Prop where
  left : p.e < p.s
  right : p.s < T
  cd_Y : ContDiff ℝ 1 p.Y
  cd_u : ContDiff ℝ 1 p.u
  val_Y (t) : p.Y t ∈ Ioc 0 G
  val_u (t) : p.u t ∈ Icc 0 1
  slope_Y (t) : -(p.Y t / 2) ≤ deriv p.Y t
  slope_u (t) : |deriv p.u t| ≤ δ
  late {t} : T ≤ t → p.Y t = ε
  seam_Y {t} : t ≤ p.s → p.Y t = G
  seam_u {t} : p.s ≤ t → p.u t = 1
  early {t} : t ≤ p.e → p.u t = 0
  overlap : ∀ᶠ t in 𝓝 p.s, p.Y t = G ∧ p.u t = 1

variable {p : Ramp} {G ε T δ : ℝ}

lemma Ok.deriv_pos (h : p.Ok G ε T δ) (t : ℝ) :
    0 < deriv (fun t => Real.exp t * p.Y t) t := by
  rw [deriv_fun_mul (by fun_prop) (h.cd_Y.differentiable one_ne_zero _),
    Real.deriv_exp, ← mul_add]
  exact mul_pos (Real.exp_pos _) (by linarith [h.slope_Y t, (h.val_Y t).1])

lemma Ok.mono (h : p.Ok G ε T δ) :
    StrictMono (fun t => Real.exp t * p.Y t) :=
  strictMono_of_deriv_pos h.deriv_pos

open Real in
private lemma bound : ∃ C > 0, ∀ t : ℝ, |deriv smoothTransition t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smoothTransition.contDiff.continuous_deriv le_rfl).continuousOn
  refine ⟨max 1 C, by positivity, fun t => ?_⟩
  rcases lt_or_ge t 0 with h|h
  · have e : smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      (eventually_lt_nhds h).mono fun _ ht => smoothTransition.zero_of_nonpos ht.le
    rw [e.deriv_eq, deriv_const, abs_zero]
    positivity
  rcases lt_or_ge 1 t with h'|h'
  · have e : smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_gt_nhds h').mono fun _ ht => smoothTransition.one_of_one_le ht.le
    rw [e.deriv_eq, deriv_const, abs_zero]
    positivity
  exact le_max_of_le_right (hC t ⟨h, h'⟩)

open Real in
private lemma step (hδ : 0 < δ) (T : ℝ) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 1 u ∧ (∀ t, u t ∈ Icc 0 1) ∧
      (∀ t, |deriv u t| ≤ δ) ∧ (∀ t ≥ T, u t = 1) ∧
      ∃ t₀, ∀ t ≤ t₀, u t = 0 := by
  obtain ⟨C, hC, h⟩ := bound
  let r := C / δ
  have hr : 0 < r := div_pos hC hδ
  refine ⟨smoothTransition ∘ (fun t => (t-T) / r + 1),
    smoothTransition.contDiff.comp (by fun_prop),
    fun t => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
    ?_, ?_, T - r, ?_⟩
  · intro t
    have e := smoothTransition.contDiff.differentiable one_ne_zero ((t-T)/r + 1)
    have g := (((hasDerivAt_id' t).sub_const T).div_const r).add_const 1
    rw [(e.hasDerivAt.comp t g).deriv, abs_mul, abs_of_pos (one_div_pos.mpr hr),
      mul_one_div, div_le_iff₀ hr]
    exact (h _).trans_eq (by rw [mul_comm, div_mul_cancel₀ _ hδ.ne'])
  · exact fun t ht => smoothTransition.one_of_one_le
      (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr ht) hr.le))
  · exact fun t ht => smoothTransition.zero_of_nonpos
      (by rw [← le_sub_iff_add_le, div_le_iff₀ hr]; linarith)

theorem make (hε : ε ∈ Ioo 0 G) (T : ℝ) (hδ : 0 < δ) (A : ℝ) :
    ∃ p, Ok p G ε T δ ∧ p.s < A := by
  have hd := sub_pos.mpr hε.2
  obtain ⟨v, cv, bv, dv, late, x, hx⟩ := step (div_pos (half_pos hε.1) hd) T
  obtain ⟨s, hs⟩ := exists_lt (min A (min x T))
  obtain ⟨hsA, hsx, hsT⟩ : s < A ∧ s < x ∧ s < T := by simpa using hs
  obtain ⟨y, hy⟩ := exists_lt s
  obtain ⟨u, cu, bu, du, seam, e, he⟩ := step hδ y
  let Y := fun t => G - (G-ε) * v t
  have seamY (t) (ht : t ≤ x) : Y t = G := by simp [Y, hx t ht]
  have low (t) : ε ≤ Y t := by
    have := mul_le_of_le_one_right hd.le (bv t).2
    dsimp [Y]
    linarith
  refine ⟨⟨s, min e y, Y, u⟩,
    ⟨(min_le_right ..).trans_lt hy, hsT, contDiff_const.sub (contDiff_const.mul cv), cu,
      fun t => ⟨hε.1.trans_le (low t), sub_le_self _ (mul_nonneg hd.le (bv t).1)⟩,
      bu, ?_, du, ?_,
      fun ht => seamY _ (ht.trans hsx.le),
      fun ht => seam _ (hy.le.trans ht),
      fun ht => he _ (ht.trans (min_le_left ..)),
      (eventually_mem_set.mpr (Ioo_mem_nhds hy hsx)).mono
        fun t h => ⟨seamY _ h.2.le, seam _ h.1.le⟩⟩, hsA⟩
  · intro t
    change -(Y t / 2) ≤ deriv Y t
    have d : HasDerivAt Y (0 - (G-ε)*deriv v t) t :=
      (hasDerivAt_const _ _).sub
        ((cv.differentiable one_ne_zero t).hasDerivAt.const_mul _)
    rw [d.deriv]
    have := (le_div_iff₀ hd).mp ((le_abs_self _).trans (dv t))
    linarith [low t]
  · intro t ht
    change Y t = ε
    simp [Y, late t ht]

end Ramp

/-! ## Cylinders -/

/-- Compact angular cylinder. -/
def cylinder (s t : ℝ) : Set (V 3) :=
  {p | p 0 ∈ Icc s t ∧ ‖sp p‖ ≤ 2}

lemma compact (s t : ℝ) : IsCompact (cylinder s t) := by
  let K := Icc s t ×ˢ Metric.closedBall (0 : V 2) 2
  have h : IsCompact K := isCompact_Icc.prod (isCompact_closedBall ..)
  convert h.image (continuous_fst.tx continuous_snd) using 1
  ext p
  constructor
  · exact fun hp => ⟨(p 0, sp p), ⟨hp.1, mem_closedBall_zero_iff.mpr hp.2⟩, tx_sp p⟩
  · rintro ⟨⟨_, _⟩, hp, rfl⟩
    exact ⟨hp.1, by simpa using hp.2⟩

/-! ## Runway stages -/

open SmoothBranching.World SmoothBranching.Glue SmoothBranching.Middle
open scoped Matrix.Norms.Elementwise

structure Row (_B : SmoothBranching.Middle.Base) where
  m : Met
  bridge : OpenPartialHomeomorph (V 4) (V 4)
  len : ℝ
  h : Met
  l : Layout
  dark : Set l.Y.N
  k : ℕ
  gi : Met
  ge : Met
  d : Data

namespace Row

variable {B : SmoothBranching.Middle.Base} (r : Row B)

@[instance_reducible]
def c : Canopy where
  G := B.G
  last := B.last
  len := r.len
  m := r.m
  side := B.A ∘ sp
  Z := B.Z
  bridge := r.bridge
  h := r.h

abbrev w := r.l.world r.c Panel.Trim.full
abbrev X := r.w.mission

abbrev μ : V 4 → r.X.M := r.l.roof.mid
abbrev φ : V 4 → r.X.M := r.l.roof.far

def retained := r.φ ⁻¹' r.X.U
def black := r.φ ⁻¹' r.dark

/-- Far physical metric, in workspace units. -/
def far : Met := r.len ^ 2 • Far.phys r.h

structure Ok : Prop where
  layout : r.l.Ok r.k r.gi r.ge Panel.Trim.full r.c r.d
  valid : r.X.Valid
  future : ∀ x ∈ r.dark, ∀ y, r.X.g.Chron r.X.U x y → y ∈ r.dark

end Row

/-- Through the seam and the last optical label. -/
def corridor (B : SmoothBranching.Middle.Base) :=
  {p : V 4 | sp p ≠ 0 ∧ p 0 ∈ Ioc 0 B.G ∧ Far.t p ≤ B.last}

variable {B : SmoothBranching.Middle.Base} [Wedges]

structure Road (R : ℕ → Row B) : Prop where
  ok : ∀ᶠ n in atTop, (R n).Ok
  wedges : Wedges.Realized B.G B.last (fun n => (R n).retained) (fun n => (R n).black)
  mid : TendsCOn 1 atTop (fun n => (R n).m) B.gm (B.box 1 B.last)
  tail (δ : ℝ) : 0 < δ → ∀ᶠ n in atTop,
    ∀ z, B.A z < B.last → 1 / 4 < radClock z →
      ‖sliceMetric ((R n).m (tx 0 z)) - sliceMetric (B.gm (tx 0 z))‖ ≤ δ
  far : ∀ p ∈ corridor B,
    Tendsto (fun q => (R q.1).far q.2)
      (atTop ×ˢ 𝓝[corridor B] p) (𝓝 (Far.phys B.h p))
  far_deriv : ∀ p ∈ corridor B,
    Tendsto (fun q => fderiv ℝ (R q.1).far q.2)
      (atTop ×ˢ 𝓝[corridor B] p) (𝓝 (fderiv ℝ (Far.phys B.h) p))

/-- The reference assumptions for planning. -/
structure Ground (B : SmoothBranching.Middle.Base) : Prop where
  geom : B.Ok 1 2
  tail : ∃ k g₀, B.End 1 k g₀
  ref : ∃ k U T, 2 ≤ k ∧ B.G < U ∧ B.last < T ∧ Far.Ref k B.h U T
  wedges : Wedges.Ok B.G B.last

structure Design extends Ramp where
  N : ℕ
  A : ℝ
  δ : ℝ

namespace Design

variable (P : Design)
abbrev band := Wedges.wedge P.N

/-- Squared angular expansion target. -/
def q := ((P.A * P.band.r) ^ 2)⁻¹

abbrev gm := graph P.band.b P.u
abbrev gf := graph P.band.b P.Y

/-- Runway, to be restricted to the bands. -/
def path (r : Row B) (p : V 3) : r.X.M :=
  if p 0 < P.s then r.μ (P.gm p) else r.φ (P.gf p)

structure Ok (B : SmoothBranching.Middle.Base) : Prop where
  ground : Ground B
  ramps : P.toRamp.Ok B.G P.band.ε Wedges.T P.δ
  cost : 0 < P.A
  labels : ∀ z, z ≠ 0 → L z ≤ P.s →
    B.A z < B.last ∧ B.Z z = z ∧ 1 / 4 < radClock z

def MidTest (g : Met) : Prop :=
  ∀ b (z : V 4), z 0 ∈ Icc 0 1 → z 1 ∈ Icc P.e P.s → ‖sp (sp z)‖ ≤ 2 →
    ∀ d, |d| ≤ P.δ → Tilt P.q d (Far.localMetric b g z)

def TailTest (g : Met) : Prop :=
  ∀ b (z : V 4), z 0 = 0 → z 1 < P.e → ‖sp (sp z)‖ ≤ 2 →
    Tilt P.q 0 (Far.localMetric b g z)

def FarTest (B : SmoothBranching.Middle.Base) (g : Met) : Prop :=
  ∀ p : V 3, p 0 ∈ Icc P.s B.last → ‖sp p‖ ≤ 2 →
    Tilt P.q (deriv P.Y (p 0))
      (Far.localMetric P.band.b g (tx (P.Y (p 0)) p))

structure Clear (r : Row B) : Prop extends P.Ok B where
  row : r.Ok
  mid : P.MidTest r.m
  tail : P.TailTest r.m
  far : P.FarTest B r.far
  early : ∀ p : V 4, sp p ≠ 0 → p 0 ∈ Ioc 0 B.G →
    Far.t p < Wedges.T → p ∈ r.retained
  room : ∀ p ∈ P.band.domain, P.s ≤ p 0 → P.gf p ∈ r.retained

variable {P}

lemma Ok.band (h : P.Ok B) : P.band.Ok B.G B.last Wedges.T Wedges.c :=
  h.ground.wedges.ok P.N

end Design

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Runway
