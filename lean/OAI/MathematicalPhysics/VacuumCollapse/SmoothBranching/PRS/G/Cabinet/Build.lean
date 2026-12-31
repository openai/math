module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.CabinetTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Zoom
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GeometryUnbend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic

/-!
# End construction

For the independent limits corollary; cf. PRS V, VI.A.2. From the
deck, we build the completed wings and prepare for gauge. We do this
in a way compatible with the entire family (regulars, labeled pairs,
through regularity and variations).

* Part I, normalizing and unbending: put the deck in fixed units,
  attach the static ends, and get regular unbent legs.
* Part II, lowering the seams: interpolation between the door
  surfaces and preparation of spacelike slicing.
* Part III, inserting the core: patch fields to obtain the completions
  (with sole possible exception at the puncture) attached along a
  common surface through the core.
* We conclude with the diamond in physical coordinates and the
  closed cylinder gauge by invoking the gauge construction.

The central property of the procedure is that each patch comes with
*uniform through* agreement with the old or model fields. This lets
us treat secants entirely locally: see `Calm` and its congruence
lemma. We also compute the new seam data directly rather than evolve
them.

Typical notation:

* `r` input core family; `z` raw spacetime point (physical coordinates
  in the original units); `T` core radius.
* `X` family parameter space with element `x`; `i j` pairs of labels.
* `m` original end mass parameter, `P` door pattern; `P.B` measured
  in original units. `R` static-end radius (after normalization, in
  the new spatial units).
* `w` family of wings, `b` past (false) or future (true). `p`
  cap point; time `p 0` increasing outward. Seam points indexed
  by `y` in spatial coordinates.
* `θ` chart to pull from the core; also the final insertion charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Build

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Set _root_.Filter TopologicalSpace
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix
open Attach.Door CapWing Cartan

variable {X : Type}

/-!
## Part I. Normalizing the two decks and unbending

First step of the construction in `Cabinet`. Set the unit of length
equal to the mass, preserving through regularity, secants, and
matching in the door region. Spacetime cap coordinates change
spatially only (bent cap time unchanged); in particular the axis
condition at the face is preserved.

`Socket` describes this stage. Then we attach the static ends.
We refer to the unbending in the incoming news geometry to do
this. We'll also check density of the physical part in the whole
completion and uniqueness of the latest point on the quiet cap
(using the radial property of the face).
-/

section

/-! ### Through regularity and slots -/

/-- At (x, p) and for secants centered at x. -/
structure Calm [TopologicalSpace X] (r : Raw X) (T : ℝ)
    (w : X → CapWing) (x : X) (p : V 4) : Prop where
  vacuum : ∀ᶠ z in 𝓝 (x, p), (w z.1).c.Vacuum ∞ z.2
  metric : Through (fun z => (w z).c.g) x p
  scale : Through (fun z => (w z).c.Ω) x p
  divided : Through (fun z => (w z).c.d) x p
  ripple {ι} (s : Ripple ι) [s.l.NeBot] {h} : s.Start r T h → x = r.label s.root →
    ∃ v, ∀ᶠ y in 𝓝 p, s.Shake (w ∘ r.label) v y

/-- Pull from a core chart, with normalization of physical units. -/
def draw (m : ℝ) (θ : V 4 → V 4) (g : V 4 → Mat 4 4) :=
  m⁻¹ ^ 2 • Coord.pullback θ g

def old (P : Pattern) (m : ℝ) (b : Bool) : V 4 → V 4 :=
  (if b then P.plusChart else P.minusChart) ∘ Static.dil m

/-- Fixed slot parameters, including the original door pattern and
the rescaled spatial data. -/
structure Slot (r : Raw X) (T : ℝ) (P : Pattern) (m R : ℝ)
    (d : Bool → X → Data) : Prop where
  good : P.Good
  mass : 0 < m
  radius : 20000 < R
  room : 3 * P.B < m * R
  width : 10 * P.B ≤ T
  upright (x) (z : V 4) : rad (sp z) ≤ 3 * P.B → z ∈ P.slab → (z ≠ 0 ∨ x ∈ r.regular) →
    P.UprightAt (r.g x z) z
  static (b x) : (d b x).StaticEnd 1 R
  common (x y) : 2.5 * P.B ≤ m * rad y → d true x y = (d false x).flipK y

/-- Normalized cap family on one wing. This stage is still for
regular caps with separate bottom data (not yet lowered to a common
slice). Near the bottom of the door (`floor`), we have through
matching with the core after the old seam translation, uniformly in
the family. On the rest of the bottom inside the edge we also retain
agreement of all labeled spacetime germs (`exterior`). -/
structure Socket [TopologicalSpace X] (r : Raw X) (T : ℝ) (P : Pattern) (m R : ℝ)
    (b : Bool) (d : X → Data) (w : X → CapWing) : Prop where
  past (x) : Quiet.Past ∞ 1 R (d x) (w x).c (w x).K (w x).v
  star (x) : Quiet.AxisStar R (w x).c (w x).K (w x).v
  compact : IsCompact {z : X × V 4 | z.2 ∈ (w z.1).K}
  vertex : Continuous fun x => (w x).v
  calm (x p) : p ∈ (w x).K → Calm r T w x p
  floor (y) : m * rad y ≤ 3 * P.B → ∀ᶠ p in 𝓝 (tx 0 y), ∀ x,
    ((w x).c.g p = draw m (old P m b) (r.g x) p ∧ (w x).c.Ω p = 1) ∧
      (0 ≤ p 0 → p ∈ (w x).K)
  pair (i j : Pair) : i b = j b → w (r.label i) = w (r.label j)
  align (y) : R ≤ rad y → rad y ≤ 10 * R → ∀ᶠ p in 𝓝 (tx 0 y), ∀ x,
    (w x).c.g p = (Quiet.edge 1 R).g p ∧ (w x).c.Ω p = (Quiet.edge 1 R).Ω p
  exterior (i j : Pair) (y) : 2.5 * P.B ≤ m * rad y → rad y ≤ R →
    ∀ᶠ p in 𝓝 (tx 0 y),
      (w (r.label i)).c.g p = (w (r.label j)).c.g p ∧
      (w (r.label i)).c.Ω p = (w (r.label j)).c.Ω p

/-! ### Fixed pullbacks -/

variable {p : V 4}

section

variable (m : ℝ) {θ : V 4 → V 4}

lemma draw_tends {ι : Type} {l : Filter ι} {g : ι → V 4 → Mat 4 4} {g₀}
    (h : ContDiffAt ℝ ∞ θ p) (hg : TendsCAt ∞ l g g₀ (θ p)) :
    TendsCAt ∞ l (fun i => draw m θ (g i)) (draw m θ g₀) p :=
  (tendsCAt_const (c₀ := m⁻¹ ^ 2) tendsto_const_nhds).smul
    (hg.coord_pullback (h.of_le (by simp)).tendsCAt)

lemma draw_eq {g g' : V 4 → Mat 4 4} (e : g (θ p) = g' (θ p)) :
    draw m θ g p = draw m θ g' p :=
  congrArg (m⁻¹ ^ 2 • ·) (pull_eq e)

lemma draw_through [TopologicalSpace X] {g : X → V 4 → Mat 4 4} {x}
    (h : ContDiff ℝ ∞ θ) (hg : Through g x (θ p)) :
    Through (fun i => draw m θ (g i)) x p := by
  have e := (Through.const (x := x) (p := p)
    (.of_forall fun q => h.contDiffAt (x := q))).graph
  filter_upwards [e.eventually hg] with _ hz using draw_tends m h.contDiffAt hz

lemma draw_varies {ι} {s : Ripple ι} {g : Pair → V 4 → Mat 4 4} {v}
    (h : ContDiff ℝ ∞ θ) (hg : s.Varies g v (θ p)) :
    s.Varies (fun i => draw m θ (g i)) (draw m θ v) p := by
  refine ⟨hg.step, draw_tends m h.contDiffAt hg.base,
    (draw_tends m h.contDiffAt hg.slope).congr (.of_forall fun z => ?_) .rfl⟩
  simp only [draw, Function.comp_apply, Pi.smul_apply, Coord.pullback,
    smul_pull, sub_pull, ← smul_sub]
  exact smul_comm ..

end

lemma tube [TopologicalSpace X] [CompactSpace X] {Y : Type} [TopologicalSpace Y]
    {y : Y} {P : X → Y → Prop} (h : ∀ x, ∀ᶠ z in 𝓝 (x, y), P z.1 z.2) :
    ∀ᶠ v in 𝓝 y, ∀ x, P x v :=
  (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun v x => P x v) fun x _ =>
      (continuous_swap.continuousAt (x := (y, x))).eventually (h x)).mono
      fun _ e x => e x trivial

namespace Normalize

-- As in `Cartan.CapAPI`, pullback of four-tensors.

lemma pull4_cd (z : T4 4 × Mat 4 4) :
    ContDiffAt ℝ ∞ (fun y => pull4 y.1 y.2) z := by
  have hd := contDiffAt_fst (𝕜 := ℝ) (n := ∞) (p := z)
  have hm := contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := z)
  simp only [pull4, eval4, contDiffAt_pi] at hd ⊢
  intro i j k l
  iterate 4 apply ContDiffAt.sum; intro _ _
  exact ((((hd _ _ _ _).mul (hm.matrix_elem _ _)).mul (hm.matrix_elem _ _)).mul
    (hm.matrix_elem _ _)).mul (hm.matrix_elem _ _)

variable {r : Raw X} {T R m : ℝ}

/-! ### Spatial dilation -/

def fit (R) (hm : 0 < m) : Quiet.Refit m⁻¹ R where
  pos := inv_pos.mpr hm
  street := {
    toFun y := m • y
    invFun y := m⁻¹ • y
    left_inv := inv_smul_smul₀ hm.ne'
    right_inv := smul_inv_smul₀ hm.ne' }
  cd := contDiff_id.const_smul m
  cd_symm := contDiff_id.const_smul m⁻¹
  shelf _ := .of_forall fun _ => by rw [inv_inv]; rfl

lemma data (R) (hm : 0 < m) (d : Data) (y) :
    (fit R hm).data d y = (d.h (m • y), m • d.k (m • y)) := by
  have e := (fit 0 hm).data_tail d (x := y) (by rw [mul_zero]; exact rad_nonneg _)
  rw [inv_inv] at e
  exact e

def resize (R : ℝ) (hm : 0 < m) (w : CapWing) : CapWing where
  c := (fit R hm).cap w.c
  K := (fit R hm).chart ⁻¹' w.K
  v := (fit R hm).chart.symm w.v

lemma calm [CurvatureAPI] [TopologicalSpace X] {w : X → CapWing} {x}
    (hm : 0 < m) (h : Calm r T w x ((fit R hm).chart p)) :
    Calm r T (resize R hm ∘ w) x p := by
  let f := fit R hm
  have cf : Through (fun _ => ⇑f.chart) x p :=
    .const (.of_forall fun _ => f.cd_chart.contDiffAt)
  refine {
    vacuum := (cf.graph.eventually h.vacuum).mono fun _ => f.vacuum (by decide) le_rfl
    metric := draw_through m f.cd_chart h.metric
    scale := cf.andThen h.scale
    divided := ?_
    ripple := ?_
  }
  · filter_upwards [cf.andThen h.divided] with z dz
    exact (tendsCAt_const (c₀ := m⁻¹ ^ 2) tendsto_const_nhds).smul
      ((dz.prodMk (f.cd_chart.contDiffAt.jacmat (by simp)).tendsCAt).andThen
        (pull4_cd _).tendsCAt)
  · intro ι s _ k hk he
    obtain ⟨v, hv⟩ := h.ripple s hk he
    exact ⟨f.cap v, (f.chart.continuous.continuousAt.eventually hv).mono fun q hq =>
      ⟨draw_varies m f.cd_chart hq.metric,
        SecantAt.pre f.cd_chart.contDiffAt.tendsCAt hq.scale⟩⟩

lemma star {w : CapWing} {d} (hm : 0 < m) (hw : Quiet.Past ∞ m R d w.c w.K w.v)
    (h : Quiet.AxisStar R w.c w.K w.v) :
    let u := resize R hm w
    Quiet.AxisStar (m⁻¹ * R) u.c u.K u.v := by
  intro u
  let f := fit R hm
  let L : V 4 →L[ℝ] V 4 := {
    toFun p := tx (p 0) (m • sp p)
    map_add' _ _ := by rw [Pi.add_apply, sp_add, smul_add, tx_add]
    map_smul' _ _ := by rw [Pi.smul_apply, sp_smul, smul_comm, smul_eq_mul, tx_smul]; rfl
    cont := f.chart.continuous }
  have fd (p t y) : fderiv ℝ f.chart p (tx t y) = tx t (m • y) :=
    (DFunLike.congr_fun (L.fderiv (x := p)) _).trans (f.chart_tx ..)
  have fs (p) : sp (f.chart p) = m • sp p := f.chart_sp _
  have fv : f.chart u.v = w.v := f.chart.apply_symm_apply _
  constructor
  · rw [lt_inv_mul_iff₀ hm, ← abs_of_pos hm, ← rad_smul, ← fs, fv]
    exact h.range
  · change bil (m⁻¹ ^ 2 • Coord.pullback f.chart w.c.g u.v) _ _ < _
    rw [smul_bil, Coord.pullback, bil_pull, jacmat_mulVec, fd, smul_zero, fv]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr hm)) h.timelike
  · intro p hp hn hz
    have hv := (hw.vacuum (p := f.chart p) hp).self_of_nhds
    change fderiv ℝ (w.c.Ω ∘ f.chart) _ _ < _
    rw [fderiv_comp _ (hv.cd_Ω.differentiableAt (by simp)) (f.cd_chart.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, fd, smul_sub, ← fs, ← fs, fv]
    exact h.radial hp ((f.chart.injective.ne hn).trans_eq fv) hz

lemma seam_draw {P : Pattern} (h : P.Good) (b g) (R) (hm : 0 < m) :
    draw m (old P m b) g = draw m (fit R hm).chart (seam P b g) := by
  have hc : ContDiff ℝ ∞ (if b then P.plusChart else P.minusChart) := by
    split
    · exact h.cd_plusChart
    · exact h.cd_minusChart
  unfold draw
  congr 1
  funext p
  refine (Coord.pullback_comp (hc.differentiable (by simp) _)
    ((fit R hm).cd_chart.differentiable (by simp) _) g).trans ?_
  cases b <;> rfl

lemma bottom (R) (hm : 0 < m) (y) :
    Tendsto (fit R hm).chart (𝓝 (tx 0 y)) (𝓝 (tx 0 (m • y))) := by
  have h := (fit R hm).chart.continuous.continuousAt (x := tx 0 y)
  rw [ContinuousAt, (fit R hm).chart_tx] at h; exact h

/-! ### Socket properties -/

variable [TopologicalSpace X] {u : BoxSet X} (h : u.Ready r T)

def pt (r : Raw X) : X := r.label (fun _ _ => ⟨0, by constructor <;> norm_num⟩)

lemma room (h : u.Ready r T) : 3 * u.P.B < u.R := by
  have e := h.room
  unfold Pattern.D at e
  linarith only [e, h.good.B_pos]

lemma pos (h : u.Ready r T) : 0 < u.R :=
  (mul_pos (by norm_num) h.good.B_pos).trans (room h)

lemma slot : Slot r T u.P u.m (u.m⁻¹ * u.R) (fun b x => (fit u.R h.mass).data (u.f b x)) where
  good := h.good
  mass := h.mass
  width := h.width
  upright := h.adm.upright
  radius := by
    rw [lt_inv_mul_iff₀ h.mass, mul_comm]
    exact ((h.wing true).past (pt r)).radius
  room := by rw [mul_inv_cancel_left₀ h.mass.ne']; exact room h
  static b x y hy := by
    rw [inv_mul_le_iff₀ h.mass] at hy
    have hr : 0.75 * u.R ≤ rad (u.m • y) := by
      rw [rad_smul, abs_of_pos h.mass]; linarith only [hy, pos h]
    have ee : u.m / (2 * (u.m * rad y)) = 1 / (2 * rad y) := by
      rw [mul_left_comm]
      simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (2 * rad y) h.mass.ne'
    simp only [data, Data.h, Data.k, h.adm.static b x _ hr, Data.schwarzschild, rad_smul,
      abs_of_pos h.mass, smul_zero, ee]
  common x y hy := by
    have e := h.adm.common x (u.m • y) (by rwa [rad_smul, abs_of_pos h.mass])
    simp only [Data.flipK, Data.h, Data.k, data, e, smul_neg]

lemma socket [CompactSpace X] [Static.API] [Quiet.EdgeAPI] [CurvatureAPI] [SecondAPI]
    (b : Bool) : Socket r T u.P u.m (u.m⁻¹ * u.R) b
      (fun x => (fit u.R h.mass).data (u.f b x)) (resize u.R h.mass ∘ u.shell b) := by
  let f := fit u.R h.mass
  have hu := h.wing b
  have hm := inv_mul_cancel₀ h.mass.ne'
  refine {
    past := ?_
    star x := star h.mass (hu.past x) (hu.star x)
    compact := ((Homeomorph.refl X).prodCongr f.chart).isCompact_preimage.mpr hu.compact
    vertex := f.chart.symm.continuous.comp hu.vertex
    calm := ?_
    floor := ?_
    pair _ _ e := congrArg (resize u.R h.mass) (hu.pair _ _ e)
    align := ?_
    exterior := ?_
  }
  · intro x
    rw [← hm]
    exact f.past (by decide) le_rfl (hu.past x)
  · intro x p hp
    apply calm
    refine ⟨hu.vacuum x _ hp, hu.metric x _ hp, hu.scale x _ hp, hu.divided x _ hp, ?_⟩
    intro ι s _ k hk ex
    subst x
    obtain ⟨v, hv⟩ := h.ripple b s hk
    exact ⟨_, hv _ hp⟩
  · intro y hy
    have hr : rad (u.m • y) ≤ 3 * u.P.B := by rwa [rad_smul, abs_of_pos h.mass]
    have he := hu.match_in _ hr
    have mem : ∀ᶠ p in 𝓝 (tx 0 (u.m • y)), ∀ x, 0 ≤ p 0 → p ∈ (u.shell b x).K := by
      apply tube
      intro x
      rw [nhds_prod_eq]
      refine hu.local_mem x _ ((hu.past x).bottom.mpr ?_) ?_
      · linarith only [hr, room h, pos h]
      · rw [(he.self_of_nhds x).2]; exact one_pos
    have hf := bottom u.R h.mass y
    filter_upwards [hf.eventually he, hf.eventually mem] with _ e eh x
    rw [seam_draw h.good b _ u.R h.mass]
    exact ⟨⟨draw_eq u.m (e x).1, (e x).2⟩, eh x⟩
  · intro y hlo hhi
    -- Apply `aligned` for a single member and use the uniform
    -- input alignment to get uniform agreement.
    let x₀ := pt r
    have e₀ : Quiet.Aligned u.m u.R (u.shell b x₀).c := fun _ h1 h2 =>
      (hu.align _ h1 h2).mono fun _ e => e _
    have he := f.aligned (hu.past x₀).toLeg e₀ hlo hhi
    rw [hm] at he
    rw [inv_mul_le_iff₀ h.mass] at hlo
    rw [mul_left_comm, le_inv_mul_iff₀ h.mass] at hhi
    have hh := hu.align (u.m • y) (by rwa [rad_smul, abs_of_pos h.mass])
      (by rwa [rad_smul, abs_of_pos h.mass])
    filter_upwards [he, (bottom u.R h.mass y).eventually hh] with p e₀ e x
    rw [← e₀.1, ← e₀.2]
    exact ⟨draw_eq u.m ((e x).1.trans (e x₀).1.symm), (e x).2.trans (e x₀).2.symm⟩
  · intro i j y hlo hhi
    rw [le_inv_mul_iff₀ h.mass] at hhi
    have hh := hu.exterior i j (u.m • y) (by rwa [rad_smul, abs_of_pos h.mass])
      (by rw [rad_smul, abs_of_pos h.mass]; linarith only [hhi, pos h])
    filter_upwards [(bottom u.R h.mass y).eventually hh] with p e using ⟨draw_eq u.m e.1, e.2⟩

end Normalize

theorem normalize [TopologicalSpace X] [CompactSpace X] [Static.API] [Quiet.EdgeAPI]
    [CurvatureAPI] [SecondAPI] {r : Raw X} {u : BoxSet X} {T} (h : u.Ready r T) :
    ∃ P m R d, Slot r T P m R d ∧ ∀ b, ∃ w, Socket r T P m R b (d b) w :=
  ⟨_, _, _, _, Normalize.slot h, fun b => ⟨_, Normalize.socket h b⟩⟩

/-! ### Uniform patches -/

def triple (c : Cap) (p : V 4) := (c.g p, c.Ω p, c.d p)

variable {c c' : Cap}

/-- Agreement at a point. -/
def Same (c c' : Cap) (p : V 4) : Prop :=
  c.g p = c'.g p ∧ c.Ω p = c'.Ω p ∧ c.d p = c'.d p

lemma Same.transfer (h : ∀ᶠ q in 𝓝 p, Same c' c q) (hv : c.Vacuum ∞ p) :
    c'.Vacuum ∞ p :=
  hv.congr (h.mono fun _ e => e.1) (h.mono fun _ e => e.2.1) (h.mono fun _ e => e.2.2)

lemma Calm.slice [TopologicalSpace X] {r : Raw X} {T} {w : X → CapWing} {x}
    (h : Calm r T w x p) : ∀ᶠ q in 𝓝 p, (w x).c.Vacuum ∞ q :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.vacuum

lemma same_iff : Same c c' p ↔ triple c p = triple c' p := by simp [Same, triple]

variable {r : Raw X} {T R m : ℝ}

section

variable [TopologicalSpace X] {w w' : X → CapWing} {x : X}

lemma varies_congr {ι} {s : Ripple ι} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Pair → V 4 → F} {d} (h : s.Varies f d p) (e : ∀ᶠ q in 𝓝 p, ∀ i, g i q = f i q) :
    s.Varies g d p :=
  h.congr
    ((tendsto_snd.eventually e).mono fun _ eq => (eq _).symm)
    ((tendsto_snd.eventually e).mono fun _ eq => (eq _).symm)
    (e.mono fun _ eq => (eq _).symm) .rfl

lemma Calm.congr (h : Calm r T w x p) (e : ∀ᶠ q in 𝓝 p, ∀ i, Same (w' i).c (w i).c q) :
    Calm r T w' x p := by
  have hs := continuous_snd.continuousAt (x := (x, p))
  refine {
    vacuum := ?_
    metric := h.metric.congr ((hs.eventually e).mono fun z eq => (eq z.1).1)
    scale := h.scale.congr ((hs.eventually e).mono fun z eq => (eq z.1).2.1)
    divided := h.divided.congr ((hs.eventually e).mono fun z eq => (eq z.1).2.2)
    ripple := ?_ }
  · filter_upwards [h.vacuum, hs.eventually (eventually_eventually_nhds.mpr e)] with z v e
    exact Same.transfer (e.mono fun _ eq => eq _) v
  · intro ι s _ _ h0 hx
    obtain ⟨v, hv⟩ := h.ripple s h0 hx
    use v
    filter_upwards [hv, eventually_eventually_nhds.mpr e] with y hy ey
    exact ⟨varies_congr hy.metric (ey.mono fun _ eq _ => (eq _).1),
      varies_congr hy.scale (ey.mono fun _ eq _ => (eq _).2.1)⟩

lemma calm_constant (u : CapWing) (hv : ∀ᶠ q in 𝓝 p, u.c.Vacuum ∞ q) :
    Calm r T (fun _ => u) x p where
  vacuum := continuous_snd.continuousAt.eventually hv
  metric := .const (hv.mono fun _ h => h.cd_g)
  scale := .const (hv.mono fun _ h => h.cd_Ω)
  divided := .const (hv.mono fun _ h => h.cd_d)
  ripple _ _ _ hk _ := ⟨⟨0, 0, 0⟩, hv.mono fun _ h =>
    ⟨SecantAt.fixed hk.step h.cd_g, SecantAt.fixed hk.step h.cd_Ω⟩⟩

end

/-! ### Preserving geometry -/

section

variable {K : Set (V 4)} {v : V 4}

lemma gradUp_eq (eg : c'.g p = c.g p) (eo : c'.Ω =ᶠ[𝓝 p] c.Ω) :
    Coord.gradUp c'.g c'.Ω p = Coord.gradUp c.g c.Ω p := by
  simp only [Coord.gradUp, eg, eo.pd_eq]

lemma outflow (h : Quiet.Outflow c c.Ω p)
    (eg : c'.g p = c.g p) (eo : c'.Ω =ᶠ[𝓝 p] c.Ω) :
    Quiet.Outflow c' c'.Ω p := by
  rw [Quiet.Outflow, gradUp_eq eg eo, eg]; exact h

lemma preserve (h : Quiet.PastShape c K v) (hs : Quiet.AxisStar R c K v)
    (eo : ∀ p ∈ K, c'.Ω =ᶠ[𝓝 p] c.Ω)
    (eg : ∀ p ∈ K, c.Ω p = 0 → c'.g =ᶠ[𝓝 p] c.g) :
    Quiet.PastShape c' K v ∧ Quiet.AxisStar R c' K v := by
  have vo := eo v h.vertex
  have vg := eg v h.vertex h.Ω_zero
  refine ⟨{ h with
    local_iff := ?_
    scri := ?_
    Ω_zero := vo.eq_of_nhds.trans h.Ω_zero
    crit := vo.fderiv_eq.trans h.crit
    hess := ?_
    cone_iff := ?_ }, ⟨hs.range, ?_, ?_⟩⟩
  · intro p hp hn
    filter_upwards [h.local_iff hp hn, eo p hp] with q hh e
    rwa [e]
  · intro p hp hn hz
    rw [(eo p hp).eq_of_nhds] at hz
    exact outflow (h.scri hp hn hz) (eg p hp hz).eq_of_nhds (eo p hp)
  · rw [Coord.hessian_congr vg vo, vg.eq_of_nhds]; exact h.hess
  · filter_upwards [h.cone_iff, vg, vo.eventuallyEq_nhds] with q h e1 e2
    rwa [gradUp_eq e1 e2, e2.eq_of_nhds]
  · rw [vg.eq_of_nhds]; exact hs.timelike
  · intro p hp hn hz
    rw [(eo p hp).fderiv_eq]
    exact hs.radial hp hn ((eo p hp).eq_of_nhds.symm.trans hz)

end

lemma same_data [SecondAPI] {y}
    (eg : c'.g =ᶠ[𝓝 (tx 0 y)] c.g) (eo : c'.Ω =ᶠ[𝓝 (tx 0 y)] c.Ω) :
    ∀ᶠ z in 𝓝 y, c'.Ω (tx 0 z) = c.Ω (tx 0 z) ∧
      Coord.sliceData c'.physical 0 z = Coord.sliceData c.physical 0 z := by
  have hc := (continuous_const (y := (0 : ℝ))).tx (continuous_id' (X := V 3))
  filter_upwards [hc.continuousAt.eventually eo,
    hc.continuousAt.eventually (Cap.physical_congr eg eo).eventuallyEq_nhds]
    with _ a b using ⟨a, Coord.sliceData_congr b⟩

lemma preserve_past [SecondAPI] {d K v}
    (h : Quiet.Past ∞ 1 R d c K v) (hs : Quiet.AxisStar R c K v)
    (e : ∀ p ∈ K, ∀ᶠ q in 𝓝 p, Same c' c q) :
    Quiet.Past ∞ 1 R d c' K v ∧ Quiet.AxisStar R c' K v := by
  have eg (p) (hp : p ∈ K) : c'.g =ᶠ[𝓝 p] c.g := (e p hp).mono fun _ a => a.1
  have eo (p) (hp : p ∈ K) : c'.Ω =ᶠ[𝓝 p] c.Ω := (e p hp).mono fun _ a => a.2.1
  obtain ⟨hp, ha⟩ := preserve h.toPastShape hs eo fun p h _ => eg p h
  refine ⟨{
    toPastShape := hp
    mass := h.mass
    radius := h.radius
    bottom := h.bottom
    vacuum := ?_
    inner := ?_
    outer := ?_ }, ha⟩
  · intro p hp
    filter_upwards [h.vacuum hp, eventually_eventually_nhds.mpr (e p hp)] with q hq eq
    exact Same.transfer eq hq
  · intro y hy hr
    filter_upwards [h.inner hy hr, same_data (eg _ hy) (eo _ hy)] with z hz ez
    rwa [ez.1, ez.2]
  · intro y hy hr
    filter_upwards [h.outer hy hr, same_data (eg _ hy) (eo _ hy)] with z hz ez
    rwa [ez.1, ez.2]

variable {P : Pattern} {b : Bool} {d : Bool → X → Data} {y : V 3}

lemma Slot.inner (h : Slot r T P m R d) (hy : m * rad y ≤ 3 * P.B) :
    rad y < R :=
  (mul_lt_mul_iff_right₀ h.mass).mp (hy.trans_lt h.room)

/-! ### Attaching the static end

We impose agreement with the old fields uniformly through the
union of all bent compacta, and keep global equality whenever
the labels on this wing agree (at this pre-insertion stage).
At the intersection with the static patch, we have
*uniform* agreement on the metric and scale from alignment. We get
it for the divided tensor too: here it matters that these
intersection points are on the common bottom, thus in the cap
of every family member.
-/

namespace Attach

open Quiet

def edgeZone (R S : ℝ) : Set (V 4) :=
  {p | (R ≤ rad (sp p) ∧ p 0 ≤ 0) ∨ S ≤ rad (sp p)}

def coverK (w : X → CapWing) : Set (V 4) :=
  Prod.snd '' {z : X × V 4 | z.2 ∈ (w z.1).K}

def Shelf (R S : ℝ) (w : X → CapWing) : Prop :=
  ∀ p ∈ edgeZone R S, ∀ᶠ q in 𝓝 p, ∀ x, Same (w x).c (edge 1 R) q

def Bound (S : ℝ) (w : X → CapWing) : Prop :=
  ∀ p ∈ coverK w, rad (sp p) < S

variable {w : X → CapWing} {S : ℝ}

lemma cover {x} (hp : p ∈ (w x).K) : p ∈ coverK w := ⟨(x, p), hp, rfl⟩

variable [TopologicalSpace X] (h : Slot r T P m R d)
  (s : Socket r T P m R b (d b) w)

include s

lemma compact : IsCompact (coverK w) := s.compact.image continuous_snd

lemma bottom (hy : rad y ≤ 10 * R) : tx 0 y ∈ coverK w :=
  cover ((s.past (Normalize.pt r)).bottom.mpr hy)

include h

lemma agree [CompactSpace X] [EdgeAPI] [WeylAPI]
    (bound : Bound S w) (hp : p ∈ coverK w) (hz : p ∈ edgeZone R S) :
    ∀ᶠ q in 𝓝 p, ∀ x, Same (w x).c (edge 1 R) q := by
  obtain ⟨hy, ht⟩ := hz.resolve_right (bound p hp).not_ge
  obtain ⟨⟨x, p⟩, hp, rfl⟩ := hp
  change p ∈ (w x).K at hp
  have ep : tx 0 (sp p) = p := by rw [← ht.antisymm ((s.past x).nonneg hp).1, tx_sp]
  have hr := (s.past x).bottom.mp (ep.symm ▸ hp)
  have e := s.align _ hy hr
  have he := EdgeAPI.vacuum_bottom (R := R) (by simpa using h.radius) (outer_of_le h.radius hy) hr
  have hv : ∀ᶠ q in 𝓝 (tx 0 (sp p)), ∀ z, (w z).c.Vacuum ∞ q :=
    tube fun z => (s.calm z _ ((s.past z).bottom.mpr hr)).vacuum
  rw [ep] at e he hv
  filter_upwards [hv, he, eventually_eventually_nhds.mpr e] with q v ve eq i
  have ed := WeylAPI.congr (v i) ve (eq.mono fun _ a => (a i).1) (eq.mono fun _ a => (a i).2)
  exact ⟨(eq.self_of_nhds i).1, (eq.self_of_nhds i).2, ed.eq_of_nhds⟩

-- Index changes by the range of the old cap family; this way
-- agreement across matching labels carries over literally.

def swap (w : X → CapWing) (f : range w → Cap) (x : X) : CapWing :=
  { w x with c := f ⟨w x, mem_range_self x⟩ }

lemma glue [CompactSpace X] [EdgeAPI] [WeylAPI] (bound : Bound S w) :
    ∃ f : range w → Cap, Shelf R S (swap w f) ∧
      ∀ p ∈ coverK w, ∀ᶠ q in 𝓝 p, ∀ x, Same (swap w f x).c (w x).c q := by
  have hc : Continuous (fun p : V 4 => rad (sp p)) := continuous_rad.comp continuous_sp
  have hz : IsClosed (edgeZone R S) :=
    ((isClosed_le continuous_const hc).inter
      (isClosed_le (continuous_apply _) continuous_const)).union
      (isClosed_le continuous_const hc)
  obtain ⟨g, gk, gz⟩ := NP.glue_closed
    (f := fun p (x : range w) => triple x.val.c p)
    (g := fun p _ => triple (edge 1 R) p)
    (compact s).isClosed hz fun p pk pz => by
      filter_upwards [agree h s bound pk pz] with _ e
      funext x
      rcases x with ⟨_, i, rfl⟩
      exact same_iff.mp (e i)
  let f (x) : Cap := ⟨fun p => (g p x).1, fun p => (g p x).2.1, fun p => (g p x).2.2⟩
  refine ⟨f, fun p hp => ?_, fun p hp => ?_⟩
  · filter_upwards [gz p hp] with _ e x
    exact same_iff.mpr (congrFun e ⟨_, mem_range_self x⟩)
  · filter_upwards [gk p hp] with _ e x
    exact same_iff.mpr (congrFun e ⟨_, mem_range_self x⟩)

lemma attach [CompactSpace X] [EdgeAPI] [WeylAPI] [SecondAPI] :
    ∃ w' S, Socket r T P m R b (d b) w' ∧ Shelf R S w' ∧ 10 * R ≤ S ∧ Bound S w' := by
  obtain ⟨c, hc⟩ := ((compact s).image (continuous_rad.comp continuous_sp)).bddAbove
  let S := max (10 * R) (c + 1)
  have bound : Bound S w := fun p hp =>
    ((hc (mem_image_of_mem _ hp)).trans_lt (lt_add_one c)).trans_le (le_max_right ..)
  obtain ⟨f, shelf, e⟩ := glue h s bound
  have ps (x) := preserve_past (c' := (swap w f x).c) (s.past x) (s.star x)
    (fun p hp => (e p (cover hp)).mono fun _ he => he x)
  refine ⟨swap w f, S, {
    past x := (ps x).1
    star x := (ps x).2
    compact := s.compact
    vertex := s.vertex
    calm x p hp := (s.calm x _ hp).congr (e p (cover hp))
    floor := ?_
    pair := ?_
    align := ?_
    exterior := ?_ }, shelf, le_max_left .., bound⟩
  · intro y hy
    have hp := bottom s (y := y) (by rarith [h.inner hy, h.radius])
    filter_upwards [s.floor y hy, e _ hp] with _ a eq x
    rw [(eq x).1, (eq x).2.1]
    exact a x
  · intro i j eq
    simp only [swap, s.pair i j eq]
  · intro y hy hr
    filter_upwards [s.align y hy hr, e _ (bottom s hr)] with _ a eq x
    rw [(eq x).1, (eq x).2.1]
    exact a x
  · intro i j y hy hr
    have hp := bottom s (y := y) (by rarith [hr, h.radius])
    filter_upwards [s.exterior i j y hy hr, e _ hp] with _ a eq
    rw [(eq (r.label i)).1, (eq (r.label i)).2.1, (eq (r.label j)).1, (eq (r.label j)).2.1]
    exact a

end Attach

/-! ### The vertex is last; density

We can use a simple maximum argument since the quiet caps here are
equipped with the radial property. Any nonvertex point yields a
physical point on the same time slice and hence also on a later slice.
So the time maximum on the closure of the physical part is attained
at the vertex. In particular we need not analyze its local Hessian
geometry further to obtain density.
-/

namespace Max

open Quiet

lemma rise {f : V 4 → ℝ} (hf : fderiv ℝ f p ≠ 0) : ∃ᶠ q in 𝓝 p, f p < f q :=
  fun hn => hf (IsLocalMax.fderiv_eq_zero (hn.mono fun _ h => le_of_not_gt h))

lemma rise_horizontal {f : V 4 → ℝ} {y : V 3}
    (hf : DifferentiableAt ℝ f p) (hne : fderiv ℝ f p (tx 0 y) ≠ 0) :
    ∃ᶠ q in 𝓝 p, q 0 = p 0 ∧ f p < f q := by
  intro hn
  let g (t : ℝ) := p + t • tx 0 y
  have dg : HasDerivAt g (tx 0 y) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (tx 0 y)).const_add p)
  have e : g 0 = p := by simp [g]
  have hm : IsLocalMax (f ∘ g) 0 := by
    change ∀ᶠ t in 𝓝 0, f (g t) ≤ f (g 0)
    rw [e]
    have ht : Tendsto g (𝓝 0) (𝓝 p) := e ▸ dg.continuousAt
    filter_upwards [ht.eventually hn] with t h
    exact le_of_not_gt fun hlt => h ⟨by simp [g], hlt⟩
  exact hne (hm.hasDerivAt_eq_zero (hf.hasFDerivAt.comp_hasDerivAt_of_eq _ dg e.symm))

section

variable {w : CapWing} {e : Data} (h : Past ∞ 1 R e w.c w.K w.v)
  (s : AxisStar R w.c w.K w.v)
include h s

lemma later (hp : p ∈ w.K) (hn : p ≠ w.v) :
    ∃ q ∈ w.K, 0 < w.c.Ω q ∧ p 0 < q 0 := by
  obtain ⟨ht, ho⟩ := h.nonneg hp
  have hw := (h.vacuum hp).self_of_nhds
  obtain ⟨q, hq, ho, he⟩ : ∃ q ∈ w.K, 0 < w.c.Ω q ∧ q 0 = p 0 := by
    rcases ho.lt_or_eq with ho | ho
    · exact ⟨_, hp, ho, rfl⟩
    have hr := rise_horizontal (hw.cd_Ω.differentiableAt (by simp)) (s.radial hp hn ho.symm).ne
    obtain ⟨q, ⟨he, hlt⟩, hm⟩ := (hr.and_eventually (h.local_iff hp hn)).exists
    rw [← ho] at hlt
    exact ⟨q, hm.mpr ⟨he.symm ▸ ht, hlt.le⟩, hlt, he⟩
  have hne : q ≠ w.v := by rintro rfl; exact ho.ne' h.Ω_zero
  have hr : ∃ᶠ z in 𝓝 q, q 0 < z 0 := by
    apply rise
    intro hn
    have e := t_fd q (tx 1 0)
    rw [hn] at e
    exact zero_ne_one e
  have hev := (h.vacuum hq).self_of_nhds.cd_Ω.continuousAt.eventually (lt_mem_nhds ho)
  obtain ⟨z, ⟨hz, hm⟩, hz'⟩ := ((hr.and_eventually (h.local_iff hq hne)).and_eventually hev).exists
  rw [he] at hz
  exact ⟨z, hm.mpr ⟨ht.trans hz.le, hz'.le⟩, hz', hz⟩

lemma vertex :
    w.v ∈ closure (w.bulk R) ∧ ∀ p ∈ w.area R, p ≠ w.v → p 0 < w.v 0 := by
  let K := w.K ∩ closure (w.bulk R)
  have mem {p} (hp : p ∈ w.K) (ho : 0 < w.c.Ω p) : p ∈ K :=
    ⟨hp, subset_closure ⟨Or.inl hp, ho⟩⟩
  have hc : IsCompact K := h.compact.inter_right isClosed_closure
  have hn : K.Nonempty := by
    have hp : tx 0 0 ∈ w.K := h.bottom.mpr (by rw [rad_zero]; rarith [h.radius])
    have ho := (h.inner hp (by rw [rad_zero]; rarith [h.radius])).self_of_nhds.1
    exact ⟨_, mem hp (by rw [ho]; exact one_pos)⟩
  obtain ⟨z, hz, hm⟩ := hc.exists_isMaxOn hn (continuous_apply 0).continuousOn
  have hlt (p) (hp : p ∈ w.K) (hne : p ≠ w.v) : p 0 < z 0 := by
    obtain ⟨q, hq, ho, ht⟩ := later h s hp hne
    exact ht.trans_le (hm (mem hq ho))
  have e : z = w.v := by_contra fun hne => lt_irrefl _ (hlt z hz.1 hne)
  subst z
  refine ⟨hz.2, ?_⟩
  rintro p (hp | hp) hne
  · exact hlt p hp hne
  · exact hp.2.1.trans_lt h.time_pos

end

lemma closure_bulk [Static.API] {w : CapWing} (h : w.Sound R)
    (hv : w.v ∈ closure (w.bulk R)) : closure (w.bulk R) = w.area R := by
  refine Set.Subset.antisymm (closure_minimal (fun _ hp => hp.1) h.closed) ?_
  intro p hp
  rcases eq_or_ne p w.v with rfl | hne
  · exact hv
  rcases (h.Ω_nonneg hp).lt_or_eq with ho | ho
  · exact subset_closure ⟨hp, ho⟩
  have hf : p ∈ w.face R := ⟨hp, ho.symm⟩
  have hd : fderiv ℝ w.c.Ω p ≠ 0 := by
    intro he
    have ge : Coord.gradUp w.c.g w.c.Ω p = 0 := by
      simp [Coord.gradUp, pd, he]
      exact Matrix.mulVec_zero _
    exact (h.outflow hf hne).1.ne' (congrFun ge 0)
  have hev := (depth_cd h.radius).continuous.continuousAt.eventually
    (lt_mem_nhds (face_deep h hf))
  refine mem_closure_iff_frequently.mpr
    ((((rise hd).and_eventually hev).and_eventually (h.local_iff hp hne)).mono ?_)
  rintro q ⟨⟨hq, ht⟩, e⟩
  rw [← ho] at hq
  exact ⟨e.mpr ⟨ht.le, hq.le⟩, hq⟩

end Max

/-! ### Normalized wings after unbending -/

variable [TopologicalSpace X]

/-- Normalized cap family, extended through the static end. The
remaining step will be to lower to a common slice, introducing
the possible singularity at the origin. -/
structure Stock (r : Raw X) (T : ℝ) (P : Pattern) (m R : ℝ)
    (b : Bool) (d : X → Data) (w : X → CapWing) : Prop
    extends Socket r T P m R b d w where
  sound (x) : (w x).Sound R
  closure (x) : closure ((w x).bulk R) = (w x).area R
  backup (x) : (w x).Backup R
  through (x : X) (p : V 4) : p ∈ (w x).area R → Calm r T w x p
  edge (p : V 4) : p ∈ wedge R → ∀ᶠ q in 𝓝 p, ∀ x, Same (w x).c (Quiet.edge 1 R) q

namespace Sew

open Build.Attach Quiet

def leg (R S : ℝ) (w : CapWing) (d : Data) : NP.Leg where
  d := d.flipK
  K := w.area R
  g := w.c.g
  Ω := w.c.Ω
  s := NP.scaleS w.c.g w.c.Ω
  b := height R
  v := w.v
  σ := id
  m := 1
  R := R
  r := S

variable {w : X → CapWing} {S : ℝ} (h : Slot r T P m R d)
  (s : Socket r T P m R b (d b) w) (hs : Shelf R S w)

include h s hs in
lemma sewing (hr : 10 * R ≤ S) (bound : Bound S w) (x) :
    (leg R S (w x) (d b x)).Sewing (w x).c (w x).K := by
  let l := leg R S (w x) (d b x)
  have e : l.d.flipK.pullback l.σ = d b x := by
    simp only [l, leg, Data.pullback_id, Data.flipK_flipK]
  change l.Sewing _ _
  refine {
    past := by rw [e]; exact s.past x
    static := by rw [e]; exact h.static b x
    σ_bij := Function.bijective_id
    cd_σ := contDiff_id
    cd_inv := ?_
    threshold := hr
    static_end := ?_
    σ_tail := fun _ _ => rfl
    b_eq := fun _ => rfl
    s_eq := rfl
    bound := fun hp => bound _ (cover hp)
    seam := fun _ => ⟨.rfl, .rfl⟩
    seam_edge := fun hp => ⟨(hs _ hp).mono fun _ e => (e x).1,
      (hs _ hp).mono fun _ e => (e x).2.1⟩
    mem := or_congr Iff.rfl ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩ }
  · have he : Function.invFun l.σ = id :=
      funext (Function.leftInverse_invFun Function.injective_id)
    rw [he]
    exact contDiff_id
  · intro y hy
    have h' := h.static b x y (le_trans (by rarith [h.radius, hr] : R ≤ S) hy)
    change (d b x).flipK y = Data.schwarzschild 1 y
    rw [Data.flipK, Data.h, Data.k, h', Data.schwarzschild]
    simp

variable {x : X}

omit [TopologicalSpace X] in
include hs in
lemma wedge_same (hp : p ∈ wedge R) :
    ∀ᶠ q in 𝓝 p, ∀ x, Same (w x).c (edge 1 R) q :=
  hs p (.inl ⟨hp.1, hp.2.1⟩)

include s in
lemma aligned (x) : Aligned 1 R (w x).c :=
  fun _ hy hr => (s.align _ hy hr).mono fun _ e => e x

variable [Static.API]
include h s

lemma bent : p ∈ (w x).K ↔ p ∈ (w x).area R ∧ 0 ≤ p 0 := by
  refine ⟨fun hp => ⟨Or.inl hp, ((s.past x).nonneg hp).1⟩, ?_⟩
  rintro ⟨hp | hp, ht⟩
  · exact hp
  have ho := outer_of_le h.radius hp.1
  have hb := hp.2.2.2
  rw [Static.bend_zero, hp.2.1.antisymm ht, sub_zero] at hb
  rw [← tx_sp p, hp.2.1.antisymm ht]
  exact (s.past x).bottom.mpr ((ho.outerFacts.B_nonneg R).mp hb)

variable [EdgeAPI]
include hs

lemma early :
    p ∈ (w x).face R ∧ p 0 ≤ 0 ↔
      10 * R ≤ rad (sp p) ∧ p 0 = Static.B 1 R (sp p) := by
  have hR : 0 < R := by rarith [h.radius]
  have hu (hy : R ≤ rad (sp p)) (ht : p 0 ≤ 0) :
      (w x).c.Ω p = 0 ↔ p 0 = Static.B 1 R (sp p) := by
    rw [((hs p (.inl ⟨hy, ht⟩)).self_of_nhds x).2.1, EdgeAPI.Ω_zero_iff _ hR,
      Static.bend_zero, sub_eq_zero, eq_comm]
  constructor
  · rintro ⟨⟨hp, hz⟩, ht⟩
    have hy : R ≤ rad (sp p) := by
      rcases hp with hp | hp
      · by_contra! hlt
        have he : tx 0 (sp p) = p := by rw [← ht.antisymm ((s.past x).nonneg hp).1, tx_sp]
        have hh := ((s.past x).inner (he.symm ▸ hp) hlt.le).self_of_nhds.1
        rw [he, hz] at hh
        exact zero_ne_one hh
      exact hp.1
    have ho := outer_of_le h.radius hy
    have e := (hu hy ht).mp hz
    exact ⟨le_of_not_gt (by rwa [← ho.outerFacts.B_pos, ← e, not_lt]), e⟩
  · rintro ⟨hr, e⟩
    have hy : R ≤ rad (sp p) := by rarith [hr, hR]
    have ho := outer_of_le h.radius hy
    have ht : p 0 ≤ 0 := by rw [e, ← not_lt, ho.outerFacts.B_pos]; exact not_lt_of_ge hr
    have hb : Static.bend 1 R p 0 = 0 := by rw [Static.bend_zero, e, sub_self]
    refine ⟨⟨Or.inr ⟨hy, ht, ?_, hb.ge⟩, (hu hy ht).mpr e⟩, ht⟩
    rw [depth_outer h.radius ho, hb]
    rarith [ho.outerFacts.F_lower]

lemma out (hp : p ∈ (w x).face R) (hne : p ≠ (w x).v) : Outflow (w x).c (w x).c.Ω p := by
  rcases hp.1 with hq | hq
  · exact (s.past x).scri hq hne hp.2
  · have e := wedge_same hs hq
    have eq := e.self_of_nhds x
    exact outflow (EdgeAPI.outflow (by rarith [h.radius]) (wedge_zone h.radius hq)
      (wedge_sliced h.radius hq) (eq.2.1.symm.trans hp.2)) eq.1
      (e.mono fun _ he => (he x).2.1)

lemma through (hp : p ∈ (w x).area R) : Calm r T w x p := by
  rcases hp with hp | hp
  · exact s.calm _ _ hp
  · exact (calm_constant ⟨_, ∅, 0⟩ (wedge_vacuum h.radius hp)).congr (wedge_same hs hp)

lemma result [CurvatureAPI] [BianchiAPI] [SecondAPI] (hr : 10 * R ≤ S) (bound : Bound S w) :
    Stock r T P m R b (d b) w := by
  have g (x) := (sewing h s hs hr bound x).good
  have v (x) := Max.vertex (s.past x) (s.star x)
  have sound (x) : (w x).Sound R := {
    radius := h.radius
    shape := (s.past x).toPastShape
    bottom := (s.past x).bottom
    last := (v x).2 _
    bent := bent h s
    edge hp := (wedge_same hs hp).mono fun _ e => ⟨(e x).1, (e x).2.1⟩
    aligned := aligned s x
    early := early h s hs
    vacuum hp _ := (through h s hs hp).slice
    near := by
      have e := s.floor 0 (by rw [rad_zero, mul_zero]; rarith [h.good.B_pos])
      rw [tx_zero_zero] at e
      exact e.mono fun _ eq => (eq x).1.2
    closed := (g x).closed
    depth_nonneg := (g x).depth_nonneg _
    Ω_nonneg := (g x).Ω_nonneg _
    local_iff := (g x).local_iff _
    outflow := out h s hs
    base_mem y := ⟨(g x).base_mem y, (g x).Ω_base_pos y⟩ }
  exact {
    toSocket := s
    sound := sound
    closure x := Max.closure_bulk (sound x) (v x).1
    backup x := ⟨_, _, s.past x, aligned s x, rfl, fun _ _ => .rfl,
      _, g x, rfl, rfl, rfl, rfl⟩
    through _ _ := through h s hs
    edge _ := wedge_same hs }

end Sew

/-- Load the normalized caps and attach the static ends. -/
theorem loadStock [CompactSpace X] [Static.API] [Quiet.EdgeAPI] [Quiet.WeylAPI]
    [CurvatureAPI] [SecondAPI] [BianchiAPI] {u : BoxSet X} (h : u.Ready r T) :
    ∃ P m R d, ∃ w : Bool → X → CapWing,
      Slot r T P m R d ∧ ∀ b, Stock r T P m R b (d b) (w b) := by
  obtain ⟨P, m, R, d, h, s⟩ := normalize h
  have hc (b) : ∃ w, Stock r T P m R b (d b) w := by
    obtain ⟨_, s₀⟩ := s b
    obtain ⟨_, _, s₁, shelf, hr, bound⟩ := Attach.attach h s₀
    exact ⟨_, Sew.result h s₁ shelf hr bound⟩
  choose w hw using hc
  exact ⟨_, _, _, _, _, h, hw⟩

end

/-!
## Part II. Lowering the seams

After normalization and unbending. We want to push the inner
portion of each seam down (in outward time) to make the two
meet. In the original core coordinates, seam heights are
`ℓ ± u*bump` as in the door construction. Thus there is a slab of
the core to insert. We use a smooth time stretching, lowering
both to a common intermediate seam. It is convenient to do this
by convex interpolation of the two heights, in potentially very
unequal units (core time; spatial radius rescales by mass).

Here we arrange spacelike slicing through the insertion and
matching with the old seam through an open overlap region. To be
precise, we do the preparation needed for defining the new
fields: make a chart `θ` to pull from the core in the insertion
region and a little beyond it.
-/

section

def window (P : Pattern) (m η : ℝ) : Set (V 4) :=
  {p | m * rad (sp p) < 3 * P.B ∧ |p 0| < η}

/-- Insertion charts, to be used on open windows. There the cap
scale is trivial, and in the fringe (near the outer or upper edge
of the window) the chart agrees with the old chart across the door
seam. At the bottom it is symmetric across wings; at nonzero
bottom points in the window it lands in the broad region where
all labeled cores agree. -/
structure Tilt (r : Raw X) (T : ℝ) (P : Pattern) (m : ℝ)
    (w : Bool → X → CapWing) (η : ℝ) (θ : Bool → V 4 → V 4) : Prop where
  pos : 0 < η
  cd (b) : ContDiff ℝ ∞ (θ b)
  det (b p) : (jacmat (θ b) p).det ≠ 0
  ne (b p) : p ≠ 0 → θ b p ≠ 0
  range (b p) : p ∈ window P m η → rad (θ b p) < T
  sliced (b x p) : p ∈ window P m η → p ≠ 0 ∨ x ∈ r.regular →
    Sliced (Coord.pullback (θ b) (r.g x) p)
  floor (b x p) : p ∈ window P m η →
    (w b x).c.Ω p = 1 ∧
    (w b x).c.g p = draw m (old P m b) (r.g x) p ∧ (w b x).c.Vacuum ∞ p
  fringe (b) (p : V 4) : 2 * P.B < m * rad (sp p) ∨ η / 2 < p 0 → θ b p = old P m b p
  center (b) : ∀ᶠ p in 𝓝 0, θ b (stamp m b p) = m • p
  reflect (y) : θ true ∘ orient false =ᶠ[𝓝 (tx 0 y)] θ false
  broad (b y) : y ≠ 0 → let z := θ b (tx 0 y); |z 0| < rad (sp z)

namespace Interpolate

/-! ### Graphs within the door slab -/

variable (P : Pattern)

def gap (y : V 3) := P.plus y - P.minus y
def ht (a : ℝ) (y : V 3) := P.minus y + a * gap P y
def off (a : ℝ) (z : V 4) := z 0 - ht P a (sp z)

/-- Future weight for the common seam: zero height on the plateau. -/
def low := (P.u - P.ℓ) / (2 * P.u)

def target (b : Bool) : ℝ := if b then 1 else 0

variable {P} {a : ℝ} {b : Bool} {y : V 3} {z : V 4}

lemma ht_zero (y) : ht P 0 y = P.minus y := by rw [ht, zero_mul, add_zero]
lemma ht_one (y) : ht P 1 y = P.plus y := by rw [ht, gap, one_mul]; ring

section

variable (h : P.Good)
include h

lemma gap_nn (y) : 0 ≤ gap P y := sub_nonneg.mpr (h.minus_le_plus y)

lemma low_range : low P ∈ Icc 0 1 := by
  have h2 : 0 < 2 * P.u := by rarith [h.pos]
  obtain ⟨a, b⟩ := abs_lt.mp h.small
  rw [mem_Icc, low, le_div_iff₀ h2, div_le_iff₀ h2]
  constructor <;> linarith only [h2, a, b]

lemma slab (ha : a ∈ Icc 0 1) (y) : tx (ht P a y) y ∈ P.slab := by
  simp only [Pattern.slab, mem_ofPred_eq, tx_zero, sp_tx, mem_Icc, ht]
  refine ⟨le_add_of_nonneg_right (mul_nonneg ha.1 (gap_nn h y)), ?_⟩
  rw [add_comm, ← le_sub_iff_add_le]
  exact mul_le_of_le_one_left (gap_nn h y) ha.2

lemma low_plateau (hy : rad y ≤ P.B) : ht P (low P) y = 0 := by
  have e : gap P y = 2 * P.u := by
    rw [gap, h.minus_inner hy, h.plus_inner hy, Pattern.Q]
    ring
  rw [ht, e, low, div_mul_cancel₀ _ (by rarith [h.pos]), h.minus_inner hy]
  ring

lemma low_broad (hy : y ≠ 0) : |ht P (low P) y| < rad y := by
  rcases le_or_gt (rad y) P.B with hr | hr
  · rw [low_plateau h hr, abs_zero]
    exact rad_pos_iff.mpr hy
  · exact (h.abs_le (slab h (low_range h) y)).trans_lt hr

lemma outer (hy : 2 * P.B ≤ rad y) : ht P a y = P.ℓ := by
  rw [ht, gap, h.plus_outer hy, h.minus_outer hy, sub_self, mul_zero, add_zero]

lemma gap_cd : ContDiff ℝ ∞ (gap P) := h.cd_plus.sub h.cd_minus

lemma off_da (a) (z) : DifferentiableAt ℝ (off P a) z :=
  (t_cd.sub ((h.cd_minus.add (contDiff_const.mul (gap_cd h))).comp
    contDiff_sp)).differentiable (by simp) z

variable {g : Mat 4 4}

lemma convex (hu : P.UprightAt g z) (ha : a ∈ Icc 0 1) :
    (Cone.ofSlice g).temporal (grad (off P a) z) := by
  intro v hv hn
  have hx : 0 < fderiv ℝ (off P 1) z v := by
    rw [← grad_dot]
    unfold off
    simp only [ht_one]
    exact hu.1 v hv hn
  have hy : 0 < fderiv ℝ (off P 0) z v := by
    rw [← grad_dot]
    unfold off
    simp only [ht_zero]
    exact hu.2 v hv hn
  have eq : off P a = a • off P 1 + (1 - a) • off P 0 := by
    funext z
    simp only [off, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
    ring
  have d := (((off_da h 1 z).hasFDerivAt.const_smul a).add
    ((off_da h 0 z).hasFDerivAt.const_smul (1 - a))).fderiv
  rw [grad_dot, eq, d]
  exact (convex_Ioi (0 : ℝ)) hx hy ha.1 (sub_nonneg.mpr ha.2) (by ring)

lemma horizontal (hs : Sliced g) (hz : rad (sp z) < P.B) :
    P.UprightAt g z := by
  have tmp (f : V 3 → ℝ) (c : ℝ) (hf : ∀ y, rad y ≤ P.B → f y = c) :
      (Cone.ofSlice g).temporal (grad (fun p => p 0 - f (sp p)) z) := by
    have e : (fun p => p 0 - f (sp p)) =ᶠ[𝓝 z] fun p => p 0 - c := by
      filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
        (eventually_lt_nhds hz)] with _ hp using congrArg _ (hf _ hp.le)
    intro v hv hn
    rw [grad_dot, e.fderiv_eq, fderiv_sub_const, t_fd]
    exact hs.causal_pos hv hn
  exact ⟨tmp _ _ (fun _ => h.plus_inner), tmp _ _ (fun _ => h.minus_inner)⟩

end

/-! ### Time stretching

Choose graph weight from the common seam up to the target,
completing the transition at cap time η/2. Add also the signed
time translation to maintain a definite derivative sign.
-/

def coeff (P : Pattern) (η : ℝ) (b : Bool) (s : ℝ) :=
  low P + Real.smoothTransition (4 * s / η - 1) * (target b - low P)

def chart (P : Pattern) (m η : ℝ) (b : Bool) (p : V 4) :=
  tx (ht P (coeff P η b (p 0)) (m • sp p) + sign b * p 0) (m • sp p)

variable {m η s : ℝ} {p : V 4}

lemma coeff_cd : ContDiff ℝ ∞ (coeff P η b) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((((contDiff_const.mul contDiff_id).div_const η).sub contDiff_const))).mul contDiff_const)

lemma coeff_low (hη : 0 < η) (hs : s ≤ η / 4) : coeff P η b s = low P := by
  rw [coeff, Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero]
  rw [sub_nonpos, div_le_iff₀ hη]
  rarith [hs]

lemma coeff_high (hη : 0 < η) (hs : η / 2 ≤ s) : coeff P η b s = target b := by
  rw [coeff, Real.smoothTransition.one_of_one_le, one_mul, add_sub_cancel]
  rw [le_sub_iff_add_le, le_div_iff₀ hη]
  rarith [hs]

lemma sp_chart : sp (chart P m η b p) = m • sp p := sp_tx ..

section

variable (h : P.Good)
include h

lemma coeff_range (s) : coeff P η b s ∈ Icc 0 1 := by
  have t : target b ∈ Icc 0 1 := by cases b <;> simp [target]
  rw [coeff, show ∀ x y f : ℝ, y + f * (x - y) = f • x + (1 - f) • y from by
    intros; simp only [smul_eq_mul]; ring]
  exact (convex_Icc ..) t (low_range h) (Real.smoothTransition.nonneg _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (by ring)

lemma coeff_mono (hη : 0 < η) : Monotone fun s => sign b * coeff P η b s := by
  have hsg : 0 ≤ (target b - low P) * sign b := by
    cases b
    · simpa [target, sign] using (low_range h).1
    · simpa [target, sign] using (low_range h).2
  intro u v huv
  simp only [coeff, mul_comm (sign b), add_mul, mul_assoc]
  gcongr
  apply Real.smoothTransition.monotone
  gcongr

lemma cd : ContDiff ℝ ∞ (chart P m η b) :=
  have sx : ContDiff ℝ ∞ (fun p : V 4 => m • sp p) := contDiff_sp.const_smul _
  (((h.cd_minus.comp sx).add ((coeff_cd.comp t_cd).mul ((gap_cd h).comp sx))).add
    (contDiff_const.mul t_cd)).tx sx

lemma mono (hη : 0 < η) (y : V 3) :
    StrictMono fun s => sign b * chart P m η b (tx s y) 0 := by
  intro s t hst
  have e (s) : sign b * (sign b * s) = s := by cases b <;> simp [sign]
  simp only [chart, tx_zero, sp_tx, ht, mul_add, e, ← mul_assoc]
  exact add_lt_add_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (coeff_mono h hη hst.le) (gap_nn h _))) hst

lemma ne (hm : 0 < m) (hη : 0 < η) (hp : p ≠ 0) : chart P m η b p ≠ 0 := by
  intro eq
  have es := congrArg sp eq
  rw [sp_chart, sp_zero, smul_eq_zero] at es
  have hy := es.resolve_left hm.ne'
  have et : p 0 = 0 := by
    apply (mono (b := b) (m := m) h hη (sp p)).injective
    dsimp only
    rw [tx_sp, eq, hy, chart, sp_tx, tx_zero, tx_zero, smul_zero, coeff_low hη (by rarith [hη]),
      low_plateau h (rad_zero.trans_le h.B_pos.le)]
    simp
  exact hp (by rw [← tx_sp p, et, hy, tx_zero_zero])

lemma center (hη : 0 < η) :
    ∀ᶠ p in 𝓝 0, chart P m η b (stamp m b p) = m • p := by
  have hw : Continuous fun p : V 4 => m * (sign b * p 0) :=
    continuous_const.mul (continuous_const.mul (continuous_apply _))
  have hr : Continuous fun p : V 4 => rad (m • sp p) :=
    continuous_rad.comp (continuous_sp.const_smul m)
  filter_upwards [hw.continuousAt.eventually (eventually_lt_nhds (by
    simp; exact hη : _ < η / 4)), hr.continuousAt.eventually
    (eventually_lt_nhds (by simpa using h.B_pos : _ < P.B))] with p hp hr
  rw [chart, stamp, sp_tx, tx_zero, coeff_low hη hp.le, low_plateau h hr.le, zero_add]
  have e : sign b * (m * (sign b * p 0)) = m • p 0 := by cases b <;> simp [sign]
  rw [e, smul_eq_mul, tx_smul, tx_sp]

lemma fringe (hm : 0 < m) (hη : 0 < η)
    (hp : 2 * P.B < m * rad (sp p) ∨ η / 2 < p 0) :
    chart P m η b p = old P m b p := by
  have e : old P m b p = tx (ht P (target b) (m • sp p) + sign b * p 0) (m • sp p) := by
    cases b <;>
      simp [old, Pattern.minusChart, Pattern.plusChart, Static.dil, target, sign,
        ht_zero, ht_one, sub_eq_add_neg]
  rw [e, chart]
  rcases hp with hr | ht
  · have hy : 2 * P.B ≤ rad (m • sp p) := by rw [rad_smul, abs_of_pos hm]; exact hr.le
    rw [outer h hy, outer h hy]
  · rw [coeff_high hη ht.le]

lemma broad (hm : 0 < m) (hη : 0 < η) (hy : y ≠ 0) :
    let z := chart P m η b (tx 0 y)
    |z 0| < rad (sp z) := by
  dsimp only
  rw [sp_chart, chart, tx_zero, tx_zero, sp_tx, coeff_low hη (by rarith [hη]), mul_zero, add_zero]
  exact low_broad h (smul_ne_zero hm.ne' hy)

omit h in
lemma reflect (hη : 0 < η) :
    chart P m η true ∘ orient false =ᶠ[𝓝 (tx 0 y)] chart P m η false := by
  have hz : |tx (0 : ℝ) y 0| < η / 4 := by simpa using hη
  filter_upwards [(continuous_apply (0 : Fin 4)).abs.continuousAt.eventually
    (eventually_lt_nhds hz)] with p hp
  simp only [Function.comp_apply, chart, orient, sign, tx_zero, sp_tx,
    Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
  rw [coeff_low hη (neg_lt.mp (abs_lt.mp hp).1).le, coeff_low hη (abs_lt.mp hp).2.le]

/-! ### Derivative

At fixed weight a (the one at p), the differential of
`off P a` pulls back to a nonzero multiple of ds.
-/

variable (p) {v : V 4}

lemma sp_jac (v) : sp (jacmat (chart P m η b) p *ᵥ v) = m • sp v := by
  have ds := (spCLM 3).hasFDerivAt (x := p)
  have dp := (cd (m := m) (η := η) (b := b) h).differentiable (by simp) p
  have d := (spCLM 3).hasFDerivAt.comp p dp.hasFDerivAt
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun (d.unique (ds.const_smul m)) v

-- Strict outward sign persists even during rapid interpolation.

lemma weight_ne (hη : 0 < η) :
    sign b + gap P (m • sp p) * deriv (coeff P η b) (p 0) ≠ 0 := by
  have hn := (coeff_mono (b := b) h hη).deriv_nonneg (x := p 0)
  rw [deriv_const_mul _ (coeff_cd.differentiable (by simp) _)] at hn
  apply right_ne_zero_of_mul (a := sign b)
  rw [mul_add, show sign b * sign b = 1 by cases b <;> simp [sign], mul_left_comm]
  exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (gap_nn h _) hn)).ne'

lemma off_jac (v) :
    grad (off P (coeff P η b (p 0))) (chart P m η b p) ⬝ᵥ
      (jacmat (chart P m η b) p *ᵥ v) =
    (sign b + gap P (m • sp p) * deriv (coeff P η b) (p 0)) * v 0 := by
  let k := coeff P η b
  have eq : off P (k (p 0)) ∘ chart P m η b = fun q =>
      sign b * q 0 + (k (q 0) - k (p 0)) * gap P (m • sp q) := by
    funext q
    simp only [Function.comp_apply, off, chart, tx_zero, sp_tx, ht, k]
    ring
  have dt := (t_cd.differentiable (by simp) p).hasFDerivAt
  have dk : DifferentiableAt ℝ k (p 0) := coeff_cd.differentiable (by simp) _
  have dg := (((gap_cd h).comp (contDiff_sp.const_smul m)).differentiable (by simp) p).hasFDerivAt
  have d := ((dt.const_mul (sign b)).add
    (((dk.hasDerivAt.comp_hasFDerivAt p dt).sub_const (k (p 0))).mul dg)).fderiv
  rw [grad_dot, jacmat_mulVec, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ (off_da h ..) ((cd h).differentiable (by simp) p), eq]
  refine (DFunLike.congr_fun d v).trans ?_
  simp [t_fd, k]
  ring

lemma det (hm : 0 < m) (hη : 0 < η) : (jacmat (chart P m η b) p).det ≠ 0 := by
  apply mulVec_injective_iff_det_ne.mp
  intro v w e
  have es := congrArg sp e
  rw [sp_jac p h, sp_jac p h] at es
  have ey := smul_right_injective _ hm.ne' es
  have et := congrArg (grad (off P (coeff P η b (p 0))) (chart P m η b p) ⬝ᵥ ·) e
  rw [off_jac p h, off_jac p h] at et
  rw [← tx_sp v, ey, mul_left_cancel₀ (weight_ne p h hη) et, tx_sp]

lemma sliced (hm : 0 < m) (hη : 0 < η) {g} (hs : Sliced g)
    (hu : P.UprightAt g (chart P m η b p)) :
    Sliced (pull g (jacmat (chart P m η b) p)) := by
  have hd := det (b := b) p h hm hη
  refine sliced_iff_spacelikeKer.mpr ⟨hs.toLorentz.pull hd, ?_⟩
  intro v hv hn
  rw [single_one_dotProduct] at hv
  rw [bil_pull]
  apply hs.good.temporal_spacelikeKer (convex h hu (coeff_range (η := η) (b := b) h (p 0)))
  · rw [off_jac p h, hv, mul_zero]
  · exact fun he => hn (mulVec_injective_iff_det_ne.mpr hd (he.trans (Matrix.mulVec_zero _).symm))

end

/-! ### Choosing the window duration

Take it uniformly so the translated graphs remain in the core
chart with both offset times temporal, and also so that the old
cap matching extends through this window.
-/

variable [TopologicalSpace X] [CompactSpace X] {r : Raw X} {T R : ℝ}
  {d : Bool → X → Data} {w : Bool → X → CapWing}
  (hr : r.Ready T) (h : Slot r T P m R d)
  (stock : ∀ b, Stock r T P m R b (d b) (w b))

def Clear (r : Raw X) (T : ℝ) (P : Pattern) (z : V 4) : Prop :=
  rad z < T ∧ ∀ x, Sliced (r.g x z) → P.UprightAt (r.g x z) z

include hr h in
lemma clear (hz : z ∈ P.slab) (hy : rad (sp z) ≤ 3 * P.B) :
    ∀ᶠ q in 𝓝 z, Clear r T P q := by
  have ht : rad z < T := by rarith [h.width, h.good.B_pos, h.good.slab_rad hz, hy]
  refine (continuous_rad.continuousAt.eventually (eventually_lt_nhds ht)).and ?_
  rcases eq_or_ne z 0 with rfl | hn
  · have hz : rad (sp (0 : V 4)) < P.B := by simpa using h.good.B_pos
    filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually
      (eventually_lt_nhds hz)] with _ hz x hs using horizontal h.good hs hz
  apply tube
  intro x
  rw [nhds_prod_eq]
  suffices ∀ᶠ q in 𝓝 x ×ˢ 𝓝 z, P.UprightAt (r.g q.1 q.2) q.2 from
    this.mono fun _ h _ => h
  refine Pattern.UprightAt.eventually (h.upright x z hy hz (.inl hn)) h.good
    (hr.sliced x z ht (.inl hn)) ?_ (hr.tends x z ht hn).tendsto tendsto_snd
  filter_upwards [tendsto_snd.eventually
    (continuous_rad.continuousAt.eventually (eventually_lt_nhds ht)),
    tendsto_snd.eventually (eventually_ne_nhds hn)] with _ ht hn using hr.sliced _ _ ht (.inl hn)

include hr h in
lemma translate (b : Bool) : ∀ᶠ s in 𝓝 0, ∀ z ∈ P.slab, rad (sp z) ≤ 3 * P.B →
    Clear r T P (tx (z 0 + sign b * s) (sp z)) := by
  let K := P.slab ∩ {z | rad (sp z) ≤ 3 * P.B}
  have hc : IsCompact K := by
    refine (isCompact_rad_le (4 * P.B)).of_isClosed_subset
      (h.good.closed_slab.inter
        (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)) ?_
    rintro z ⟨hz, hy : rad (sp z) ≤ 3 * P.B⟩
    change rad z ≤ _
    rarith [h.good.slab_rad hz, hy]
  suffices ∀ᶠ s in 𝓝 0, ∀ z ∈ K, Clear r T P (tx (z 0 + sign b * s) (sp z)) from
    this.mono fun _ h z hz hy => h z ⟨hz, hy⟩
  apply hc.eventually_all
  intro z hz
  have hc : Continuous fun u : ℝ × V 4 => tx (u.2 0 + sign b * u.1) (sp u.2) :=
    ((t_cd.continuous.comp continuous_snd).add (continuous_const.mul continuous_fst)).tx
      (continuous_sp.comp continuous_snd)
  have ht := hc.tendsto (0, z)
  rw [mul_zero, add_zero, tx_sp, nhds_prod_eq] at ht
  exact ht.eventually (clear hr h hz.1 hz.2)

def Match (r : Raw X) (P : Pattern) (m : ℝ) (w : Bool → X → CapWing)
    (b : Bool) (p : V 4) : Prop :=
  ∀ x, (w b x).c.Ω p = 1 ∧
    (w b x).c.g p = draw m (old P m b) (r.g x) p ∧ (w b x).c.Vacuum ∞ p

include h stock in
lemma match_floor (b : Bool) : ∀ᶠ s in 𝓝 0, ∀ y, m * rad y ≤ 3 * P.B →
    Match r P m w b (tx s y) := by
  have hc : IsCompact {y : V 3 | m * rad y ≤ 3 * P.B} := by
    simp_rw [← le_div_iff₀' h.mass]
    exact isCompact_rad_le _
  apply hc.eventually_all
  intro y hy
  have e := (stock b).floor _ hy
  have hv : ∀ᶠ p in 𝓝 (tx 0 y), ∀ x, (w b x).c.Vacuum ∞ p :=
    tube fun x => ((stock b).calm x _ ((e.self_of_nhds x).2 le_rfl)).vacuum
  rw [← nhds_prod_eq]
  apply (continuous_fst.tx continuous_snd).continuousAt.eventually
  filter_upwards [e, hv] with _ e v x using ⟨(e x).1.2, (e x).1.1, v x⟩

include hr h stock

lemma duration :
    ∃ η, 0 < η ∧ ∀ b p, p ∈ window P m η →
      Clear r T P (chart P m η b p) ∧ Match r P m w b p := by
  obtain ⟨η, hη, hh⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_all.mpr (translate hr h)).and (eventually_all.mpr (match_floor h stock)))
  refine ⟨η, hη, ?_⟩
  intro b p hp
  obtain ⟨ht, hm⟩ := hh (by rw [Real.dist_eq, sub_zero]; exact hp.2 : dist (p 0) 0 < η)
  constructor
  · have hu := slab h.good (coeff_range (η := η) (b := b) h.good (p 0)) (m • sp p)
    have hz := ht b _ hu (by rw [sp_tx, rad_smul, abs_of_pos h.mass]; exact hp.1.le)
    rw [sp_tx] at hz
    exact hz
  · simpa only [tx_sp] using hm b (sp p) hp.1.le

/-- Produce the charts on a short window. -/
theorem tilt : ∃ η θ, Tilt r T P m w η θ := by
  obtain ⟨η, hη, hc⟩ := duration hr h stock
  refine ⟨η, chart P m η, {
    pos := hη
    cd _ := cd h.good
    det _ p := det p h.good h.mass hη
    ne _ _ := ne h.good h.mass hη
    range b p hp := (hc b p hp).1.1
    sliced := ?_
    floor b x p hp := (hc b p hp).2 x
    fringe _ _ := fringe h.good h.mass hη
    center _ := center h.good hη
    reflect _ := reflect hη
    broad _ _ := broad h.good h.mass hη }⟩
  intro b x p hp hx
  have hz := (hc b p hp).1
  have hs := hr.sliced x _ hz.1 (hx.imp_left (ne h.good h.mass hη))
  exact sliced p h.good h.mass hη hs (hz.2 x hs)

end Interpolate

end

/-!
## Part III. Inserting the core

Using the tilting charts, we can now insert the remaining portion of
the core into each cap; this is where the puncture itself enters. We
verify all required matching and regularity, including through
regularity in the family and through convergence of secants. It
helps that we needn't change the region of the cap (thanks to the
stretching into a thin window), or even its conformal factor, since
the door patch already used physical scale. In particular we keep
backup regular geometry agreeing near the whole face; we don't have
to infer a new asymptotic structure from singular data.

This yields the completed wings, ready for threading.
-/

section

/-! ### Canonical variation -/

section

variable {ι : Type} (s : Ripple ι)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def jump (f : Pair → V 4 → F) (p : V 4) :=
  s.l.limUnder fun i => (s.t i)⁻¹ • (f (s.q i) p - f (s.p i) p)

lemma varies_jump [s.l.NeBot] {f : Pair → V 4 → F} {d} {p}
    (h : ∀ᶠ z in 𝓝 p, s.Varies f d z) :
    ∀ᶠ z in 𝓝 p, s.Varies f (jump s f) z := by
  have e : jump s f =ᶠ[𝓝 p] d := h.mono fun _ h =>
    (h.slope.tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)).limUnder_eq
  filter_upwards [h, e.symm.eventuallyEq_nhds] with _ h e
  exact h.congr (.of_forall fun _ => rfl) (.of_forall fun _ => rfl) .rfl e

lemma shake [s.l.NeBot] {w : Pair → CapWing} :
    ∃ v, ∀ p, (∃ v, ∀ᶠ z in 𝓝 p, s.Shake w v z) → ∀ᶠ z in 𝓝 p, s.Shake w v z := by
  refine ⟨⟨jump s (fun i => (w i).c.g), jump s (fun i => (w i).c.Ω), 0⟩, ?_⟩
  rintro p ⟨v, h⟩
  filter_upwards [varies_jump s (h.mono fun _ h => h.metric), varies_jump s
    (h.mono fun _ h => h.scale)] with _ hg ho using ⟨hg, ho⟩

end

/-! ### The trivial conformal extension -/

variable {p : V 4}

def plain (g : V 4 → Mat 4 4) : Cap :=
  ⟨g, fun _ => 1, Coord.riemann g⟩

lemma defect_zero (g : V 4 → Mat 4 4) : defect 0 g = Coord.riemann g := by
  unfold defect
  simp

lemma plain_vacuum {g} (hm : Coord.IsMetricAt ∞ g p)
    (hs : ∀ᶠ z in 𝓝 p, Sliced (g z) ∧ Coord.ricci g z = 0) :
    (plain g).Vacuum ∞ p := by
  have e : (plain g).physical = g := funext fun _ => by simp [Cap.physical, plain]
  refine {
    cd_g := hm.contDiffAt
    cd_Ω := contDiffAt_const
    cd_d := hm.riemann_contDiffAt le_rfl
    sliced := hs.mono fun _ h => h.1
    dense := .of_forall fun _ => subset_closure one_ne_zero
    divided := .of_forall fun _ _ => ?_
    ricci := ?_ }
  · rw [e, defect_zero]; exact (one_smul ℝ _).symm
  · rw [e]; exact hs.mono fun _ h _ => h.2

lemma plain_same {c : Cap} {g} (hv : c.Vacuum ∞ p)
    (he : ∀ᶠ z in 𝓝 p, c.Ω z = 1 ∧ c.g z = g z) :
    Same (plain g) c p := by
  obtain ⟨ho, hg⟩ := he.self_of_nhds
  have e : c.physical =ᶠ[𝓝 p] g := by
    filter_upwards [he] with _ he
    simp only [Cap.physical, he.1, he.2, inv_one, one_pow, one_smul]
  refine ⟨hg.symm, ho.symm, ?_⟩
  rw [hv.divided.self_of_nhds (ho.trans_ne one_ne_zero), ho, one_smul,
    defect_zero, Coord.riemann_congr e]
  rfl

/-! ### Changing the core -/

variable [TopologicalSpace X]

structure Run (r : Raw X) (T : ℝ) (P : Pattern) (m R : ℝ)
    (d : Bool → X → Data) (w : Bool → X → CapWing) (η : ℝ)
    (θ : Bool → V 4 → V 4) : Prop where
  raw : r.Ready T
  slot : Slot r T P m R d
  stock (b) : Stock r T P m R b (d b) (w b)
  tilt : Tilt r T P m w η θ

namespace Run

variable {r : Raw X} {T : ℝ} {P : Pattern} {m R : ℝ}
  {d : Bool → X → Data} {w : Bool → X → CapWing} {η : ℝ} {θ : Bool → V 4 → V 4}
  (h : Run r T P m R d w η θ) {b : Bool} {x : X} {y : V 3}

lemma op : IsOpen (window P m η) :=
  (isOpen_lt (continuous_const.mul (continuous_rad.comp continuous_sp))
    continuous_const).inter (isOpen_lt (continuous_apply _).abs continuous_const)

omit [TopologicalSpace X] in
lemma safe_near (hx : p ≠ 0 ∨ x ∈ r.regular) :
    ∀ᶠ q in 𝓝 p, q ≠ 0 ∨ x ∈ r.regular := by
  rcases hx with hx | hx
  · exact (eventually_ne_nhds hx).mono fun _ => Or.inl
  · exact .of_forall fun _ => .inr hx

-- The run argument in definitions of fields ties together
-- the parameters (so one can use field notation).

def addCap (_ : Run r T P m R d w η θ) (b : Bool) (x : X) : CapWing :=
  ⟨plain (draw m (θ b) (r.g x)), ∅, 0⟩

include h

lemma raw_metric (hp : rad p < T) (hx : p ≠ 0 ∨ x ∈ r.regular) :
    Coord.IsMetricAt ∞ (r.g x) p := by
  refine ⟨h.raw.smooth _ _ hp hx, ?_, (h.raw.sliced _ _ hp hx).det_ne⟩
  filter_upwards [continuous_rad.continuousAt.eventually (eventually_lt_nhds hp),
    safe_near hx] with _ hp hx using (h.raw.sliced _ _ hp hx).isSymm

lemma draw_metric [CurvatureAPI] (b) (hp : p ∈ window P m η) (hx : p ≠ 0 ∨ x ∈ r.regular) :
    let g := draw m (θ b) (r.g x)
    Coord.IsMetricAt ∞ g p ∧ Sliced (g p) ∧ Coord.ricci g p = 0 := by
  have hp' := h.tilt.range b p hp
  have hx' := hx.imp_left (h.tilt.ne b p)
  have hm := h.raw_metric hp' hx'
  have hd := h.tilt.det b p
  have hc := (h.tilt.cd b).contDiffAt (x := p)
  have hs : 0 < m⁻¹ ^ 2 := pow_pos (inv_pos.mpr h.slot.mass) _
  refine ⟨(hm.pullback (hc.of_le (by simp)) hd).smul hs.ne',
    (sliced_smul_iff hs).mpr (h.tilt.sliced b x p hp hx), ?_⟩
  rw [draw, Coord.ricci_smul hs.ne', (hm.of_le (by decide)).ricci_pullback
    (hc.of_le (by decide)) hd, Coord.pullback, h.raw.ricci _ _ hp' hx']
  simp [pull]

lemma add_vacuum [CurvatureAPI] (b) (hp : p ∈ window P m η)
    (hx : p ≠ 0 ∨ x ∈ r.regular) : (h.addCap b x).c.Vacuum ∞ p := by
  apply plain_vacuum (h.draw_metric b hp hx).1
  filter_upwards [op.mem_nhds hp, safe_near hx] with _ hp hx using (h.draw_metric b hp hx).2

lemma add_calm [CurvatureAPI] (b x) (hp : p ∈ window P m η) (hn : p ≠ 0) :
    Calm r T (h.addCap b) x p := by
  have hm : Through (fun i => draw m (θ b) (r.g i)) x p := by
    apply draw_through m (h.tilt.cd b)
    filter_upwards [(continuous_rad.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds (h.tilt.range b p hp)),
      continuous_snd.continuousAt.eventually (eventually_ne_nhds (h.tilt.ne b p hn))]
      with _ hp hn using h.raw.tends _ _ hp hn
  have hv : ∀ᶠ z in 𝓝 (x, p), (h.addCap b z.1).c.Vacuum ∞ z.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (show ∀ᶠ q in 𝓝 p, q ∈ window P m η from op.mem_nhds hp),
      continuous_snd.continuousAt.eventually (eventually_ne_nhds hn)]
      with _ hp hn using h.add_vacuum b hp (.inl hn)
  refine ⟨hv, hm, Through.const (.of_forall fun _ => contDiffAt_const), ?_, ?_⟩
  · filter_upwards [hv, hm] with _ hv hm using
      hm.riemann le_rfl hv.sliced.self_of_nhds.det_ne
  · intro ι s _ f hs _
    refine ⟨⟨draw m (θ b) f, fun _ => 0, 0⟩, ?_⟩
    filter_upwards [op.mem_nhds hp, eventually_ne_nhds hn] with q hq hn
    exact ⟨draw_varies m (h.tilt.cd b)
      (hs.varies _ (h.tilt.ne b q hn) (h.tilt.range b q hq)),
      SecantAt.fixed hs.step contDiffAt_const⟩

/-! ### Patching

Switch both metric and divided tensor on the open window. This
gives exact agreement with the inserted fields *through* there.
And on the open fringe we still have exact agreement with all three
old fields, since even the divided tensor agrees where the regions
overlap. The lower edge of the window needn't be handled: it's
strictly on the wrong side of the seam here.
-/

open Classical in
def new (b : Bool) (x : X) : CapWing :=
  { w b x with
    c := {
      g := (window P m η).piecewise (h.addCap b x).c.g (w b x).c.g
      Ω := (w b x).c.Ω
      d := (window P m η).piecewise (h.addCap b x).c.d (w b x).c.d } }

lemma add_same (b) (hp : p ∈ window P m η) :
    ∀ᶠ q in 𝓝 p, ∀ x, Same (h.new b x).c (h.addCap b x).c q := by
  classical
  filter_upwards [op.mem_nhds hp] with q hq x
  exact ⟨piecewise_eq_of_mem _ _ _ hq, (h.tilt.floor b x q hq).1, piecewise_eq_of_mem _ _ _ hq⟩

lemma window_g (b x) (hp : p ∈ window P m η) :
    (h.new b x).c.g p = draw m (θ b) (r.g x) p :=
  ((h.add_same b hp).self_of_nhds x).1

lemma window_Ω (b x) (hp : p ∈ window P m η) :
    (h.new b x).c.Ω p = 1 :=
  (h.tilt.floor b x p hp).1

lemma window_phys (b x) (hp : p ∈ window P m η) :
    (h.new b x).c.physical p = draw m (θ b) (r.g x) p := by
  rw [Cap.physical, h.window_Ω b x hp, inv_one, one_pow, one_smul, h.window_g b x hp]

def Fringe (_ : Run r T P m R d w η θ) (p : V 4) : Prop :=
  2 * P.B < m * rad (sp p) ∨ η / 2 < p 0

lemma fringe_near (hf : h.Fringe p) : ∀ᶠ q in 𝓝 p, h.Fringe q := by
  have ho : IsOpen {p | h.Fringe p} :=
    (isOpen_lt continuous_const
      (continuous_const.mul (continuous_rad.comp continuous_sp))).union
      (isOpen_lt continuous_const (continuous_apply _))
  exact ho.mem_nhds hf

lemma overlap (b x) (hf : h.Fringe p) (hp : p ∈ window P m η) :
    Same (h.addCap b x).c (w b x).c p := by
  have e : θ b =ᶠ[𝓝 p] old P m b :=
    (h.fringe_near hf).mono fun _ => h.tilt.fringe b _
  apply plain_same (h.tilt.floor b x _ hp).2.2
  filter_upwards [e.eventuallyEq_nhds, op.mem_nhds hp] with q e hq
  obtain ⟨ho, hg, _⟩ := h.tilt.floor b x q hq
  refine ⟨ho, hg.trans ?_⟩
  simp only [draw, Pi.smul_apply, Coord.pullback, e.eq_of_nhds, e.jacmat_eq]

lemma old_same (b) (hf : h.Fringe p) :
    ∀ᶠ q in 𝓝 p, ∀ x, Same (h.new b x).c (w b x).c q := by
  classical
  filter_upwards [h.fringe_near hf] with q hf x
  by_cases hq : q ∈ window P m η
  · obtain ⟨a, _, b₁⟩ := h.overlap b x hf hq
    obtain ⟨a', _, b₂⟩ := (h.add_same b hq).self_of_nhds x
    exact ⟨a'.trans a, rfl, b₂.trans b₁⟩
  · exact ⟨piecewise_eq_of_notMem _ _ _ hq, rfl, piecewise_eq_of_notMem _ _ _ hq⟩

lemma fringe_g (b x) (hf : h.Fringe p) :
    (h.new b x).c.g =ᶠ[𝓝 p] (w b x).c.g := (h.old_same b hf).mono fun _ e => (e x).1

lemma fringe_R (hp : R ≤ rad (sp p)) : h.Fringe p :=
  .inl ((show 2 * P.B < m * R by rarith [h.slot.room, h.slot.good.B_pos]).trans_le
    (mul_le_mul_of_nonneg_left hp h.slot.mass.le))

lemma cover (hp : p ∈ (w b x).area R) :
    p ∈ window P m η ∨ h.Fringe p := by
  rcases hp with hp | hp
  · refine or_iff_not_imp_right.mpr ?_
    intro hn
    obtain ⟨hy, ht⟩ := not_or.mp hn
    have ht0 := (((h.stock b).sound x).bent.mp hp).2
    exact ⟨by rarith [hy, h.slot.good.B_pos], by rw [abs_of_nonneg ht0]; rarith [ht, h.tilt.pos]⟩
  · exact .inr (h.fringe_R hp.1)

lemma face_fringe (hp : p ∈ (w b x).face R) : h.Fringe p :=
  (h.cover hp.1).resolve_left fun hp' => zero_ne_one (hp.2.symm.trans (h.window_Ω b x hp'))

/-! ### Completion properties -/

lemma calm [CurvatureAPI] (hp : p ∈ (w b x).area R) (hn : p ≠ 0) :
    Calm r T (h.new b) x p := by
  rcases h.cover hp with hw | hf
  · exact (h.add_calm b x hw hn).congr (h.add_same b hw)
  · exact ((h.stock b).through x p hp).congr (h.old_same b hf)

lemma origin : 0 ∈ window P m η :=
  ⟨by simp [h.slot.good.B_pos], by simpa using h.tilt.pos⟩

lemma vacuum [CurvatureAPI] (hp : p ∈ (w b x).area R) (hx : p ≠ 0 ∨ x ∈ r.regular) :
    ∀ᶠ q in 𝓝 p, (h.new b x).c.Vacuum ∞ q := by
  rcases ne_or_eq p 0 with hn | rfl
  · exact (h.calm hp hn).slice
  filter_upwards [op.mem_nhds h.origin, safe_near hx] with q hq hx
  exact Same.transfer ((h.add_same b hq).mono fun _ e => e x) (h.add_vacuum b hq hx)

lemma edge (b) (hp : p ∈ wedge R) :
    ∀ᶠ q in 𝓝 p, ∀ x, (h.new b x).c.g q = (Quiet.edge 1 R).g q ∧
      (h.new b x).c.Ω q = (Quiet.edge 1 R).Ω q := by
  filter_upwards [h.old_same b (h.fringe_R hp.1), (h.stock b).edge p hp] with _ a e x
  exact ⟨(a x).1.trans (e x).1, (e x).2.1⟩

lemma sound [CurvatureAPI] (b x) :
    (h.new b x).Sound R ∧ Quiet.AxisStar R (h.new b x).c (w b x).K (w b x).v := by
  have s := (h.stock b).sound x
  obtain ⟨hs, ha⟩ := preserve (c' := (h.new b x).c) s.shape ((h.stock b).star x)
    (fun _ _ => .rfl) fun _ hp ho => h.fringe_g _ _ (h.face_fringe ⟨.inl hp, ho⟩)
  refine ⟨{ s with
    shape := hs
    edge hp := (h.edge b hp).mono fun _ e => e x
    aligned := ?_
    vacuum hp hn := h.vacuum hp (.inl hn)
    outflow hp hn := outflow (s.outflow hp hn)
      (h.fringe_g b x (h.face_fringe hp)).eq_of_nhds .rfl }, ha⟩
  intro y hy hr
  filter_upwards [s.aligned hy hr, h.fringe_g b x
    (p := tx 0 y) (h.fringe_R (by rwa [sp_tx]))] with _ e g
  exact ⟨g.trans e.1, e.2⟩

lemma backup (b x) : (h.new b x).Backup R := by
  obtain ⟨d, c, a, b', o, g, l⟩ := ((h.stock b).backup x).backup
  exact ⟨d, c, a, b', o, fun p hp => (g p hp).trans
    (h.fringe_g b x (h.face_fringe hp)).symm, l⟩

lemma sweep [CurvatureAPI] (b) : Sweep (h.new b) R where
  closure := (h.stock b).closure
  compact := (h.stock b).compact
  vertex := (h.stock b).vertex
  vacuum _ _ hp hn := (h.calm hp hn).vacuum
  metric _ _ hp hn := (h.calm hp hn).metric
  scale _ _ hp := ((h.stock b).through _ _ hp).scale
  divided _ _ hp hn := (h.calm hp hn).divided
  inverse _ _ hp hn := by
    filter_upwards [(h.calm hp hn).vacuum, (h.calm hp hn).metric] with _ v g
    exact g.andThen (contDiffAt_id.matrix_inv v.sliced.self_of_nhds.det_ne).tendsCAt

/-! ### The lower seam -/

section

omit h
variable {f f' θ₀ : V 4 → V 4}

lemma pull_draw (hf : DifferentiableAt ℝ f p) (hd : DifferentiableAt ℝ θ₀ (f p))
    (e : θ₀ ∘ f =ᶠ[𝓝 p] f') (g) :
    Coord.pullback f (draw m θ₀ g) p = draw m f' g p := by
  calc
    _ = m⁻¹ ^ 2 • Coord.pullback f (Coord.pullback θ₀ g) p := by
      simp only [draw, Coord.pullback, pull, Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by
      rw [← Coord.pullback_comp hd hf]
      simp only [draw, Pi.smul_apply, Coord.pullback, e.eq_of_nhds, e.jacmat_eq]

lemma draw_scale (hm : 0 < m) (g) :
    draw m (fun p => m • p) g p = g (m • p) := by
  have hj : jacmat (fun p => m • p) p = m • (1 : Mat 4 4) := by
    ext i j
    rw [jacmat_apply]
    have e : fderiv ℝ (fun p => m • p) p = m • ContinuousLinearMap.id ℝ (V 4) :=
      ((hasFDerivAt_id p).const_smul m).fderiv
    simp [pd, e, Pi.single_apply, Matrix.one_apply]
  simp only [draw, Coord.pullback, pull, Pi.smul_apply, hj, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one]
  rw [smul_smul m, ← pow_two, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hm.ne')]

lemma negative (p) : jacmat (orient false) p 0 0 < 0 := by
  have hd := orient_da false p
  rw [jacmat_apply, ← pd_apply hd,
    pd_vertical (differentiableAt_pi.mp hd 0) (v := -1)]
  · norm_num
  · simp [orient, sign]
    exact (hasDerivAt_id' (p 0)).neg

end

lemma zoom (b) : ∀ᶠ p in 𝓝 0, ∀ x,
    Coord.pullback (stamp m b) (h.new b x).c.physical p = r.g x (m • p) := by
  have ht := (stamp_cd m b).continuous.tendsto 0
  rw [stamp_origin] at ht
  filter_upwards [ht.eventually (show ∀ᶠ p in 𝓝 0, p ∈ window P m η from op.mem_nhds h.origin),
    eventually_eventually_nhds.mpr (h.tilt.center b)] with p hp e x
  exact (pull_eq (h.window_phys b x hp)).trans
    ((pull_draw (stamp_da ..) ((h.tilt.cd b).differentiable (by simp) _) e _).trans
      (draw_scale h.slot.mass _))

lemma horizontal (hy : m * rad y < 3 * P.B) : tx 0 y ∈ window P m η := by
  exact ⟨by rwa [sp_tx], by simpa using h.tilt.pos⟩

lemma mirror (hy : m * rad y < 3 * P.B) :
    Coord.pullback (orient false) (h.new true x).c.physical =ᶠ[𝓝 (tx 0 y)]
      (h.new false x).c.physical := by
  have hw : ∀ᶠ q in 𝓝 (tx 0 y), q ∈ window P m η := op.mem_nhds (h.horizontal hy)
  have ht := (orient_cd false).continuous.tendsto (tx 0 y)
  rw [orient_tx0] at ht
  filter_upwards [hw, ht.eventually hw, (h.tilt.reflect y).eventuallyEq_nhds] with p hp hn e
  rw [h.window_phys false x hp]
  exact (pull_eq (h.window_phys true x hn)).trans
    (pull_draw (orient_da ..) ((h.tilt.cd true).differentiable (by simp) _) e _)

def seed (b : Bool) (x) := Coord.sliceData (h.new b x).c.physical 0

-- Final horizontal data. Near the door center, read from the future
-- insert; elsewhere, keep the old normalized future data. The past
-- data must correspond to flipping k, as we verify below.

def fruit (x : X) : Data := fun y =>
  if m * rad y < 2.5 * P.B then h.seed true x y else d true x y

lemma fruit_old (b : Bool) (x) (hy : 2.5 * P.B ≤ m * rad y) :
    (if b then h.fruit x else (h.fruit x).flipK) y = d b x y := by
  have e : h.fruit x y = d true x y := ite_eq_right hy.not_gt
  cases b
  · exact (Data.flipK_congr (e.trans (h.slot.common x y hy))).trans
      (congrFun (Data.flipK_flipK _) y)
  · exact e

lemma beyond (hy : R ≤ rad y) : 2.5 * P.B < m * rad y :=
  ((mul_lt_mul_of_pos_right (by norm_num) h.slot.good.B_pos).trans h.slot.room).trans_le
    (mul_le_mul_of_nonneg_left hy h.slot.mass.le)

lemma static (x) : (h.fruit x).StaticEnd 1 R :=
  fun y hy => (h.fruit_old true x (h.beyond hy).le).trans (h.slot.static true x y hy)

lemma inner_bottom (b x) (hy : rad y ≤ R) : tx 0 y ∈ (w b x).K :=
  ((h.stock b).past x).bottom.mpr (by rarith [hy, h.slot.radius])

lemma late (hy : 2.5 * P.B ≤ m * rad y) : h.Fringe (tx 0 y) := by
  left
  rw [sp_tx]
  exact (mul_lt_mul_of_pos_right (by norm_num) h.slot.good.B_pos).trans_le hy

lemma flat (hy : rad y ≤ R) : base R y = tx 0 y :=
  base_flat h.slot.radius (by rarith [hy, h.slot.radius])

lemma bottom [Static.API] (b) (i j : Pair) (hn : y ≠ 0) :
    ∀ᶠ p in 𝓝 (base R y),
      let c := (h.new b (r.label i)).c
      let d := (h.new b (r.label j)).c
      c.g p = d.g p ∧ c.Ω p = d.Ω p := by
  dsimp only
  rcases le_total R (rad y) with hr | hr
  · filter_upwards [h.edge b (base_wedge h.slot.radius hr)] with _ e
    exact ⟨(e _).1.trans (e _).1.symm, (e _).2.trans (e _).2.symm⟩
  rw [h.flat hr]
  rcases le_or_gt (2.5 * P.B) (m * rad y) with hy | hy
  · filter_upwards [(h.stock b).exterior i j y hy hr,
      h.fringe_g b (r.label i) (h.late hy), h.fringe_g b (r.label j) (h.late hy)]
      with _ e f g using ⟨f.trans (e.1.trans g.symm), e.2⟩
  · have hop : IsOpen {p : V 4 | |p 0| < rad (sp p)} :=
      isOpen_lt (continuous_apply _).abs (continuous_rad.comp continuous_sp)
    have he : ∀ᶠ z in 𝓝 (θ b (tx 0 y)), |z 0| < rad (sp z) :=
      hop.mem_nhds (h.tilt.broad b y hn)
    have hw := h.horizontal (hy.trans (mul_lt_mul_of_pos_right (by norm_num) h.slot.good.B_pos))
    filter_upwards [op.mem_nhds hw, (h.tilt.cd b).continuous.continuousAt.eventually he]
      with _ hp he
    rw [h.window_g _ _ hp, h.window_g _ _ hp, h.window_Ω _ _ hp, h.window_Ω _ _ hp]
    exact ⟨draw_eq m (h.raw.broad i j _ (h.tilt.range _ _ hp) he), rfl⟩

variable [CurvatureAPI] [SecondAPI]

lemma flip (hy : m * rad y < 3 * P.B) (hx : y ≠ 0 ∨ x ∈ r.regular) :
    h.seed false x y = (h.seed true x).flipK y := by
  have hp := h.inner_bottom true x (h.slot.inner hy.le).le
  have hn : y ≠ 0 → tx 0 y ≠ 0 := fun hn e => hn (by simpa using congrArg sp e)
  have ho : 0 < (h.new true x).c.Ω (tx 0 y) := by
    rw [h.window_Ω _ _ (h.horizontal hy)]; exact one_pos
  have sol := solution_of_vacuum (h.vacuum (.inl hp) (hx.imp_left hn)).self_of_nhds ho
  refine (Coord.sliceData_congr (h.mirror hy).symm).trans ?_
  rw [Coord.sliceData_pullback_neg (ψ := id) (x := y) (sol.metric.of_le (by decide)) sol.sliced
    (((orient_cd false).of_le (by decide)).contDiffAt) (.of_forall (orient_tx0 false))
    (orient_det _ _) (negative _), Data.pullback_id]
  rfl

lemma inner (b : Bool) (hy : rad y ≤ R) (hx : y ≠ 0 ∨ x ∈ r.regular) :
    h.seed b x y = (if b then h.fruit x else (h.fruit x).flipK) y := by
  rcases le_or_gt (2.5 * P.B) (m * rad y) with hr | hr
  · rw [h.fruit_old b x hr]
    have hd := ((h.stock b).past x).inner (h.inner_bottom b x hy) hy
    exact (same_data (h.fringe_g b x (h.late hr)) .rfl).self_of_nhds.2.trans hd.self_of_nhds.2
  have e : h.fruit x y = h.seed true x y := ite_eq_left hr
  cases b
  · exact (h.flip (hr.trans (mul_lt_mul_of_pos_right (by norm_num) h.slot.good.B_pos))
      hx).trans (Data.flipK_congr e.symm)
  · exact e.symm

lemma common [Static.API] (i j : Pair) (hn : y ≠ 0) :
    h.fruit (r.label i) y = h.fruit (r.label j) y := by
  rcases le_total R (rad y) with hr | hr
  · rw [h.static _ _ hr, h.static _ _ hr]
  have ei : h.seed true (r.label i) y = h.fruit (r.label i) y := h.inner true hr (.inl hn)
  have ej : h.seed true (r.label j) y = h.fruit (r.label j) y := h.inner true hr (.inl hn)
  have e := h.bottom true i j hn
  rw [h.flat hr] at e
  rw [← ei, ← ej]
  exact (same_data (e.mono fun _ a => a.1) (e.mono fun _ a => a.2)).self_of_nhds.2

-- For quiet caps also check through the radius cutoff: near =R
-- we use old geometry on both sides of the radius cutoff.

lemma regular (b : Bool) (hx : x ∈ r.regular) :
    Quiet.Past ∞ 1 R (if b then h.fruit x else (h.fruit x).flipK)
      (h.new b x).c (w b x).K (w b x).v := by
  have hd := (h.stock b).past x
  refine {
    toPastShape := (h.sound b x).1.shape
    bottom := hd.bottom
    vacuum hp := h.vacuum (.inl hp) (.inr hx)
    mass := hd.mass
    radius := hd.radius
    inner := ?_
    outer := ?_ }
  · intro y hy hr
    have hh := hd.inner hy hr
    rcases lt_or_ge (rad y) R with hz | hz
    · filter_upwards [hh, continuous_rad.continuousAt.eventually (eventually_lt_nhds hz)]
        with _ hh hz using ⟨hh.1, h.inner b hz.le (.inr hx)⟩
    have ho := h.beyond hz
    filter_upwards [hh, (continuous_const.mul continuous_rad).continuousAt.eventually
      (eventually_gt_nhds ho), same_data (h.fringe_g b x (h.late ho.le)) .rfl]
      with _ hh ho e
    rw [e.2, h.fruit_old b x ho.le]
    exact hh
  · intro y hy hr
    filter_upwards [hd.outer hy hr, same_data (h.fringe_g b x
      (h.late (h.beyond hr).le)) .rfl] with _ hh e
    rwa [e.2]

/-! ### The completed car -/

variable [Static.API]

def car : Car X := ⟨m, R, h.fruit, h.new⟩

omit [Static.API] in
lemma ready : h.car.Ready r where
  mass := h.slot.mass
  radius := h.slot.radius
  static := h.static
  sound b x := (h.sound b x).1
  backup := h.backup
  regular b _ := h.regular b
  sweep := h.sweep
  pair b i j hij := by
    have e := (h.stock b).pair i j hij
    have ek := congrArg CapWing.K e
    have ev := congrArg CapWing.v e
    have eo := congrArg (fun u => u.c.Ω) e
    refine ⟨ek, ev, eo, ?_⟩
    intro p hp
    have hf := h.face_fringe (b := b) (x := r.label i) hp
    exact (h.fringe_g b _ hf).trans (by rw [e]; exact (h.fringe_g b _ hf).symm)

lemma result : h.car.Adjust r T where
  prepared := {
    ready := h.ready
    center b := by
      filter_upwards [op.mem_nhds h.origin] with _ hp x using h.window_Ω b x hp
    zoom b := (h.zoom b).mono fun _ e x _ => e x
    inner b _ _ := h.inner b
    common i j _ := h.common i j
    axis b x := (h.sound b x).2 }
  local_zero := by
    have he (b) := (h.stock b).floor 0 (by simp [h.slot.good.B_pos.le])
    simp only [tx_zero_zero] at he
    exact (eventually_all.mpr he).mono fun _ e hp b x => (e b x).2 hp
  ripple b _ s _ _ hs := by
    obtain ⟨v, hv⟩ := shake s (w := h.new b ∘ r.label)
    exact ⟨v, fun z hp hn => hv z ((h.calm hp hn).ripple s hs rfl)⟩
  bottom b i j _ := h.bottom b i j
  edge b _ := h.edge b

end Run

/-- From the decked family to completed caps ready for threading. -/
theorem assemble [CompactSpace X] [CurvatureAPI] [BianchiAPI] [SecondAPI]
    [Static.API] [Quiet.EdgeAPI] [Quiet.WeylAPI] {r : Raw X} {T : ℝ} {u : BoxSet X}
    (hr : r.Ready T) (hu : u.Ready r T) :
    ∃ a : Car X, a.Adjust r T := by
  obtain ⟨_, _, _, _, _, h, s⟩ := loadStock hu
  obtain ⟨_, _, t⟩ := Interpolate.tilt hr h s
  exact ⟨_, (Run.mk hr h s t).result⟩

end

/-! ## Conclusion -/

public theorem makeCabinetAPI [Static.API] [Quiet.EdgeAPI] [Quiet.WeylAPI]
    [CurvatureAPI] [SecondAPI] [BianchiAPI] [Gauge.GaugeAPI] : CabinetAPI where
  build hr hu := by
    obtain ⟨a, ha⟩ := assemble hr hu
    obtain ⟨t, ht⟩ := Gauge.GaugeAPI.build hr ha.prepared
    exact ⟨a, t, ha, ht⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Cabinet.Build.makeCabinetAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Cabinet.Build
