module

public import Mathlib.Basic.Real.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.CapAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Door plan and draw

The interface between the effective outer deck, the statistical realization
and the geometry of continuing the horizons. Compare Rg and Io.

* `Plan.Ready` specifies an effective solution containing the two large disks.
  They have exact spacetime agreement with the effective cylinder around
  the matching seams. Farther out we require a common leg (through the weld
  and out to the static radius) only at the level of Cauchy data.
* We impose a convenient triangular shape as well as the geometric conditions
  of the quiet interface on these **effective** caps. The *actual* caps needn't
  be triangular and indeed their null faces will be constructed by perturbation.
* `Draw.Valid` specifies the part of the output returned along with the vacuum
  cylinder by the statistical realization. In particular, it supplies a past
  quiet leg, plus enough accuracy to then continue the future congruence.
  Here we use finite accuracy and local moment tests, so that realization does
  not require taking the geometric limit.

Time is outward on both caps, as in the quiet interface. "Cylinder" here is in
the physical Cartesian coordinates X (worldtime increasing, q = coordinate 0).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false

sb_fix_matrix

@[expose] public section
noncomputable section

namespace DeckStat
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise
open Cartan Attach.Door Bichar

/-! ## Common ingredients -/

abbrev Glow := V 4 → V 3 → ℝ

/-- Transported physical brightness (homogeneous of degree −4).

We set its value at zero momentum conventionally to zero, never requiring
regularity or transport there. -/
structure Radiant (k : ℕ) (g : Met) (b : Glow) (z : V 4) : Prop where
  homo : Render.Gas.Homo (-4) (b z)
  zero : b z 0 = 0
  cd {p : V 3} : p ≠ 0 → ContDiffAt ℝ k (Function.uncurry b) (z, p)
  liouville {p : V 3} : p ≠ 0 → Render.Gas.liouville g b z p = 0

/-- Auxiliary stress on the effective cylinder. -/
def cylDefect (g : Met) (b : Glow) (z : V 4) :=
  Coord.einstein g z - Render.Gas.tensor (g z) (b z)

inductive Side
| past
| future
deriving DecidableEq, Inhabited

namespace Side

def sign : Side → ℝ
  | past => -1
  | future => 1

def chart (i : Side) (pat : Pattern) : V 4 → V 4 :=
  match i with
  | past => pat.minusChart
  | future => pat.plusChart

def metric (i : Side) (pat : Pattern) (g : Met) : Met :=
  Coord.pullback (i.chart pat) g

def leg (i : Side) (d : Legs) : Data :=
  match i with
  | past => d.minus
  | future => d.plus

end Side

/-! ## Effective plan -/

structure Plan where
  /-- Radius to begin merging. -/
  B : ℝ
  /-- Static mass. -/
  m : ℝ
  /-- Static radius scale (bent bottom reaches Scri at 10 R). -/
  R : ℝ
  /-- Radius of future horizon at effective seam. -/
  a : ℝ
  c : Side → Cap
  f : Side → Glow
  /-- Maps from cap to cylinder X (defined locally over the chamber disks). -/
  χ : Side → V 4 → V 4

namespace Plan

variable (P : Plan)

def pat (ℓ : ℝ) : Pattern := ⟨P.B, ℓ, 1⟩

def D := 3 * P.B

def vertex : V 4 := tx (10 * P.R) 0

def finish : Side → ℝ
  | .past => 10 * P.R
  | .future => (10 * P.R - P.a) / 2

def h (z : V 4) := rad (sp z) - (P.a + z 0)

def K (i : Side) : Set (V 4) :=
  {z | 0 ≤ z 0 ∧ rad (sp z) ≤ 10 * P.R - z 0 ∧ (i = .future → 0 ≤ P.h z)}

/-- The chamber disk (only from the horizon out in the future). -/
def disk (i : Side) : Set (V 3) :=
  {y | tx 0 y ∈ P.K i ∧ rad y ≤ 5 * P.D}

def data (i : Side) : Data :=
  Coord.sliceData (P.c i).physical 0

/-- Required geometry on one effective cap. `zone` is the part of the cylinder
avoiding any auxiliary stress (where **actual** vacuum is also requested). -/
structure Works (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) (i : Side) : Prop where
  effective {z} : z ∈ P.K i → ∀ᶠ x in 𝓝 z,
    (P.c i).Regular n 0 x ∧
    Radiant n (P.c i).g (P.f i) x ∧
    ((P.c i).Ω x ≠ 0 →
      Coord.einstein (P.c i).physical x =
        (P.c i).Ω x ^ 2 • Render.Gas.tensor ((P.c i).g x) (P.f i x))
  /-- Scri is on the outer side; also through the margin at the corner
  (at the past vertex, we only ask up through the vertex time). -/
  sign {z} : z ∈ P.K i → ∀ᶠ x in 𝓝 z, x 0 ∈ Icc 0 (P.finish i) →
    Real.sign ((P.c i).Ω x) = Real.sign (10 * P.R - x 0 - rad (sp x))
  one {y} : tx 0 y ∈ P.K i → rad y ≤ P.R →
    ∀ᶠ x in 𝓝 (tx 0 y), (P.c i).Ω x = 1
  static {y} : rad y ∈ Icc (P.R / 3) P.R →
    P.data i =ᶠ[𝓝 y] Data.schwarzschild P.m
  outer {y} : rad y ∈ Icc P.R (10 * P.R) → ∀ᶠ x in 𝓝 y,
    (P.c i).Ω (tx 0 x) = (Quiet.edge P.m P.R).Ω (tx 0 x) ∧
    ((P.c i).Ω (tx 0 x) ≠ 0 →
      P.data i x = Coord.sliceData (Quiet.edge P.m P.R).physical 0 x)
  dark {y} : rad y ∈ Icc (P.R / 4) (10 * P.R) →
    ∀ᶠ x in 𝓝 y, P.f i (tx 0 x) = 0

  slice {y} : y ∈ P.disk i →
    P.χ i ∘ tx 0 =ᶠ[𝓝 y] i.chart (P.pat 0) ∘ tx 0
  match_disk {y} : y ∈ P.disk i → ∀ᶠ x in 𝓝 (tx 0 y),
    P.χ i x ∈ interior zone ∧ ContDiffAt ℝ n (P.χ i) x ∧
    Render.Gas.Transfer (g (P.χ i x)) (jacmat (P.χ i) x) i.sign ((P.c i).g x) 1 ∧
    ∀ p, P.f i x p =
      b (P.χ i x) (Render.Gas.cross ((P.c i).g x) (jacmat (P.χ i) x) i.sign p)

/-- Underlying geometry (cylinder in physical Cartesian coordinates). -/
structure Under (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) : Prop where
  cd {z} : z ≠ 0 → ContDiffAt ℝ n g z
  sliced {z} : z ≠ 0 → Sliced (g z)
  radiant {z} : z ≠ 0 → Radiant n g b z
  cdGas {z} : z ≠ 0 → ContDiffAt ℝ n (fun q => Render.Gas.tensor (g q) (b q)) z
  ein {z} : z ≠ 0 → z ∈ zone → Coord.einstein g z = Render.Gas.tensor (g z) (b z)

/-- Readiness of the effective deck. `g` and `b` are an effective cylinder
metric and its physical brightness. Their regularity requirements are
imposed separately as part of the cylinder realization. -/
structure Ready (n : ℕ) (zone : Set (V 4)) (g : Met) (b : Glow) : Prop where
  large : 2 < P.B
  mass : 0 < P.m
  room : 20 * P.D + 20000 * P.m + 100 < P.R
  radius : P.a ∈ Ioo 0 P.B

  upright : (P.pat 0).Upright g
  works (i) : P.Works n zone g b i
  past : Quiet.PastShape (P.c .past) (P.K .past) P.vertex
  future : Quiet.FutureShape 2 (P.c .future) (P.K .future) P.h 0

  common {y} : rad y ∈ Icc P.D P.R → ∀ᶠ x in 𝓝 y,
    P.data .future x = (P.data .past).flipK x ∧
    ∀ p, P.f .future (tx 0 x) p = P.f .past (tx 0 x) (-p)
  root : ∃ r : Glow, ∀ ⦃y⦄, rad y ∈ Icc (2 * P.D) (P.R / 3) →
    ∀ᶠ x in 𝓝 (tx 0 y), ∀ p, p ≠ 0 →
      ContDiffAt ℝ n (Function.uncurry r) (x, p) ∧ P.f .past x p = r x p ^ 2
  bright : ∃ y p, rad y ∈ Ioo (3 * P.D) (3.5 * P.D) ∧ 0 < P.f .past (tx 0 y) p

/-- The geometry of the draw will be observed on this fixed collar. -/
structure Collar (U : Set (V 4)) : Prop where
  op : IsOpen U
  sub : P.K .future ⊆ U
  regular {x} : x ∈ U → (P.c .future).Regular 60 0 x

end Plan

/-! ## Draw after realization -/

structure Draw where
  ℓ : ℝ
  legs : Legs
  /-- Actual future cap. -/
  c : Cap
  /-- Comparison metric on the collar (reflects seam displacement). -/
  ref : Met

/-- Collar above the bottom slice. -/
def above (U : Set (V 4)) : Set (V 4) := {x ∈ U | 0 ≤ x 0}

namespace Draw

/-- Finite accuracy requirements. `g` is now the *actual* cylinder metric.
Good scales `s` and analytic orders are supplied by realization.
The reference metric is allowed since the macro seam displacement, small
as resolution M tends to infinity, needn't be small on the wavelength scale. -/
structure Valid (d : Draw) (k : ℕ) (P : Plan) (U : Set (V 4))
    (g : Met) (M : ℝ) (s : Geometry.Kernel.Scale) : Prop where
  small : |d.ℓ| < M⁻¹
  mass : d.legs.m = P.m
  radius : d.legs.R = P.R
  common : Common (P.pat d.ℓ) d.legs
  past : ∃ c K v, Quiet.Past k P.m P.R d.legs.minus c K v
  future : Quiet.Leg k P.m P.R d.legs.plus d.c (above U)

  seam (i : Side) {y} : rad y ≤ 2 * P.D →
    i.leg d.legs =ᶠ[𝓝 y] Coord.sliceData (i.metric (P.pat d.ℓ) g) 0
  bottom {y} : tx 0 y ∈ U →
    d.c.Ω (tx 0 y) = (P.c .future).Ω (tx 0 y)

  Ω {x} : x ∈ above U → jnorm 1 (d.c.Ω - (P.c .future).Ω) x < M⁻¹
  metric {x} : x ∈ above U → ‖d.c.g x - (P.c .future).g x‖ < M⁻¹

  background {x} : x ∈ U →
    Sliced (d.ref x) ∧ ContDiffAt ℝ 60 d.ref x ∧
    jnorm 60 (d.ref - (P.c .future).g) x < M⁻¹
  coarse {x} : x ∈ above U → ‖fderiv ℝ (d.c.g - d.ref) x‖ ≤ s.K
  test {x} : x ∈ above U → s.K⁻¹ ^ 2 ≤ x 0 →
    Geometry.Kernel.Test s d.ref d.c.g x

end Draw

/-! ## Cutting a seam

We provide explicit formulas for reading both effective and actual
cylinders in slab coordinates. Here x is the spatial seam coordinate
in unit-periodic units, y = W x is the world spatial coordinate.
Map a slab bottom to the cylinder; extend in the simplest way using
the time coordinate for reading Cauchy data. There's no need for this
simple extension to coincide with `χ` spacetime even at zero offset.
-/

namespace Plan

variable (P : Plan)

def W := 100 * P.R

/-- Seam radius (in y units). -/
def ρ (x : V 3) := rad (P.W • x)

def cut (ℓ : ℝ) (i : Side) (z : V 4) : V 4 :=
  i.chart (P.pat ℓ) (tx (z 0) (P.W • sp z))

def cutMetric (ℓ : ℝ) (i : Side) (g : Met) :=
  Coord.pullback (P.cut ℓ i) g

def cutData (ℓ : ℝ) (i : Side) (g : Met) :=
  Coord.sliceData (P.cutMetric ℓ i g) 0

def cutCross (ℓ : ℝ) (i : Side) (g : Met) (z : V 4) :=
  Render.Gas.cross (P.cutMetric ℓ i g z) (jacmat (P.cut ℓ i) z) i.sign

structure Clean (n : ℕ) (ℓ : ℝ) (g : Met) : Prop where
  R_pos : 0 < P.R
  good : (P.pat ℓ).Good
  upright : (P.pat ℓ).Upright g
  sliced {z} : z ≠ 0 → Sliced (g z)
  cd {z} : z ≠ 0 → ContDiffAt ℝ n g z

end Plan

/-! ## Dropping regularity -/

variable {P : Plan} {n k : ℕ} {zone : Set (V 4)} {g : Met} {b : Glow} {i : Side}
variable {x : V 3} {z : V 4}

lemma Radiant.of_le (h : Radiant n g b z) (hk : k ≤ n) : Radiant k g b z :=
  { h with cd := fun hp => (h.cd hp).of_le (by exact_mod_cast hk) }

lemma Plan.Under.of_le (h : Under n zone g b) (hk : k ≤ n) : Under k zone g b :=
  { h with
    cd := fun hz => (h.cd hz).of_le (by exact_mod_cast hk)
    cdGas := fun hz => (h.cdGas hz).of_le (by exact_mod_cast hk)
    radiant := fun hz => (h.radiant hz).of_le hk }

lemma Plan.Works.of_le (h : P.Works n zone g b i) (hk : k ≤ n) : P.Works k zone g b i :=
  have hle : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  { h with
    effective := fun hz => (h.effective hz).mono fun _ hx =>
      ⟨hx.1.of_le hle, hx.2.1.of_le hk, hx.2.2⟩
    match_disk := fun hy => (h.match_disk hy).mono fun _ hx =>
      ⟨hx.1, hx.2.1.of_le hle, hx.2.2⟩ }

lemma Plan.Ready.of_le (h : P.Ready n zone g b) (hk : k ≤ n) : P.Ready k zone g b :=
  { h with
    works := fun i => (h.works i).of_le hk
    root := by
      obtain ⟨r, hr⟩ := h.root
      exact ⟨r, fun _ hy => (hr hy).mono fun _ hx p hp =>
        ⟨(hx p hp).1.of_le (by exact_mod_cast hk), (hx p hp).2⟩⟩ }

lemma Draw.Valid.of_le {d : Draw} {U : Set (V 4)} {M : ℝ} {s : Geometry.Kernel.Scale}
    (h : d.Valid n P U g M s) (hk : k ≤ n) : d.Valid k P U g M s :=
  have hle : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  { h with
    past := by obtain ⟨_, _, _, hp⟩ := h.past; exact ⟨_, _, _, hp.of_le hle⟩
    future := h.future.of_le hle }

lemma Plan.Clean.of_le {ℓ : ℝ} (h : P.Clean n ℓ g) (hk : k ≤ n) : P.Clean k ℓ g :=
  { h with cd := fun hz => (h.cd hz).of_le (by exact_mod_cast hk) }

/-! ## Triangles -/

namespace Plan

lemma time_mem (hz : z ∈ P.K i) : z 0 ∈ Icc 0 (P.finish i) := by
  refine ⟨hz.1, ?_⟩
  cases i
  · exact sub_nonneg.mp ((rad_nonneg _).trans hz.2.1)
  · have hv : P.a + z 0 ≤ 10 * P.R - z 0 :=
      (sub_nonneg.mp (hz.2.2 rfl)).trans hz.2.1
    change z 0 ≤ (10 * P.R - P.a) / 2
    linarith only [hv]

lemma rad_le (hz : z ∈ P.K i) : rad (sp z) ≤ 10 * P.R :=
  hz.2.1.trans (sub_le_self _ hz.1)

lemma tx_mem_K : tx 0 x ∈ P.K i ↔
    rad x ≤ 10 * P.R ∧ (i = .future → P.a ≤ rad x) := by
  simp [K, h, sub_nonneg]

variable (P)

lemma continuous_h : Continuous P.h :=
  (continuous_rad.comp continuous_sp).sub (continuous_const.add (continuous_apply _))

lemma compact_K (i : Side) : IsCompact (P.K i) := by
  have ct := continuous_apply (0 : Fin 4) (A := fun _ => ℝ)
  have cr := continuous_rad (n := 3)
  have closed : IsClosed (P.K i) := by
    refine (isClosed_le continuous_const ct).inter ?_
    refine (isClosed_le (cr.comp continuous_sp) (continuous_const.sub ct)).inter ?_
    change IsClosed {z | i = .future → 0 ≤ P.h z}
    by_cases hi : i = .future
    · simpa only [hi, true_implies] using (isClosed_le continuous_const P.continuous_h)
    · simp [hi]
  refine ((isCompact_Icc.prod (isCompact_rad_le _)).image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset closed fun z hz =>
      ⟨(z 0, sp z), ⟨time_mem hz, rad_le hz⟩, tx_sp _⟩

lemma compact_disk (i : Side) : IsCompact (P.disk i) :=
  (isCompact_rad_le _).inter_left ((P.compact_K i).isClosed.preimage
    (continuous_const.tx continuous_id))

lemma continuous_ρ : Continuous P.ρ :=
  continuous_rad.comp (by fun_prop : Continuous (fun x : V 3 => P.W • x))

lemma W_pos (hR : 0 < P.R) : 0 < P.W := mul_pos (by norm_num) hR

lemma ρ_mul (hR : 0 < P.R) (x : V 3) : P.ρ x = P.W * rad x := by
  rw [ρ, rad_smul, abs_of_pos (P.W_pos hR)]

lemma compact_ρ (hR : 0 < P.R) (r : ℝ) : IsCompact {x | P.ρ x ≤ r} := by
  simp only [P.ρ_mul hR, ← le_div_iff₀' (P.W_pos hR)]
  exact isCompact_rad_le _

lemma tiny (hR : 0 < P.R) (hx : P.ρ x ≤ P.R) : ‖x‖ < 0.1 := by
  rw [P.ρ_mul hR, W] at hx
  refine (norm_le_rad x).trans_lt ?_
  apply lt_of_mul_lt_mul_left _ hR.le
  linarith only [hR, hx]

lemma pat_good (hB : 2 < P.B) {ℓ : ℝ} (hℓ : |ℓ| < 0.001) : (P.pat ℓ).Good :=
  ⟨zero_lt_one, by simpa [pat], by simpa [pat]⟩

namespace Ready

variable {P} (h : P.Ready n zone g b)
include h

lemma B_pos : 0 < P.B := (by norm_num : (0:ℝ) < 2).trans h.large

lemma D_pos : 0 < P.D := mul_pos (by norm_num) h.B_pos

lemma D_lt : 20 * P.D < P.R := by linarith only [h.room, h.mass]

lemma R_pos : 0 < P.R := (mul_pos (by norm_num) h.D_pos).trans h.D_lt

lemma a_lt : P.a < P.D := by
  unfold D
  linarith only [h.radius.2, h.B_pos]

lemma W_pos : 0 < P.W := P.W_pos h.R_pos

lemma finish_pos (i : Side) : 0 < P.finish i := by
  cases i <;> simp only [finish] <;> linarith only [h.R_pos, h.a_lt, h.D_lt]

lemma mem_disk : x ∈ P.disk i ↔
    rad x ≤ 5 * P.D ∧ (i = .future → P.a ≤ rad x) := by
  rw [disk, mem_ofPred_eq, tx_mem_K]
  exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx =>
    ⟨⟨hx.1.trans (by linarith only [h.D_pos, h.D_lt]), hx.2⟩, hx.1⟩⟩

lemma good : (P.pat 0).Good := P.pat_good h.large (by norm_num)

lemma clean (hg : Under n zone g b) : P.Clean n 0 g :=
  ⟨h.R_pos, h.good, h.upright, hg.sliced, hg.cd⟩

end Ready

end Plan

/-! ## Both plates at once -/

namespace Side

variable (i) {pat : Pattern}

lemma sign_sq : i.sign * i.sign = 1 := by cases i <;> simp [sign]

def unchart (i : Side) (pat : Pattern) : V 4 → V 4 :=
  match i with
  | past => pat.minusChart
  | future => pat.plusInv

@[simp] lemma unchart_chart (pat : Pattern) (z : V 4) : i.unchart pat (i.chart pat z) = z := by
  cases i <;> simp [chart, unchart]

@[simp] lemma chart_unchart (pat : Pattern) (z : V 4) : i.chart pat (i.unchart pat z) = z := by
  cases i <;> simp [chart, unchart]

variable (hp : pat.Good)
include hp

lemma cd_chart : ContDiff ℝ ∞ (i.chart pat) := by
  cases i
  · exact hp.cd_minusChart
  · exact hp.cd_plusChart

lemma cd_unchart : ContDiff ℝ ∞ (i.unchart pat) := by
  cases i
  · exact hp.cd_minusChart
  · exact hp.cd_plusInv

lemma det (z : V 4) : (jacmat (i.chart pat) z).det ≠ 0 := by
  cases i
  · exact hp.det_minus z
  · exact hp.det_plus z

lemma chart_ne (y : V 3) : i.chart pat (tx 0 y) ≠ 0 := by
  cases i
  · rw [chart, pat.minus_bottom]
    exact hp.minus_ne y
  · rw [chart, pat.plus_bottom]
    exact hp.plus_ne y

lemma chart_mem (y : V 3) : i.chart pat (tx 0 y) ∈ pat.slab := by
  cases i <;> simp [Pattern.slab, chart, pat.minus_bottom, pat.plus_bottom, hp.minus_le_plus]

lemma transfer (hs : Sliced (g (i.chart pat z)))
    (hu : pat.UprightAt (g (i.chart pat z)) (i.chart pat z)) :
    Render.Gas.Transfer (g (i.chart pat z)) (jacmat (i.chart pat) z)
      i.sign (i.metric pat g z) 1 := by
  cases i
  · change Render.Gas.Transfer _ (jacmat pat.minusChart _) (-1) (pat.minusMetric g z) _
    obtain ⟨hs', he⟩ := hp.cone_minus hs hu.2
    refine ⟨hs, hs', zero_lt_one, (one_smul _ _).symm, past.sign_sq, fun v => ?_⟩
    rw [he, Cone.pull_causal _ (hp.det_minus z), Cone.reverse_causal, neg_one_smul]
    rfl
  · change Render.Gas.Transfer _ (jacmat pat.plusChart _) 1 (pat.plusMetric g z) _
    obtain ⟨hs', he⟩ := hp.cone_plus hs hu.1
    refine ⟨hs, hs', zero_lt_one, (one_smul _ _).symm, future.sign_sq, fun v => ?_⟩
    rw [he, Cone.pull_causal _ (hp.det_plus z), one_smul]
    rfl

lemma transfer_near (hs : ∀ ⦃z⦄, z ≠ 0 → Sliced (g z))
    (hc : ∀ ⦃z⦄, z ≠ 0 → ContinuousAt g z) (hu : pat.Upright g)
    (y : V 3) :
    ∀ᶠ z in 𝓝 (tx 0 y), Render.Gas.Transfer (g (i.chart pat z)) (jacmat (i.chart pat) z)
      i.sign (i.metric pat g z) 1 := by
  have h := hu.near hp (fun _ hx => hs hx) (fun _ hx => hc hx) (i.chart_ne hp y) (i.chart_mem hp y)
  exact ((i.cd_chart hp).continuous.continuousAt.eventually h).mono
    fun _ hz => i.transfer hp hz.1 hz.2

end Side

/-! ## Slice crossing -/

section

open Render.Gas _root_.Matrix

variable {G H A : Mat 4 4} {B : Mat 3 3} {σ r : ℝ} (h : SliceJac A B)
include h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SliceJac.transfer (hg : Sliced G) (hd : A.det ≠ 0) (hs : σ * σ = 1)
    (ht : 0 < σ * A 0 0) :
    Transfer G A σ (pull G A) 1 := by
  have hp := h.sliced hg hd
  have hc := hp.good.causal_of_time hp.sliceNormal_time
  refine .of_causal hg hp zero_lt_one (one_smul _ _).symm hs hc
    (hp.good.ne_zero hp.sliceNormal_time) ?_
  rw [h.mulVec_zero, ← mul_assoc]
  exact mul_nonneg ht.le (hp.causal_nonneg hc)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SliceJac.oriented (hf : Transfer G A σ H r) :
    0 < σ * A 0 0 := by
  have hc := hf.chart.good.causal_of_time hf.chart.sliceNormal_time
  have hn := hf.chart.good.ne_zero hf.chart.sliceNormal_time
  have ht := hf.ambient.causal_nonneg ((hf.causal_iff _).mpr hc)
  rw [Pi.smul_apply, smul_eq_mul, h.mulVec_zero, ← mul_assoc] at ht
  have hd := hf.det
  rw [h.det, mul_ne_zero_iff] at hd
  exact (nonneg_of_mul_nonneg_left ht (hf.chart.causal_pos hc hn)).lt_of_ne'
    (mul_ne_zero hf.sign_ne hd.1)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SliceJac.sp_mulVec (p : V 4) :
    sp (Aᵀ *ᵥ p) = Bᵀ *ᵥ sp p := by
  rw [← sliceIncl_transpose_mulVec, ← sliceIncl_transpose_mulVec,
    mulVec_mulVec, ← transpose_mul, h, transpose_mul, mulVec_mulVec]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SliceJac.inv (hd : A.det ≠ 0) : SliceJac A⁻¹ B⁻¹ := by
  have hb := hd
  rw [h.det, mul_ne_zero_iff] at hb
  calc
    A⁻¹ * _ = A⁻¹ * ((sliceIncl 3 * B) * B⁻¹) := by
      rw [Matrix.mul_assoc (sliceIncl 3), mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb.2),
        Matrix.mul_one]
    _ = _ := by
      rw [← h, Matrix.mul_assoc A, ← Matrix.mul_assoc,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SliceJac.cross (hd : A.det ≠ 0) (H : Mat 4 4) (σ : ℝ) (p : V 3) :
    cross H A σ p = σ • B⁻¹ᵀ *ᵥ p := by
  rw [Render.Gas.cross, sp_smul, (h.inv hd).sp_mulVec, wav, sp_tx]

end

/-! ## Resizing the slab -/

/-- Rescale time and space independently. -/
def resize (a b : ℝ) : V 4 →L[ℝ] V 4 where
  toFun z := tx (a * z 0) (b • sp z)
  map_add' x y := by rw [Pi.add_apply, sp_add, mul_add, smul_add, tx_add]
  map_smul' c x := by
    rw [Pi.smul_apply, sp_smul, smul_eq_mul, mul_left_comm, smul_comm b c, tx_smul]
    rfl
  cont := (continuous_const.mul (continuous_apply _)).tx
    (continuous_sp.const_smul b)

namespace Resize

variable (a b : ℝ)

lemma apply (z : V 4) : resize a b z = tx (a * z 0) (b • sp z) := rfl

@[simp] lemma tx_eq (t : ℝ) (x : V 3) :
    resize a b (tx t x) = tx (a * t) (b • x) := by simp [apply]

@[simp] lemma time (z : V 4) : resize a b z 0 = a * z 0 := by rw [apply, tx_zero]

@[simp] lemma space (z : V 4) : sp (resize a b z) = b • sp z := sp_tx ..

lemma trans (c d : ℝ) (z : V 4) :
    resize a b (resize c d z) = resize (a * c) (b * d) z := by
  rw [apply, space, time, smul_smul, ← mul_assoc, apply]

@[simp] lemma one (z : V 4) : resize 1 1 z = z := by simp [apply]

lemma jac_mulVec (z v : V 4) : jacmat (resize a b) z *ᵥ v = resize a b v := by
  rw [jacmat_mulVec, ContinuousLinearMap.fderiv]

lemma jac_time (z : V 4) : jacmat (resize a b) z 0 0 = a := by
  have h := congrFun (jac_mulVec a b z (Pi.single 0 1)) 0
  rwa [Matrix.mulVec_single_one, time, Pi.single_eq_same, mul_one] at h

lemma slice (z : V 4) :
    SliceJac (jacmat (resize a b) z) (b • (1 : Mat 3 3)) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, jac_mulVec, sliceIncl_mulVec, tx_eq, mul_zero,
    ← Matrix.mulVec_mulVec, sliceIncl_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma jac_det (z : V 4) : (jacmat (resize a b) z).det = a * b ^ 3 := by
  rw [(slice a b z).det, jac_time, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

variable {a b}

section

variable (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

lemma inv (z : V 4) : resize a⁻¹ b⁻¹ (resize a b z) = z := by
  rw [trans, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, one]

lemma inv' (z : V 4) : resize a b (resize a⁻¹ b⁻¹ z) = z := by
  rw [trans, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, one]

lemma det (z : V 4) : (jacmat (resize a b) z).det ≠ 0 := by
  rw [jac_det]
  exact mul_ne_zero ha (pow_ne_zero _ hb)

lemma sliced (hg : Sliced (g (resize a b z))) :
    Sliced (Coord.pullback (resize a b) g z) :=
  (slice a b z).sliced hg (det ha hb z)

lemma cross (H : Mat 4 4) (z : V 4) (σ : ℝ) (p : V 3) :
    Render.Gas.cross H (jacmat (resize a b) z) σ p = σ • b⁻¹ • p := by
  rw [(slice a b z).cross (det ha hb z), Coord.inv_smul, inv_one,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec]

end

lemma transfer (ha : 0 < a) (hb : b ≠ 0) (hg : Sliced (g (resize a b z))) :
    Render.Gas.Transfer (g (resize a b z)) (jacmat (resize a b) z) 1
      (Coord.pullback (resize a b) g z) 1 :=
  (slice a b z).transfer hg (det ha.ne' hb z) (one_mul _) (by rwa [one_mul, jac_time])

lemma sliceData [SecondAPI] (ha : 0 < a) (hb : b ≠ 0)
    (hg : Coord.IsMetricAt 1 g (tx 0 (b • x))) (hs : Sliced (g (tx 0 (b • x)))) :
    Coord.sliceData (Coord.pullback (resize a b) g) 0 x =
      (Coord.sliceData g 0).pullback (fun y => b • y) x :=
  Coord.sliceData_pullback' hg hs (resize a b).contDiff.contDiffAt
    (.of_forall fun y => by simp) (det ha.ne' hb _) (by rwa [jac_time])

lemma flip [SecondAPI] (hg : Coord.IsMetricAt 1 g (tx 0 x)) (hs : Sliced (g (tx 0 x))) :
    Coord.sliceData (Coord.pullback (resize (-1) 1) g) 0 x =
      (Coord.sliceData g 0).flipK x := by
  rw [Coord.sliceData_pullback_neg (ψ := id) hg hs
      (resize (-1) 1).contDiff.contDiffAt (.of_forall fun y => by simp)
      (det (by simp) one_ne_zero _) (by simp [jac_time]), Data.pullback_id]

end Resize

/-! ## Cutting API -/

namespace Plan

variable {ℓ : ℝ}

lemma cut_def (P : Plan) (ℓ : ℝ) (i : Side) :
    P.cut ℓ i = i.chart (P.pat ℓ) ∘ resize 1 P.W :=
  funext fun z => by simp [cut, Resize.apply]

lemma cut_tx (P : Plan) (ℓ : ℝ) (i : Side) (t : ℝ) (x : V 3) :
    P.cut ℓ i (tx t x) = i.chart (P.pat ℓ) (tx t (P.W • x)) := by simp [cut]

lemma cut_add (P : Plan) (ℓ : ℝ) (i : Side) (z : V 4) :
    P.cut ℓ i z = tx ℓ 0 + P.cut 0 i z := by
  cases i <;> simp [cut, Side.chart, Pattern.plusChart, Pattern.minusChart,
    Pattern.plus, Pattern.minus, pat, ← tx_add, sub_eq_add_neg, add_assoc]

lemma sp_cut (P : Plan) (ℓ : ℝ) (i : Side) (z : V 4) :
    sp (P.cut ℓ i z) = P.W • sp z := by
  cases i <;> simp [cut, Side.chart, Pattern.plusChart, Pattern.minusChart]

section

variable (hp : (P.pat ℓ).Good) (i : Side)
include hp

lemma cut_ne (x : V 3) : P.cut ℓ i (tx 0 x) ≠ 0 := by
  rw [cut_tx]
  exact i.chart_ne hp _

lemma cd_cut : ContDiff ℝ ∞ (P.cut ℓ i) := by
  rw [cut_def]
  exact (i.cd_chart hp).comp (resize 1 P.W).contDiff

lemma jac_cut (z : V 4) :
    jacmat (P.cut ℓ i) z =
      jacmat (i.chart (P.pat ℓ)) (resize 1 P.W z) * jacmat (resize 1 P.W) z := by
  rw [cut_def]
  exact jacmat_comp ((i.cd_chart hp).differentiable (by simp) _)
    (resize 1 P.W).differentiableAt

lemma det_cut (hR : 0 < P.R) (z : V 4) : (jacmat (P.cut ℓ i) z).det ≠ 0 := by
  rw [jac_cut hp, Matrix.det_mul]
  exact mul_ne_zero (i.det hp _) (Resize.det one_ne_zero (P.W_pos hR).ne' _)

lemma cutMetric_resize (g : Met) :
    P.cutMetric ℓ i g = Coord.pullback (resize 1 P.W) (i.metric (P.pat ℓ) g) := by
  rw [cutMetric, cut_def]
  exact funext fun _ => Coord.pullback_comp ((i.cd_chart hp).differentiable (by simp) _)
    (resize 1 P.W).differentiableAt _

lemma cut_flip (hx : 2 * P.B < P.ρ x) :
    P.cut ℓ .future =ᶠ[𝓝 (tx 0 x)] P.cut ℓ .past ∘ resize (-1) 1 := by
  have hc : ContinuousAt (fun z => P.ρ (sp z)) (tx 0 x) :=
    (P.continuous_ρ.comp continuous_sp).continuousAt
  have ht : 2 * P.B < P.ρ (sp (tx 0 x)) := by simpa using hx
  filter_upwards [hc.eventually (eventually_gt_nhds ht)] with z hz
  simp [cut, Side.chart, Pattern.plusChart, Pattern.minusChart, hp.plus_outer hz.le,
    hp.minus_outer hz.le]

lemma cutMetric_flip (g : Met) (hx : 2 * P.B < P.ρ x) :
    P.cutMetric ℓ .future g =ᶠ[𝓝 (tx 0 x)]
      Coord.pullback (resize (-1) 1) (P.cutMetric ℓ .past g) :=
  (Coord.pullback_congr (cut_flip hp hx) g).trans (.of_forall fun _ =>
    Coord.pullback_comp ((cd_cut hp .past).differentiable (by simp) _)
      (resize (-1) 1).differentiableAt _)

end

lemma cd_cut_joint (hB : 2 < P.B) (i : Side) :
    ContDiff ℝ ∞ (fun p : ℝ × V 4 => P.cut p.1 i p.2) := by
  have he : (fun p : ℝ × V 4 => P.cut p.1 i p.2) =
      fun p => tx p.1 0 + P.cut 0 i p.2 := funext fun _ => P.cut_add _ i _
  rw [he]
  have hp := P.pat_good hB (ℓ := 0) (by norm_num)
  exact (contDiff_fst.tx contDiff_const).add ((cd_cut hp i).comp contDiff_snd)

lemma jac_cut_eq (P : Plan) (ℓ : ℝ) (i : Side) :
    jacmat (P.cut ℓ i) = jacmat (P.cut 0 i) := by
  refine funext fun z => Matrix.ext_of_mulVec_single fun _ => ?_
  rw [jacmat_mulVec, jacmat_mulVec, funext (P.cut_add ℓ i), fderiv_const_add]

namespace Clean

variable (h : P.Clean n ℓ g)
include h

lemma W_pos : 0 < P.W := P.W_pos h.R_pos

lemma chart_transfer (i : Side) (y : V 3) :
    ∀ᶠ z in 𝓝 (tx 0 y), Render.Gas.Transfer (g (i.chart (P.pat ℓ) z))
      (jacmat (i.chart (P.pat ℓ)) z) i.sign (i.metric (P.pat ℓ) g z) 1 :=
  i.transfer_near h.good (fun _ hz => h.sliced hz)
    (fun _ hz => (h.cd hz).continuousAt) h.upright y

lemma chart_metric (i : Side) (y : V 3) :
    Coord.IsMetricAt n (i.metric (P.pat ℓ) g) (tx 0 y) := by
  have hs := h.chart_transfer i y
  refine ⟨Coord.contDiffAt_pullback (h.cd (i.chart_ne h.good y)) ?_,
    hs.mono (fun _ hz => hz.chart.isSymm), hs.self_of_nhds.chart.det_ne⟩
  exact (i.cd_chart h.good).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma transfer (i : Side) (x : V 3) :
    ∀ᶠ z in 𝓝 (tx 0 x), Render.Gas.Transfer (g (P.cut ℓ i z))
      (jacmat (P.cut ℓ i) z) i.sign (P.cutMetric ℓ i g z) 1 := by
  have hr : Tendsto (resize 1 P.W) (𝓝 (tx 0 x)) (𝓝 (tx 0 (P.W • x))) := by
    simpa using ((resize 1 P.W).continuous.continuousAt (x := tx 0 x)).tendsto
  filter_upwards [hr.eventually (h.chart_transfer i _)] with z hz
  rw [jac_cut h.good, cutMetric_resize h.good, cut_def, Function.comp_apply]
  simpa only [mul_one] using hz.trans (Resize.transfer zero_lt_one h.W_pos.ne' hz.chart)

lemma metric (i : Side) (x : V 3) :
    Coord.IsMetricAt n (P.cutMetric ℓ i g) (tx 0 x) := by
  have hs := h.transfer i x
  refine ⟨Coord.contDiffAt_pullback (h.cd (cut_ne h.good i x)) ?_,
    hs.mono (fun _ hz => hz.chart.isSymm), hs.self_of_nhds.chart.det_ne⟩
  exact (cd_cut h.good i).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)

lemma sliced_cut (i : Side) (x : V 3) : Sliced (P.cutMetric ℓ i g (tx 0 x)) :=
  (h.transfer i x).self_of_nhds.chart

variable [SecondAPI]

lemma cutData_resize (hn : 1 ≤ n) (i : Side) :
    P.cutData ℓ i g =
      (Coord.sliceData (i.metric (P.pat ℓ) g) 0).pullback (fun x => P.W • x) := by
  rw [cutData, cutMetric_resize h.good]
  exact funext fun x => Resize.sliceData zero_lt_one h.W_pos.ne'
    ((h.chart_metric i _).of_le (by exact_mod_cast hn))
    (h.chart_transfer i _).self_of_nhds.chart

lemma cutData_merge (hn : 1 ≤ n) (hx : 2 * P.B < P.ρ x) :
    P.cutData ℓ .future g x = (P.cutData ℓ .past g).flipK x :=
  (Coord.sliceData_congr (cutMetric_flip h.good g hx)).trans <|
    Resize.flip ((h.metric .past x).of_le (by exact_mod_cast hn)) (h.sliced_cut .past x)

end Clean

end Plan

/-! ## Compare slice data from two different spacetime identifications

When the embeddings into the cylinder only agree on the slice, the spacetime
Jacobians can differ in their temporal columns. The normals nevertheless
agree up to orientation as ambient vectors, so that Cauchy data are compared
exactly. We'll use this for both the world-space maps and slab-space maps.
-/

open Render.Gas

/-- A germ isometry with indicated time orientation. -/
structure Enters (G : Met) (φ : V 4 → V 4) (σ : ℝ) (g : Met) (z : V 4) : Prop where
  cd : ContDiffAt ℝ 2 φ z
  near : ∀ᶠ q in 𝓝 z, Transfer (G (φ q)) (jacmat φ q) σ (g q) 1

/-- Paired germs at two bottom points, agreeing as maps of the bottom. -/
structure Agrees (G : Met) (φ ψ : V 4 → V 4) (σ τ : ℝ) (g g' : Met) (x : V 3) : Prop where
  left : Enters G φ σ g (tx 0 x)
  right : Enters G ψ τ g' (tx 0 x)
  slice : φ ∘ tx 0 =ᶠ[𝓝 x] ψ ∘ tx 0

variable {G g' : Met} {φ ψ : V 4 → V 4} {σ τ : ℝ}

namespace Enters

variable (h : Enters G φ σ g z)
include h

lemma transfer : Transfer (G (φ z)) (jacmat φ z) σ (g z) 1 :=
  h.near.self_of_nhds

lemma eq : g =ᶠ[𝓝 z] Coord.pullback φ G :=
  h.near.mono fun _ hq => (one_smul _ _).symm.trans hq.eqn.symm

lemma diff : DifferentiableAt ℝ φ z := h.cd.differentiableAt (by decide)

lemma det : (jacmat φ z).det ≠ 0 := h.transfer.det

lemma eventually : ∀ᶠ q in 𝓝 z, Enters G φ σ g q := by
  filter_upwards [h.cd.eventually (by decide), eventually_eventually_nhds.mpr h.near]
    with q hq hn using ⟨hq, hn⟩

omit h

lemma comp (hl : Enters G φ σ g (ψ z)) (h' : Enters g ψ τ g' z) :
    Enters G (φ ∘ ψ) (σ * τ) g' z := by
  refine ⟨hl.cd.comp _ h'.cd, ?_⟩
  filter_upwards [h'.diff.continuousAt.eventually hl.eventually, h'.eventually] with q hl hr
  rw [jacmat_comp hl.diff hr.diff]
  simpa only [Function.comp_apply, mul_one] using hl.transfer.trans hr.transfer

end Enters

/-- Comparison Jacobian from the first to the second germ. -/
def bridge (φ ψ : V 4 → V 4) (x : V 3) :=
  (jacmat ψ (tx 0 x))⁻¹ * jacmat φ (tx 0 x)

namespace Agrees

variable (h : Agrees G φ ψ σ τ g g' x)
include h

lemma eventually : ∀ᶠ y in 𝓝 x, Agrees G φ ψ σ τ g g' y := by
  have ht : ContinuousAt (tx 0) x := continuousAt_const.tx continuousAt_id
  filter_upwards [ht.eventually h.left.eventually, ht.eventually h.right.eventually,
    h.slice.eventuallyEq_nhds] with y hl hr he using ⟨hl, hr, he⟩

lemma eq : φ (tx 0 x) = ψ (tx 0 x) :=
  h.slice.eq_of_nhds

lemma mul_bridge : jacmat ψ (tx 0 x) * bridge φ ψ x = jacmat φ (tx 0 x) := by
  rw [bridge, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.right.det), Matrix.one_mul]

lemma transfer : Transfer (g' (tx 0 x)) (bridge φ ψ x) (τ * σ) (g (tx 0 x)) 1 := by
  have hl := h.left.transfer
  rw [h.eq] at hl
  simpa only [mul_one, inv_one, bridge] using h.right.transfer.symm.trans hl

lemma sliceJac : SliceJac (bridge φ ψ x) (1 : Mat 3 3) := by
  have ht : DifferentiableAt ℝ (tx 0) x := differentiableAt_const _ |>.tx differentiableAt_id
  have he := h.slice.jacmat_eq
  rw [jacmat_comp h.left.diff ht, jacmat_comp h.right.diff ht, jacmat_tx_eq_sliceIncl] at he
  rw [SliceJac, Matrix.mul_one, bridge, Matrix.mul_assoc, he, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.right.det), Matrix.one_mul]

lemma pull_eq : pull (g' (tx 0 x)) (bridge φ ψ x) = g (tx 0 x) :=
  h.transfer.eqn.trans (one_smul _ _)

lemma space : sliceMetric (g (tx 0 x)) = sliceMetric (g' (tx 0 x)) := by
  rw [← h.pull_eq, h.sliceJac.sliceMetric_pull, pull_one]

lemma normal :
    bridge φ ψ x *ᵥ sliceNormal (g (tx 0 x)) =
      (τ * σ) • sliceNormal (g' (tx 0 x)) := by
  have ht := h.sliceJac.oriented h.transfer
  rw [← h.pull_eq]
  rcases sq_eq_one_iff.mp h.transfer.sign_sq with e|e
  · rw [e, one_mul] at ht
    rw [h.sliceJac.sliceNormal_pull h.transfer.ambient h.transfer.det ht, e, one_smul]
  · rw [e, neg_one_mul, neg_pos] at ht
    rw [h.sliceJac.sliceNormal_pull_neg h.transfer.ambient h.transfer.det ht, e, neg_one_smul]

lemma ambient_normal :
    jacmat φ (tx 0 x) *ᵥ sliceNormal (g (tx 0 x)) =
      (τ * σ) • (jacmat ψ (tx 0 x) *ᵥ sliceNormal (g' (tx 0 x))) := by
  rw [← h.mul_bridge, ← Matrix.mulVec_mulVec, h.normal, Matrix.mulVec_smul]

variable [SecondAPI] (hG : Coord.IsMetricAt 1 G (φ (tx 0 x)))
include hG

lemma second : (Coord.sliceData g 0 x).2 = (τ * σ) • (Coord.sliceData g' 0 x).2 := by
  have ht : ContDiffAt ℝ 2 (tx 0) x := contDiffAt_const.tx contDiffAt_id
  have hG' : Coord.IsMetricAt 1 G (ψ (tx 0 x)) := by rwa [← h.eq]
  simp only [Coord.sliceData]
  rw [← Coord.second_postcomp hG ht h.left.cd h.left.det h.left.eq,
    ← Coord.second_postcomp hG' ht h.right.cd h.right.det h.right.eq, h.ambient_normal,
    Coord.second_congr .rfl h.slice]
  ext i j
  rw [Coord.second, Matrix.of_apply, bil_smul_left, ← mul_neg]
  rfl

lemma data (hs : τ = σ) : Coord.sliceData g 0 x = Coord.sliceData g' 0 x :=
  Prod.ext h.space ((h.second hG).trans (by rw [hs, h.left.transfer.sign, one_smul]))

lemma flip (hs : τ = -σ) : Coord.sliceData g 0 x = (Coord.sliceData g' 0).flipK x :=
  Prod.ext h.space ((h.second hG).trans (by
    rw [hs, neg_mul, h.left.transfer.sign, neg_one_smul]; rfl))

end Agrees

namespace Plan

lemma Under.metric (h : Under n zone g b) (hz : z ≠ 0) :
    Coord.IsMetricAt n g z :=
  ⟨h.cd hz, (eventually_ne_nhds hz).mono fun _ hx => (h.sliced hx).isSymm,
    (h.sliced hz).det_ne⟩

lemma Under.cd_defect (h : Under n zone g b) (hk : k + 2 ≤ n) (hz : z ≠ 0) :
    ContDiffAt ℝ k (cylDefect g b) z :=
  ((h.metric hz).einstein_contDiffAt (by exact_mod_cast hk)).sub
    ((h.cdGas hz).of_le (by exact_mod_cast (Nat.le_add_right k 2).trans hk))

variable {ℓ : ℝ}

lemma Clean.cut_enters (h : P.Clean n ℓ g) (i : Side) (x : V 3) :
    Enters g (P.cut ℓ i) i.sign (P.cutMetric ℓ i g) (tx 0 x) :=
  ⟨(cd_cut h.good i).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), h.transfer i x⟩

lemma Clean.chart_enters (h : P.Clean n ℓ g) (i : Side) (y : V 3) :
    Enters g (i.chart (P.pat ℓ)) i.sign (i.metric (P.pat ℓ) g) (tx 0 y) :=
  ⟨(i.cd_chart h.good).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top), h.chart_transfer i y⟩

lemma Works.enters (h : P.Works n zone g b i) (hn : 2 ≤ n) {y} (hy : y ∈ P.disk i) :
    Enters g (P.χ i) i.sign (P.c i).g (tx 0 y) :=
  ⟨(h.match_disk hy).self_of_nhds.2.1.of_le (by exact_mod_cast hn),
    (h.match_disk hy).mono fun _ hx => hx.2.2.1⟩

lemma cd_jac_cut (hB : 2 < P.B) (i : Side) :
    ContDiff ℝ ∞ (fun p : ℝ × V 4 => jacmat (P.cut p.1 i) p.2) := by
  have he : (fun p : ℝ × V 4 => jacmat (P.cut p.1 i) p.2) =
      jacmat (P.cut 0 i) ∘ Prod.snd :=
    funext fun p => congrFun (P.jac_cut_eq p.1 i) p.2
  rw [he]
  refine ContDiff.comp (contDiff_iff_contDiffAt.mpr fun z => ?_) contDiff_snd
  exact (cd_cut (P.pat_good hB (by norm_num)) i).contDiffAt.jacmat (by simp)

lemma cd_cutMetric (hB : 2 < P.B) (hg : ContDiffAt ℝ n g (P.cut ℓ i z)) :
    ContDiffAt ℝ n (fun p : ℝ × V 4 => P.cutMetric p.1 i g p.2) (ℓ, z) :=
  have hle : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  (hg.comp (ℓ, z) ((cd_cut_joint hB i).of_le hle).contDiffAt).pull
    ((cd_jac_cut hB i).of_le hle).contDiffAt

end Plan

end DeckStat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
