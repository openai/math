module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.SpinJetsAndGateCondition
public import OAI.Analysis.AsymptoticField.OscillatoryIntegral.RayFold.SpacetimeFrame
public import OAI.Analysis.AsymptoticField.DirectionalDerivative
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.JetScale
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.OscillatoryIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.BroadInversion.Ray

open Analysis.AsymptoticField Set Filter Topology
open scoped FastCol RayFold.Fast

variable [Scale]

namespace Test
open RayFold

/-! ## Model derivatives -/

def cut (v : V) : V := (0, v.2)

def g (b : V → 𝓡) (v : V) := dirDerivWithin univ v b 0

def H (b : V → 𝓡) (v w : V) := cds univ [v, w] b 0

def J (b : V → 𝓡) (u v w : V) := cds univ [u, v, w] b 0

/-- Model second and third derivatives involving one row direction `w`.
Each direction has a slope-radial-angle image (`u, v, w`) and also an
increment of normalized lag (`s, t`; zero for the distinguished row). -/
def second (b : V → 𝓡) (v w : V) (t : 𝓡) :=
  H b v w + t * g b (cut w)

def spill (b : V → 𝓡) (v w : V) :=
  H b v (cut w) - v.1 * H b eη w

def third (b : V → 𝓡) (u v w : V) (s t : 𝓡) :=
  J b u v w + s * spill b v w + t * spill b u w

/-- Projective lens based at `x`, with a normalized lag
and three linear coordinates. -/
structure Lens (x : Point) where
  d : Point →L[𝓡] 𝓡
  f : Point →L[𝓡] V
  one : d x = 1

namespace Lens

variable {x : Point} (L : Lens x)

/-- Lag change. -/
def r (y : Point) := L.d y - 1

def n (y : Point) := L.f y - L.f x

/-- Measure increments of the three coordinates;
divide the first by lag to measure slope. -/
def chart (y : Point) : V := ((L.n y).1 / L.d y, (L.n y).2)

def pull (b : V → 𝓡) (y : Point) := b (L.chart y)

/-- Phase model: lag also multiplies. -/
def phase (b : V → 𝓡) (y : Point) := L.d y * L.pull b y

theorem ne : L.d x ≠ 0 := L.one ▸ one_ne_zero

theorem here : L.r x = 0 := by rw [r, L.one, sub_self]

theorem center : L.chart x = 0 := by simp [chart, n]

theorem base (b) : L.pull b x = b 0 := by rw [pull, L.center]

variable {L} {i j k y : Point} {u v w : V} {s t : 𝓡} {b : V → 𝓡}

/-- Images (chart-increment and lag) of a direction at the center. -/
structure Along (L : Lens x) (i : Point) (u : V) (s : 𝓡) : Prop where
  vector : L.f i = u
  lag : L.d i = s

/-- Away from the center the chart derivative has an error
only in the slope direction. -/
def miss (L : Lens x) (u : V) (s : 𝓡) (y : Point) :=
  -(L.r y * u.1 + s * (L.chart y).1) / L.d y

theorem miss_zero (L : Lens x) (u s) : L.miss u s x = 0 := by simp [miss, L.here, L.center]

theorem ready (L : Lens x) (hb : RegularAt b 0) : RegularAt b (L.chart x) := L.center ▸ hb

namespace Along

theorem cd_d (hi : L.Along i u s) (y) : HasRegularDerivAlongAt y i L.d s :=
  (HasRegularDerivAlongAt.id.clm L.d).of_eq hi.lag

theorem cd_r (hi : L.Along i u s) (y) : HasRegularDerivAlongAt y i L.r s :=
  ((hi.cd_d y).sub (.const 1)).of_eq (sub_zero _)

theorem cd_n (hi : L.Along i u s) (y) : HasRegularDerivAlongAt y i L.n u :=
  ((HasRegularDerivAlongAt.id.clm L.f).sub (.const (L.f x))).of_eq ((sub_zero _).trans hi.vector)

theorem through (hi : L.Along i u s) (hy : L.d y ≠ 0) :
    HasRegularDerivAlongAt y i L.chart (u + L.miss u s y • eη) := by
  refine (((hi.cd_n y).fst.div (hi.cd_d y) hy).prod (hi.cd_n y).snd).of_eq ?_
  refine Prod.ext ?_ ?_
  · simp only [eη, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, miss, r, chart]
    field_simp
    ring
  · simp [eη]

theorem cd_chart (hi : L.Along i u s) : HasRegularDerivAlongAt x i L.chart u :=
  (hi.through L.ne).of_eq (by rw [miss_zero, zero_smul, add_zero])

theorem cd_miss (hi : L.Along i u s) (v t) :
    HasRegularDerivAlongAt x i (L.miss v t) (-(s * v.1 + t * u.1)) :=
  ((((hi.cd_r x).mul (.const v.1)).add ((HasRegularDerivAlongAt.const t).mul hi.cd_chart.fst)).neg.div
    (hi.cd_d x) L.ne).of_eq (by simp [L.here, L.center, L.one])

theorem dirDerivWithin_pull (hi : L.Along i u s) (hb : RegularAt b 0) :
    HasRegularDerivAlongAt x i (L.pull b) (dirDerivWithin univ u b 0) :=
  (hi.cd_chart.after b (L.ready hb)).of_eq (by rw [L.center])

theorem pull_around (hi : L.Along i u s) (hb : RegularAt b 0) :
    ∀ᶠ y in 𝓝 x, L.d y ≠ 0 ∧
      HasRegularDerivAlongAt y i (L.pull b)
        (dirDerivWithin univ (u + L.miss u s y • eη) b (L.chart y)) := by
  filter_upwards [L.d.continuous.continuousAt.eventually_ne L.ne,
    hi.cd_chart.reg.diff.continuousAt.eventually (L.ready hb).eventually] with y hy hr
  exact ⟨hy, (hi.through hy).after b hr⟩

theorem pull_germ (hi : L.Along i u s) (hb : RegularAt b 0) :
    dirDerivWithin univ i (L.pull b) =ᶠ[𝓝 x] fun y =>
      L.pull (dirDerivWithin univ u b) y + L.miss u s y * L.pull (dirDerivWithin univ eη b) y := by
  filter_upwards [hi.pull_around hb] with y hy
  refine hy.2.eqn.trans ?_
  rw [dirDerivWithin_add_dir, dirDerivWithin_smul_dir]
  rfl

theorem pull_twice (hi : L.Along i u s) (hj : L.Along j v t) (hb : RegularAt b 0) :
    cds univ [i, j] (L.pull b) x =
      dirDerivWithin univ u (dirDerivWithin univ v b) 0 +
        -(s * v.1 + t * u.1) * dirDerivWithin univ eη b 0 := by
  refine (cds_congr_nhds (S := univ) (hj.pull_germ hb) [i]).trans ?_
  refine ((hi.dirDerivWithin_pull (hb.cd v)).add
    ((hi.cd_miss v t).mul (hi.dirDerivWithin_pull (hb.cd eη)))).eqn.trans ?_
  rw [miss_zero, zero_mul, add_zero, base]

/-- Along a row (horizontal for lag), the term from the first coordinate
of the slope chart has denominator lag. It cancels the prefactor. -/
theorem phase_germ (hk : L.Along k w 0) (hb : RegularAt b 0) :
    dirDerivWithin univ k (L.phase b) =ᶠ[𝓝 x] fun y =>
      L.pull (dirDerivWithin univ w b) y + L.r y * L.pull (dirDerivWithin univ (cut w) b) y := by
  filter_upwards [hk.pull_around hb] with y ⟨hy, hp⟩
  have hv : L.d y • (w + L.miss w 0 y • eη) = w + L.r y • cut w := by
    apply Prod.ext
    · simp [miss, cut, eη, r]
      field_simp
      ring
    · simp [cut, eη, r, sub_smul]
  refine ((hk.cd_d y).mul hp).eqn.trans ?_
  rw [zero_mul, zero_add, ← smul_eq_mul, ← dirDerivWithin_smul_dir,
    hv, dirDerivWithin_add_dir, dirDerivWithin_smul_dir]
  rfl

theorem r_mul_twice (hi : L.Along i u s) (hj : L.Along j v t)
    {f : Point → 𝓡} (hf : RegularAt f x) :
    cds univ [i, j] (fun y => L.r y * f y) x =
      t * dirDerivWithin univ i f x + s * dirDerivWithin univ j f x := by
  have he : dirDerivWithin univ j (fun y => L.r y * f y) =ᶠ[𝓝 x]
      fun y => t * f y + L.r y * dirDerivWithin univ j f y := by
    filter_upwards [hf.eventually] with y hy using ((hj.cd_r y).mul (hy.cdat j)).eqn
  refine (cds_congr_nhds (S := univ) he [i]).trans ?_
  refine (((HasRegularDerivAlongAt.const t).mul (hf.cdat i)).add
    ((hi.cd_r x).mul ((hf.cd j).cdat i))).eqn.trans ?_
  simp [L.here]

theorem one (hk : L.Along k w 0) (hb : RegularAt b 0) :
    dirDerivWithin univ k (L.phase b) x = g b w :=
  ((hk.cd_d x).mul (hk.dirDerivWithin_pull hb)).eqn.trans (by simp [g, L.one])

theorem two (hj : L.Along j v t) (hk : L.Along k w 0) (hb : RegularAt b 0) :
    cds univ [j, k] (L.phase b) x = second b v w t := by
  refine (cds_congr_nhds (S := univ) (hk.phase_germ hb) [j]).trans ?_
  refine ((hj.dirDerivWithin_pull (hb.cd w)).add
    ((hj.cd_r x).mul (hj.dirDerivWithin_pull (hb.cd _)))).eqn.trans ?_
  rw [base, L.here, zero_mul, add_zero]
  rfl

theorem three (hi : L.Along i u s) (hj : L.Along j v t) (hk : L.Along k w 0)
    (hb : RegularAt b 0) :
    cds univ [i, j, k] (L.phase b) x = third b u v w s t := by
  refine (cds_congr_nhds (S := univ) (hk.phase_germ hb) [i, j]).trans ?_
  have hw := hb.cd w
  have hd := hb.cd (cut w)
  have hd' := (hi.dirDerivWithin_pull hd).reg
  rw [(hi.dirDerivWithin_pull hw).reg.cdr.cds_add ((hi.cd_r x).reg.mul hd').cdr,
      hi.pull_twice hj hw, hi.r_mul_twice hj hd', (hi.dirDerivWithin_pull hd).eqn,
      (hj.dirDerivWithin_pull hd).eqn]
  change J b u v w + _ * H b eη w + (t * H b u (cut w) + s * H b v (cut w)) = _
  unfold third spill
  ring

end Along

theorem reg_phase (L : Lens x) (hb : RegularAt b 0) : RegularAt (L.phase b) x :=
  have hi : L.Along 0 _ _ := ⟨rfl, rfl⟩
  ((hi.cd_d x).mul (hi.dirDerivWithin_pull hb)).reg

end Lens

/-! ## Stationary jet algebra -/

variable {b : V → 𝓡}

/-! ### Expanding against a direction -/

theorem norm_v (v : V) : ‖v‖ = max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) := rfl

theorem split (v : V) : v.1 • eη + v.2.1 • ey + v.2.2 • eφ = v := by
  simp [eη, ey, eφ]

theorem g_split (v : V) :
    g b v = v.1 * g b eη + v.2.1 * g b ey + v.2.2 * g b eφ := by
  conv => lhs; rw [← split v]
  unfold g
  rw [dirDerivWithin_add_dir, dirDerivWithin_add_dir,
    dirDerivWithin_smul_dir, dirDerivWithin_smul_dir, dirDerivWithin_smul_dir]
  rfl

theorem g_cut (v : V) :
    g b (cut v) = v.2.1 * g b ey + v.2.2 * g b eφ := by
  rw [g_split (cut v)]
  simp [cut]

theorem H_split (v w : V) :
    H b v w = v.1 * H b eη w + v.2.1 * H b ey w + v.2.2 * H b eφ w :=
  g_split v (b := dirDerivWithin univ w b)

theorem H_zero (w : V) : H b 0 w = 0 := by rw [H_split]; simp

theorem H_eta (a : 𝓡) (w : V) :
    H b (a, 0, 0) w = a * H b eη w := by rw [H_split]; simp

theorem H_symm (hb : SpinJet b) (v w : V) :
    H b v w = H b w v :=
  hb.reg.cds_perm (.swap ..)

theorem J_rot (hb : SpinJet b) (u v w : V) :
    J b u v w = J b v w u :=
  hb.reg.cds_perm ((List.Perm.swap _ _ [w]).trans (.cons _ (.swap ..)))

variable {u v w : V}

theorem H_bound (hb : SpinJet b) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖H b v w‖ ≤ 1 :=
  hb.bound _ (by simp) (by simp [hv, hw])

theorem J_bound (hb : SpinJet b) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖J b u v w‖ ≤ 1 :=
  hb.bound _ (by simp) (by simp [hu, hv, hw])

theorem g_le {r : ℝ} (h : ∀ i, ‖i‖ = 1 → ‖g b i‖ ≤ r) (v : V) :
    ‖g b v‖ ≤ ‖v‖ * r := by
  rw [g_split v]
  trop [norm_v v, h _ norm_eη, h _ norm_ey, h _ norm_eφ]

theorem H_le (hb : SpinJet b) (v : V) (hw : ‖w‖ = 1) :
    ‖H b v w‖ ≤ ‖v‖ :=
  (g_le (b := dirDerivWithin univ w b) (r := 1) (fun _ hi => H_bound hb hi hw) v).trans_eq (mul_one _)

/-- Slope component strictly dominates. -/
abbrev Front (v : V) := max ‖v.2.1‖ ‖v.2.2‖ < ‖v‖

theorem J_le {r : ℝ} (h : ∀ i, ‖i‖ = 1 → ‖J b i v w‖ ≤ r) (u : V) :
    ‖J b u v w‖ ≤ ‖u‖ * r :=
  g_le (b := cds univ [v, w] b) h u

theorem J_first {r : ℝ} (h : ∀ i, ‖i‖ = 1 → ‖J b i v w‖ ≤ r)
    (hη : ‖J b eη v w‖ = r) (hu : Front u) :
    ‖J b u v w‖ = ‖u‖ * r := by
  have eqn : J b u v w =
      u.1 * J b eη v w + u.2.1 * J b ey v w + u.2.2 * J b eφ v w :=
    g_split u (b := cds univ [v, w] b)
  rw [eqn]
  trop [hη, h _ norm_ey, h _ norm_eφ, norm_v u, hu]

/-- If slope wins in each argument and has unit third derivative,
only the ηηη term matters in the cubic. -/
theorem J_exact (hb : SpinJet b) (h : ‖J b eη eη eη‖ = 1)
    (hu : Front u) (hv : Front v) (hw : Front w) :
    ‖J b u v w‖ = ‖u‖ * (‖v‖ * (‖w‖ * 1)) := by
  have hw' (i) (hi : ‖i‖ = 1) (j) (hj : ‖j‖ = 1) :
      ‖J b i w j‖ ≤ ‖w‖ * 1 := by
    rw [J_rot hb]
    exact J_le (fun _ hk => J_bound hb hk hj hi) w
  apply J_first _ _ hu
  · intro i hi
    rw [J_rot hb]
    exact J_le (fun _ hk => hw' _ hk i hi) v
  · rw [J_rot hb]
    apply J_first _ _ hv
    · exact fun _ hk => hw' _ hk _ norm_eη
    · rw [J_rot hb]
      exact J_first (fun _ hk => J_bound hb hk norm_eη norm_eη) h hw

/-! ### Inflection and the two third derivatives -/

abbrev tiny (k : ℕ) := (slack ^ k)⁻¹

/-- Common properties induced by near-null directions (rows or columns):
substantial vector, tiny radial component, tiny mixed second derivative
against the phase direction. -/
structure Knot (b : V → 𝓡) (v : V) : Prop where
  lo : tiny 30 ≤ ‖v‖
  hi : ‖v‖ ≤ slack ^ 2
  side : ‖v.2.1‖ ≤ tiny 140
  twist : ‖H b v eφ‖ ≤ tiny 170

/-- Spin jet in a very phase-stationary regime. -/
structure Station (b : V → 𝓡) : Prop where
  jet : SpinJet b
  flat : ‖g b eφ‖ ≤ tiny 190
  ramp : tiny 21 ≤ ‖g b ey‖
  unit : ‖H b eφ eφ‖ = 1
  small : ‖H b eη eφ‖ < 1
  bend : max ‖H b eη eη‖ ‖J b eη eη eη‖ = 1

/-- Thus slope wins: else the φ component has full size
and dominates the twist by phase curvature. -/
theorem Knot.front (hv : Knot b v) (hs : Station b) : Front v := by
  have hf := hv.twist
  rw [H_split v] at hf
  trop [hv.lo, hv.side, norm_v v, hf, hs.small, hs.unit, H_bound hs.jet norm_ey norm_eφ]

/-- If the slope test also tiny, we can't have unit slope curvature;
instead the slope cubic is large. -/
theorem Knot.unit (hv : Knot b v) (hs : Station b) (hη : ‖H b eη v‖ ≤ tiny 170) :
    ‖J b eη eη eη‖ = 1 := by
  rw [H_symm hs.jet, H_split v] at hη
  have f := hv.front hs
  trop [hη, f, norm_v v, hv.lo, hs.bend,
    H_bound hs.jet norm_ey norm_eη, H_bound hs.jet norm_eφ norm_eη]

theorem Knot.spill_le (hv : Knot b v) (hw : Knot b w) (hs : Station b)
    (hη : ‖H b eη w‖ ≤ tiny 170) :
    ‖spill b v w‖ ≤ tiny 130 := by
  have h : H b v (cut w) = w.2.1 * H b v ey + w.2.2 * H b v eφ := by
    rw [H_symm hs.jet v, H_symm hs.jet v, H_symm hs.jet v]
    exact g_cut w (b := dirDerivWithin univ v b)
  rw [spill, h]
  trop [hv.twist, hw.side, hv.hi, hw.hi, hη, H_le hs.jet v norm_ey, norm_v w, norm_v v]

/-- Net result on third derivatives: under that extra test on the row,
spills are small, cubic dominates. -/
theorem third_large (hu : Knot b u) (hv : Knot b v) (hw : Knot b w) (hs : Station b)
    (hη : ‖H b eη w‖ ≤ tiny 170) {s t : 𝓡} (hst : ‖s‖ ≤ 1) (htt : ‖t‖ ≤ 1) :
    tiny 90 ≤ ‖third b u v w s t‖ := by
  have h := J_exact hs.jet (hw.unit hs hη) (hu.front hs) (hv.front hs) (hw.front hs)
  unfold third
  trop [h, hu.lo, hv.lo, hw.lo, hst, htt, hv.spill_le hw hs hη, hu.spill_le hw hs hη]

/-! ### Row/column direction geometry -/

/-- Direction geometry needed at the base point (for each of two
orientations, depending on whether the frame directions are swapped).

On rows (frame X, depth, phase) the lens should see `row` and no lag
increment; on columns (opposite frame X, frame Z, phase) see `col` and
increment `lag`. In particular depth and phase increments are unchanged;
`s` measures how frame X affects slope; the lag responds to frame Z
with rate `t`; to isolate this lag motion one also shears by `h`.
See `Lens.Fits`.

Here we also use `V` to *specify* row or column directions as triples.
Thus in row/col **inputs**, read `eη` as frame X; in col inputs read
`ey` as frame Z. -/
structure Shape where
  h : 𝓡
  s : 𝓡
  t : 𝓡
  lean : ‖h‖ ≤ slack
  slope : tiny 2 ≤ ‖s‖
  slope' : ‖s‖ ≤ slack
  reach : tiny 1 ≤ ‖t‖
  reach' : ‖t‖ ≤ 1

namespace Shape
variable (a : Shape)

def row (u : V) : V := (a.s * u.1, u.2)
def col (v : V) : V := (-(a.s * (v.1 - a.h * v.2.1)), 0, v.2.2)
def lag (v : V) := a.t * v.2.1

/-- Column direction isolating lag. -/
def pole : V := (a.h, 1, 0)

/-- Model mixed matrix. -/
def entry (b : V → 𝓡) (u v : V) := second b (a.col v) (a.row u) (a.lag v)

theorem norm_row (hu : ‖u‖ = 1) : ‖a.row u‖ ∈ Icc (tiny 2) slack := by
  rw [norm_v (a.row _)]
  change max ‖a.s * u.1‖ (max ‖u.2.1‖ ‖u.2.2‖) ∈ _
  constructor <;> trop [norm_v u, hu, a.slope, a.slope']

theorem reach_col (hv : ‖v‖ = 1) :
    tiny 3 ≤ max ‖a.col v‖ ‖a.lag v‖ ∧ ‖a.col v‖ ≤ slack ^ 2 ∧ ‖a.lag v‖ ≤ 1 := by
  rw [norm_v (a.col _)]
  unfold lag col
  simp only
  refine ⟨?_, ?_, ?_⟩
  · trop [norm_v v, hv, a.slope, a.lean, a.reach]
  · trop [norm_v v, hv, a.slope', a.lean]
  · trop [norm_v v, hv, a.reach']

theorem row_flat (hu : u.1 = 0) : a.row u = u :=
  Prod.ext (show a.s * u.1 = _ by simp [hu]) rfl

theorem entry_flat (hu : u.1 = 0) (v : V) :
    a.entry b u v = H b (a.col v) u + a.lag v * g b u := by
  rw [entry, second, a.row_flat hu, show cut u = u from Prod.ext hu.symm rfl]

theorem entry_twist (u : V) :
    a.entry b u eφ = H b eφ (a.row u) := by
  simp [entry, second, col, lag, eφ]

theorem entry_pole (hu : u.1 = 0) :
    a.entry b u a.pole = a.t * g b u := by
  have hz : a.col a.pole = 0 := by simp [col, pole]
  rw [a.entry_flat hu, hz, H_zero]
  simp [lag, pole]

theorem entry_slope (u : V) :
    a.entry b u eη = -a.s * H b eη (a.row u) := by
  have hz : a.col eη = (-a.s, 0, 0) := by simp [col, eη]
  rw [entry, second, hz, H_eta]
  simp [lag, eη]

theorem entry_axis (u : V) :
    a.entry b u ey =
      (a.s * a.h) * H b eη (a.row u) + a.t * g b (cut (a.row u)) := by
  have hz : a.col ey = (a.s * a.h, 0, 0) := by simp [col, ey]
  rw [entry, second, hz, H_eta]
  simp [lag, ey]

/-- A near-null column gives a knot.
Indeed depth increment zero by construction. Testing against the
depth row shows the vector is substantial (or lag would dominate);
testing against the phase row controls twist. -/
theorem knot_col (hs : Station b) (hv : ‖v‖ = 1)
    (hn : ∀ u, ‖u‖ = 1 → ‖a.entry b u v‖ ≤ tiny 190) :
    Knot b (a.col v) := by
  obtain ⟨hlo, hhi, ht⟩ := a.reach_col hv
  refine ⟨?_, hhi, (show ‖(0 : 𝓡)‖ ≤ _ by tfast), ?_⟩
  · have h := hn ey norm_ey
    rw [a.entry_flat (by rfl)] at h
    trop [h, hlo, hs.ramp, H_le hs.jet (a.col v) norm_ey]
  · have h := hn eφ norm_eφ
    rw [a.entry_flat (by rfl)] at h
    trop [h, ht, hs.flat]

/-- A near-null row gives a knot, *plus* the extra slope test.
For this test use column X. Now testing against Z also effectively
tests against pure lag: tiny depth increment. Testing against the
phase column controls twist. -/
theorem knot_row (hs : Station b) (hu : ‖u‖ = 1)
    (hn : ∀ v, ‖v‖ = 1 → ‖a.entry b u v‖ ≤ tiny 190) :
    Knot b (a.row u) ∧ ‖H b eη (a.row u)‖ ≤ tiny 170 := by
  obtain ⟨hlo, hhi⟩ := a.norm_row hu
  have hη : ‖H b eη (a.row u)‖ ≤ tiny 170 := by
    have h := hn eη norm_eη
    rw [entry_slope] at h
    trop [h, a.slope]
  refine ⟨⟨by trop [hlo], by trop [hhi], ?_, ?_⟩, hη⟩
  · have h := hn ey norm_ey
    rw [entry_axis, g_cut] at h
    trop [h, a.slope', a.lean, hη, a.reach, hs.ramp, hs.flat, norm_v (a.row u), hhi]
  · rw [H_symm hs.jet, ← entry_twist]
    trop [hn eφ norm_eφ]

end Shape

/-! ## A phase modeled through the lens -/

def Close (x c y : 𝓡) : Prop := ‖x - c * y‖ ≤ cond⁻¹

theorem slack_of_unit (hu : ‖u‖ = 1) : ‖u‖ ≤ slack := by trop [hu]

theorem Close.small {x c y} (h : Close x c y) (hc : tiny 5 ≤ ‖c‖) (hx : ‖x‖ ≤ cond⁻¹) :
    ‖y‖ ≤ tiny 190 := by
  unfold Close at h
  trop [hc, h, hx]

theorem Close.large {x c y} (h : Close x c y) (hc : tiny 5 ≤ ‖c‖) (hy : tiny 90 ≤ ‖y‖) :
    cond⁻¹ ≤ ‖x‖ := by
  unfold Close at h
  trop [hc, h, hy]

namespace Lens

variable {x : Point} {L : Lens x} {i : Point}

def turn : Bool → Point → Point
| false => id
| true => swap

/-- Direction geometry for one of the two orientations. -/
structure Fits (L : Lens x) (F : RayFold.Frame) (flip : Bool) (a : Shape) : Prop where
  row (u : V) : L.Along (turn flip (F.row u)) (a.row u) 0
  col (v : V) : L.Along (turn flip (F.col v)) (a.col v) (a.lag v)

/-- The phase is well approximated by a lens model. -/
structure Model (L : Lens x) (F : RayFold.Frame) (b : V → 𝓡) (c : 𝓡)
    (Φ : Point → 𝓡) : Prop where
  width : F.w ≠ 0
  depth : F.d ≠ 0
  scale : tiny 5 ≤ ‖c‖
  jet : SpinJet b
  reg : RegularAt Φ x
  err : JetBound (F.cap cond) (fun y => Φ y - c * L.phase b y) x (Real.exp (-0.0001))

def light (F : RayFold.Frame) (i : Point) := ‖F.pack i‖ ≤ slack

variable {F : RayFold.Frame}

theorem light_turn (flip) (hi : light F i) : light F (turn flip i) := by
  cases flip
  · exact hi
  · exact (norm_swap F i).trans_le hi

private theorem coords_zero (F : RayFold.Frame) : F.coords 0 = 0 := map_zero F.coordL

namespace Model
variable {Φ : Point → 𝓡} {c : 𝓡} (h : L.Model F b c Φ)
include h

theorem light_row (flip) (hu : ‖u‖ ≤ slack) : light F (turn flip (F.row u)) := by
  apply light_turn
  change max ‖F.coords (F.scale _)‖ (max ‖F.coords 0‖ ‖u.2‖) ≤ _
  rw [Frame.coords_scale h.width h.depth, coords_zero, Prod.norm_def]
  trop [Prod.norm_def u, hu]

theorem light_col (flip) (hv : ‖v‖ ≤ slack) : light F (turn flip (F.col v)) := by
  apply light_turn
  change max ‖F.coords 0‖ (max ‖F.coords (F.scale _)‖ ‖((0, v.2.2) : Plane)‖) ≤ _
  rw [coords_zero, norm_zero, Frame.coords_scale h.width h.depth, Prod.norm_def, Prod.norm_def]
  trop [norm_v v, hv]

/-- Scaling up directions to nearly full strength leaves
errors at most the testing threshold, through third derivatives. -/
theorem close (ws : List Point) (hw : ∀ i ∈ ws, light F i) (hn : ws.length ≤ 3) :
    Close (cds univ ws Φ x) c (cds univ ws (L.phase b) x) := by
  let r := cpowN (-0.000002)
  have hr : ‖r‖ = Real.exp (-0.000002) := norm_cpowN _
  have hall : ∀ j ∈ ws, r • j ∈ F.cap cond := by
    intro j hj
    have hj' : ‖F.packL j‖ ≤ slack := hw j hj
    change ‖F.packL (r • j)‖ ≤ cond⁻¹
    rw [map_smul, norm_smul]
    trop [hr, hj']
  have he := h.err.scaled_bound r ws hall
  have hb := L.reg_phase h.jet.reg
  rw [h.reg.cdr.cds_sub ((RegularAt.const _).mul hb).cdr, hb.cdr.cds_const_mul] at he
  have hpow : ‖r‖ ^ 3 ≤ ‖r‖ ^ ws.length :=
    pow_le_pow_of_le_one (norm_nonneg _) (by trop [hr]) hn
  unfold Close
  trop [hr, hpow, he]

variable {flip : Bool} {a : Shape}

theorem first (hf : L.Fits F false a) (hu : ‖u‖ = 1) (hu' : u.1 = 0) :
    Close (dirDerivWithin univ (0, 0, u.2) Φ x) c (g b u) := by
  have e : turn false (F.row u) = (0, 0, u.2) := by
    have hz : (u.1, 0) = (0 : Plane) := by rw [hu']; rfl
    rw [Frame.row, hz, F.scale_zero]
    rfl
  have hj := h.close [_] (by simpa using h.light_row false (slack_of_unit hu)) (by simp)
  rwa [cds_singleton, cds_singleton, (hf.row u).one h.jet.reg, e, a.row_flat hu'] at hj

theorem matrix (hf : L.Fits F flip a) (hu : ‖u‖ ≤ slack) (hv : ‖v‖ ≤ slack) :
    Close (cds univ [turn flip (F.row u), turn flip (F.col v)] Φ x) c (a.entry b u v) := by
  rw [h.reg.cds_perm (.swap ..), Shape.entry, ← (hf.col v).two (hf.row u) h.jet.reg]
  exact h.close _ (by simp [h.light_row flip hu, h.light_col flip hv]) (by simp)

/-- Test rows y, φ against pure lag and φ.
This minor uses the radial ramp and phase curvature on the diagonal;
one off-diagonal uses the small first phase derivative. -/
theorem minor (hf : L.Fits F flip a) (hs : Station b) :
    let M := fun u v => cds univ [turn flip (F.row u), turn flip (F.col v)] Φ x
    cond⁻¹ ≤ ‖M ey a.pole * M eφ eφ - M ey eφ * M eφ a.pole‖ := by
  have hz : ‖a.pole‖ ≤ slack := by
    change max ‖a.h‖ (max ‖(1 : 𝓡)‖ ‖(0 : 𝓡)‖) ≤ _
    trop [a.lean]
  intro M
  have row {u : V} (hu : ‖u‖ = 1) (hu' : u.1 = 0) :
      Close (M u a.pole) c (a.t * g b u) ∧
      Close (M u eφ) c (H b eφ u) := by
    have hn := slack_of_unit hu
    have h₁ := h.matrix hf hn hz
    have h₂ := h.matrix hf hn (slack_of_unit norm_eφ)
    rw [a.entry_pole hu'] at h₁
    rw [Shape.entry_twist, a.row_flat hu'] at h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨h₁, h₂⟩ := row norm_ey rfl
  obtain ⟨h₃, h₄⟩ := row norm_eφ rfl
  unfold Close at h₁ h₂ h₃ h₄
  trop [h₁, h₂, h₃, h₄, a.reach, a.reach', h.scale, hs.ramp,
    hs.unit, H_bound h.jet norm_eφ norm_ey, hs.flat]

theorem mixed (hf : L.Fits F flip a) (hs : Station b) :
    Mixed (turn flip ∘ F.row) (turn flip ∘ F.col) cond Φ x := by
  refine ⟨⟨a.h, (by trop [a.lean]), h.minor hf hs⟩, ?_⟩
  intro u v hu hv hnu hnv
  -- Near-null directions on the actual matrix remain near-null on the model.
  have u' := slack_of_unit hu
  have v' := slack_of_unit hv
  obtain ⟨ku, hη⟩ := a.knot_row hs hu (fun j hj =>
    (h.matrix hf u' (slack_of_unit hj)).small h.scale (hnu j hj.le))
  have kv := a.knot_col hs hv (fun i hi =>
    (h.matrix hf (slack_of_unit hi) v').small h.scale (hnv i hi.le))
  have t' := (a.reach_col hv).2.2
  -- Thus both thirds large in the model; conclude by comparison again.
  have lr := h.light_row flip u'
  have lc := h.light_col flip v'
  simp only [Function.comp_apply]
  constructor
  · rw [h.reg.cds_perm (.cons _ (.swap ..))]
    apply (h.close _ (by simp [lr, lc]) (by simp)).large h.scale
    rw [(hf.row u).three (hf.col v) (hf.row u) h.jet.reg]
    exact third_large ku kv ku hs hη (by tfast) t'
  · rw [h.reg.cds_perm ((List.Perm.swap _ _ [_]).trans (.cons _ (.swap ..)))]
    apply (h.close _ (by simp [lr, lc]) (by simp)).large h.scale
    rw [(hf.col v).three (hf.col v) (hf.row u) h.jet.reg]
    exact third_large kv kv ku hs hη t' t'

/-- Both orientations: a fold certificate. -/
theorem cert (hf : ∀ o, ∃ a, L.Fits F o a) : Cert F cond Φ x := by
  obtain ⟨_, hf₀⟩ := hf false
  obtain ⟨_, hf₁⟩ := hf true
  intro ha
  have angleClose := h.first hf₀ norm_eφ rfl
  have radialClose := h.first hf₀ norm_ey rfl
  have hs : Station b := by
    have he := angleClose.small h.scale ha
    obtain ⟨-, hr, ht, hs, hb⟩ := h.jet.stationary (he.trans (by tfast))
    exact ⟨h.jet, he, hr, ht, hs, hb⟩
  have h₀ := h.mixed hf₀ hs
  have h₁ := h.mixed hf₁ hs
  exact ⟨radialClose.large h.scale (by trop [hs.ramp]), h₀, h₁⟩

end Model
end Lens
end Test

end HarmonicTransfer.BroadInversion.Ray

end

end OAI.MathematicalPhysics.NavierStokes
