module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SphericalFit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Polar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Witness
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

/-!
# The radial spacetime

From the scalar profiles we construct:

* `g`, the spherical metric in punctured coordinates;
* `met`, the metric after a conformal modification in the cap
  (to break symmetry; see `First.Reduction.Witness`).

We verify the chart, metric and cylinder properties, in particular
temporality and orientation. And all this at high finite regularity in
families. Interfaces:

* `polar` satisfies `Polar.Chart`, `Polar.Physics`, `Polar.Shape`;
* `profile` satisfies `SphericalFit`;
* the pair from `met` satisfies `Cyl.Good`;
* separate properties for the seed API.

We also give some tools used in `Light` and `Implementation`, in
particular `frame`, the null-frame expression of vectors. Transport
and field equations are not considered here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Model

set_option autoImplicit false
open scoped Accelerate FastAdditive
@[expose] public section
noncomputable section

open scoped EO Entries Est Price

open Set Filter Real Red
open Cyl (Side)
open scoped Topology

variable {n : ℕ} {f : ℝ → Model} {m : Model} {i : Side}
  {x : X 4} {ω : X 3} {t y : ℝ}

/-! ## Coordinates

Except for the centers, punctured space is parametrized by
`event s y ω`, with inverse coordinates `σ`, `coord`, `normal`.
The radius associated to the spherical orbits will be
`r = exp(-s)`.

On each side `i` there are also:

* `rel i`: signed y;
* `here i`: the state at that coordinate.

`At` abbreviates `Good` plus noncentrality. `On i` adds that
the point lies in the state domain of side i (all the way
to the other horizon).

For convenience (rewriting etc.) we give direct definitions for some
things like `event` and `form` which are defeq to those for `polar`.
-/

def polar (m : Model) : Polar where
  q := m.Q
  p := m.P
  a := m.A
  T := m.T
  R := m.L
  c := m.c .inner
  d := -m.c .outer
  h := m.locate 0

def coord (m : Model) (x : X 4) := m.locate (x 0 / len x.tail)
def σ (m : Model) (x : X 4) := log (m.L (m.coord x) / len x.tail)
def r (m : Model) (x : X 4) := exp (-m.σ x)
def normal (x : X 4) := ang x.tail

def event (m : Model) (s y : ℝ) (ω : X 3) :=
  exp (-s) • X.cons (m.T y) (m.L y • ω)

def rel (m : Model) (i : Side) (x : X 4) := axis i (m.coord x)
def here (m : Model) (i : Side) (x : X 4) := m.st i (m.rel i x)

@[simp] lemma axis_rel (m : Model) (i x) : axis i (m.rel i x) = m.coord x := axis_axis ..
@[simp] lemma rel_inner (m : Model) (x) : m.rel .inner x = m.coord x := axis_inner _
@[simp] lemma rel_outer (m : Model) (x) : m.rel .outer x = -m.coord x := axis_outer _

structure At (m : Model) (x : X 4) : Prop extends m.Good where
  tail : x.tail ≠ 0

structure On (m : Model) (i : Side) (x : X 4) : Prop extends m.At x where
  mem : m.rel i x < m.top i

lemma ne_tail (h : x.tail ≠ 0) : x ≠ 0 := by rintro rfl; exact h rfl

lemma ev_tail (h : x.tail ≠ 0) : ∀ᶠ u in 𝓝 x, u.tail ≠ 0 :=
  X.continuous_tail.continuousAt.eventually_ne h

lemma r_pos (m : Model) (x) : 0 < m.r x := exp_pos _

lemma At.ne (h : m.At x) : x ≠ 0 := ne_tail h.tail
lemma At.len_pos' (h : m.At x) : 0 < len x.tail := len_pos.mpr h.tail

lemma At.on_pick (h : m.At x) : m.On (m.pick (m.coord x)) x :=
  ⟨h, h.pick _⟩

lemma At.unit (h : m.At x) : len (normal x) = 1 := len_of_mem_shell (ang_mem h.tail)

lemma At.dot (h : m.At x) : normal x ⬝ᵥ normal x = 1 := by
  rw [← len_sq_dot, h.unit]; norm_num

lemma At.evAt (h : m.At x) : ∀ᶠ u in 𝓝 x, m.At u :=
  (ev_tail h.tail).mono fun _ hu => ⟨h.toGood, hu⟩

lemma At.slope_coord (h : m.At x) : m.slope (m.coord x) = x 0 / len x.tail :=
  h.slope_locate _

lemma At.radius_len (h : m.At x) : m.r x * m.L (m.coord x) = len x.tail := by
  unfold r σ
  rw [exp_neg, exp_log (div_pos (h.L_pos _) h.len_pos')]
  entries [h.len_pos'.ne', (h.L_pos (m.coord x)).ne']

lemma At.time_coord (h : m.At x) : m.r x * m.T (m.coord x) = x 0 := by
  have := h.slope_coord
  unfold slope at this
  price +ideal only [h.len_pos', h.L_pos (m.coord x), this, h.radius_len]

lemma At.rebuild (h : m.At x) : m.event (m.σ x) (m.coord x) (normal x) = x := by
  change m.r x • _ = x
  entries (defs := [normal, ang]) [h.time_coord, h.radius_len, h.len_pos'.ne']

lemma event_time (m : Model) (s y ω) :
    (m.event s y ω) 0 = exp (-s) * m.T y := by entries (defs := [event])

lemma event_tail (m : Model) (s y ω) :
    (m.event s y ω).tail = (exp (-s) * m.L y) • ω := by entries (defs := [event])

lemma Good.len_event (h : m.Good) (s y) (hw : len ω = 1) :
    len (m.event s y ω).tail = exp (-s) * m.L y := by
  rw [event_tail, len_smul, hw, abs_of_pos (mul_pos (exp_pos _) (h.L_pos y)), mul_one]

lemma Good.at_event (h : m.Good) (s y) (hw : len ω = 1) :
    m.At (m.event s y ω) :=
  ⟨h, len_pos.mp (by rw [h.len_event s y hw]; exact mul_pos (exp_pos _) (h.L_pos y))⟩

lemma Good.coord_event (h : m.Good) (s y) (hw : len ω = 1) :
    m.coord (m.event s y ω) = y := by
  unfold coord
  rw [event_time, h.len_event s y hw, mul_div_mul_left _ _ (exp_pos (-s)).ne']
  exact h.locate_slope y

lemma Good.σ_event (h : m.Good) (s y) (hw : len ω = 1) :
    m.σ (m.event s y ω) = s := by
  unfold σ
  rw [h.coord_event s y hw, h.len_event s y hw, show _ / _ = exp s by
    price +logs only [h.L_pos y], log_exp]

lemma Good.normal_event (h : m.Good) (s y) (hw : len ω = 1) :
    normal (m.event s y ω) = ω := by
  unfold normal ang
  rw [h.len_event s y hw, event_tail]
  exact inv_smul_smul₀ (mul_pos (exp_pos _) (h.L_pos y)).ne' _

lemma lip_iff (x : X 4) :
    (x 0 ≤ lip * len x ↔ x 0 ≤ 4 * len x.tail) ∧
    (x 0 < lip * len x ↔ x 0 < 4 * len x.tail) := by
  have p : 0 < lip ∧ lip^2 = 16/17 := by unfold lip; price +ideal
  have e : (lip * len x)^2 = (16/17) * ((x 0)^2 + len x.tail^2) :=
    by rw [mul_pow, p.2, X.len_sq_tail]
  have u : 0 ≤ lip * len x := mul_nonneg p.1.le (len_nonneg _)
  generalize lip * len x = a at u e ⊢
  constructor <;> constructor <;> intro h <;> price only [u, e, h, len_nonneg x.tail]

lemma Good.slope_d (h : m.Good) : m.slope (-m.c .outer) = 4 := by
  simpa [dir] using h.slope_h .outer

lemma At.through_iff (h : m.At x) :
    x 0 ≤ lip * len x ↔ m.coord x ≤ -m.c .outer := by
  symm
  rw [← h.slope_strict.le_iff_le, h.slope_coord, h.slope_d,
    div_le_iff₀ h.len_pos', (lip_iff x).1]

lemma At.before_iff (h : m.At x) :
    x 0 < lip * len x ↔ m.coord x < -m.c .outer := by
  symm
  rw [← h.slope_strict.lt_iff_lt, h.slope_coord, h.slope_d,
    div_lt_iff₀ h.len_pos', (lip_iff x).2]

lemma On.through (h : m.On i x) :
    x 0 ≤ lip * len x ↔ m.through i (m.rel i x) := by
  rw [h.through_iff]
  cases i
  · exact iff_of_true (by rw [← rel_inner]; exact h.mem.le) (.inl rfl)
  · simp [Model.through, le_neg]

/-! ### Regularity -/

namespace Rules

section
variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ∞} {x : D}

@[scoped est 200] lemma jointEval {ι : Type} [Fintype ι] {g : ℝ → D → ι → F}
    (h : Joint k g t x) (i : ι) : Joint k (fun t x => g t x i) t x :=
  joint_pi.mp h i

variable {g h : ℝ → D → X n}

@[scoped est] lemma jointDot (hg : Joint k g t x) (hh : Joint k h t x) :
    Joint k (fun t x => g t x ⬝ᵥ h t x) t x :=
  (hg.prodMk hh).post' contDiff_dot

@[scoped est] lemma jointLen (hg : Joint k g t x) (ne : g t x ≠ 0) :
    Joint k (fun t x => len (g t x)) t x :=
  hg.post (contDiffAt_len ne)

@[scoped est] lemma jointTail {a : ℝ → D → X (n+1)} (ha : Joint k a t x) :
    Joint k (fun t x => (a t x).tail) t x :=
  ha.post' X.contDiff_tail

@[scoped est] lemma jointCons {a : ℝ → D → ℝ} (ha : Joint k a t x) (hg : Joint k g t x) :
    Joint k (fun t x => X.cons (a t x) (g t x)) t x :=
  (ha.prodMk hg).post' X.contDiff_cons

@[scoped est] lemma jointNormal {a : ℝ → D → X 4} (ha : Joint k a t x)
    (ne : (a t x).tail ≠ 0) :
    Joint k (fun t x => normal (a t x)) t x :=
  (jointTail ha).post (contDiffAt_ang ne)

@[scoped est] lemma jointAxis {a : ℝ → D → ℝ} (ha : Joint k a t x) :
    Joint k (fun t x => axis i (a t x)) t x :=
  ha.post' (axis_smooth _ _)

variable {a : D → ℝ} {v : D} {y w : ℝ}

@[scoped est] lemma moveExp (ha : Moves a x v y w) :
    Moves (fun x => exp (a x)) x v (exp y) (w * exp y) :=
  ha.deriv (Real.hasDerivAt_exp _)

@[scoped est] lemma moveAxis (ha : Moves a x v y w) :
    Moves (fun x => axis i (a x)) x v (axis i y) (w * dir i) :=
  ha.deriv (axis_der _ _)

end
end Rules
open scoped Rules

namespace Family

lemma coordJ (h : Family n f) (t) (hx : x.tail ≠ 0) :
    Joint n (fun t => (f t).coord) t x := by
  unfold Model.coord; est_core [h.locate]
  · exact len_ne_zero.mpr hx
  · exact hx

lemma σ (h : Family n f) (t) (hx : x.tail ≠ 0) :
    Joint n (fun t => (f t).σ) t x := by
  have a := len_ne_zero.mpr hx
  unfold Model.σ; est [h.L, h.coordJ t hx]
  · exact div_ne_zero ((h.good _).L_pos _).ne' a
  · exact a

lemma r (h : Family n f) (t) (hx : x.tail ≠ 0) :
    Joint n (fun t => (f t).r) t x := by
  unfold Model.r; est [h.σ t hx]

lemma rel (h : Family n f) (i t) (hx : x.tail ≠ 0) :
    Joint n (fun t => (f t).rel i) t x := by
  unfold Model.rel; est [h.coordJ t hx]

lemma evOn (h : Family n f) (hx : (f t).On i x) :
    ∀ᶠ z in 𝓝 (t, x), (f z.1).On i z.2 := by
  have hu := (h.rel i t hx.tail).continuousAt.eventually_lt
    ((h.top i).comp continuous_fst).continuousAt hx.mem
  filter_upwards [hu, continuousAt_snd.eventually (ev_tail hx.tail)] with z hz hz'
  exact ⟨⟨h.good _, hz'⟩, hz⟩

end Family

/-- Convert parameter-regularity to spatial regularity in a fixed family member. -/
@[elab_without_expected_type] lemma space (k : ℕ∞)
    {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : D} {g : ℝ → D → F}
    (hg : Joint n g t x) (le : k ≤ n) : CAt k (g t) x :=
  (hg.of_le le).contDiffAt

/-! ### Near centers -/

lemma center (hx : x ≠ 0) (hc : x.tail = 0) : x 0 ≠ 0 :=
  fun h => hx (by entries [h, hc])

lemma center_split (hx : x ≠ 0) (hc : x.tail = 0) :
    ∃ i, dir i * x 0 < 0 := by
  rcases (center hx hc).lt_or_gt with a|a
  · exact ⟨.inner, by simpa [dir]⟩
  · exact ⟨.outer, by simpa [dir]⟩

lemma Family.center (h : Family n f) (hc : x.tail = 0) (hx : dir i * x 0 < 0)
    (t) {b : ℝ → ℝ} (hb : Continuous b) :
    ∀ᶠ z in 𝓝 (t, x), z.2.tail ≠ 0 → (f z.1).rel i z.2 < b z.1 := by
  let a u := axis i (b u)
  have ca : Continuous a := (axis_smooth 1 i).continuous.comp hb
  have cv : Continuous (fun z : ℝ × ℝ => (f z.1).slope z.2) :=
    continuous_iff_continuousAt.mpr fun _ => (h.slope _ _).continuousAt
  have v : ∀ᶠ z in 𝓝 (t, x),
      dir i * z.2 0 < dir i * (f z.1).slope (a z.1) * len z.2.tail :=
    ContinuousAt.eventually_lt (by fun_prop)
      ((continuous_const.mul
        (cv.comp (continuous_fst.prodMk (ca.comp continuous_fst)))).mul (by fun_prop)).continuousAt
      (by simpa [hc])
  filter_upwards [v] with ⟨s, y⟩ hs hy
  have w : (f s).At y := ⟨h.good _, hy⟩
  have e : dir i * (f s).slope ((f s).coord y) < dir i * (f s).slope (axis i (b s)) := by
    rw [w.slope_coord, ← mul_div_assoc]; exact (div_lt_iff₀ w.len_pos').mpr hs
  cases i <;> simpa [dir, w.slope_strict.lt_iff_lt, neg_lt] using e

lemma Good.center (h : m.Good) (hc : x.tail = 0)
    (hx : dir i * x 0 < 0) (b : ℝ) :
    ∀ᶠ u in 𝓝 x, u.tail ≠ 0 → m.rel i u < b :=
  (continuousAt_const.prodMk continuousAt_id).eventually
    (h.family.center hc hx 0 (b := fun _ => b) continuous_const)

/-- In the deep flat region (or central). -/
def Deep (m : Model) (i : Side) (x : X 4) :=
  x ≠ 0 ∧ (x.tail ≠ 0 → m.rel i x < m.base i - 1)

lemma Family.deep (h : Family n f) (hc : x.tail = 0)
    (hx : dir i * x 0 < 0) (t) :
    ∀ᶠ z in 𝓝 (t, x), (f z.1).Deep i z.2 := by
  have ne : x ≠ 0 := by rintro rfl; simp at hx
  exact (continuousAt_snd.eventually_ne ne).and
    (h.center hc hx t ((h.base i).sub continuous_const))

lemma Good.deep (h : m.Good) (hc : x.tail = 0)
    (hx : dir i * x 0 < 0) : ∀ᶠ u in 𝓝 x, m.Deep i u :=
  (continuousAt_const.prodMk continuousAt_id).eventually (h.family.deep hc hx 0)

/-! ## Tangent vectors

`enc` is the push-forward by `event` divided by r. Thus the inverse
`S,Y,θ` gives the components in `s,y,ω`, times r. These velocities
are identified using both the algebraic formulas for the coordinate
maps and their already established regularity (`At.coords`).
-/

def vec (m : Model) (y : ℝ) (ω : X 3) (ds dy : ℝ) (dn : X 3) :=
  X.cons (-m.T y * ds + deriv m.T y * dy)
    ((-m.L y * ds + deriv m.L y * dy) • ω + m.L y • dn)

def enc (m : Model) (x : X 4) := m.vec (m.coord x) (normal x)

def S (m : Model) (x v : X 4) :=
  (deriv m.L (m.coord x) * v 0 - deriv m.T (m.coord x) * (normal x ⬝ᵥ v.tail))
    / m.delta (m.coord x)

def Y (m : Model) (x v : X 4) :=
  (m.L (m.coord x) * v 0 - m.T (m.coord x) * (normal x ⬝ᵥ v.tail))
    / m.delta (m.coord x)

def θ (m : Model) (x v : X 4) :=
  (m.L (m.coord x))⁻¹ • (v.tail - (normal x ⬝ᵥ v.tail) • normal x)

lemma At.enc (h : m.At x) (v) :
    m.enc x (m.S x v) (m.Y x v) (m.θ x v) = v := by
  entries (defs := [Model.enc, vec, S, Y, θ, delta]) (gb := 1)
    [(h.delta_pos (m.coord x)).ne', (h.L_pos (m.coord x)).ne']

lemma At.dec (h : m.At x) (ds dy) {dn} (hn : normal x ⬝ᵥ dn = 0) :
    m.S x (m.enc x ds dy dn) = ds ∧
    m.Y x (m.enc x ds dy dn) = dy ∧
    m.θ x (m.enc x ds dy dn) = dn := by
  entries (defs := [Model.enc, vec, S, Y, θ, delta]) (gb := 1)
    [h.dot, hn, (h.delta_pos (m.coord x)).ne', (h.L_pos (m.coord x)).ne']

lemma S_smul (m : Model) (x a v) : m.S x (a • v) = a * m.S x v := by
  entries (defs := [S])
lemma Y_smul (m : Model) (x a v) : m.Y x (a • v) = a * m.Y x v := by
  entries (defs := [Y])
lemma θ_smul (m : Model) (x) (a : ℝ) (v) : m.θ x (a • v) = a • m.θ x v := by
  entries (defs := [θ])

lemma Good.dT (h : m.Good) (y) : HasDerivAt m.T (deriv m.T y) y :=
  (space 1 (h.family.T 0 y) (by decide)).diff1.hasDerivAt

lemma Good.dL (h : m.Good) (y) : HasDerivAt m.L (deriv m.L y) y :=
  (space 1 (h.family.L 0 y) (by decide)).diff1.hasDerivAt

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p v : D} {a b : D → ℝ} {c : D → X 3} {s ds dy : ℝ} {dn : X 3}

lemma Good.event (h : m.Good) (hs : Moves a p v s ds) (hy : Moves b p v y dy)
    (hw : Moves c p v ω dn) :
    Moves (fun z => m.event (a z) (b z) (c z)) p v (m.event s y ω)
      (exp (-s) • m.vec y ω ds dy dn) := by
  unfold Model.event
  est_core [hy.deriv (h.dT _), hy.deriv (h.dL _)]
  · rfl
  · entries (defs := [vec])

lemma tangent (hc : Moves c p v ω dn) (h : ∀ᶠ u in 𝓝 p, len (c u) = 1) :
    ω ⬝ᵥ dn = 0 := by
  have e := (hc.dot hc).eq (Moves.const _ _ 1)
    (h.mono fun _ hu => by dsimp only; rw [← len_sq_dot, hu]; norm_num)
  entries [e]
end

lemma At.coords (h : m.At x) (v) :
    Moves m.σ x v (m.σ x) (m.S x v / m.r x) ∧
    Moves m.coord x v (m.coord x) (m.Y x v / m.r x) ∧
    Moves normal x v (normal x) ((m.r x)⁻¹ • m.θ x v) := by
  have a := Moves.of_diff (v := v) (space 1 (h.family.σ 0 h.tail) (by decide)).diff1
  have b := Moves.of_diff (v := v) (space 1 (h.family.coordJ 0 h.tail) (by decide)).diff1
  have d : CAt 1 normal x := (contDiffAt_ang h.tail).comp x X.contDiff_tail.contDiffAt
  have w := Moves.of_diff (v := v) d.diff1
  have hw := tangent w (h.evAt.mono fun _ hu => hu.unit)
  have e : m.r x • m.enc x _ _ _ = v :=
    (h.event a b w).eq (Moves.id x v) (h.evAt.mono fun _ hu => hu.rebuild)
  have e' := (eq_inv_smul_iff₀ (m.r_pos x).ne').mpr e
  rw [div_eq_inv_mul, div_eq_inv_mul, ← S_smul, ← Y_smul, ← θ_smul, ← e']
  simp only [h.dec _ _ hw]
  exact ⟨a, b, w⟩

lemma Family.chart (h : Family n f) (t) {k : ℕ} (hk : k ≤ n) :
    (f t).polar.Chart k where
  slope_strict := (h.good t).slope_strict
  y_reg hx := space k (h.coordJ t hx) (by exact_mod_cast hk)
  s_reg hx := space k (h.σ t hx) (by exact_mod_cast hk)
  coords_event s y _ hw :=
    ⟨(h.good t).σ_event s y hw, (h.good t).coord_event s y hw,
      (h.good t).normal_event s y hw, ((h.good t).at_event s y hw).tail⟩
  event_coords hx := At.rebuild ⟨h.good t, hx⟩
  event_fderiv s y ω ds dy dn := by
    have a := Moves.id (s, y, ω) (ds, dy, dn)
    exact ((h.good t).event a.fst a.snd.fst a.snd.snd).velocity
  near_center hx hc := by
    refine tendsto_atBot.mpr fun b => eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [(h.good t).center (i := .inner) hc (by simpa [dir]) b] with u hu nu
    change (f t).coord u ≤ b
    simpa using (hu nu).le
  near_far hx hc := by
    refine tendsto_atTop.mpr fun b => eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [(h.good t).center (i := .outer) hc (by simpa [dir]) (-b)] with u hu nu
    change b ≤ (f t).coord u
    simpa using (hu nu).le

namespace Family

lemma delta (h : Family n f) {k : ℕ} (hk : k < n) (t y) :
    Joint k (fun t => (f t).delta) t y := by
  unfold Model.delta
  est [h.L, h.T]

lemma decode {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {p : D} {u v : ℝ → D → X 4} (h : Family n f) {k : ℕ} (hk : k < n)
    (hu : Joint k u t p) (hv : Joint k v t p) (hx : (u t p).tail ≠ 0) :
    Joint k (fun t x => (f t).S (u t x) (v t x)) t p ∧
    Joint k (fun t x => (f t).Y (u t x) (v t x)) t p ∧
    Joint k (fun t x => (f t).θ (u t x) (v t x)) t p := by
  have a := ((h.good t).delta_pos ((f t).coord (u t p))).ne'
  have b := ((h.good t).L_pos ((f t).coord (u t p))).ne'
  unfold Model.S Model.Y Model.θ
  refine ⟨?_, ?_, ?_⟩ <;> est [h.T, h.L, h.delta hk, h.coordJ t hx] <;> assumption

end Family

/-! ## Metric -/

def form (m : Model) (x : X 4) (ds dy : ℝ) (dn : X 3) (es ey : ℝ) (en : X 3) :=
  2 * m.Q (m.coord x) * ds * es + (1 - 2 * m.P (m.coord x)) * (ds * ey + dy * es) -
  2 * m.A (m.coord x) * dy * ey + dn ⬝ᵥ en

def pairing (m : Model) (x v w : X 4) :=
  m.form x (m.S x v) (m.Y x v) (m.θ x v) (m.S x w) (m.Y x w) (m.θ x w)

def matrix (m : Model) (x : X 4) : Mat 4 :=
  fun i j => m.pairing x (Pi.single i 1) (Pi.single j 1)

lemma bil_matrix (m : Model) (x v w) : (m.matrix x).bil v w = m.pairing x v w := by
  entries (defs := [matrix, pairing, form, S, Y, θ])

open scoped Classical in
/-- Spherical metric (pre-modification). -/
def g (m : Model) : Met := fun x =>
  if x.tail = 0 then if x = 0 then 0 else mink 3
  else m.matrix x

@[simp] lemma g_zero (m : Model) : m.g 0 = 0 := by simp [g]

lemma g_center (m : Model) (hx : x ≠ 0) (hc : x.tail = 0) :
    m.g x = mink 3 := by simp [g, hc, hx]

lemma g_off (m : Model) (hx : x.tail ≠ 0) :
    m.g x = m.matrix x := by simp [g, hx]

lemma At.bil (h : m.At x) (v w) :
    (m.g x).bil v w = m.pairing x v w := by
  rw [g_off m h.tail, bil_matrix]

lemma At.symm (h : m.At x) : (m.g x).Symm := by
  apply Mat.Symm.of_bil; intro v w
  rw [h.bil, h.bil]; entries (defs := [pairing, form])

lemma At.bil_enc (h : m.At x)
    (ds dy dn es ey en) (hd : normal x ⬝ᵥ dn = 0) (he : normal x ⬝ᵥ en = 0) :
    (m.g x).bil (m.enc x ds dy dn) (m.enc x es ey en) =
      m.form x ds dy dn es ey en := by
  rw [h.bil]; simp only [pairing, h.dec ds dy hd, h.dec es ey he]

lemma Good.flat_coeff (h : m.Good) (hy : axis i y < m.base i - 1) :
    m.T y = y + dir i ∧ m.L y = 1 ∧
    deriv m.T y = 1 ∧ deriv m.L y = 0 ∧
    m.Q y = (1 - m.T y ^ 2)/2 ∧ m.P y = (1 - m.T y)/2 ∧ m.A y = 1/2 := by
  have e : ∀ᶠ z in 𝓝 y, m.T z = z + dir i ∧ m.L z = 1 := by
    filter_upwards [(axis_der i y).continuousAt.eventually (gt_mem_nhds hy)] with z hz
    have u := h.flat_TL hz.le
    rw [axis_axis, show axis i (axis i z + 1) = z + dir i by
      entries (defs := [axis]) [dir_sq i]] at u
    exact u
  refine ⟨e.self_of_nhds.1, e.self_of_nhds.2, ?_, ?_, ?_⟩
  · exact (((hasDerivAt_id' y).add_const (dir i)).congr_of_eventuallyEq
      (e.mono fun _ hu => hu.1)).deriv
  · exact ((hasDerivAt_const y (1:ℝ)).congr_of_eventuallyEq (e.mono fun _ hu => hu.2)).deriv
  · have hu : axis i y ≤ m.base i := by price only [hy]
    have ht := hu.trans_lt (h.base_top i)
    rw [← axis_axis i y, h.Q ht, (h.coeff ht).1, (h.coeff ht).2, (h.flat_TL hy.le).1,
      h.toLaws.flat _ hu, Flat.p (by price only [hu, h.base i])]
    have ne : axis i y ≠ 0 := by price only [hu, h.base i]
    dsimp only [Radial.flat]
    cases i <;> entries (defs := [flip, axis, dir]) [ne]

lemma Good.g_flat (h : m.Good) (hx : m.Deep i x) : m.g x = mink 3 := by
  by_cases hc : x.tail = 0
  · exact m.g_center hx.1 hc
  have u : m.At x := ⟨h, hc⟩
  obtain ⟨_, l, t', l', q, p, a⟩ := h.flat_coeff (i := i) (y := m.coord x) (hx.2 hc)
  apply Mat.ext_bil; intro v w
  rw [u.bil, mink_bil]
  simp only [pairing, form, S, Y, θ, delta, l, t', l', q, p, a]
  entries [u.dot]

lemma Family.g (h : Family n f) {k : ℕ} (hk : k < n) (t) (hx : x ≠ 0) :
    Joint k (fun t => (f t).g) t x := by
  by_cases hc : x.tail = 0
  · obtain ⟨i, hi⟩ := center_split hx hc
    exact joint_const.congr ((h.deep hc hi t).mono fun _ hu => (h.good _).g_flat hu)
  refine Joint.congr (f := fun t => (f t).matrix) ?_
    ((continuousAt_snd.eventually (ev_tail hc)).mono fun _ hu => g_off _ hu)
  refine joint_pi.mpr fun a => joint_pi.mpr fun b => ?_
  have dec (j) := h.decode hk (t := t) joint_id (joint_const (y := Pi.single j 1)) hc
  obtain ⟨sa, ya, da⟩ := dec a
  obtain ⟨sb, yb, db⟩ := dec b
  unfold matrix pairing form
  est [h.Q, (fun t x => (h.coeff t x).1), (fun t x => (h.coeff t x).2), h.coordJ t hc]

lemma Good.g_reg (h : m.Good) (hx : x ≠ 0) : CAt 5 m.g x :=
  (h.family.g (k := 5) (by decide) 0 hx).contDiffAt

section Scaling

variable {a : ℝ}

lemma coord_scale (m : Model) (x) (ha : 0 < a) :
    m.coord (a • x) = m.coord x := by
  unfold coord; rw [X.tail_smul, len_smul, abs_of_pos ha, Pi.smul_apply, smul_eq_mul,
    mul_div_mul_left _ _ ha.ne']

lemma normal_scale (x) (ha : 0 < a) : normal (a • x) = normal x := by
  unfold normal ang
  rw [X.tail_smul, len_smul, abs_of_pos ha]; entries [ha.ne']

lemma g_css (m : Model) (x) (ha : 0 < a) : m.g (a • x) = m.g x := by
  have e : m.matrix (a • x) = m.matrix x := by
    unfold matrix pairing form S Y θ; rw [m.coord_scale x ha, normal_scale x ha]
  simp [g, X.tail_smul, ha.ne', e]

lemma At.scale (h : m.At x) (ha : 0 < a) : m.At (a • x) :=
  ⟨h.toGood, by rw [X.tail_smul]; exact smul_ne_zero ha.ne' h.tail⟩

lemma At.r_scale (h : m.At x) (ha : 0 < a) : m.r (a • x) = a * m.r x := by
  have e := (h.scale ha).radius_len
  rw [m.coord_scale x ha, X.tail_smul, len_smul, abs_of_pos ha] at e
  price +ideal only [e, h.radius_len, h.L_pos (m.coord x)]

end Scaling

/-! ### Spherical symmetry -/

def rotate (R : Mat 3) (x : X 4) := X.cons (x 0) (R.mv x.tail)

lemma rotate_tail (R : Mat 3) (x) : (rotate R x).tail = R.mv x.tail := by
  rw [rotate, X.tail_cons]

def Rotation (R : Mat 3) := ∀ v, len (R.mv v) = len v

namespace Rotation

variable {R : Mat 3} (h : Rotation R)
include h

lemma length (v) : len (R.mv v) = len v := h v

lemma dot (u v) : R.mv u ⬝ᵥ R.mv v = u ⬝ᵥ v := dot_map_of_len R.clm h u v

lemma dot4 (u v) : rotate R u ⬝ᵥ rotate R v = u ⬝ᵥ v := by
  entries (defs := [rotate]) [h.dot u.tail v.tail]

lemma length4 (x) : len (rotate R x) = len x := by
  apply (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).mp
  rw [len_sq_dot, len_sq_dot, h.dot4]

lemma zero (v) : R.mv v = 0 ↔ v = 0 := by
  rw [← len_eq_zero, h.length, len_eq_zero]

lemma tail (x) : (rotate R x).tail = 0 ↔ x.tail = 0 := by rw [rotate_tail, h.zero]

lemma zero4 (x) : rotate R x = 0 ↔ x = 0 := by
  rw [← len_eq_zero, h.length4, len_eq_zero]

lemma normal (x) : normal (rotate R x) = R.mv (normal x) := by
  unfold Model.normal ang; rw [rotate_tail, h.length]; entries

variable (m : Model)

lemma coord (x) : m.coord (rotate R x) = m.coord x := by
  unfold Model.coord; rw [rotate_tail, h.length]; rfl

lemma r (x) : m.r (rotate R x) = m.r x := by
  unfold Model.r σ; rw [h.coord, rotate_tail, h.length]

lemma S (x v) : m.S (rotate R x) (rotate R v) = m.S x v := by
  unfold Model.S; rw [h.coord, h.normal, rotate_tail, h.dot]; rfl

lemma Y (x v) : m.Y (rotate R x) (rotate R v) = m.Y x v := by
  unfold Model.Y; rw [h.coord, h.normal, rotate_tail, h.dot]; rfl

lemma θ (x v) : m.θ (rotate R x) (rotate R v) = R.mv (m.θ x v) := by
  unfold Model.θ; rw [h.coord, h.normal, rotate_tail, h.dot]; entries

lemma bil (x v w) :
    (m.g (rotate R x)).bil (rotate R v) (rotate R w) = (m.g x).bil v w := by
  simp only [g, h.tail, h.zero4]
  split
  · split
    · simp
    · rw [mink_bil, mink_bil, rotate_tail, rotate_tail, h.dot]; rfl
  · rw [bil_matrix, bil_matrix]
    simp only [pairing, form, h.S, h.Y, h.θ, h.coord, h.dot]

lemma surjective : Function.Surjective (rotate R) := by
  intro u
  obtain ⟨v, hv⟩ := (bijective_of_len R.clm h).surjective u.tail
  change R.mv v = _ at hv
  exact ⟨X.cons (u 0) v, by rw [rotate, X.cons_zero, X.tail_cons, hv, X.cons_tail]⟩

lemma mv (x v) :
    (m.g (rotate R x)).mv (rotate R v) = rotate R ((m.g x).mv v) := by
  suffices e : ∀ u, u ⬝ᵥ (m.g (rotate R x)).mv (rotate R v) =
      u ⬝ᵥ rotate R ((m.g x).mv v) by
    funext i; simpa using e (Pi.single i 1)
  intro u
  obtain ⟨u, rfl⟩ := h.surjective u
  rw [h.dot4, ← Mat.bil_eq_dot, h.bil, Mat.bil_eq_dot]

end Rotation

/-! ### Conformal modification at cap -/

/-- Conformal factor modifying near the center of the cap, trivial through the lip. -/
def factor := cap_witness.choose

lemma factor_reg (hx : x ≠ 0) : CAt ⊤ factor x :=
  cap_witness.choose_spec.1 x hx

lemma factor_css (x) {a : ℝ} (ha : 0 < a) : factor (a • x) = factor x :=
  cap_witness.choose_spec.2.1 x a ha

lemma factor_one (hx : x 0 ≤ 5 * len x.tail) : factor x = 1 :=
  cap_witness.choose_spec.2.2.1 x hx

lemma factor_pos (x) : 0 < factor x :=
  cap_witness.choose_spec.2.2.2.1 x

/-- Final physical metric. -/
def met (m : Model) : Met := fun x => factor x • m.g x

lemma met_zero (m : Model) : m.met 0 = 0 := by simp [met]

lemma met_css (m : Model) (x) {a : ℝ} (ha : 0 < a) :
    m.met (a • x) = m.met x := by
  unfold met; rw [factor_css x ha, m.g_css x ha]

lemma met_eq (m : Model) (hx : x 0 ≤ 5 * len x.tail) :
    m.met x = m.g x := by
  unfold met; rw [factor_one hx, one_smul]

lemma met_lip (m : Model) (hx : x ≠ 0) (h : x 0 ≤ lip * len x) :
    m.met =ᶠ[𝓝 x] m.g := by
  have a := (lip_iff x).1.mp h
  have lt : x 0 < 5 * len x.tail := by
    by_cases hc : x.tail = 0
    · price only [a, center hx hc, len_nonneg x.tail]
    · price only [a, len_pos.mpr hc]
  exact (ContinuousAt.eventually_lt (f := fun u : X 4 => u 0)
    (g := fun u => 5 * len u.tail) (continuous_apply _).continuousAt (by fun_prop) lt).mono
      fun _ hu => m.met_eq hu.le

lemma At.met_same (h : m.At x) (hy : m.coord x ≤ -m.c .outer) :
    m.met x = m.g x :=
  (m.met_lip h.ne (h.through_iff.mpr hy)).self_of_nhds

lemma Family.met (h : Family n f) {k : ℕ} (hk : k < n) (t) (hx : x ≠ 0) :
    Joint k (fun t => (f t).met) t x :=
  (joint_const_param ((factor_reg hx).lower le_top)).smul (h.g hk t hx)

lemma Good.witness (h : m.Good) : HasWit false m.met (X.cons 1 0) := by
  apply cap_witness.choose_spec.2.2.2.2
  have hv : dir .outer * (X.cons 1 0 : X 4) 0 < 0 := by norm_num [dir]
  filter_upwards [h.deep (by simp) hv] with u hu
  unfold met; rw [h.g_flat hu]; rfl

lemma Rotation.met {R : Mat 3} (h : Rotation R) (m : Model)
    (A : Mat 4) (ha : ∀ x, A.mv x = rotate R x)
    (hx : x 0 ≤ 5 * len x.tail) :
    (m.met (A.mv x)).pull A = m.met x := by
  have e : (rotate R x) 0 ≤ 5 * len (rotate R x).tail := by
    rw [rotate_tail, h.length]; exact hx
  rw [ha, m.met_eq e, m.met_eq hx]
  apply Mat.ext_bil; intro v w
  rw [Mat.pull_bil, ha, ha, h.bil]

lemma Good.center_met (h : m.Good) (hx : x 0 < 0) (hc : x.tail = 0) :
    ∀ᶠ u in 𝓝 x, m.met u = mink 3 := by
  have e : ∀ᶠ u in 𝓝 x, u 0 < 0 :=
    (continuous_apply _).continuousAt.eventually (gt_mem_nhds hx)
  filter_upwards [h.deep (i := .inner) hc (by simpa [dir]), e] with u hu eu
  exact (m.met_eq (by price only [eu, len_nonneg u.tail])).trans (h.g_flat hu)

lemma Good.physics (h : m.Good) : m.polar.Physics m.met where
  metric := by
    intro s y ω hy hw ds dy dn es ey en hd he
    have hc := h.coord_event s y hw
    have hn := h.normal_event s y hw
    have a := h.at_event s y hw
    have eq := a.bil_enc ds dy dn es ey en (by rw [hn]; exact hd) (by rw [hn]; exact he)
    unfold Model.enc form at eq
    rw [← a.met_same (by rw [hc]; exact hy), hc, hn] at eq
    exact eq
  center_flat := h.center_met

/-! ## Side-dependent null frames

In terms of a side's outgoing null variable u,
with `du = dσ + l d(rel)`, the radial metric divided by r² reads

    2q du² - 2 du d(rel).

Thus we can use as frame variables `β = dir * r du` and
`α = dir * r d(rel) − q β`. These give the coefficients of
a null pair with inner product −1, future-directed as verified below.
-/

def β (m : Model) (i : Side) (x v : X 4) :=
  dir i * m.S x v + (m.here i x).l * m.Y x v

def α (m : Model) (i : Side) (x v : X 4) :=
  m.Y x v - (m.here i x).q * m.β i x v

def frame (m : Model) (i : Side) (x : X 4) (a b : ℝ) (dn : X 3) :=
  m.enc x (dir i * (b - (m.here i x).l * (a + (m.here i x).q * b)))
    (a + (m.here i x).q * b) dn

/- Time components of the first (N) and second (K) frame vectors. -/

def tn (m : Model) (i : Side) (y : ℝ) :=
  m.T (axis i y) * dir i * (m.st i y).l + deriv m.T (axis i y)

def tk (m : Model) (i : Side) (y : ℝ) :=
  -m.T (axis i y) * dir i * (m.st i y).p + deriv m.T (axis i y) * (m.st i y).q

lemma Y_split (m : Model) (i x v) :
    m.Y x v = m.α i x v + (m.here i x).q * m.β i x v := by
  entries (defs := [α])

lemma S_split (m : Model) (i x v) :
    m.S x v = dir i * (m.β i x v - (m.here i x).l * m.Y x v) := by
  entries (defs := [β]) [dir_sq i]

lemma β_smul (m : Model) (i x a v) :
    m.β i x (a • v) = a * m.β i x v := by
  rw [β, S_smul, Y_smul, β]; entries

lemma α_smul (m : Model) (i x a v) :
    m.α i x (a • v) = a * m.α i x v := by
  rw [α, Y_smul, β_smul, α]; entries

lemma frame_time (m : Model) (i x a b dn) :
    m.frame i x a b dn 0 = a * m.tn i (m.rel i x) + b * m.tk i (m.rel i x) := by
  rw [tn, tk, axis_rel]
  unfold frame here; entries (defs := [enc, vec, State.p])

namespace At

lemma frame (h : m.At x) (i v) :
    m.frame i x (m.α i x v) (m.β i x v) (m.θ x v) = v := by
  rw [Model.frame, ← Y_split, ← S_split, h.enc]

lemma time (h : m.At x) (i v) :
    v 0 = m.α i x v * m.tn i (m.rel i x) + m.β i x v * m.tk i (m.rel i x) := by
  simpa only [h.frame] using m.frame_time i x (m.α i x v) (m.β i x v) (m.θ x v)

lemma decode (h : m.At x) (i a b) {dn} (hn : normal x ⬝ᵥ dn = 0) :
    m.α i x (m.frame i x a b dn) = a ∧
    m.β i x (m.frame i x a b dn) = b ∧
    m.θ x (m.frame i x a b dn) = dn := by
  simp only [Model.frame, α, β, h.dec _ _ hn, and_true]
  entries [dir_sq i]

lemma zero (h : m.At x) {v}
    (ha : m.α i x v = 0) (hb : m.β i x v = 0) (hd : m.θ x v = 0) : v = 0 := by
  rw [← h.frame i v, ha, hb, hd]
  entries (defs := [Model.frame, Model.enc, vec])

end At

namespace On

lemma state (h : m.On i x) :
    m.Q (m.coord x) = (m.here i x).q ∧
    m.P (m.coord x) = flip i (m.here i x).p ∧
    m.A (m.coord x) = (m.here i x).p * (m.here i x).l := by
  rw [← axis_rel m i x, h.Q h.mem]; exact ⟨rfl, h.coeff h.mem⟩

lemma metric (h : m.On i x) (v w) :
    (m.g x).bil v w = -m.α i x v * m.β i x w - m.β i x v * m.α i x w +
      m.θ x v ⬝ᵥ m.θ x w := by
  rw [h.bil, pairing, form, h.state.1, h.state.2.1, h.state.2.2]
  cases i <;> entries (defs := [α, β, flip, dir, State.p])

lemma metric_right (h : m.On i x) (v a b) {dn} (hn : normal x ⬝ᵥ dn = 0) :
    (m.g x).bil v (m.frame i x a b dn) =
      -m.α i x v * b - m.β i x v * a + m.θ x v ⬝ᵥ dn := by
  rw [h.metric]; simp only [h.decode i a b hn]

lemma metric_frame (h : m.On i x) (a b c d) {u v}
    (hu : normal x ⬝ᵥ u = 0) (hv : normal x ⬝ᵥ v = 0) :
    (m.g x).bil (m.frame i x a b u) (m.frame i x c d v) =
      -a*d - b*c + u ⬝ᵥ v := by
  rw [h.metric_right _ _ _ hv]; simp only [h.decode i a b hu]

lemma causal (h : m.On i x) {v} (hv : v ≠ 0) (hc : (m.g x).bil v v ≤ 0) :
    0 ≤ m.α i x v * m.β i x v ∧ m.α i x v + m.β i x v ≠ 0 := by
  rw [h.metric, ← len_sq_dot] at hc
  constructor
  · price only [hc]
  · intro e; apply hv
    have u : m.α i x v = 0 ∧ m.β i x v = 0 ∧ len (m.θ x v) = 0 := by
      price +ideal only [hc, e]
    exact h.zero u.1 u.2.1 (len_eq_zero.mp u.2.2)

lemma lorentz (h : m.On i x) : IsLorentz (m.g x) := by
  refine ⟨h.symm, m.frame i x 1 1 0, ?_, ?_⟩
  · rw [h.metric_frame _ _ _ _ (by simp) (by simp)]; norm_num
  · intro v hv eqn
    rw [h.symm.bil, h.metric_right _ _ _ (by simp), dotProduct_zero] at eqn
    by_contra! hc
    price only [eqn, (h.causal hv hc).2]

lemma signsHere (h : m.On i x) : Signs (m.c i) (m.rel i x) (m.here i x) :=
  (h.sound h.mem).toSigns

lemma both (_h : m.On i x) (ho : m.On i.other x) :
    m.c i < m.rel i x := by
  have hx := ho.mem
  unfold rel top at hx; rw [axis_other, other_other, neg_lt_neg_iff] at hx
  exact hx

lemma revHere (h : m.On i x) (ho : m.On i.other x) :
    m.here i.other x = (m.here i x).rev := by
  unfold here rel; rw [axis_other]; exact h.rev ⟨h.both ho, h.mem⟩

lemma rev_frame (h : m.On i x) (ho : m.On i.other x) (v) :
    m.α i.other x v = (m.here i x).q * m.β i x v ∧
    m.β i.other x v = m.α i x v / (m.here i x).q := by
  simp only [α, β, h.revHere ho, State.rev, dir_other]
  entries (defs := [State.p]) [(h.signsHere.right.mpr (h.both ho)).ne']

end On

lemma Good.lorentz (h : m.Good) (hx : x ≠ 0) : IsLorentz (m.g x) := by
  by_cases hc : x.tail = 0
  · rw [m.g_center hx hc]; exact (temporal_mink _).lorentz
  · have a : m.At x := ⟨h, hc⟩
    exact a.on_pick.lorentz

lemma Good.met_lorentz (h : m.Good) (hx : x ≠ 0) : IsLorentz (m.met x) :=
  (h.lorentz hx).smul (factor_pos _)

/-- Desired sign of the frame variables. On (nonzero)
causal vectors we want this to agree with the future orientation, in
either cylinder or punctured coordinates. -/
def Ahead (m : Model) (i : Side) (x v : X 4) :=
  0 ≤ m.α i x v ∧ 0 ≤ m.β i x v ∧ 0 < m.α i x v + m.β i x v

lemma On.ahead (h : m.On i x) {v} (hv : m.Ahead i x v) {j} (hj : m.On j x) :
    m.Ahead j x v := by
  have : j = i ∨ j = i.other := by cases i <;> cases j <;> decide
  rcases this with rfl|rfl
  · exact hv
  unfold Ahead at *
  rw [(h.rev_frame hj v).1, (h.rev_frame hj v).2]
  price only [hv, h.signsHere.right.mpr (h.both hj)]

/-! ## Cylinder formulas

In cylinder coordinates the signed radial variable is `profile.y`, the
log-radius variable σ is `cyc`, and the outgoing variable is
`dir * t − lag(y)`. For verification of temporality, we push forward
nonzero causal vectors and use their frame coefficients α,β, which have
a common sign. Then cylinder time variation (scaled by r) is

    tilt * α + (1 + q * tilt) * β,

a positive combination. This also allows us to check that switching
cylinders preserves the orientation.
-/

open Cyl (rad tube cross ell SwitchTime)
open Passage

def profile (m : Model) : Profile where
  V y := -2 * m.Q y
  c := m.c
  Y := m.yAt
  F i r := m.lag i (m.yAt i r)

lemma dir_sign (i : Side) : -i.sign = dir i := by cases i <;> norm_num [Cyl.Side.sign, dir]

lemma Good.pot (h : m.Good) (hy : y < m.top i) :
    m.profile.pot i y = -2*(m.st i y).q := by
  unfold Profile.pot; rw [dir_sign]
  exact congrArg _ (h.Q hy)

lemma pair_bil (m : Model) (i x v w) :
    (toPair m.met i x).bil v w =
      exp (-2 * ell i x) * factor (pun i x) *
        (m.g (pun i x)).bil ((jac (pun i) x).mv v) ((jac (pun i) x).mv w) := by
  unfold toPair pullMetric met
  rw [Mat.smul_bil, Mat.pull_bil, Mat.smul_bil]
  simp [smul_eq_mul, mul_assoc]

lemma Good.pair_lorentz (h : m.Good) (i) (hx : x ∈ tube 1) :
    IsLorentz (toPair m.met i x) :=
  ((h.met_lorentz (pun_ne_zero i x)).pull (pun_det i (tube_subset_chart hx))).smul (exp_pos _)

def cyc (m : Model) (i : Side) (x : X 4) := dir i * x 0 - m.clock i (m.profile.y i x)

/-- A model cylinder point off the center. -/
structure RingPoint (m : Model) (i : Side) (x : X 4) : Prop extends m.Good where
  bound : rad x ∈ Ioo 0 1.1

namespace RingPoint

lemma radius_loc (h : m.RingPoint i x) : m.radius i (m.profile.y i x) = rad x :=
  h.radius_yAt _ (by price only [h.bound])

lemma local_chart (h : m.RingPoint i x) :
    m.profile.y i x < m.top i ∧ m.dial i (m.profile.y i x) = m.clock i (m.profile.y i x) :=
  h.near (by rw [h.radius_loc]; exact h.bound.2)

lemma tail (h : m.RingPoint i x) : x.tail ≠ 0 := len_pos.mp h.bound.1

lemma unit (h : m.RingPoint i x) : len (normal x) = 1 :=
  len_of_mem_shell (ang_mem h.tail)

lemma ev (h : m.RingPoint i x) : ∀ᶠ u in 𝓝 x, m.RingPoint i u :=
  (Cyl.continuous_rad.continuousAt.eventually (isOpen_Ioo.mem_nhds h.bound)).mono fun _ hu =>
    ⟨h.toGood, hu⟩

lemma chart (h : m.RingPoint i x) : x ∈ First.chart :=
  h.bound.2.trans (by norm_num)

lemma pun_event (h : m.RingPoint i x) :
    pun i x = m.event (m.cyc i x) (axis i (m.profile.y i x)) (normal x) := by
  have r : m.radius .inner (axis i (m.profile.y i x)) = Cyl.r i x := by
    cases i
    · rw [axis_inner, h.radius_loc, Cyl.r]
    · rw [axis_outer, radius_outer, h.radius_loc, Cyl.r]
  have d : punTau i x = m.cyc i x + m.dial .inner (axis i (m.profile.y i x)) := by
    cases i
    · rw [punTau, axis_inner, h.local_chart.2, cyc, dir]; ring
    · rw [punTau, axis_outer, dial_outer, h.local_chart.2, h.radius_loc, cyc, dir, Cyl.r]; ring
  rw [pun_polar_all, event, T, L, d, r, neg_add, exp_add]
  entries (defs := [normal, ang, rad])

lemma rel (h : m.RingPoint i x) : m.rel i (pun i x) = m.profile.y i x := by
  rw [Model.rel, h.pun_event, h.coord_event _ _ h.unit, axis_axis]

lemma σ (h : m.RingPoint i x) : m.σ (pun i x) = m.cyc i x := by
  rw [h.pun_event, h.σ_event _ _ h.unit]

lemma normal_pun (h : m.RingPoint i x) : normal (pun i x) = normal x := by
  rw [h.pun_event, h.normal_event _ _ h.unit]

lemma on (h : m.RingPoint i x) : m.On i (pun i x) := by
  constructor
  · rw [h.pun_event]; exact h.at_event _ _ h.unit
  · rw [h.rel]; exact h.local_chart.1

section

variable (v : X 4)

-- Punctured point and velocity

local macro "X₀" : term => `(pun i x)
local macro "W" : term => `(Mat.mv (jac (pun i) x) v)
local macro "q₀" : term => `(State.q (here m i X₀))

lemma move (i x v) : Moves (pun i) x v (pun i x) ((jac (pun i) x).mv v) := by
  rw [jac_mv]; exact Moves.of_diff (pun_cAt i 1 x).diff1

-- Differentiate `rel`, `σ`, etc. on the push-forward, to compute `quad`.

lemma loc (h : m.RingPoint i x) :
    Moves (m.profile.y i) x v (m.rel i X₀) (m.Y X₀ W / m.r X₀ * dir i) :=
  (Rules.moveAxis ((move i x v).trans (h.on.coords _).2.1)).congr
    (h.ev.mono fun _ hu => hu.rel.symm)

lemma out (h : m.RingPoint i x) :
    Moves (m.profile.outgoing i) x v (m.σ X₀ + m.height i (m.rel i X₀))
      (dir i * m.β i X₀ W / m.r X₀) := by
  have a := (move i x v).trans (h.on.coords _).1
  have b := (h.loc v).deriv (h.family.height (t := 0) h.on.mem).2
  refine ((a.add b).change rfl ?_).congr ?_
  · unfold β here; entries [dir_sq i]
  · filter_upwards [h.ev] with u hu
    rw [Profile.outgoing, dir_sign, hu.σ, cyc, clock]
    change _ - m.lag i (m.profile.y i u) = _
    ring

lemma time (h : m.RingPoint i x) :
    m.r X₀ * v 0 =
      tilt q₀ * m.α i X₀ W + (1 + q₀ * tilt q₀) * m.β i X₀ W := by
  have a := (h.loc v).deriv (h.family.lag (t := 0) h.on.mem).2
  have b := ((h.out v).add a).eq ((Moves.const x v (dir i)).mul ((Moves.id x v).apply 0))
    (Eventually.of_forall fun u => by
      dsimp only; rw [Profile.outgoing, dir_sign]
      exact sub_add_cancel ..)
  unfold α here
  entries (gb := 3) [b, dir_sq i, (m.r_pos X₀).ne']

lemma quad (h : m.RingPoint i x) :
    (m.g X₀).bil W W = m.r X₀ ^ 2 * m.profile.quad i x v := by
  have d := ((move i x v).trans (h.on.coords _).2.2).congr (g := normal)
    (h.ev.mono fun _ hu => hu.normal_pun.symm)
  rw [h.on.metric, Profile.quad, (h.loc v).velocity, (h.out v).velocity]
  change _ = _ * (len (fderiv ℝ normal x v) ^ 2 - _ - _)
  rw [d.velocity, len_sq_dot, ← h.rel, h.pot h.on.mem]
  unfold α here
  entries [dir_sq i, (m.r_pos X₀).ne']

variable {v}

lemma pos (h : m.RingPoint i x) (hv : m.Ahead i X₀ W) : 0 < v 0 := by
  unfold Ahead at hv
  price only [h.time v, tilt_pos q₀, tilt_spacelike q₀, m.r_pos X₀, hv]

lemma forward (h : m.RingPoint i x) (hv : v ≠ 0)
    (hc : Future (toPair m.met i x) dtCov v) : m.Ahead i X₀ W := by
  have nw : W ≠ 0 := fun e => hv (Mat.mv_injective (pun_det i h.chart) (by simpa))
  have cw := hc.1; rw [pair_bil] at cw
  have a := h.on.causal nw
    (nonpos_of_mul_nonpos_right cw (mul_pos (exp_pos _) (factor_pos _)))
  have b : 0 ≤ v 0 := by simpa [dtCov] using hc.2
  unfold Ahead
  price only [h.time v, tilt_pos q₀, tilt_spacelike q₀, m.r_pos X₀, a, b]

end

lemma metric (h : m.RingPoint i x) :
    ∃ l > 0, ∀ v, (toPair m.met i x).bil v v = l * m.profile.quad i x v := by
  refine ⟨exp (-2 * ell i x) * factor (pun i x) * m.r (pun i x) ^ 2,
    mul_pos (mul_pos (exp_pos _) (factor_pos _)) (pow_pos (m.r_pos _) _), fun v => ?_⟩
  rw [pair_bil, h.quad, ← mul_assoc]

lemma temporal (h : m.RingPoint i x) (hx : x ∈ tube 1) :
    Temporal (toPair m.met i x) := by
  refine (h.pair_lorentz i hx).oriented_of_pos fun v hv he => ?_
  by_contra! hc
  exact (h.pos (h.forward hv ⟨hc, he.ge⟩)).ne' (by simpa [dtCov] using he)

/-- In a band wider than the unit-tube overlap, the other cylinder
time is also good: its derivative is also a positive combination,
in the other frame. -/
lemma switch (h : m.RingPoint i x) (hx : x ∈ tube 1) (hr : 0.4 < rad x) :
    SwitchTime (toPair m.met i) i x := by
  have b : m.RingPoint i.other (cross i x) := by
    refine ⟨h.toGood, ?_⟩
    rw [Cyl.rad_cross (by price only [h.bound])]
    price only [hr, h.bound]
  refine (h.temporal hx).isTime_iff.mpr fun v hc hv => ?_
  have c : Moves (cross i) x v (cross i x) ((jac (cross i) x).mv v) := by
    rw [jac_mv]; exact Moves.of_diff (Cyl.cross_cAt h.bound.1).diff1
  have e := (c.trans (move i.other _ _)).eq (move i x v)
    (h.ev.mono fun _ hu => pun_cross i hu.chart hu.bound.1)
  have k := b.on
  refine b.pos (v := (jac (cross i) x).mv v) ?_
  rw [e]
  rw [pun_cross i h.chart h.bound.1] at k ⊢
  exact h.on.ahead (h.forward hv hc) k

end RingPoint

/-! ### Centers and cylinder properties -/

def tubeSize (m : Model) (i : Side) :=
  min 0.6 (m.radius i (m.base i - 1))

lemma pun_center (i) (hx : rad x < 0.6) :
    pun i x = exp (i.sign * x 0) • X.cons i.sign x.tail := by
  cases i
  · simpa [Cyl.Side.sign] using pun_inner hx.le
  · simpa [Cyl.Side.sign] using pun_outer hx.le

lemma pun_center_jac (i) (hx : rad x < 0.6) (v) :
    (jac (pun i) x).mv v =
      exp (i.sign * x 0) • X.cons (v 0) (v.tail + (i.sign * v 0) • x.tail) := by
  have u := variation (fun x : X 4 => exp (i.sign * x 0) • X.cons i.sign x.tail) x v
  have e : pun i =ᶠ[𝓝 x] fun x => exp (i.sign * x 0) • X.cons i.sign x.tail :=
    (Cyl.continuous_rad.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy => pun_center i hy
  rw [jac_mv, (u.congr e).velocity]
  have a : i.sign ^ 2 = 1 := by cases i <;> norm_num [Cyl.Side.sign]
  entries [a]

namespace Good

lemma ring (h : m.Good) (hx : rad x < 1.1) (hp : (pun i x).tail ≠ 0) :
    m.RingPoint i x := by
  refine ⟨h, len_pos.mpr fun e => hp ?_, hx⟩
  simp [pun_polar_all, X.tail_smul, e]

lemma size_pos (h : m.Good) (i) : 0 < m.tubeSize i :=
  lt_min (by norm_num) (h.radius_range ..).1

lemma yAt_small (h : m.Good) {r} (hr : r ∈ Ioo 0 (m.tubeSize i)) :
    m.yAt i r < m.base i - 1 ∧ m.yAt i r = -1 - 1/r := by
  have v := h.radius_yAt i (r := r) (by unfold tubeSize at hr; price)
  have u := (h.radius_strict i).lt_iff_lt.mp (v.trans_lt (hr.2.trans_le (min_le_right _ _)))
  refine ⟨u, ?_⟩
  rw [h.radius_base u.le] at v
  price +ideal only [v, u, h.base i, hr.1]

lemma flat_cyl (h : m.Good) (hx : rad x < m.tubeSize i) : m.g (pun i x) = mink 3 := by
  refine h.g_flat (i := i) ⟨pun_ne_zero i x, fun hp => ?_⟩
  have a := h.ring (by unfold tubeSize at hx; price only [hx]) hp
  rw [a.rel]; exact (h.yAt_small ⟨a.bound.1, hx⟩).1

lemma center_cyl (h : m.Good) (hx : rad x < m.tubeSize i) :
    ∃ l > 0, ∀ v, (toPair m.met i x).bil v v = l * Profile.flat i x v := by
  refine ⟨exp (-2 * ell i x) * factor (pun i x) * exp (i.sign * x 0) ^ 2,
    mul_pos (mul_pos (exp_pos _) (factor_pos _)) (pow_pos (exp_pos _) _), ?_⟩
  intro v
  rw [pair_bil, h.flat_cyl hx, pun_center_jac _ (lt_min_iff.mp hx).1,
    mink_bil, Profile.flat, len_sq_dot]
  entries

lemma temporal_cyl (h : m.Good) (i) (hx : x ∈ tube 1) :
    Temporal (toPair m.met i x) := by
  by_cases hc : x.tail = 0
  · have hr : rad x < m.tubeSize i := by simpa [rad, hc] using h.size_pos i
    obtain ⟨l, hl, H⟩ := h.center_cyl hr
    refine (h.pair_lorentz i hx).oriented_of_pos fun v hv he => ?_
    have zero : v 0 = 0 := by simpa [dtCov] using he
    have tv : X.tail v ≠ 0 := fun h => Model.center hv h zero
    rw [H, Profile.flat, zero, mul_zero, zero_smul, add_zero]
    price only [hl, len_pos.mpr tv]
  · have a : m.RingPoint i x :=
      ⟨h, len_pos.mpr hc, (show rad x ≤ 1 from hx).trans_lt (by norm_num)⟩
    exact a.temporal hx

end Good

lemma Family.cyl (h : Family n f) (t) {k : ℕ} (hk : k < n) :
    Cyl.Good k (toPair (f t).met) :=
  good_of_temporal
    (fun _ hx => (h.met hk t hx).contDiffAt)
    (fun _ hx => ((h.good t).met_lorentz hx).symm)
    (fun i _ hx => (h.good t).temporal_cyl i hx)
    (fun x hx hr => by
      change rad x ≤ 1 at hx
      have a : (f t).RingPoint .inner x :=
        ⟨h.good t, by price only [hr, hx]⟩
      exact a.switch hx (by price only [hr]))

lemma Family.temporal (h : Family n f) (t) {k : ℕ} (hk : k < n) (hx : x ≠ 0) :
    TemporalAt k (f t).met x :=
  temporal_of_good (h.cyl t hk) hx

lemma Good.temporal_met (h : m.Good) (hx : x ≠ 0) : Temporal (m.met x) :=
  (h.family.temporal 0 (k := 5) (by decide) hx).eventually_temporal.self_of_nhds

lemma Good.temporal (h : m.Good) (hx : x ≠ 0) : Temporal (m.g x) := by
  have a := (h.temporal_met hx).smul (inv_pos.mpr (factor_pos x))
  rwa [met, inv_smul_smul₀ (factor_pos x).ne'] at a

/-! ### Profile interface -/

lemma Family.V (h : Family n f) (t y) :
    Joint n (fun t => (f t).profile.V) t y :=
  joint_const.mul (h.Q t y)

lemma Family.path (h : Family n f) : ProfilePath (fun t => (f t).profile) where
  c := h.c
  val := continuous_iff_continuousAt.mpr fun x => (h.V x.1 x.2).continuousAt
  der := continuous_iff_continuousAt.mpr fun x =>
    (JointEst.deriv (k := 0) ((h.V x.1 x.2).of_le (by have := h.room; enat_omega))).continuousAt

namespace Good

lemma dpot (h : m.Good) (hy : y < m.top i) :
    deriv (m.profile.pot i) y = -2 * -(m.st i y).k := by
  unfold Profile.pot
  rw [dir_sign]
  exact ((h.dq_side hy).const_mul (-2)).deriv

lemma rate_profile (h : m.Good) (i) : m.profile.rate i = m.rate i := by
  change -deriv (m.profile.pot i) (m.c i) / 2 = _
  rw [h.dpot (h.gap i)]; unfold rate; price

lemma fit (h : m.Good) : SphericalFit m.profile (toPair m.met) where
  reg y := space 2 (h.family.V 0 y) (by decide)
  horizon i := by
    change m.profile.pot i (m.c i) = _
    rw [h.pot (h.gap i), h.horizon, mul_zero]
  span := h.span
  neg y hy := by
    have ht : y < m.top .inner := hy.2
    change -2 * m.Q y < 0
    rw [← axis_inner y, h.Q ht]
    exact mul_neg_of_neg_of_pos (by norm_num) ((h.sound ht).right.mpr hy.1)
  dec i y hy := by
    have ht := hy.trans_lt (h.gap i)
    rw [h.dpot ht]
    price only [(h.sound ht).slope hy]
  curv _ hy := h.curvature (hy.2.trans_lt h.span)
  away := (show -1 < m.c .inner by price only [h.first]).ne'
  regY i r hr :=
    have a : r ∈ Ioo 0 1.5 := by price
    ⟨h.yAt i a, h.yAt_rising i a⟩
  regF i r hr := by
    have a : r ∈ Ioo 0 1.5 := by price
    have ht := (h.near ((h.radius_yAt i a).trans_lt (by price))).1
    obtain ⟨j, d⟩ := h.family.lag (t := 0) ht
    exact ⟨(space 3 j (by decide)).comp r (h.yAt i a),
      (rising d (tilt_pos _)).comp (h.yAt_rising i a)⟩
  pos i := by
    rw [← h.radius_h i]
    exact h.yAt_radius ..
  over r _ := by simp [profile, Model.yAt]
  metric i x hx :=
    (show m.RingPoint i x from ⟨h, by price only [hx]⟩).metric
  center i :=
    ⟨-1, fun _ => rfl, _, h.size_pos i, fun _ hr => (h.yAt_small hr).2,
      fun _ hx => h.center_cyl hx⟩

end Good

/-! ## Future orientation and shape

Using cylinder goodness, in either cylinder, punctured time is
strictly increasing on nonzero future causal vectors. Moreover the
sign interpretation `Ahead` on causal vectors works independently
of the chosen frame; in particular both null frame vectors have positive
punctured time component.
-/

lemma On.time_pos (h : m.On i x) {v} (hv : m.Ahead i x v) (hc : (m.g x).bil v v ≤ 0) :
    0 < v 0 := by
  obtain ⟨j, x, hx, rfl⟩ := pun_cover h.ne
  have a := h.ring ((Cyl.tube_mem.mp hx).trans_lt (by norm_num)) h.tail
  obtain ⟨w, rfl⟩ := Mat.mv_surjective (pun_det j a.chart) v
  have b := a.pos (h.ahead hv a.on)
  have p := pun_isTime (h.family.cyl 0 (k := 5) (by decide)) j hx
  refine (a.temporal hx).isTime_iff.mp p w ⟨?_, by simpa [dtCov] using b.le⟩ ?_
  · rw [pair_bil]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos (exp_pos _) (factor_pos _)).le hc
  · rintro rfl; simp at b

lemma On.times (h : m.On i x) :
    0 < m.tn i (m.rel i x) ∧ 0 < m.tk i (m.rel i x) := by
  have p (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b) :
      0 < a * m.tn i (m.rel i x) + b * m.tk i (m.rel i x) := by
    have d : normal x ⬝ᵥ 0 = 0 := by simp
    rw [← m.frame_time i x a b 0]
    apply h.time_pos
    · simp only [Ahead, h.decode i a b d]
      exact ⟨ha, hb, hp⟩
    · rw [h.metric_frame _ _ _ _ d d, dotProduct_zero]; price
  exact ⟨by simpa using p 1 0 (by norm_num) le_rfl (by norm_num),
    by simpa using p 0 1 le_rfl (by norm_num) (by norm_num)⟩

lemma Good.times (h : m.Good) (hy : y < m.top i) : 0 < m.tn i y ∧ 0 < m.tk i y := by
  let w : X 3 := Pi.single 0 1
  have hw : len w = 1 := by simp [w, len_single]
  have e : m.rel i (m.event 0 (axis i y) w) = y := by
    rw [rel, h.coord_event _ _ hw, axis_axis]
  have a : m.On i (m.event 0 (axis i y) w) := ⟨h.at_event _ _ hw, by rwa [e]⟩
  rw [← e]; exact a.times

lemma Good.polar_times (h : m.Good) (y) : 0 < m.polar.outTime y ∧ 0 < m.polar.inTime y := by
  obtain ⟨i, x, hx, rfl⟩ := h.cover y
  dsimp only [Polar.outTime, Polar.inTime, Polar.b, polar]
  rw [(h.coeff hx).2, (h.coeff hx).1]
  have hp := (h.sound hx).p
  have hl := (h.sound hx).l
  obtain ⟨hn, hk⟩ := h.times hx
  cases i
  · refine ⟨(mul_pos hp hn).trans_eq ?_, (div_pos hk hp).trans_eq ?_⟩
    · entries (defs := [tn, dir, flip])
    · rw [← div_div]; entries (defs := [tk, dir, flip, State.p]) [hp.ne', hl.ne']
  · refine ⟨(mul_pos hl hk).trans_eq ?_, (div_pos hn hl).trans_eq ?_⟩
    · entries (defs := [tk, dir, flip, State.p])
    · entries (defs := [tn, dir, flip]) [hp.ne', hl.ne']

@[elab_without_expected_type]
private lemma regShape {g : ℝ → ℝ → ℝ} {k : ℕ} (hk : k ≤ n)
    (h : ∀ y, Joint n g t y) : ContDiff ℝ k (g t) :=
  contDiff_iff_contDiffAt.mpr fun y => space k (h y) (by exact_mod_cast hk)

lemma Family.shape (h : Family n f) (t) {k : ℕ} (hk : k ≤ n) :
    (f t).polar.Shape k where
  reg_q := regShape hk (h.Q t)
  reg_p := regShape hk fun y => (h.coeff t y).1
  reg_a := regShape hk fun y => (h.coeff t y).2
  reg_b := regShape hk (h.B t)
  reg_T := regShape hk (h.T t)
  reg_R := regShape hk (h.L t)
  pb _ := rfl
  ab := (h.good t).ab
  a_pos := (h.good t).A_pos
  p_pos := ((h.good t).signs _).1.1
  p_zero := ((h.good t).signs _).1.2
  b_pos := ((h.good t).signs _).2.1
  b_zero := ((h.good t).signs _).2.2
  deriv_q_pos := (h.good t).deriv_Q_left
  c_lt := (h.good t).launch.1.1
  lt_d := (h.good t).launch.1.2
  T_zero := (h.good t).launch.2
  R_pos := (h.good t).L_pos
  delta_pos := (h.good t).delta_pos
  outTime_pos y := ((h.good t).polar_times y).1
  inTime_pos y := ((h.good t).polar_times y).2
  flat := by
    filter_upwards [eventually_lt_atBot ((f t).base .inner - 1)] with y hy
    obtain ⟨a, b, _, _, c, d, e⟩ := (h.good t).flat_coeff (i := .inner) (y := y) (by simpa)
    dsimp only [polar]; rw [c, d, e, a, b]; entries (defs := [dir])
  far := by
    filter_upwards [eventually_gt_atTop (1-(f t).base .outer)] with y hy
    obtain ⟨a, b, _⟩ := (h.good t).flat_coeff (i := .outer) (y := y)
      (by rw [axis_outer]; price only [hy])
    exact ⟨a, b⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Radial.Model
