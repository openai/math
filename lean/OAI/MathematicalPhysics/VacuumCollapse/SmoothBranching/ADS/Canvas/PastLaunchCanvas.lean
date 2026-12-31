module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A compactification convention for the launch

For joining charts through a large range of scales (especially ADS exit comparison
and SB ADc2), we use a single Cartesian chart. Scaling it by a constant puts it into
core units, AdS units, etc. Here we record how to interpret matrices in that chart.

`g : V 4 → Mat 4 4` is always the **compact** metric representative. Its coordinates
are thought of as a clock and a signed spatial displacement from center. They agree
with geodesic polar spatial coordinates for the empty background compactification.
The clock increases into the future (so use time reflection when needed). The
boundary is at radius `π / 2` in AdS units, marked by time (in AdS units) and
angle. Parameter `a > 0` converts distances in coordinates to distances in AdS units.
`phys a g` inside is the physical metric representative in coordinate-length units
and its Einstein constant is `-3*a²`. By contrast the `Wall` structure uses AdS units
for physical lengths even in a chart with `a ≠ 1`.

* `Valid a k g p`: Pointwise chart tests for an actual solution with temporal
  clock; includes Dirichlet data if at the boundary, and Einstein if in the
  interior. `Basic` and `Solution` omit boundary data. On a relatively open set
  of valid points one gets a good wall.
* `FG` is an optional further gauge for the boundary collar.
* `rev`, `dilate`, `shift`: Elementary operations to reorient the clock, change
  scale, and re-center time.
* `Canvas.API` (contract): valid-point operations, passage to wall conditions,
  behavior under elementary operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise Topology

/-- The closed tube in coordinate units. -/
def ball (a : ℝ) : Set (V 4) := {p | a * rad (sp p) ≤ π / 2}

/-- Relative openness, including the subset condition. -/
abbrev Open (a : ℝ) (U : Set (V 4)) : Prop := RelOpen U (ball a)

/-- Parametrization of the boundary. -/
def edge (a : ℝ) (q : cyl) : V 4 := tx (q.1 / a) ((π / 2 / a) • q.2.1)

def mark (a : ℝ) : V 4 → cyl := Function.invFun (edge a)

/-- Conformal factor. -/
def factor (a : ℝ) (p : V 4) : ℝ := Real.cos (a * rad (sp p))

/-- Pass from compact to physical (coordinate units); used in the interior. -/
def phys (a : ℝ) (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  (factor a p ^ 2)⁻¹ • g p

/-- Pass from physical (coordinate units) to compact; used in the interior. -/
def coat (a : ℝ) (γ : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  factor a p ^ 2 • γ p

def wall (a : ℝ) (g : V 4 → Mat 4 4) : Wall (flat 4) where
  h := Lor.ofSlice g
  Ω p := factor a p / a
  mark := mark a

/-- Regular compact metric with temporal clock (no equation or boundary condition). -/
structure Basic (a : ℝ) (k : ℕ∞ω) (g : V 4 → Mat 4 4) (p : V 4) : Prop where
  pos : 0 < a
  low : 2 ≤ k
  high : k ≤ ∞
  mem : a * rad (sp p) ≤ π / 2
  near_cd : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k g q
  near_sliced : ∀ᶠ q in 𝓝 p, Sliced (g q)

/-- Basic, and Einstein away from the boundary. -/
structure Solution (a : ℝ) (k : ℕ∞ω) (g : V 4 → Mat 4 4) (p : V 4) : Prop
    extends Basic a k g p where
  ricci : a * rad (sp p) < π / 2 →
    Coord.ricci (phys a g) p = (-3 * a ^ 2) • phys a g p

/-- The metric induced by `G` on boundary tangents is `c` times the unit cylinder
metric (in coordinate units). The point-on-boundary hypothesis is implicit. -/
def Induces (p : V 4) (G : Mat 4 4) (c : ℝ) : Prop :=
  ∀ v w : V 4, sp p ⬝ᵥ sp v = 0 → sp p ⬝ᵥ sp w = 0 →
    bil G v w = c * (-(v 0 * w 0) + (2 / π)^2 * (sp v ⬝ᵥ sp w))

def Boundary (a : ℝ) (g : V 4 → Mat 4 4) (p : V 4) : Prop :=
  a * rad (sp p) = π / 2 → ∃ c, 0 < c ∧ Induces p (g p) c

/-- Pointwise tests for a solution up to the marked boundary. -/
structure Valid (a : ℝ) (k : ℕ∞ω) (g : V 4 → Mat 4 4) (p : V 4) : Prop
    extends Solution a k g p where
  boundary : Boundary a g p

/-- Preferred radial gauge at `p`, with normalization if at the boundary;
usually imposed on a collar. The radial equation is for compact metric. -/
structure FG (a : ℝ) (g : V 4 → Mat 4 4) (p : V 4) : Prop where
  radial : g p *ᵥ tx 0 (sp p) = tx 0 (sp p)
  normalized : a * rad (sp p) = π / 2 → Induces p (g p) 1

/-! ### Elementary operations -/

def timeFlip (p : V 4) : V 4 := eta 4 *ᵥ p

/-- Pull back by clock reflection (and reorient). -/
def rev (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  pull (g (timeFlip p)) (eta 4)

/-- Convert to new coordinates, measuring a unit as `b` old units. -/
def dilate (b : ℝ) (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  g (b • p)

/-- Center the new time at old time `b`. This also changes the wall marking. -/
def shift (b : ℝ) (g : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  g (p + tx b 0)

/-! ### Basic facts -/

section
variable {a b : ℝ} {k k' : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}

theorem Basic.cd (h : Basic a k g p) : ContDiffAt ℝ k g p := h.near_cd.self_of_nhds
theorem Basic.sliced (h : Basic a k g p) : Sliced (g p) := h.near_sliced.self_of_nhds

theorem Basic.of_le (h : Basic a k g p) (h₂ : 2 ≤ k') (hle : k' ≤ k) :
    Basic a k' g p where
  pos := h.pos
  low := h₂
  high := hle.trans h.high
  mem := h.mem
  near_cd := h.near_cd.mono fun _ hq => hq.of_le hle
  near_sliced := h.near_sliced

theorem Solution.of_le (h : Solution a k g p) (h₂ : 2 ≤ k') (hle : k' ≤ k) :
    Solution a k' g p :=
  ⟨h.toBasic.of_le h₂ hle, h.ricci⟩

theorem Valid.of_le (h : Valid a k g p) (h₂ : 2 ≤ k') (hle : k' ≤ k) :
    Valid a k' g p :=
  ⟨h.toSolution.of_le h₂ hle, h.boundary⟩

theorem Solution.valid (h : Solution a k g p) (hp : a * rad (sp p) < π / 2) :
    Valid a k g p :=
  ⟨h, fun hq => (hp.ne hq).elim⟩

theorem FG.boundary (h : FG a g p) : Boundary a g p :=
  fun hp => ⟨1, one_pos, h.normalized hp⟩

@[simp] theorem timeFlip_coord (p : V 4) : timeFlip p 0 = -p 0 := by
  simp [timeFlip, eta, Matrix.mulVec_diagonal]

@[simp] theorem sp_timeFlip (p : V 4) : sp (timeFlip p) = sp p := by
  funext i
  simp [sp_apply, timeFlip, eta, Matrix.mulVec_diagonal]

@[simp] theorem timeFlip_timeFlip (p : V 4) : timeFlip (timeFlip p) = p := by
  rw [← tx_sp (timeFlip _), timeFlip_coord, sp_timeFlip, timeFlip_coord, sp_timeFlip, neg_neg,
    tx_sp]

theorem timeFlip_smul (a : ℝ) (p : V 4) : timeFlip (a • p) = a • timeFlip p :=
  Matrix.mulVec_smul ..

@[simp] theorem timeFlip_zero : timeFlip 0 = 0 := Matrix.mulVec_zero _

theorem timeFlip_tx (t : ℝ) (x : V 3) : timeFlip (tx t x) = tx (-t) x := by
  rw [← tx_sp (timeFlip _), timeFlip_coord, sp_timeFlip, tx_zero, sp_tx]

theorem dilate_rev (b : ℝ) (g : V 4 → Mat 4 4) :
    dilate b (rev g) = rev (dilate b g) := by
  funext q
  simp only [dilate, rev, timeFlip_smul]

theorem dilate_dilate (a b : ℝ) (g : V 4 → Mat 4 4) :
    dilate b (dilate a g) = dilate (a * b) g := by
  funext q
  simp only [dilate, smul_smul]

@[simp] theorem dilate_one (g : V 4 → Mat 4 4) : dilate 1 g = g := by
  funext q
  simp only [dilate, one_smul]

theorem factor_pos (ha : 0 < a) (hp : a * rad (sp p) < π / 2) : 0 < factor a p :=
  Real.cos_pos_of_mem_Ioo ⟨by
    linarith only [Real.pi_pos, mul_nonneg ha.le (rad_nonneg (sp p))], hp⟩

theorem factor_eq_zero (hp : a * rad (sp p) = π / 2) : factor a p = 0 := by
  rw [factor, hp, Real.cos_pi_div_two]

theorem phys_coat (ha : 0 < a) (hp : a * rad (sp p) < π / 2) :
    phys a (coat a g) p = g p :=
  inv_smul_smul₀ (pow_ne_zero 2 (factor_pos ha hp).ne') _

theorem coat_phys (ha : 0 < a) (hp : a * rad (sp p) < π / 2) :
    coat a (phys a g) p = g p :=
  smul_inv_smul₀ (pow_ne_zero 2 (factor_pos ha hp).ne') _

theorem phys_rev (a : ℝ) (g : V 4 → Mat 4 4) : phys a (rev g) = rev (phys a g) := by
  funext q
  simp only [phys, rev, pull, factor, sp_timeFlip, Matrix.mul_smul, Matrix.smul_mul]

theorem factor_smul (a : ℝ) (hb : 0 < b) (p : V 4) :
    factor a (b • p) = factor (a * b) p := by
  simp only [factor, sp_smul, rad_smul, abs_of_pos hb, mul_assoc]

theorem phys_dilate (a : ℝ) (hb : 0 < b) (g : V 4 → Mat 4 4) :
    phys (a * b) (dilate b g) = dilate b (phys a g) := by
  funext q
  simp only [phys, dilate, factor_smul _ hb]

theorem phys_shift (a b : ℝ) (g : V 4 → Mat 4 4) :
    phys a (shift b g) = shift b (phys a g) := by
  funext q
  simp only [phys, shift, factor, sp_add, sp_tx, add_zero]

@[simp] theorem rev_rev (g : V 4 → Mat 4 4) : rev (rev g) = g := by
  have he : eta 4 * eta 4 = 1 := by
    refine Matrix.ext_of_mulVec_single ?_
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    exact timeFlip_timeFlip _
  funext q
  rw [rev, rev, timeFlip_timeFlip, pull, pull]
  rw [← mul_assoc, ← mul_assoc, ← Matrix.transpose_mul, he, Matrix.transpose_one,
    one_mul, mul_assoc, he, mul_one]

end

/-! ### Contract -/

class API : Prop where
  -- regularity
  smooth_factor : ContDiff ℝ ∞ (fun x : ℝ × V 4 => factor x.1 x.2)
  smooth_timeFlip : ContDiff ℝ ∞ timeFlip
  jacmat_timeFlip (p : V 4) : jacmat timeFlip p = eta 4

  -- compactification in the interior
  phys_regular {a : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}
    (h : Basic a k g p) (hp : a * rad (sp p) < π / 2) :
    ContDiffAt ℝ k (phys a g) p ∧ Sliced (phys a g p)
  valid_coat {a : ℝ} {k : ℕ∞ω} {γ : V 4 → Mat 4 4} {p : V 4}
    (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞)
    (hp : a * rad (sp p) < π / 2)
    (hr : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k γ q)
    (hs : ∀ᶠ q in 𝓝 p, Sliced (γ q))
    (he : Coord.ricci γ p = (-3 * a ^ 2) • γ p) :
    Valid a k (coat a γ) p
  einstein {a : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {U : Set (V 4)}
    (ho : IsOpen U) (h : ∀ p ∈ U, Solution a k g p) :
    (Lor.ofSlice (phys a g)).Einstein (-3 * a ^ 2) k U

  -- boundary calculations and wall
  mark_edge {a : ℝ} (ha : 0 < a) (q : cyl) : mark a (edge a q) = q
  edge_mark {a : ℝ} {p : V 4} (ha : 0 < a) (hp : a * rad (sp p) = π / 2) :
    edge a (mark a p) = p
  edge_radius {a : ℝ} (ha : 0 < a) (q : cyl) : a * rad (sp (edge a q)) = π / 2
  edge_metric {a : ℝ} (ha : 0 < a) (g : V 4 → Mat 4 4) (q : cyl) (c : ℝ) :
    Induces (edge a q) (g (edge a q)) c ↔
      cyl.pullback (flat 4) (edge a) g q = (c / a ^ 2) • cylMetric q
  interior_eq {a : ℝ} {U : Set (V 4)} (ha : 0 < a) (ho : Open a U) :
    interior U = {p ∈ U | a * rad (sp p) < π / 2}
  wall_face {a : ℝ} (g : V 4 → Mat 4 4) {U : Set (V 4)}
    (ha : 0 < a) (hs : U ⊆ ball a) :
    (wall a g).face U = {p ∈ U | a * rad (sp p) = π / 2}
  wall_open {a : ℝ} (g : V 4 → Mat 4 4) {U : Set (V 4)}
    (ha : 0 < a) (ho : Open a U) :
    (wall a g).Open U
  wall_phys {a : ℝ} (g : V 4 → Mat 4 4) {p : V 4}
    (ha : 0 < a) (hp : a * rad (sp p) < π / 2) :
    (wall a g).g.cone p = Cone.ofSlice (a ^ 2 • phys a g p)
  wall_dirichlet {a : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {U : Set (V 4)}
    (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞) (ho : Open a U)
    (h : ∀ p ∈ U, Basic a k g p) (hb : ∀ p ∈ U, Boundary a g p) :
    (wall a g).Dirichlet k U
  wall_good {a : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {U : Set (V 4)}
    (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞) (ho : Open a U)
    (h : ∀ p ∈ U, Valid a k g p) :
    (wall a g).Good k U

  -- elementary changes

  solution_congr {a : ℝ} {k : ℕ∞ω} {g g' : V 4 → Mat 4 4} {p : V 4}
    (h : Solution a k g p) (he : g =ᶠ[𝓝 p] g') : Solution a k g' p
  solution_rev {a : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}
    (h : Solution a k g (timeFlip p)) : Solution a k (rev g) p
  solution_dilate {a b : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}
    (hb : 0 < b) (h : Solution a k g (b • p)) : Solution (a * b) k (dilate b g) p
  solution_shift {a b : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}
    (h : Solution a k g (p + tx b 0)) : Solution a k (shift b g) p
  valid_congr {a : ℝ} {k : ℕ∞ω} {g g' : V 4 → Mat 4 4} {p : V 4}
    (h : Valid a k g p) (he : g =ᶠ[𝓝 p] g') : Valid a k g' p
  valid_rev {a : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}
    (h : Valid a k g (timeFlip p)) : Valid a k (rev g) p
  valid_dilate {a b : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}
    (hb : 0 < b) (h : Valid a k g (b • p)) : Valid (a * b) k (dilate b g) p
  valid_shift {a b : ℝ} {k : ℕ∞ω} {g : V 4 → Mat 4 4} {p : V 4}
    (h : Valid a k g (p + tx b 0)) : Valid a k (shift b g) p
  fg_rev {a : ℝ} {g : V 4 → Mat 4 4} {p : V 4}
    (h : FG a g (timeFlip p)) : FG a (rev g) p
  fg_dilate {a b : ℝ} {g : V 4 → Mat 4 4} {p : V 4}
    (hb : 0 < b) (h : FG a g (b • p)) : FG (a * b) (dilate b g) p
  fg_shift {a b : ℝ} {g : V 4 → Mat 4 4} {p : V 4}
    (h : FG a g (p + tx b 0)) : FG a (shift b g) p

  -- wall embeddings, with adjusted markings
  emb_rev {a : ℝ} (k : ℕ∞ω) (g : V 4 → Mat 4 4) {U V' : Set (V 4)}
    (ha : 0 < a) (hs : U ⊆ ball a) (hm : MapsTo timeFlip U V') :
    (wall a (rev g)).Emb (N := flat 4)
      ⟨(wall a g).h.reverse, (wall a g).Ω, fun p => (-(mark a p).1, (mark a p).2)⟩
      k U V' timeFlip
  emb_dilate {a b : ℝ} (k : ℕ∞ω) (g : V 4 → Mat 4 4) {U V' : Set (V 4)}
    (ha : 0 < a) (hb : 0 < b) (hs : U ⊆ ball (a * b)) (hm : MapsTo (b • ·) U V') :
    (wall (a * b) (dilate b g)).Emb (wall a g) k U V' (b • ·)
  emb_shift {a b : ℝ} (k : ℕ∞ω) (g : V 4 → Mat 4 4) {U V' : Set (V 4)}
    (ha : 0 < a) (hs : U ⊆ ball a) (hm : MapsTo (· + tx b 0) U V') :
    (wall a (shift b g)).Emb
      { wall a g with mark := fun p => ((mark a p).1 - a * b, (mark a p).2) }
      k U V' (· + tx b 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas
