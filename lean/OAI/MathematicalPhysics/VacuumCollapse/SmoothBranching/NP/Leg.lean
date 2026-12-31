module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.QuietCenter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# The common past leg

Interface for geometry shared between past stability and incoming news. A smooth
quiet center gives an unbent leg (`LegAPI`). Compare the manuscript Iq1: undo the
bend of Ak on the quiet solution to get a regular leg with static end. We continue
to use the double-null static chart instead of a cylinder-at-spatial-infinity
presentation. Thus our leg uses just one coordinate system; it is compact modulo
the exact static end, without an i⁰ point in the chart.

* `K` includes null infinity up to the regular vertex, and the initial slice (bottom).
* The first coordinate is temporal, increasing **towards the past**; bottom
  is its graph with value `b` (typically nonpositive). The induced data in these
  coordinates are a spatial reparametrization of the center data with time sign
  reversed.
* Fields and vacuum equation have open margins.
* `Polar` is useful for constructing charts on the leg. For `N = grad Ω`, the vertex
  is a sink whose basin includes null infinity. In particular there are polar fields
  on a neighborhood of that face; transport along `N` is essentially radial transport
  there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- The leg (`Good` below). -/
structure Leg where
  d : Data
  K : Set (V 4)
  g : V 4 → Mat 4 4
  Ω : V 4 → ℝ
  s : V 4 → ℝ
  b : V 3 → ℝ
  v : V 4
  σ : V 3 → V 3
  m : ℝ
  R : ℝ
  r : ℝ

namespace Leg
variable (l : Leg)

def physical (p : V 4) : Mat 4 4 := ((l.Ω p)⁻¹ ^ 2) • l.g p

def face : Set (V 4) := l.K ∩ {p | l.Ω p = 0}

def depth (p : V 4) : ℝ := p 0 - l.b (sp p)

def base (x : V 3) : V 4 := tx (l.b x) x

def shift (p : V 4) : V 4 := tx (p 0 + l.b (sp p)) (sp p)

def N : V 4 → V 4 := Coord.gradUp l.g l.Ω

/-- The map back to static coordinates. -/
def bend : V 4 → V 4 := Static.bend l.m l.R

/-- Pointwise conditions; we require them on neighborhoods. -/
structure Equations (n : ℕ∞ω) (p : V 4) : Prop where
  metric : Coord.IsMetricAt n l.g p
  sliced : Sliced (l.g p)
  cdΩ : ContDiffAt ℝ n l.Ω p
  dense : p ∈ closure {q | l.Ω q ≠ 0}
  ricci : l.Ω p ≠ 0 → Coord.ricci l.physical p = 0
  cdN : ContDiffAt ℝ n l.N p
  cds : ContDiffAt ℝ n l.s p
  norm : fderiv ℝ l.Ω p (l.N p) = 2 * l.s p * l.Ω p
  hess : Coord.hessian l.g l.Ω p =
    l.s p • l.g p - l.Ω p • Coord.schouten l.g p
  ds (w : V 4) : fderiv ℝ l.s p w = -bil (Coord.schouten l.g p) w (l.N p)

/-- Global reference geometry. -/
structure Good (n : ℕ∞ω) : Prop where
  equations (p) : p ∈ l.K → ∀ᶠ q in 𝓝 p, l.Equations n q
  closed : IsClosed l.K
  bounded : ∃ c : ℝ, ∀ p ∈ l.K, |p 0| ≤ c
  cd_b : ContDiff ℝ n l.b
  depth_nonneg (p) : p ∈ l.K → 0 ≤ l.depth p
  Ω_nonneg (p) : p ∈ l.K → 0 ≤ l.Ω p
  local_iff (p) : p ∈ l.K → p ≠ l.v →
    ∀ᶠ q in 𝓝 p, q ∈ l.K ↔ 0 ≤ l.depth q ∧ 0 ≤ l.Ω q

  vertex : l.v ∈ l.face
  crit : fderiv ℝ l.Ω l.v = 0
  s_neg : l.s l.v < 0
  cone_iff : ∀ᶠ p in 𝓝 l.v, p ∈ l.K ↔ 0 ≤ l.Ω p ∧ 0 ≤ l.N p 0
  outflow (p) : p ∈ l.face → p ≠ l.v → 0 < l.N p 0

  base_mem (x) : l.base x ∈ l.K
  band : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ l.K, l.depth p ≤ δ →
    0 < l.Ω p ∧ (Cone.ofSlice (l.g p)).temporal (fun i => pd i l.depth p)
  sliceData : Coord.sliceData (Coord.pullback l.shift l.physical) 0 = l.d.flipK.pullback l.σ
  σ_bij : Function.Bijective l.σ
  cd_σ : ContDiff ℝ n l.σ
  cd_inv : ContDiff ℝ n (Function.invFun l.σ)

  mass : 0 ≤ l.m
  bend_radius : 20000 * l.m < l.R
  threshold : 10 * l.R ≤ l.r
  static_end : l.d.StaticEnd l.m l.r
  σ_tail (x) : l.r < rad x → l.σ x = x
  b_tail (x) : l.r < rad x → l.b x = Static.B l.m l.R x - Static.F l.m x
  g_tail (p) : l.r < rad (sp p) → Static.Zone l.m (l.bend p) →
    l.g p = l.R ^ 2 • Coord.pullback l.bend (Static.h l.m) p
  Ω_tail (p) : l.r < rad (sp p) → Static.Zone l.m (l.bend p) →
    l.Ω p = l.R * Far.y (l.bend p)
  K_tail (p) : l.r < rad (sp p) →
    (p ∈ l.K ↔ l.bend p 0 ∈ Icc 0 (Static.F l.m (sp p)))

/-- Polar fields through the vertex. Here `k` is a localization vector resembling
flat inversion, null on null infinity. It is *not* assumed to give coordinates.
The tip orientation fixes positive coordinate time for the physical cone. -/
structure Polar (n : ℕ∞ω) (B : Set (V 4)) (k : V 4 → V 4) : Prop where
  isOpen : IsOpen B
  face_sub : l.face ⊆ B
  equations (p) : p ∈ B → l.Equations n p

  cd (p) : p ∈ B → ContDiffAt ℝ (n - 3) k p
  tip : k l.v = 0
  basis : pull (eta 4) (jacmat k l.v) = l.g l.v
  transport (p) : p ∈ B → fderiv ℝ k p (l.N p) = l.s p • k p
  length (p) : p ∈ B → bil (eta 4) (k p) (k p) = (2 / l.s l.v) * l.Ω p
  sign (p) : p ∈ l.face → ∀ᶠ q in 𝓝 p, q ∈ l.K → q ≠ l.v → 0 < k q 0

  /-- Regular radial integration. -/
  solve (m : ℕ∞ω) (lo : 1 ≤ m) (hi : m + 1 ≤ n - 2)
      (j : ℕ) (f : V 4 → ℝ) (cd : ∀ p ∈ B, ContDiffAt ℝ (m + 1) f p)
      (h : j = 0 → f l.v = 0) :
    ∃ u : V 4 → ℝ, (∀ p ∈ B, ContDiffAt ℝ m u p) ∧
      (∀ p ∈ B, fderiv ℝ u p (l.N p) + j * l.s p * u p = f p) ∧ (j = 0 → u l.v = 0)
  constant (f : V 4 → ℝ) (hd : ∀ p ∈ B, DifferentiableAt ℝ f p)
      (h : ∀ p ∈ B, fderiv ℝ f p (l.N p) = 0) :
    ∀ p ∈ B, f p = f l.v

end Leg

/-- Common leg existence and polar construction. -/
class LegAPI : Prop where
  leg {d : Data} : QuietCenter d → ∃ l : Leg, l.Good ∞ ∧ l.d = d
  polar {l : Leg} {n : ℕ∞ω} : l.Good n → 4 ≤ n → n ≤ ∞ → ∃ B k, l.Polar n B k

namespace Leg
variable (l : Leg)

@[simp] lemma sp_base (x) : sp (l.base x) = x := sp_tx ..

@[simp] lemma base_zero (x) : l.base x 0 = l.b x := rfl

@[simp] lemma depth_base (x) : l.depth (l.base x) = 0 := by simp [depth]

@[simp] lemma sp_shift (p) : sp (l.shift p) = sp p := sp_tx ..

@[simp] lemma shift_zero (p) : l.shift p 0 = p 0 + l.b (sp p) := rfl

@[simp] lemma depth_shift (p) : l.depth (l.shift p) = p 0 := by simp [depth]

@[simp] lemma shift_tx_zero (x) : l.shift (tx 0 x) = l.base x := by simp [shift, base]

lemma shift_depth (p) : l.shift (tx (l.depth p) (sp p)) = p := by simp [shift, depth]

lemma depth_eq_zero {p} : l.depth p = 0 ↔ p = l.base (sp p) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [h, shift_tx_zero] using (l.shift_depth p).symm
  · exact (congrArg l.depth h).trans (l.depth_base _)

@[simp] lemma sp_bend (p) : sp (l.bend p) = sp p := Static.sp_bend ..

@[simp] lemma bend_zero (p) : l.bend p 0 = Static.B l.m l.R (sp p) - p 0 := rfl

@[simp] lemma bend_bend (p) : l.bend (l.bend p) = p := Static.bend_bend ..

lemma Equations.of_le {l : Leg} {m n : ℕ∞ω} {p} (e : l.Equations n p) (h : m ≤ n) :
    l.Equations m p :=
  { e with
    metric := e.metric.of_le h
    cdΩ := e.cdΩ.of_le h
    cdN := e.cdN.of_le h
    cds := e.cds.of_le h }

namespace Good
open SmoothBranching.Extensions
variable {l} {n : ℕ∞ω} (hl : l.Good n) {p : V 4}
include hl

lemma of_le {m : ℕ∞ω} (h : m ≤ n) : l.Good m :=
  { hl with
    equations := fun p hp => (hl.equations p hp).mono fun _ e => e.of_le h
    cd_b := hl.cd_b.of_le h
    cd_σ := hl.cd_σ.of_le h
    cd_inv := hl.cd_inv.of_le h }

lemma eqs (hp : p ∈ l.K) : l.Equations n p := (hl.equations p hp).self_of_nhds

lemma cd_depth : ContDiff ℝ n l.depth :=
  (contDiff_apply ℝ ℝ 0).sub (hl.cd_b.comp contDiff_sp)

lemma cd_base : ContDiff ℝ n l.base := hl.cd_b.tx contDiff_id

lemma cd_shift : ContDiff ℝ n l.shift :=
  ((contDiff_apply ℝ ℝ 0).add (hl.cd_b.comp contDiff_sp)).tx contDiff_sp

lemma compact (a) : IsCompact (l.K ∩ {p | rad (sp p) ≤ a}) := by
  obtain ⟨c,hc⟩ := hl.bounded
  apply (isCompact_closedBall (0 : V 4) (max c a)).of_isClosed_subset
    (hl.closed.inter (isClosed_le (continuous_rad.comp continuous_sp) continuous_const))
  rintro p ⟨hp,hx⟩
  rw [mem_closedBall_zero_iff]
  rw [← tx_sp p, norm_tx, Real.norm_eq_abs]
  exact max_le_max (hc _ hp) ((norm_le_rad _).trans hx)

lemma closed_face : IsClosed l.face :=
  ContinuousOn.preimage_isClosed_of_isClosed
    (fun _ hp => (hl.eqs hp).cdΩ.continuousAt.continuousWithinAt)
    hl.closed isClosed_singleton

lemma face_depth_pos (hp : p ∈ l.face) : 0 < l.depth p := by
  obtain ⟨_,h,h'⟩ := hl.band
  exact lt_of_not_ge fun hle => (h' _ hp.1 (hle.trans h.le)).1.ne' hp.2

lemma Ω_base_pos (x) : 0 < l.Ω (l.base x) := by
  obtain ⟨_,h,h'⟩ := hl.band
  exact (h' _ (hl.base_mem x) (by simpa using h.le)).1

lemma temporal_base (x) :
    (Cone.ofSlice (l.g (l.base x))).temporal (fun i => pd i l.depth (l.base x)) := by
  obtain ⟨_,h,h'⟩ := hl.band
  exact (h' _ (hl.base_mem x) (by simpa using h.le)).2

lemma R_pos : 0 < l.R :=
  (mul_nonneg (by norm_num) hl.mass).trans_lt hl.bend_radius

lemma outer {x} (hx : l.r < rad x) : Static.Outer l.m x :=
  ⟨hl.mass, hl.bend_radius.trans (((le_mul_of_one_le_left hl.R_pos.le
    (by norm_num)).trans hl.threshold).trans_lt hx)⟩

lemma depth_tail (hx : l.r < rad (sp p)) :
    l.depth p = Static.F l.m (sp p) - l.bend p 0 := by
  rw [depth, hl.b_tail _ hx, bend_zero]; abel

end Good
end Leg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
