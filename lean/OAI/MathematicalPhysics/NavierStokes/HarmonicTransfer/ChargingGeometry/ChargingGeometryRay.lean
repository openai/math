module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Chain


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Set

variable [Scale]

/-!
## Stability at intermediate speeds (Paper II A4.10)

We deal with *approximate* geodesics and their Jacobi fields,
without any good-speed restriction. In particular there might genuinely
be speed transition windows, and no nonfolding or symbol bounds are asked.
We need control in both directions.
-/

/-- Metric second time derivative divided by metric. -/
def jacobi [MovingLoop] (p : 𝓡 × 𝓡) : 𝓡 := dirDerivWithin univ (1, 0) m p + m p ^ 2

section
variable [MovingLoop]

/-- Approximate geodesic: x material label, P velocity; errors smaller by a power. -/
structure NearPath (I : Set 𝓡) (x P : 𝓡 → 𝓡) : Prop where
  x_ni : NearlyInternalOn x I
  P_ni : NearlyInternalOn P I
  deriv : ∀ t ∈ I, ∃ u v : 𝓡,
    HasDerivWithinAt x u I t ∧ HasDerivWithinAt P v I t ∧
    ‖g (t, x t) * u - P t‖ < max 1 ‖P t‖ ∧
    ‖v + m (t, x t) * P t‖ < max 1 ‖P t‖

/-- Approximate Jacobi field in variables `X=g δx`, `Y=δP+m X`. -/
structure NearVariation (I : Set 𝓡) (x X Y : 𝓡 → 𝓡) : Prop where
  X_ni : NearlyInternalOn X I
  Y_ni : NearlyInternalOn Y I
  deriv : ∀ t ∈ I, ∃ u v : 𝓡,
    HasDerivWithinAt X u I t ∧ HasDerivWithinAt Y v I t ∧
    (‖(u - Y t, v - jacobi (t, x t) * X t)‖ < ‖(X t, Y t)‖ ∨
      (u = Y t ∧ v = jacobi (t, x t) * X t))

/-- Polynomial stability property in both directions. -/
class Stability : Prop where
  /-- Polynomial stability for the approximate Jacobi system on a
  scheduled geometry. The cost uses any upper bound for the metric. -/
  jacobi_bound {G : ℝ}
    (hg : ∀ p : 𝓡 × 𝓡, ‖g p‖ ≤ G)
    {s t : 𝓡} (hs : s ∈ Icc start 1) (ht : t ∈ Icc start 1)
    {x P X Y : 𝓡 → 𝓡}
    (ha : NearPath (uIcc s t) x P) (hv : NearVariation (uIcc s t) x X Y) :
    ‖(X t, Y t)‖ ≤ G ^ 4 * ‖(X s, Y s)‖

export Stability (jacobi_bound)

end

/-!
## Bright geodesics (Paper II A4.2)

Strip coordinate `p=(t,x)`, with `x` a material label; `S=g⁻¹∂_x`.
`Ray.P V` is geodesic velocity from speed `V` in the quiet interval.
Across the changing geometry we give estimates for safe speeds;
on the quiet interval itself one can use arbitrary speeds.

`L P u := ∂_t u + m u + S(P u)`.
`Ray.J V` is the corresponding continuity solution from 1 in quiet time,
equal to `∂_V P`.
`Ray.solve V` is a right inverse of `L P`. All three respect symbol
bounds, including the solver with flux input (see `Solver.jet`).
-/

/-- Extra factor in the dilution estimate, for summing contributions
of nearby strands of the loop. -/
def diskCost : ℝ := scalePowerNorm 1e-5

abbrev strip (I : Set 𝓡) : Set (𝓡 × 𝓡) := I ×ˢ univ

/-- Overall time window. -/
abbrev window : Set 𝓡 := Ioo start 1

/-- Quiet interval. -/
abbrev still : Set 𝓡 := Ioo calm 1

/-- A quiet time at which clients can conveniently sample masses. -/
abbrev anchor : 𝓡 := 7 / 10

abbrev Sheet := 𝓡 × 𝓡 → 𝓒

def Period (I : Set 𝓡) (u : Sheet) : Prop :=
  ∀ p ∈ strip I, u (p + (0, 1)) = u p

/-- Quiet core interval for splitting the inverse. -/
abbrev seeds := Icc (2 / 3 : 𝓡) (3 / 4)

/-- Time intervals where we want estimates local in the interval: they must include the short
interval used for splitting between retarded and advanced inverses. -/
structure TimeBand (I : Set 𝓡) : Prop where
  isOpen : IsOpen I
  connected : I.OrdConnected
  subset : I ⊆ window
  core : seeds ⊆ I

lemma seeds_still : seeds ⊆ still :=
  Icc_subset_Ioo (by norm_num [calm]) (by norm_num)

lemma anchor_seed : anchor ∈ seeds := ⟨by norm_num [anchor], by norm_num [anchor]⟩

lemma anchor_still : anchor ∈ still := seeds_still anchor_seed

lemma TimeBand.open_strip {I} (i : TimeBand I) : IsOpen (strip I) :=
  i.isOpen.prod isOpen_univ

lemma TimeBand.anchor {I} (i : TimeBand I) : ChargingGeometry.anchor ∈ I := i.core anchor_seed

lemma TimeBand.still {I} (h : TimeBand I) : TimeBand (I ∩ still) where
  isOpen := h.isOpen.inter isOpen_Ioo
  connected := h.connected.inter ordConnected_Ioo
  subset := inter_subset_left.trans h.subset
  core := subset_inter h.core seeds_still

variable [MovingLoop]

/-- Continuity operator; also the linearization at `P` of Burgers transport. -/
def L (P : 𝓡 × 𝓡 → 𝓡) (u : Sheet) (p : 𝓡 × 𝓡) : 𝓒 :=
  dirDerivWithin univ (1, 0) u p + m p • u p +
    (g p)⁻¹ • dirDerivWithin univ (0, 1) (fun q => P q • u q) p

/-- Horizontal mass at a given time. -/
def mass (u : Sheet) (t : 𝓡) : 𝓒 :=
  intervalIntegral 0 1 fun x => g (t, x) • u (t, x)

/-- If `slow`, derivatives have unit time cost even near the final time. -/
def test (slow : Bool) (p : 𝓡 × 𝓡) : Set (𝓡 × 𝓡) :=
  {w | ‖w.1‖ ≤ (if slow then 1 else ‖1 - p.1‖) ∧ ‖w.2‖ ≤ ‖g p‖⁻¹}

/-- Scalar solver properties at fixed speed, interval. -/
structure Green (I : Set 𝓡) (P : 𝓡 × 𝓡 → 𝓡) (solve : Sheet → Sheet) : Prop where
  reg {f} : RegularOn f (strip I) → RegularOn (solve f) (strip I)
  eqn {f} : RegularOn f (strip I) → EqOn (L P (solve f)) f (strip I)
  mass_zero {f} : RegularOn f (strip I) → Period I f → (∀ t ∈ I, mass f t = 0) →
    ∀ t ∈ I, mass (solve f) t = 0
  period {f} : RegularOn f (strip I) → Period I f → Period I (solve f)
  congr {f k} : RegularOn f (strip I) → EqOn f k (strip I) → EqOn (solve f) (solve k) (strip I)
  add {f k} : RegularOn f (strip I) → RegularOn k (strip I) →
    EqOn (solve (f + k)) (solve f + solve k) (strip I)
  smul (c : 𝓒) {f} : RegularOn f (strip I) → EqOn (solve (c • f)) (c • solve f) (strip I)
  conj {f} : RegularOn f (strip I) → EqOn (solve (star f)) (star (solve f)) (strip I)
  bound {f A} : RegularOn f (strip I) → (∀ p ∈ strip I, ‖f p‖ ≤ A) → ∀ p ∈ strip I, ‖solve f p‖ ≤ A

/-- Solver acting fiberwise with passive parameters. -/
def fibers {Z : Type} (solve : 𝓡 → Sheet → Sheet) (v : Z → 𝓡)
    (f : (𝓡 × 𝓡) × Z → 𝓒) (x : (𝓡 × 𝓡) × Z) : 𝓒 :=
  solve (v x.2) (fun p => f (p, x.2)) x.1

variable [Selected]

/-- Admissibility of speed on interval. -/
def SafeOn (I : Set 𝓡) (V : 𝓡) : Prop := grid.Safe V ∨ I ⊆ still

/-- Inverse under `SafeOn`, including action on symbol classes. -/
structure Solver (P J : 𝓡 → 𝓡 × 𝓡 → 𝓡) (solve : 𝓡 → Sheet → Sheet) : Prop where
  green {I V} : TimeBand I → SafeOn I V → Green I (P V) (solve V)

  reg {I} : TimeBand I →
    ∀ {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
    [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z] {U}, IsOpen U →
    ∀ {v : Z → 𝓡} {f}, (∀ z ∈ U, SafeOn I (v z)) → RegularOn v U →
    RegularOn f (strip I ×ˢ U) → RegularOn (fibers solve v f) (strip I ×ˢ U)
  /-- If input is sum of a source of size A⋅W and S of a flux of size
  A⋅W⋅max(1,‖P‖), with symbol bounds, get solution of size A⋅W.
  Weight options: 1 or ‖J‖, which for safe speeds is ‖P‖/‖V‖.
  Jet assumptions fiber-local, passive cap C arbitrary containing zero. -/
  jet {I} : TimeBand I →
    ∀ {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
    [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [FiniteDimensional 𝓡 Z] {U}, IsOpen U →
    ∀ {v : Z → 𝓡} {F H f : (𝓡 × 𝓡) × Z → 𝓒}, (∀ z ∈ U, SafeOn I (v z)) → RegularOn v U →
    RegularOn F (strip I ×ˢ U) → RegularOn H (strip I ×ˢ U) →
    (∀ x ∈ strip I ×ˢ U, f x = F x + (g x.1)⁻¹ • dirDerivWithin univ ((0, 1), 0) H x) →
    ∀ {z}, z ∈ U → ∀ {C}, 0 ∈ C → JetBound C v z (max 1 ‖v z‖) →
    ∀ {A : ℝ} {W : 𝓡 × 𝓡 → ℝ} {slow},
    (W = 1 ∨ W = fun p => ‖J (v z) p‖) →
    (∀ p ∈ strip I, JetBound (test slow p ×ˢ C) F (p, z) (A * W p)) →
    (∀ p ∈ strip I, JetBound (test slow p ×ˢ C) H (p, z) (A * W p * max 1 ‖P (v z) p‖)) →
    ∀ p ∈ strip I, JetBound (test slow p ×ˢ C) (fibers solve v f) (p, z) (A * W p)

/-- Domain for regularity in speeds. -/
abbrev rays := strip window ×ˢ {V | grid.Safe V}

/-- Pointwise estimates along a bright geodesic bundle. -/
structure Beam (P J : 𝓡 → 𝓡 × 𝓡 → 𝓡) (V : 𝓡) (p : 𝓡 × 𝓡) : Prop where
  P_period : P V (p + (0, 1)) = P V p
  J_period : J V (p + (0, 1)) = J V p
  speed : HasDerivAt (fun W => P W p) (J V p) V

  P_jet : JetBound (cap p ×ˢ {w | ‖w‖ ≤ ‖V‖}) (fun x => P x.2 x.1) (p, V) ‖P V p‖
  J_jet : JetBound (cap p ×ˢ {w | ‖w‖ ≤ ‖V‖}) (fun x => J x.2 x.1) (p, V) ‖J V p‖

  P_pos : 0 < P V p
  J_pos : 0 < J V p
  norm_P : ‖P V p‖ = ‖V‖ * ‖J V p‖
  size_P : max 1 ‖P V p‖ = max 1 (‖V‖ / ‖len p.1‖)
  J_le : ‖J V p‖ ≤ 1
  dilute : p.1 ≤ join → ‖g p‖ * ‖J V p‖ ≤ diskCost
  lower : 1 ≤ ‖P V p‖ * ‖g p‖

/-- Bright geodesic velocities `P V` with `J V` the derivative in the
quiet speed, and solver for the linearized equation. -/
class Ray where
  P : 𝓡 → 𝓡 × 𝓡 → 𝓡
  J : 𝓡 → 𝓡 × 𝓡 → 𝓡
  solve : 𝓡 → Sheet → Sheet
  solver : Solver P J solve

  P_still (V) {p : 𝓡 × 𝓡} : p.1 ∈ still → P V p = V
  J_still (V) {p : 𝓡 × 𝓡} : p.1 ∈ still → J V p = 1
  P_reg : RegularOn (fun x => P x.2 x.1) rays
  J_reg : RegularOn (fun x => J x.2 x.1) rays

  P_eq {V} {p : 𝓡 × 𝓡} : (grid.Safe V ∨ calm < p.1) → p.1 ∈ window →
    dirDerivWithin univ (1, 0) (P V) p + m p * P V p +
      (g p)⁻¹ * dirDerivWithin univ (0, 1) (fun q => (P V q) ^ 2 / 2) p = 0
  J_eq {V} {p : 𝓡 × 𝓡} : (grid.Safe V ∨ calm < p.1) → p.1 ∈ window →
    dirDerivWithin univ (1, 0) (J V) p + m p * J V p +
      (g p)⁻¹ * dirDerivWithin univ (0, 1) (fun q => P V q * J V q) p = 0

  beam {V} {p : 𝓡 × 𝓡} : grid.Safe V → p.1 ∈ window → Beam P J V p
  order {V W} {p : 𝓡 × 𝓡} : grid.Safe V → grid.Safe W → V ≺ₚ W →
    p.1 ∈ window → P V p ≺ₚ P W p
  /-- Comparison principle along backward geodesics. -/
  compare {V} : grid.Safe V → ∀ {I}, TimeBand I →
    ∀ {u : 𝓡 × 𝓡 → 𝓡} {t b}, RegularOn u (strip I) → t ∈ I →
    (∀ p ∈ strip I, p.1 ≤ t →
      dirDerivWithin univ (1, 0) u p + P V p / g p * dirDerivWithin univ (0, 1) u p ≤ 0) →
    (∀ x, b ≤ u (t, x)) →
    ∀ p ∈ strip I, p.1 ≤ t → b ≤ u p

end HarmonicTransfer.ChargingGeometry

/-!
## Conservation of horizontal mass
-/
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Set

variable [Scale] {I : Set 𝓡} {u h : Sheet} {s t : 𝓡}

private lemma row_ni (r : RegularOn u (strip I)) (ht : t ∈ I) :
    NearlyInternalOn (fun x => u (t, x)) (uIcc 0 1) :=
  r.ni.comp ((NearlyInternalOn.const _).prod .id) (fun _ _ => ⟨ht, trivial⟩)

variable [MovingLoop]

private lemma weighted_reg (r : RegularOn u (strip I)) :
    RegularOn (fun p => g p • u p) (strip I) :=
  (regular_g.mono (subset_univ _)).smul r

lemma mass_add (r : RegularOn u (strip I)) (k : RegularOn h (strip I)) (ht : t ∈ I) :
    mass (u + h) t = mass u t + mass h t :=
  (intervalIntegral_congr (fun _ _ => smul_add ..)).trans
    (intervalIntegral_add (row_ni (weighted_reg r) ht) (row_ni (weighted_reg k) ht))

lemma mass_eq_zero (z : ∀ x, u (t, x) = 0) : mass u t = 0 := by
  simp [mass, z]

lemma mass_smul (r : RegularOn u (strip I)) (ht : t ∈ I) (c : 𝓡)
    (e : ∀ x, h (t, x) = c • u (t, x)) :
    mass h t = c • mass u t := by
  refine (intervalIntegral_congr ?_).trans (intervalIntegral_smul (row_ni (weighted_reg r) ht) _)
  intro x _
  dsimp only
  rw [e, smul_comm]

/-- Mass conservation between two times when the source has zero
mass, including the case of exact continuity. -/
lemma mass_const (i : TimeBand I) (r : RegularOn u (strip I)) (k : RegularOn h (strip I))
    (per : Period I h) (hs : s ∈ I) (ht : t ∈ I)
    (z : ∀ b ∈ uIcc s t, mass (fun p =>
      dirDerivWithin univ (1, 0) u p + m p • u p + (g p)⁻¹ • dirDerivWithin univ (0, 1) h p) b = 0) :
    mass u t = mass u s := by
  let w p := g p • u p
  have wr := weighted_reg r
  have wm : RegularOn (fun p => w (p.1, p.2)) (I ×ˢ uIcc 0 1) :=
    wr.mono (fun _ hp => ⟨hp.1, trivial⟩)
  have mreg : RegularOn (mass u) I :=
    RegularOn.intervalIntegral_const_open (f := fun b x => w (b, x)) wm i.isOpen
  have sub := i.connected.uIcc_subset hs ht
  refine (mreg.ni.mono sub).eq_of_deriv_zero fun b hb => ?_
  refine ((hasDerivAt_dirDerivWithin (mreg.regAt (i.isOpen.mem_nhds (sub hb))).diff).congr_deriv
    (?_ : dirDerivWithin univ 1 (mass u) b = 0)).hasDerivWithinAt
  rw [← z b hb]
  have ht' := sub hb
  have n (x) := i.open_strip.mem_nhds (show (b, x) ∈ strip I from ⟨ht', trivial⟩)
  have dt : dirDerivWithin univ 1 (mass u) b = intervalIntegral 0 1
    (fun x => dirDerivWithin univ (1, 0) w (b, x)) :=
    (RegularOn.cds_intervalIntegral_const_open (f := fun b x => w (b, x)) wm i.isOpen ht' [1]).trans
      (intervalIntegral_congr (fun x _ => (wr.regAt (n x)).dirDerivWithin_left 1))
  have dx : intervalIntegral 0 1 (fun x => dirDerivWithin univ (0, 1) h (b, x)) = 0 := by
    rw [intervalIntegral_eq_sub (row_ni k ht')
      (fun x _ => (hasDerivAt_dirDerivWithin_right (k.regAt (n x)).diff).hasDerivWithinAt)]
    have eq : h (b + 0, 0 + 1) = h (b, 0) := per (b, 0) ⟨ht', trivial⟩
    simpa using sub_eq_zero.mpr eq
  have ni := row_ni (wr.cds_univ i.open_strip [(1, 0)]) ht'
  have nj := row_ni (k.cds_univ i.open_strip [(0, 1)]) ht'
  rw [← add_zero (dirDerivWithin ..), ← dx, dt]
  refine (intervalIntegral_add ni nj).symm.trans (intervalIntegral_congr ?_)
  intro x _
  dsimp only [cds_singleton]
  rw [(regular_g.regAt Filter.univ_mem).cdr.dirDerivWithin_smul (r.regAt (n x)).cdr, smul_add,
    smul_inv_smul₀ (g_pos _).ne', smul_add, ← mul_smul, m, mul_div_cancel₀ _ (g_pos _).ne',
    add_comm (_ • u _)]

end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
