module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveAnalytic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveUniform
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinFiber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateDivergence

/-!
# Correction on a shell

Interface for solving a Cauchy problem through a shell, perturbing zero.
See `Solvable` for the precise statement (proved via a Cartesian
realization).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Shell

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open SmoothBranching.PDE Function AP.Localization

variable {P E Y ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

@[expose] public section

def tau (d : ℝ) (p : Pt) : ℝ := p.w - d * p.v

/-- The compact shell of unit spinors. -/
def unit (B : Box) : Set Pt :=
  B.footprint ×ˢ {u | qsq u = 1}

/-- Working through an open coefficient domain. -/
structure Regular (S : Law P E) (m : ℕ∞ω) (a : Pt → P) (u : Pt → E) (p : Pt) : Prop where
  ca : ContDiffAt ℝ m a p
  cu : ContDiffAt ℝ m u p
  dom : (a p, u p) ∈ S.dom

/-- Global spin compatibility. Like `Law.Descends`, but the
parameters need only be invariant under *radial* dilation. -/
structure Compatible (S : Law P E) (R : ℂ → E →L[ℝ] E) (a : Pt → P) : Prop where
  radial : RadialSpin a
  cov (u p c) : Covaries R u → p.u ≠ 0 → c ≠ 0 →
    Regular S 1 a u p → Regular S 1 a u (p.turn c) →
    S.resid a u (p.turn c) = R c (S.resid a u p)

abbrev Joint (flag : Prop) (n : ℕ) (l : Filter ι)
    (a : ι → Y → Pt → P) (a₀ : Y → Pt → P) (x : Y × Pt) :=
  StrongAt flag n l (fun i => uncurry (a i)) (uncurry a₀) x

/-- Through a point: convergence to a reference where zero is an
exact solution (`quiet`) and we have a strict time. -/
structure Fit (S : Law P E) (d : ℝ) (flag : Prop) (n : ℕ) (l : Filter ι)
    (a : ι → Y → Pt → P) (a₀ : Y → Pt → P) (x : Y × Pt) : Prop where
  conv : Joint flag n l a a₀ x
  timely : S.Timely d (uncurry a₀ x, 0)
  quiet : ∀ᶠ y in 𝓝 x, S.F (uncurry a₀ y, 0) = 0

/-- Cauchy problem through a shell and a passive compactum K,
perturbing zero. The tests need only be done on the compact
unit shell, except for spin compatibility. -/
structure Data (S : Law P E) (R : ℂ → E →L[ℝ] E) (B : Box) (K : Set Y)
    (d : ℝ) (flag : Prop) (k : ℕ) (l : Filter ι)
    (a : ι → Y → Pt → P) (a₀ : Y → Pt → P) : Prop where
  sound : S.Sound
  spin : SpinAction R
  tidy : B.Tidy
  compact : IsCompact K
  order : 1 ≤ k
  fit : ∀ x ∈ K ×ˢ unit B, Fit S d flag (k + 30) l a a₀ x
  compat : ∀ᶠ y in l ×ˢ 𝓝ˢ K, Compatible S R (a y.1 y.2)

/-- Through K and B: joint convergence to zero. -/
abbrev Shrinks (k : ℕ) (l : Filter ι) (u : ι → Y → Pt → E) (K : Set Y) (B : Box) :=
  StrongNear k l (fun i => uncurry (u i)) (fun _ => 0) (K ×ˢ B.set)

/-- Small solutions through K and B, with zero trace at any
prescribed time, and the strict time property persisting at zero. -/
def Solvable : Prop :=
  ∀ {P E Y ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {S : Law P E} {R : ℂ → E →L[ℝ] E}
    {B : Box} {K : Set Y} {d : ℝ} {flag : Prop} {k : ℕ} {l : Filter ι}
    {a : ι → Y → Pt → P} {a₀ : Y → Pt → P},
    Data S R B K d flag k l a a₀ → ∀ t : ℝ,
    ∃ u : ι → Y → Pt → E, Shrinks k l u K B ∧
      ∀ᶠ y in l ×ˢ 𝓝ˢ K, Covaries R (u y.1 y.2) ∧ ∀ p ∈ B.set,
        Regular S (tier flag k) (a y.1 y.2) (u y.1 y.2) p ∧
        S.resid (a y.1 y.2) (u y.1 y.2) p = 0 ∧
        S.Timely d (a y.1 y.2 p, 0) ∧
        (tau d p = t → u y.1 y.2 p = 0)

end

/-!
## Radial extension and collars
-/

variable {S : Law P E} {R : ℂ → E →L[ℝ] E}
  {B : Box} {K : Set Y} {d : ℝ} {flag : Prop} {k : ℕ} {l : Filter ι}
  {a : ι → Y → Pt → P} {a₀ : Y → Pt → P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
public lemma eval_add (z : P × E) (s t : Fin 4 → E) :
    S.eval (z, fun i => s i + t i) = (∑ i, S.A i z (s i)) + S.eval (z, t) := by
  simp only [Law.eval, map_add, Finset.sum_add_distrib, add_assoc]

public lemma Regular.of_le {m n : ℕ∞ω} {a u p} (h : Regular S n a u p) (e : m ≤ n) :
    Regular S m a u p :=
  ⟨h.ca.of_le e, h.cu.of_le e, h.dom⟩

public lemma one_tier (h : 1 ≤ k) : (1 : ℕ∞ω) ≤ tier flag k :=
  le_trans (by exact_mod_cast h) le_tier

public lemma unit_compact (hb : B.Tidy) : IsCompact (unit B) :=
  hb.compact.prod isCompact_qsq

public lemma unit_sub : unit B ⊆ B.set :=
  fun _ h => ⟨h.1.1, h.1.2, ne_zero_of_qsq h.2⟩

public lemma radial (s : SpinAction R) {u} (h : Covaries R u) : RadialSpin u :=
  fun p nz r hr => (h p nz _ (Complex.ofReal_ne_zero.mpr hr.ne')).trans (s.radial r hr _)

/-- Invariance of a radial quantity holds trivially at the zero spinor too. -/
public lemma radial_eq {α : Sort*} {f : Pt → α} (h : RadialSpin f) {r : ℝ} (hr : 0 < r) :
    (fun p => f (p.turn r)) = f := by
  funext p
  rcases eq_or_ne p.u 0 with e | nz
  · rw [show p.turn r = p from Prod.ext rfl (by change _ • p.u = p.u; rw [e, smul_zero])]
  · exact h _ nz _ hr

public lemma timely_open [FiniteDimensional ℝ E] (hs : S.Sound) (d : ℝ) :
    IsOpen {z | S.Timely d z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have b : ContinuousAt (fun y => S.H.comp (S.graph d y)) z :=
    continuousAt_const.clm_comp ((hs.cdA 3 hz.1).continuousAt.sub
      ((continuousAt_const (y := d)).smul (hs.cdA 0 hz.1).continuousAt))
  filter_upwards [hs.op.eventually_mem hz.1, Propagation.Divergence.eventually_positive b.tendsto hz.2]
    with y hy p using ⟨hy, p⟩

variable [FiniteDimensional ℝ E]

lemma Fit.near {n : ℕ} {x} (h : Fit S d flag n l a a₀ x) (s : S.Sound) :
    ∀ᶠ y in 𝓝 x, Fit S d flag n l a a₀ y := by
  have t := (h.conv.cd.continuousAt.prodMk continuousAt_const).eventually
    ((timely_open s d).eventually_mem h.timely)
  filter_upwards [Localization.near h.conv, t, h.quiet.eventually_nhds] with _ c m q using ⟨c, m, q⟩

variable (h : Data S R B K d flag k l a a₀)
include h

/-- Fitness persists on the unit bundle slightly beyond the footprint. -/
public lemma Data.room :
    ∃ U ∈ 𝓝ˢ B.footprint, ∀ x, x.1 ∈ K → x.2.1 ∈ U → qsq x.2.u = 1 →
      Fit S d flag (k + 30) l a a₀ x := by
  have e : ∀ᶠ x in 𝓝ˢ K ×ˢ 𝓝ˢ B.footprint ×ˢ 𝓝ˢ {u | qsq u = 1},
      Fit S d flag (k + 30) l a a₀ x := by
    rw [← h.tidy.compact.nhdsSet_prod_eq isCompact_qsq, ← h.compact.nhdsSet_prod_eq
      (h.tidy.compact.prod isCompact_qsq)]
    exact eventually_nhdsSet_iff_forall.mpr fun x hx => (h.fit x hx).near h.sound
  obtain ⟨A, a, D, d, f⟩ := eventually_prod_iff.mp e
  obtain ⟨U, u, V, v, g⟩ := eventually_prod_iff.mp d
  exact ⟨_, u, fun x hy hw hq => f (a.self_of_nhdsSet _ hy) (g hw (v.self_of_nhdsSet _ hq))⟩

/-- One can freely allow a collar in `Solvable`. -/
public lemma Data.fatten :
    ∃ δ > 0, Data S R (B.fatten δ) K d flag k l a a₀ := by
  obtain ⟨U, m, f⟩ := h.room
  obtain ⟨δ, pos, tidy, sub⟩ :=
    (eventually_mem_nhdsWithin.and (h.tidy.fatten.and (h.tidy.collar m))).exists
  exact ⟨δ, pos, { h with tidy := tidy, fit := fun x hx => f x hx.1 (sub hx.2.1) hx.2.2 }⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Shell
