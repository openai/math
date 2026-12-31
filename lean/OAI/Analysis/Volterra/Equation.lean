module
public import OAI.Analysis.NormEstimates.ScopedInstances
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

/-!
# Weakly singular semilinear Volterra equations

This file sets up a common local theory for mild equations

  `u t = v t + ∫ s in a..t, K t s (N s (u s))`.

We assume an integrable majorant `M * (t-s)^p` for `K t s` (`-1 < p`, not necessarily
negative). The nonlinear term may depend measurably on time. We require continuity
on `(a,b]` only, and boundedness. This allows initial heat evolutions of rough data
such as L∞ velocities. When the free evolution `v` is continuous on `[a,b]`, so is
the solution.

Here are definitions and elementary lemmas.
* `Basic`: measurability, integrability, estimates and continuity for Duhamel
* `Picard`: contraction principle, persistence, holomorphic dependence
* `Continuation`: maximal solutions, symmetries, evolution and short time bounds
* `Focus`: separate analysis with power weights (time-singular paths)
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section
noncomputable section

open scoped NormEstimates.FastNormed
open Set _root_.MeasureTheory

namespace Volterra

section

variable {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
variable {a b a' b' C M p : ℝ}

/-- A sup bound on a closed time interval. -/
def Bound (a b M : ℝ) (u : ℝ → X) : Prop :=
  ∀ ⦃t⦄, t ∈ Icc a b → ‖u t‖ ≤ M

theorem Bound.mono {u : ℝ → X} (h : Bound a b M u) (ha : a ≤ a') (hb : b' ≤ b) :
    Bound a' b' M u :=
  fun _ ht => h (Icc_subset_Icc ha hb ht)

theorem Bound.weaken {u : ℝ → X} (h : Bound a b M u) (hM : M ≤ C) : Bound a b C u :=
  fun _ ht => le_trans (h ht) hM

/-- Bounded paths, continuous except possibly at the initial time. -/
structure Traj (a b : ℝ) (u : ℝ → X) : Prop where
  cont : ContinuousOn u (Ioc a b)
  bdd : ∃ B, Bound a b B u

theorem Traj.of_continuousOn {u : ℝ → X} (h : ContinuousOn u (Icc a b)) : Traj a b u := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn h.norm).bddAbove
  exact ⟨h.mono Ioc_subset_Icc_self, M, fun t ht => hM (mem_image_of_mem _ ht)⟩

theorem Traj.mono {u : ℝ → X} (h : Traj a b u) (ha : a ≤ a') (hb : b' ≤ b) :
    Traj a' b' u :=
  ⟨h.cont.mono (Ioc_subset_Ioc ha hb), h.bdd.imp fun _ hB => hB.mono ha hb⟩

/-- Hypotheses on the nonlinearity on just one ball; the bound is on the value at 0
and on the Lipschitz constant. -/
structure NonlinBall (a b B L : ℝ) (N : ℝ → X → Y) : Prop where
  nonneg : 0 ≤ L
  meas : ∀ x, AEStronglyMeasurable (fun t => N t x) (volume.restrict (Icc a b))
  zero : Bound a b L (fun t => N t 0)
  lip : ∀ ⦃t⦄, t ∈ Icc a b → ∀ ⦃x x'⦄, ‖x‖ ≤ B → ‖x'‖ ≤ B →
    ‖N t x - N t x'‖ ≤ L * ‖x - x'‖

/-- Measurable in time, bounded and Lipschitz on balls. -/
def NonlinOn (a b : ℝ) (N : ℝ → X → Y) : Prop :=
  ∀ B, 0 ≤ B → ∃ L, NonlinBall a b B L N

theorem NonlinBall.mono {N : ℝ → X → Y} {B L} (h : NonlinBall a b B L N)
    (ha : a ≤ a') (hb : b' ≤ b) : NonlinBall a' b' B L N :=
  ⟨h.nonneg, fun x => (h.meas x).mono_set (Icc_subset_Icc ha hb), h.zero.mono ha hb,
   fun _ ht => h.lip (Icc_subset_Icc ha hb ht)⟩

theorem NonlinOn.mono {N : ℝ → X → Y} (h : NonlinOn a b N)
    (ha : a ≤ a') (hb : b' ≤ b) : NonlinOn a' b' N :=
  fun B hB => (h B hB).imp fun _ hL => hL.mono ha hb

variable [NormedSpace ℝ X] [NormedSpace ℝ Y]

/-- Strong continuity and an integrable majorant on the time triangle. -/
structure KernelOn (a b M p : ℝ) (K : ℝ → ℝ → Y →L[ℝ] X) : Prop where
  nonneg : 0 ≤ M
  order : -1 < p
  bound : ∀ ⦃t s⦄, a ≤ s → s < t → t ≤ b → ‖K t s‖ ≤ M * (t - s) ^ p
  cont : ∀ y, ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2 y)
    {z | a ≤ z.2 ∧ z.2 < z.1 ∧ z.1 ≤ b}

theorem KernelOn.mono {K : ℝ → ℝ → Y →L[ℝ] X} (h : KernelOn a b M p K)
    (ha : a ≤ a') (hb : b' ≤ b) : KernelOn a' b' M p K :=
  ⟨h.nonneg, h.order, fun _ _ hs hst ht => h.bound (ha.trans hs) hst (ht.trans hb),
   fun y => (h.cont y).mono fun _ hz => ⟨ha.trans hz.1, hz.2.1, hz.2.2.trans hb⟩⟩

def duhamel (a : ℝ) (K : ℝ → ℝ → Y →L[ℝ] X) (f : ℝ → Y) (t : ℝ) : X :=
  ∫ s in a..t, K t s (f s)

@[simp] theorem duhamel_self (K : ℝ → ℝ → Y →L[ℝ] X) (f : ℝ → Y) :
    duhamel a K f a = 0 := by simp [duhamel]

/-- One Picard step. -/
def pic (a : ℝ) (K : ℝ → ℝ → Y →L[ℝ] X) (N : ℝ → X → Y) (v u : ℝ → X) (t : ℝ) : X :=
  v t + duhamel a K (fun s => N s (u s)) t

/-- Solution of the mild equation. Integrability in this equation will follow
automatically from the estimates on `K` and `N`. -/
structure Solves (a b : ℝ) (K : ℝ → ℝ → Y →L[ℝ] X) (N : ℝ → X → Y)
    (v u : ℝ → X) : Prop extends Traj a b u where
  eqn : EqOn u (pic a K N v u) (Icc a b)

variable {K : ℝ → ℝ → Y →L[ℝ] X} {N : ℝ → X → Y} {v u : ℝ → X}

theorem Solves.initial (h : Solves a b K N v u) (hab : a ≤ b) :
    u a = v a := by simpa [pic] using h.eqn (left_mem_Icc.mpr hab)

theorem Solves.mono (h : Solves a b K N v u) (hb : b' ≤ b) :
    Solves a b' K N v u :=
  ⟨h.toTraj.mono le_rfl hb, h.eqn.mono (Icc_subset_Icc_right hb)⟩

/-- Integrated majorant up to a given duration. -/
def cost (M p d : ℝ) : ℝ := M * (d ^ (p + 1) / (p + 1))

end

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable (a : ℝ) (K : ℝ → ℝ → Y →L[ℝ] X) (N : ℝ → X → Y) (v : ℝ → X)

/-- Lifespan: supremum of existence times. -/
def life : EReal :=
  sSup {t | ∃ b : ℝ, t = b ∧ a ≤ b ∧ ∃ u, Solves a b K N v u}

open Classical in
/-- Path representing (under local assumptions) the maximal solution.
Only intended on the lifespan, left-closed right-open. -/
def sol (t : ℝ) : X :=
  if h : ∃ u, Solves a t K N v u then h.choose t else 0

end Volterra

end

end

end OAI.Analysis
