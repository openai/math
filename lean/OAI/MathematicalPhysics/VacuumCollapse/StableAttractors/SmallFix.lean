module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIterFix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import Mathlib.Analysis.Normed.Module.FiniteDimension

-- internal

/-!
# Implicit equation for a small correction

If a parametrized fixed-point equation is well behaved on some ball
(`Good`), so is its solution, defined by iterating from zero. We get:

* the equation itself on a neighborhood (so it can be differentiated)
* smoothness at any positive order, given regularity at the solution
* implicit symbol estimates.

Used in solving Hamilton–Jacobi by characteristics: the footpoint
is target plus a small correction. The solution rule doesn't depend
on parameters of the estimates (ball radius; widths; derivative budget).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmallFix

set_option autoImplicit false

open scoped Dominance EO
open Gauge Metric Filter Topology

variable {E Y : Type} [NormedAddCommGroup Y]
  {f : E × Y → Y} {a : E} {r : ℝ} {k : ℕ∞}

/-- Iterate from zero. -/
def solve (f : E × Y → Y) (a : E) : Y := iterFix (fun y => f (a, y)) 0

variable [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trapping and contraction on a closed ball. -/
structure Good (f : E × Y → Y) (a : E) (r : ℝ) : Prop where
  pos : 0 < r
  small : ∀ z ∈ closedBall 0 r, CAt 1 f (a, z) ∧ ‖f (a, z)‖ < r ∧
    ‖fderiv ℝ (fun y => f (a, y)) z‖ < 1/2

namespace Good
open scoped Price

variable (h : Good f a r)
include h

-- begin internal

private lemma diff (z) (hz : z ∈ closedBall (0 : Y) r) :
    DifferentiableAt ℝ (fun y => f (a, y)) z :=
  (h.small z hz).1.diff1.comp (f := fun y => (a, y)) z (by fun_prop)

-- end internal

variable [FiniteDimensional ℝ Y]

-- begin internal

private lemma point :
    HalfFixed (fun y => f (a, y)) (closedBall 0 r) (solve f a) := by
  have lip : LipschitzOnWith ⟨1/2, by norm_num⟩ (fun y => f (a, y)) (closedBall 0 r) :=
    (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le h.diff
      (fun z hz => (h.small z hz).2.2.le)
  exact iterFix_spec lip.dist_le_mul
    (fun z hz => by simpa using (h.small z hz).2.1.le) isClosed_closedBall.isComplete
    (mem_closedBall_self h.pos.le)

-- end internal

lemma mem : solve f a ∈ closedBall 0 r := /-impl-/ h.point.mem

lemma eq : solve f a = f (a, solve f a) := /-impl-/ h.point.eq.symm

lemma unique {z} (hz : z ∈ closedBall 0 r) (he : z = f (a, z)) :
    z = solve f a := /-impl-/ (h.point.unique hz he.symm).symm

lemma norm_lt : ‖solve f a‖ < r := /-impl-/ by
  rw [h.eq]
  exact (h.small _ h.mem).2.1

lemma near : ∀ᶠ x in 𝓝 a, Good f x r := /-impl-/ by
  refine Eventually.mono ?_ fun _ hx => ⟨h.pos, hx⟩
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro z hz
  obtain ⟨hc, hy, hd⟩ := h.small z hz
  have ht : CAt 0 (fun p => fderiv ℝ (fun y => f (p.1, y)) p.2) (a, z) :=
    ContDiffAt.fderiv (f := fun (p : E × Y) y => f (p.1, y))
      (hc.comp ((a, z), z) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)
  exact (hc.eventually (by simp)).and ((hc.continuousAt.norm.eventually (gt_mem_nhds hy)).and
    (ht.continuousAt.norm.eventually (gt_mem_nhds hd)))

lemma germ : ∀ᶠ x in 𝓝 a, solve f x = f (x, solve f x) := /-impl-/
  h.near.mono fun _ hx => hx.eq

lemma lower (v : Y) :
    ‖v‖ ≤ 2 * ‖fderiv ℝ (fun y => y - f (a, y)) (solve f a) v‖ := /-impl-/ by
  let L := fderiv ℝ (fun y => f (a, y)) (solve f a)
  have hL : ‖L‖ ≤ 1/2 := (h.small _ h.mem).2.2.le
  erw [((hasFDerivAt_id _).sub (h.diff _ h.mem).hasFDerivAt).fderiv]
  change ‖v‖ ≤ 2 * ‖v - L v‖
  price! [norm_sub_norm_le v (L v), L.le_opNorm v]

lemma smooth [CompleteSpace E] (hk : 1 ≤ k) (hc : CAt k f (a, solve f a)) :
    CAt k (solve f) a := /-impl-/ by
  let F : E × Y → Y := fun z => z.2 - f z
  have hF : CAt k F (a, solve f a) := contDiffAt_snd.sub hc
  have h0 : F (a, solve f a) = 0 := sub_eq_zero.mpr h.eq
  let L := fderiv ℝ (fun y => F (a, y)) (solve f a)
  have hi : L.IsInvertible := by
    have hin : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).mpr fun v he => ?_
      have hlow : ‖v‖ ≤ 2 * ‖L v‖ := h.lower v
      exact norm_le_zero_iff.mp (by simpa [he] using hlow)
    exact ⟨(L.toLinearMap.linearEquivOfInjective hin rfl).toContinuousLinearEquiv, rfl⟩
  obtain ⟨g, cg, hg, eq, -⟩ := hF.implicit_solution hk hi
  have hr : ∀ᶠ x in 𝓝 a, ‖g x‖ < r :=
    cg.continuousAt.norm.eventually (gt_mem_nhds (by simpa [hg] using h.norm_lt))
  have he : ∀ᶠ x in 𝓝 a, g x = f (x, g x) :=
    eq.mono fun _ hx => sub_eq_zero.mp (hx.trans h0)
  apply cg.congr_of_eventuallyEq
  filter_upwards [h.near, hr, he] with x hx hr he
  exact (hx.unique (by simpa using hr.le) he).symm

end Good

variable {G : Gauge}
  {I J : Type} [Axes E I] [Fintype I] [Axes Y J] [Fintype J] [FiniteDimensional ℝ Y]
  {x : ℋ E} {f : ℋ (E × Y → Y)} {c : ℋ (I → ℝ)} {s t : ℋ ℝ}

/-- Implicit symbol estimate at a good ball. -/
lemma drift [CompleteSpace E] (ht : Ev (t ≠ 0))
    (h : Ev (Good f x s))
    (hd : G.Drift k f (x, solve f x) (Sum.elim c fun _ => t) t⁻¹) :
    G.Drift k (solve f) x c t⁻¹ := /-impl-/ by
  refine ((Fits.id.snd.drift ht).sub hd).implicit ht ?_ ?_ ?_
  · intro n hn
    evt [h, hd.uc n hn] with h hd
    rcases n with _ | n
    · exact (h.smooth le_rfl (h.small _ h.mem).1).lower (by simp)
    · exact h.smooth (by enat_omega) hd
  · exact h.mono fun h => h.germ.mono fun _ he => sub_eq_zero.mpr he
  · intro v
    dominance! only [h.mono fun h => h.lower v]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmallFix
