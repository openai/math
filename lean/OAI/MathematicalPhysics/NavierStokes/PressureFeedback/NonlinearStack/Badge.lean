module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Play
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.LayerReadouts
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.LaunchedEulerMotion
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Play

/-! # Restoring a leaf motion with the announced launch

`Score.OK.play` restores all layers and phase shifts if we have:

* a stack solver run and a consistent root motion;
* a load (launch symbols and assigned forces match that run);
* the active Euler law with root stress.

A choir supplies the launch symbols, so we can track the launch of the
leaf motion. The announced scalar increment from the root (a phase-shift
section of the choir chord) is exact, including at depth d.

This is a final step common to E, K and P in Paper III.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer Glue
open scoped FastCol

/-- Identification when the launch part of a slot has no latch freedom. -/
theorem Solved.of_latch [Scale]
    {A : Type} [CommRing A] [Algebra ℚ A] [TopologicalSpace A]
    {J : ℕ} {s : DifferentialLayer.Stack A J} {stock t u k z} (h : Solved s stock t u k z)
    {i : Slot J} (hi : i.succ ≤ k) (fixed : ∀ y, (u.back i y).1 = 0) :
    z.m i = (u.seed i).1 :=
  sub_eq_zero.mp ((congrArg Prod.fst (h.latch i hi)).symm.trans (fixed _))

namespace Banner

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]
variable {J : ℕ} {w : World I}

structure Announced (b : Banner I J) (d : 𝓡) (m : Choir I J) (n : Node J)
    (z : DifferentialLayer.Run w.Sym J) (f : Node J → DifferentialLayer.Vec w.Sym) : Prop where
  load : Load (b.score w d).stack z n f
  badge {p : Pt I} : p.1 ∈ w.U →
    (b.score w d).badge z n p = b.chord m n p.2 • asymptoticUnitVec 2

open MovingDomain
open SupplementaryPaths (dz)

/-- Accumulated launch on a section. -/
theorem Announced.total {b : Banner I J} {m : Choir I J} {d n}
    {z : DifferentialLayer.Run w.Sym J} {f} (a : b.Announced d m n z f) (st : w.start ∈ w.U) (π β) :
    dz π + MovingDomain.freeze
      (sample (b.score w d).phase.theta β ((b.score w d).badge z n)) w.start =
      dz (fun x => b.total π m n (x, b.theta x + β)) := by
  funext x
  rw [Pi.add_apply, MovingDomain.freeze, sample, a.badge st, dz, ← add_smul]
  rfl

namespace Fits

variable {b : Banner I J} (h : b.Fits w)
variable {m : Choir I J} {n : Node J} {z : DifferentialLayer.Run w.Sym J}
  {f : Node J → DifferentialLayer.Vec w.Sym}

include h

private lemma announced {d} (hd : 0 < d) (v : b.Voices m n)
    (load : Load (b.score w d).stack z n f)
    (init : ∀ i : Slot J, i.succ ≤ n →
      (b.score w d).stack.init ∘ z.m i = Pi.single 2 (d⁻¹ • w.printZ (m i))) :
    b.Announced d m n z f := by
  refine ⟨load, fun {p} hp => ?_⟩
  have sum : w.padV (seed (b.score w d).stack z n) p =
    d⁻¹ • b.chord m n p.2 • asymptoticUnitVec 2 := by
    by_cases hx : p.2.1 ∈ w.W
    · have a : p ∈ w.S := ⟨hp, hx, trivial⟩
      rw [w.padV_apply _ hx, seed_sum (h.score hd).stackLaws, A.vec_sum,
        chord_on _ _ (h.mem a), Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have step : i.succ ≤ n := (Finset.mem_filter.mp hi).2
      rw [init i step, Pi.single_smul', ← World.vertical, A.vec_smul, A.vec_smul_const,
        h.vertical_eval (v i step).toNice a, mul_smul]
      exact smul_comm _ _ _
    · have off : p.2 ∉ b.S := fun h' => hx (h.W.symm ▸ h'.1)
      rw [w.padV_of_notMem _ hx, chord_off _ _ off, zero_smul, smul_zero]
  funext j
  rw [Score.badge, Score.covector, sum, Score.covUnscale]
  by_cases e : j = 2
  · simp [Score.diag, Banner.score, asymptoticUnitVec, e]
    field_simp [hd.ne']
  · simp [asymptoticUnitVec, e]

/-- The slots may feel force; only the launch-time trace of each symbol
is prescribed. -/
lemma forced (v : b.Voices m n)
    (load : Load (b.staff w).stack z n f)
    (init : ∀ i : Slot J, i.succ ≤ n →
      (b.staff w).stack.init ∘ z.m i = w.vertical (m i)) :
    b.Announced 1 m n z f :=
  h.announced one_pos v load fun i hi => (init i hi).trans (by rw [inv_one, one_smul]; rfl)

/-- Unforced, at depth d. -/
lemma deep {d} (hd : 0 < d) (v : b.Voices m n)
    (launch : ∀ i : Slot J, i.succ ≤ n → z.m i = Pi.single 2 (d⁻¹ • w.printZ (m i))) :
    b.Announced d m n z 0 := by
  have cov (i : Slot J) (hi : i.succ ≤ n) : (b.score w d).stack.LaunchCov i (z.m i) := by
    rw [launch i hi]
    exact (h.launch d (v i hi)).2
  exact h.announced hd v (Load.of_launch (h.score hd).stackLaws cov)
    fun i hi => (cov i hi).1.trans (launch i hi)

lemma unforced (v : b.Voices m n)
    (launch : ∀ i : Slot J, i.succ ≤ n → z.m i = w.vertical (m i)) :
    b.Announced 1 m n z 0 :=
  h.deep one_pos v fun i hi => (launch i hi).trans (by rw [inv_one, one_smul]; rfl)

section Restoration

open SupplementaryPaths (Motion)

variable [NearlyInternal.ColKernelTheory]
variable {stock : LayerSplice.Stock w.Sym} {t : Terms J}
variable {U : Set 𝓡} {τ : 𝓡} {Ω K : Set AsymptoticVector3}
variable {Y P : Motion} {π : AsymptoticVector3 → 𝓡}
  {H : 𝓡 → AsymptoticVector3 → AsymptoticVector3} {g : AsymptoticVector3 → AsymptoticVector3}

local notation "s" => b.staff w

/-- Given root success with the right root stress, the fully restored
leaf solves Euler at every phase shift, with the total scalar launch.
It leaves the exterior velocity undisturbed — the property needed for
exact accounting.

Here working at depth 1; keeping root correction, incident field
and force arbitrary. -/
theorem restore (wz : Weave (s).stack stock t z n)
    (a : b.Announced 1 m n z f)
    (time : w.U = U) (start : w.start = τ)
    (stage : Stage s Ω (U ×ˢ K)) (op : OpenRep Ω)
    (root : (s).Root z Y P)
    (anchor : EqOn (MovingDomain.freeze Y τ) g Ω)
    (size : ∀ p ∈ MovingDomain.along Y '' (U ×ˢ Ω), ‖p.2‖ ≤ 1)
    (act : Active U Ω τ (U ×ˢ K) (Function.uncurry H) Y
      (mute (w.padM ((s).stack.stress z 0))) (dz π) (mute (w.padV (f 0))))
    (β) :
    SupplementaryPaths.LaunchedMotion U Ω K τ g (fun x => b.total π m n (x, b.theta x + β))
      (sample (s).phase.theta β ((s).lay z Y n)) H
      (sample (s).phase.theta β (w.padV (f n))) ∧
    Undisturbed (U ×ˢ Ω) (U ×ˢ b.core) Y (sample (s).phase.theta β ((s).lay z Y n)) := by
  subst U τ
  have d : (s).d0 = 1 := rfl
  rw [← Score.physical_one d, ← Score.stressAt_one d] at act
  have play := (h.score one_pos).play wz a.load root act stage le_rfl β
  have e := play.euler wz.toDone
  rw [Score.physical_one d] at e
  have st := h.world.start
  refine ⟨{
    time := stage.openU
    start := st
    op := op
    inset := by simpa only [MovingDomain.fibre_prod_of_mem st] using e.inset w.start
    euler := e
    size := fun p hp => without_expected_type size _ (play.quiet.image.subset ⟨p, hp, rfl⟩)
    anchor := play.start.trans anchor
    launch := ?_
  }, play.quiet⟩
  have l := play.active.2
  rw [a.total st, MovingDomain.Starts, MovingDomain.fibre_prod_of_mem st] at l
  exact l

end Restoration
end Fits
end Banner
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
