module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Bloom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Costs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.BasicReal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustPolyBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Polynomial bookkeeping at a regular fixed base

Specialize the singular-wave criterion (`Seed.polyWave`) to a single regular
equation, compared with itself at every scale. With the fixed-base
energy estimate this gives all the wave bounds needed by the polynomial
augmented theory. Thus the latter can be used also for ordinary hosts.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false

open scoped Accelerate

open StableAttractors.Extensions

open Wave Set
open Robust -- internal

theorem PolyWave_regular (K : Scale) (c : Source.Config) (s : Stage)
    (a : LinearEq ER.IdS) (hr : 2 ≤ c.r) (hs : s.Valid)
    (ha : COn 110 a s.D)
    (hp : Cyl.Periodic a s.L)
    (hg : ∀ x ∈ s.D, (a x).p.Good)
    (hb : ∀ x ∈ frontier s.D, Barrier s.D (a x).p.metric x)
    (hd : ∀ k ∈ testLevels c, Decay s.D s.L a k) :
    PolyWave K c s a := /-impl-/ by
  obtain ⟨_, h⟩ := invoice_const hs (ha.lower (by decide)) hp hg hb
  refine Seed.polyWave ?_ hr hd (h.energy_const K)
  have h6 : COn 6 a s.D := ha.lower (by decide)
  refine ⟨hs, ⟨ha, hp, hg, hb⟩, Ev.all ⟨h6, hp, hg, hb⟩, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hx.mono (fun hx => h6 _ hx), fun w hw => ?_⟩
    obtain ⟨_, _, hc⟩ := hs.period_cv (Function.Periodic.pds hp w)
      (fun _ hy => ((h6 _ hy).pds w (show (0 : ℕ∞) + _ ≤ _ by simpa using hw)).continuousAt) hx
    exact ⟨0, Scale.Bd.zero_iff.mpr (.of_ordinary hc.dom)⟩
  · simp only [replacePot_self]
    refine ⟨fun _ _ _ _ => ?_, fun z => ?_⟩
    · simp only [sub_self]
      exact Pw.zero
    obtain ⟨f, hf⟩ := exists_spine z (-(a z).p.d)
    refine ⟨f, hf, fun _ _ _ => ?_⟩
    simp only [sub_self, Prod.mk_zero_zero, smul_zero]
    exact Pw.zero
  · intro _ _ _ _ _
    simp only [Tame, replacePot_self, sub_self, Prod.mk_zero_zero]
    exact Pw.zero

/-- A fixed host is polynomial with respect to any scale. -/
theorem PolyHost.of_const {c : Source.Config} [c.Ready] {p : Play c}
    (h : p.Host) (K : Scale) : PolyHost K p.toStage p := /-impl-/ by
  have := PolyBase.large c
  have hj : 110 ≤ ((4*c.W : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 110 ≤ 4*c.W)
  exact ⟨PolyBase.of_const h K,
    PolyWave_regular K c _ _ (by omega) h.stage
      ((h.solves.alignedEqn_reg h.stage h.settings).lower hj)
      (h.solves.periodic.alignedEqn h.stage h.settings)
      (fun _ => h.solves.alignedEqn_good h.stage h.settings)
      (fun _ => h.solves.barrier h.stage h.settings h.out)
      (fun k hk => h.damped k hk.1 hk.2)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
