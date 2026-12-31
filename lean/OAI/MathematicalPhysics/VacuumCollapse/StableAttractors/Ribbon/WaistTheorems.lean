module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonWaistDisk

-- internal

/-!
# Annular waist: main theorems

Incoming data suitable for the solver; dispersion of the chief beam;
sharp readout of the fields in rotated coordinates on the hollow core.
Implementation Packet/Disk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

public section
noncomputable section

section
namespace Test
open ER

variable {P ι : Type} {N : ℕ}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι] [fι : Fintype ι]
  {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)}
  {a : ℋ (P → Ann N)} {lift : ℋ (P → Four ℂ)}

include fι

theorem incomingOK (hT : T.Shuttered) (hg : T.Geometry p g)
    (ha : T.AnnOK p a) (hl : T.LiftOK p lift) :
    T.IncomingOK p (fun v => (a v).incoming T.s (g v) (lift v)) := /-impl-/
  WC.incomingOK ⟨hT, hg, ha⟩ hl

theorem dispersed (hT : T.Shuttered) (hg : T.Geometry p g)
    (ha : T.AnnOK p a) (L : ℋ (Four ℂ)) :
    T.Dispersed (g p) ((g p).chief T.s ((a p).incoming T.s (g p) L)) := /-impl-/
  WC.dispersed ⟨hT, hg, ha⟩ L

/-- Local lensing and transverse jets on the hollow core. -/
theorem waist_est (hT : T.Shuttered) (hg : T.Geometry p g) (hf : T.Fermi p g)
    (ha : T.AnnOK p a) {Q : ℋ (P → Fields)}
    (hq : T.Strong p g (fun v => (a v).incoming T.s (g v) (lift v)) Q) :
    T.WaistEst p a (fun v => (g v).pX (a v).O (Q v)) ∧
    T.HollowEst p (fun v => (g v).hX (a v).O (Q v)) := /-impl-/ by
  have h : T.GoodWave p g a lift Q := ⟨⟨⟨hT, hg, ha⟩, hf⟩, hq⟩
  exact ⟨h.waist_est, h.hollow_est⟩

-- Remaining parameterized API also specialized to finite axes, for uniformity.

set_option linter.unusedSectionVars false

theorem AnnOK.mono (ha : T.AnnOK p a)
    {S : Test ι} (hK : T.K = S.K) (hs : Ev (T.s = S.s)) (hR : T.K.g.Dom T.R S.R)
    (hw : ∀ i, T.K.g.Dom (T.w 0 i) (S.w 0 i)) :
    S.AnnOK p a := /-impl-/ by
  refine ⟨ha.orth, ?_, ?_, ?_⟩
  · rw [← hK]; exact ha.w.cost hw
  · rw [← hK]; exact ha.O.cost hw
  · intro u hu
    unfold J; rw [← hK]
    have hx : T.Label u := by
      unfold Label at *
      evt [hs, hu]; rw [hs]; exact hu
    refine ((ha.c _ hx).cost ?_).mono ?_
    · rintro (i | i)
      · exact hw i
      · exact hR
    · exact Gauge.Dom.refl.congr_right (by evt [hs]; rw [hs])

theorem Agree.incoming (hT : T.Shuttered) (hg : T.Geometry p g)
    {g' : ℋ (P → Tube)} (he : T.Agree p g g') (N : ℕ) :
    Ev (∀ a : Ann N, ∀ L, a.incoming T.s (g p) L = a.incoming T.s (g' p) L) := /-impl-/
  he.same_incoming hT hg N

end Test
end

theorem Ann.early_zero {N : ℕ} (a : Ann N) {s : Span} (g : Tube) {y : X 3}
    (hr : 0 < s.r) (hy : s.r / 2 ≤ |y 0|) :
    a.early s g y = 0 := /-impl-/
  Test.early_vanish a g hr hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
