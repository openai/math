module

public import OAI.NumberTheory.Langlands.Law.Descends
public import OAI.NumberTheory.Langlands.Calibration.Overlap
import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
import OAI.NumberTheory.Langlands.Calibration.Floor
import OAI.NumberTheory.Langlands.Law.TreeClosure

/-!
# Compatible cohomological poses

Lean's center-only probe criterion agrees exactly with existence of
a descended compatible cohomological representation in a neutral step.
In particular this characterizes the floor condition in
`pair:fast`, not requiring dg chart realizations for that floor.

As elsewhere, `Law.IsBalanced` for an observation means the equality
of external laws, including external coefficients beyond the two-way
diagrams' slots: see `Law.twoWays_iff` in `Law.TwoWays`.
`Descends.uniform` is the uniformity over bounded coefficients.
`FitsModel` is lengths and exactness.

Rank recursion: the rank agrees with that of any nonnegative
arrow rhythm satisfying the triangle equalities; see `Rhythm.unique`
for the recursion, used here for uniqueness of external law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Calibration

open Law

variable [Serre.Available.{0}]
  {C : TriCat.{0}} {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {I J : Type} {U : UFrame I} {V : UFrame J}

structure Pose (S : ActionA C.ac A) (w : C → ℝ) (F : AF C.ac (Step U A)) : Prop where
  fits : FitsModel F w
  balances : IsBalanced S (observe F (U.rankedDiag A))
  descends : Descends (observe F (U.rankedDiag A)) F

def Posed (S : ActionA C.ac A) (w : C → ℝ) : Prop :=
  ∃ (I : Type) (U : UFrame I) (F : AF C.ac (Step U A)), Pose S w F

variable {S : ActionA C.ac A} {w : C → ℝ} {F : AF C.ac (Step U A)}

private theorem cohom_iff : Cohomological (observe F (U.rankedDiag A)) ↔ F.Cohom :=
  cohom_pull_iff ((ActionA.regular _).restrict (U.rankedDiagT A)) F

theorem Posed.probe (p : Posed S w) (b : Bounded w) : Probe S w := by
  obtain ⟨_, U, F, k⟩ := p
  exact ⟨b, _, ⟨⟨step_realizable F, k.balances⟩, cohom_iff.mpr k.fits.1,
    fun X => (observe_mass F (U.rankedDiagT A) _).trans (k.fits.2 X)⟩⟩

theorem Pose.unique {G : AF C.ac (Step V A)} (p : Pose S w F) (q : Pose S w G)
    (b : Bounded w) :
    observe F (U.rankedDiag A) = observe G (V.rankedDiag A) := by
  funext t
  erw [p.balances, q.balances, observe_rk F (U.rankedDiagT A),
    observe_rk G (V.rankedDiagT A)]
  obtain ⟨_, _, h⟩ := C.cone (t.pair S).untri
  exact p.fits.rhythm.unique q.fits.rhythm b
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) h h

variable [AllLengths A] [QLinear A]

theorem Probe.posed (p : Probe S w) (seed : HasSeed A) : Posed S w := by
  obtain ⟨L, h⟩ := p.exists_witness
  obtain ⟨I,U,F,_,d⟩ := h.compatible.realizable.descends seed
  obtain rfl := d.observe
  refine ⟨I, U, F, ⟨⟨cohom_iff.mp h.cohom, fun X => ?_⟩, h.compatible.balanced, d⟩⟩
  exact (observe_mass F (U.rankedDiagT A) _).symm.trans (h.mass X)

/-- Direct floor criterion. -/
theorem floor_probe_iff (seed : HasSeed A) (Q : Price C) (x : ℝ) :
    Probe S (Q.r x) ↔ Posed S (Q.r x) :=
  ⟨(·.posed seed), (·.probe (floor_supported Q x).bounded)⟩

end OAI.NumberTheory.Langlands.Calibration
