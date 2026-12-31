module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PadSight
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.Predicts.PadPredicts
import OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge.PadSame

/-! Pad an entire fit -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge

open ArithmeticIntersections Arith ED Spec
open scoped Ac

open _root_.MeasureTheory Filter
open scoped Analysis.Langlands.Frobenius Topology

variable [Division] [FrameAPI]
    {G : Type} [Group G] [TopologicalSpace G]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        [MeasurableSpace V] [BorelSpace V]
    {q : TimeMode G} {d : Type} [Fintype d]
    {M : Model q d V} {S : Arith} [Full S] {s : Scalar S}
    {Q : S.B} {r : Label (Q ⊗ₒ Q) (Rotation V)} {F : Test Q d V}
    {ε ρ k : ℝ} {ν : Measure (Pair q d V)} {j : d} {t : TimeGroup G}
    {A : FramedList Q Unit (Columns q d V)}

variable {I : Type} {U : UFrame I}
    {R : Arith} [R.NeutralTensor] {L : PrimePlaces R} {m : PrimeMotion L G}
    {p : Passage U (fun _ => R) S} {P : I → R.N}
    {b : Bridge p (fun i => R.ofN (P i)) Q} {v : Place R}
    {D : Rod m P d (Columns q d V)}

def PadArrives (p : Passage U (fun _ => R) S) (X : I → R.Bundle) (k : ℝ) : Prop :=
  ∃ N : S.B, Bundle.Neutral N ∧ brank N = k ∧ Nonempty (Bridge p X N)

structure ValidRank (p : Passage U (fun _ => R) S) (v : Place R)
    (J : Padding I m false) (k : ℝ) : Prop where
  pos : 0 < k
  pin : PadArrives p (fun i => (m.twist false v (J.c i)).bundle (J.J i)) k
  move {z : I → TimeGroup G} {t} (h : Tendsto z U.f (𝓝 t)) :
    PadArrives p (fun i => (m.moved false v (J.c i) (z i)).bundle (J.J i)) k

variable {J : Padding I m false}

theorem Fits.pad [LiftRules p] (hf : Fits M s r F b v ε ρ D ν) (h : Ready M s r F)
    (hv : ValidRank p v J k) :
    Fits M s r F b v ε (ρ * k) (D.pad J) ν where
  pin := by
    obtain ⟨a, ha, he⟩ := hf.pin
    obtain ⟨N, hN, hk, ⟨c⟩⟩ := hv.pin
    have hn : 0 < brank N := hk.symm ▸ hv.pos
    exact ⟨fun j => (a j).pad (D.pairPin v J) c (projPads ((ha j).frame h) N hn),
      fun j => (ha j).pad h hN hn hk, fun j k => (he j k).pad _ c⟩
  move j z _ hz hc := by
    obtain ⟨a, ha⟩ := hf.move j hz hc
    obtain ⟨N, hN, hk, ⟨c⟩⟩ := hv.move hz
    have hn : 0 < brank N := hk.symm ▸ hv.pos
    exact ⟨a.pad (D.pairMove v J z) c (projPads (ha.frame h) N hn), ha.pad h hN hn hk⟩

omit [FrameAPI] [FiniteDimensional ℝ V] [BorelSpace V] [S.Full] in
theorem Fits.rho_pos [Nonempty d] (hf : Fits M s r F b v ε ρ D ν) : 0 < ρ := by
  obtain ⟨a, ha, -⟩ := hf.pin
  let j : d := Classical.ofNonempty
  rw [← (ha j).rank]
  exact (ha j).valid.horizontal.pos

end OAI.NumberTheory.Langlands.FundamentalCurve.FrameBridge
