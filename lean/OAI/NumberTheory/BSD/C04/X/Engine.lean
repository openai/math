module

public import OAI.NumberTheory.BSD.C04.D.Diagram
public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C04.ProbeLaw
public import OAI.NumberTheory.BSD.C04.First.Criterion
public import OAI.NumberTheory.BSD.C04.Canon.Pair
public import OAI.NumberTheory.BSD.Good

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04.X
open C02 RankCircuits.EC

def mass (b : GRW) : ℝ := b.W * (b.R : ℝ)^b.g

lemma mass_pos (b : GRW) : 0 < mass b :=
  mul_pos (Nat.cast_pos.mpr b.W_pos) (pow_pos (Nat.cast_pos.mpr b.R_pos) _)

structure Engine where
  A : GRW → ∀ K, CA K
  B : GRW → ∀ K, CA K
  pair (b K) : Pair (A b K) (B b K)
  z (E : Geo) (b K) : Probes b (A b K).L
  law (E b) : ∃ c : ℝ, 0 ≤ c ∧ ∀ K, ProbeLaw E c b (A b K) (z E b K)
  first (E) : ∃ c : ℝ, 0 ≤ c ∧ ∃ T : AgeError.Input,
    ∀ b {I : Type} (u : Ultrafilter I) [UFree u] (K : I → NF) (n : I → ℕ),
    High u K n →
    ∀ M : FirstModel u (fun i => A b (K i)) (fun _ => mass b),
    ∀ S : SpecSet M.a.L,
    FirstCriterion M.r₁ n (fun i (a : ProbeGen E b) => (z E b (K i)).eval a) S.flag →
    Nonempty (FirstDiagram E (goodPrimes E) c T b M.a S)

structure Session where
  I : Type
  u : Ultrafilter I
  [free : UFree u]
  K : I → NF
  he : Exhausts u K
  s : I → ℝ
  pos : ∀ i, 0 < s i

attribute [instance] Session.free

def Success (e : Engine) (b : GRW) (d : Session) (E : Geo) (c : ℝ) (T : AgeError.Output) :
    Prop :=
  ∃ C, GoodCuts d.u (fun i => e.B b (d.K i)) d.s C ∧
    ∃ M : SecondModel d.u (fun i => e.B b (d.K i)) (mass b) d.s C,
      Nonempty (SecondDiagram E (goodPrimes E) c T b M.a)

class TuneGap : Prop where
  run (e : Engine) (curves : Finset Geo) :
    ∃ d : GRW → Session, ∀ E ∈ curves,
    ∃ c : ℝ, 0 ≤ c ∧ ∃ T, ∀ b, Success e b (d b) E c T

end OAI.NumberTheory.BSD.C04.X
