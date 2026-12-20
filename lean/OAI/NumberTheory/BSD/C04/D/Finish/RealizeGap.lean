module

public import OAI.NumberTheory.BSD.C02.Assembly.Orchestra
public import OAI.NumberTheory.BSD.C04.Ambient.Model
public import OAI.NumberTheory.BSD.C04.Canon.Stage
public import OAI.NumberTheory.BSD.C04.D.Finish.Realization
public import OAI.NumberTheory.BSD.Central.Arith.Tests

public section

namespace OAI.NumberTheory.BSD.C04
open C02

class RealizeGap : Prop where
  make {ι : Type} (u : Ultrafilter ι) [UFree u] {K : ι → NF} (hK : Exhausts u K)
      {D : Sep.Schedule} {s : ι → Scale} (O : ∀ i, Orchestra D (s i).ent (K i))
      (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i) :
    ∃ S : ArithSys, S.A.TestsWith D ∧
      ∀ (a : ∀ i, (O i).S.F),
        let A := fun i => (O i).S.ca (a i)
        ∀ k C, (∀ i, (A i).ht (C i) ≠ ⊤) →
          ∀ (M : AmbientModel u A k μ C), Nonempty (Realization S M.a)

end OAI.NumberTheory.BSD.C04
