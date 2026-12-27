module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Geo.Contracts

/-! ## The geometry-to-search certificate for a round -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open P2 SharedCat
open Filter Topology

variable {ι : Type}

def Stage.race [Fintype ι] {r : Round ι} (s : Stage r) : Geo.Race (WithBot ι) where
  N := r.N
  k := r.k
  T := s.T
  lam := s.Λ
  K := s.K
  spots := r.M
  center := r.center

namespace Round

/-- Generous constant covering the combinatorial errors in the geometry. -/
def geoConstant (ι : Type) : ℝ :=
  10000 * (Nat.factorial (Nat.card ι + 3) : ℝ)^2

lemma geoConstant_pos (ι : Type) : 0 < geoConstant ι := by
  have hp : 0 < (Nat.card ι + 3).factorial := Nat.factorial_pos _
  unfold geoConstant
  positivity

/-- Allowed errors in the geometry-to-search certificate. -/
def slack (r : Round ι) : ℝ := geoConstant ι * r.ε

lemma slack_pos (r : Round ι) : 0 < r.slack :=
  mul_pos (geoConstant_pos _) r.ε_pos

lemma tendsto_slack {α : Type*} {l : Filter α} {r : α → Round ι}
    (hk : Tendsto (fun n => (r n).k) l atTop) :
    Tendsto (fun n => (r n).slack) l (𝓝 0) := by
  have he : Tendsto (fun n => (r n).ε) l (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hk
  simpa [slack] using he.const_mul (geoConstant ι)

abbrev Certificate [LinearOrder ι] [Fintype ι]
    {X : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
    (r : Round ι) (Accept : Stage r → Score X → Prop) :=
  Geo.Certificate Stage.race Accept r.slack

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
