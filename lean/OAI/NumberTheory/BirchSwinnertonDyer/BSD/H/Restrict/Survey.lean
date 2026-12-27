module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prob.Broad
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Prize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Race

/-!
# Search estimate: interface

See `OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict.Round.Search` for the theorem.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict

open Prob P2 SharedCat Filter Topology Real
open scoped BigOperators

variable {ι : Type}

namespace Round

/-- Error budget in the search estimate. -/
def searchErr (r : Round ι) : ℝ := 100 * (r.D + 1) * r.slack

lemma tendsto_searchErr {α : Type*} {l : Filter α} {r : α → Round ι}
    (hk : Tendsto (fun n => (r n).k) l atTop) :
    Tendsto (fun n => (r n).searchErr) l (𝓝 0) := by
  simpa only [mul_zero,searchErr,D] using
    (tendsto_slack hk).const_mul (100 * (((Nat.card ι + 1 : ℕ) : ℝ) + 1))

end Round

variable [Fintype ι] {r : Round ι}

variable {X Y : Type} [CompleteLattice X] [MetricSpace X] [LengthLattice X] [CompleteSpace X]
  [CompleteLattice Y] [MetricSpace Y] [LengthLattice Y] [CompleteSpace Y]

/-- Cross expression used for the telescope of traces. -/
def crossAt (P : Y) (g g' : Score Y) (a t b : ℝ) : ℝ :=
  ((g.restrict P ⊔ Score.const a) ⊓ Score.const t).trace +
  (((g'.restrict P ⊔ Score.const t) ⊓ Score.const b).shift (-t)).trace

/-- Deficit of the cross term from the trivial upper bound. -/
def Stage.deficit (s : Stage r) (P : ℝ → Y)
    (g g' : Score Y) (a t b z : ℝ) :=
  (b * size (P z) -
   crossAt (P z) (g.scale s.Δ⁻¹) (g'.scale s.Δ⁻¹) a t b) / (exp (-z)*s.advance)

namespace Round

variable (r) (G : Score X → Score Y) (P : Stage r → ℝ → Y)

/-- Rank bounds from search, and averaged cross inequality. -/
structure Search : Prop where
  rank_lb : ∀ (s : Stage r) {z : ℝ}, |z| ≤ log r.L →
    1 - r.searchErr ≤ size (P s z) / (exp (-z)*s.advance)
  cross_lb : ∀ {f g : Score X} {a t b : ℝ}, a ≤ t → t ≤ b →
    (Score.const a ≤ f ∧ f ≤ Score.const b) →
    (Score.const a ≤ g ∧ g ≤ Score.const b) →
    ∃ loss : Stage r → ℝ, (∀ s, 0 ≤ loss s) ∧ (𝔼 s, loss s ≤ r.searchErr) ∧
      ∀ (s : Stage r) {z : ℝ}, |z| ≤ log r.L →
        b - (f ⊔ g).trace / r.W - (1 + |a| + |b|)*loss s ≤
          s.deficit (P s) (G f) (G g) a t b z

/-- Certificate should be supplied for this accept-predicate on sampled tests. -/
def Permit (s : Stage r) (f : Score X) : Prop :=
  f.Bounded ∧ ∀ z, ((G f).scale (√r.W)⁻¹).level (s.cut z) ≤ P s z

end Round
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Restrict
