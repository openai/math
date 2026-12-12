module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.UniformBounds
public import OAI.AlgebraicGeometry.ZilberPink.Period.PairPlace
public import OAI.AlgebraicGeometry.ZilberPink.Period.FormPair

/-!
# Stability under pairing
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

section
variable (Z X Y : SystemData)

def restrictTangent (b : Branch Z X) (x : Z.X.H.Mark) (j : EmbeddingReturn Z.X.H) (v : Z.i → ℂ) : TangentData X.X.n :=
  atTangent X (b.send x) (b.jump j) (v ∘ b.cut)

structure Split (a : Branch Z X) (b : Branch Z Y) : Prop where
  idx : FI.of (X.X.n ⊕ Y.X.n) = Z.X.n
  same (x j v) :
    HEq ((restrictTangent Z X a x j v).sum (restrictTangent Z Y b x j v)) (atTangent Z x j v)

variable (k : FI) (e : k ≃ (X.i ⊕ Y.i))
local notation "d" => duo X.X.H Y.X.H

def left : Branch (X.pair Y k e) X where
  cut := e.symm ∘ Sum.inl
  send := (d).left.lift
  jump j := j.pass (d).left
  fields := by
    change _ ≤ (X.X.pair Y.X e).H.E
    rw [X.X.pair_E]
    exact le_sup_left
  pos x := X.X.pair_place_left Y.X e x
  here x h := ((X.X.pair_here Y.X e x).mp h).1
  spec _ := ⟨rfl,rfl,rfl⟩

def right : Branch (X.pair Y k e) Y where
  cut := e.symm ∘ Sum.inr
  send := (d).right.lift
  jump j := j.pass (d).right
  fields := by
    change _ ≤ (X.X.pair Y.X e).H.E
    rw [X.X.pair_E]
    exact le_sup_right
  pos x := X.X.pair_place_right Y.X e x
  here x h := ((X.X.pair_here Y.X e x).mp h).2
  spec _ := ⟨rfl,rfl,rfl⟩

lemma pair_split : Split _ X Y (left X Y k e) (right X Y k e) := by
  refine ⟨rfl, fun x j v => heq_of_eq ?_⟩
  let p := (X.X.pair Y.X e).place x
  have pl : p ∘ e.symm ∘ Sum.inl = _ := (left X Y k e).pos x
  have pr : p ∘ e.symm ∘ Sum.inr = _ := (right X Y k e).pos x
  simp only [TangentData.sum,restrictTangent,atTangent]
  congr 1
  · change ((j.pass (d).left).shot _).sum ((j.pass (d).right).shot _) = _
    erw [EmbeddingReturn.pass_shot,EmbeddingReturn.pass_shot]
    exact (j.shot_sum ..).symm
  · change _ = (X.X.ω.pair Y.X.ω e).atVec p v
    erw [Form.pair_atVec,pl,pr]
    rfl
end

variable [Tangent.Current]

lemma realizableData_split : ∀ᵂ M, ∀ (Z X Y : InternalSystem)
    (_ : ∃ (a : ★(Branch Z X)) (b : ★(Branch Z Y)), ☆(Split Z X Y a b)),
    RealizableData X → RealizableData Y → RealizableData Z := by
  eventually M =>
  rintro Z X Y ⟨a,b,h⟩ rx ry _ _
  obtain ⟨d,hx⟩ := rx
  obtain ⟨e,hy⟩ := ry
  refine ⟨max d e, ?_⟩
  intro S _ c g
  obtain ⟨u,cu⟩ := ‡child g a
  obtain ⟨v,cv⟩ := ‡child g b
  have := ‡indexWorld
  have := c.localComparison
  refine ‡pass (‡realizable_sum
    ((hx S c u).weaken cu.low (le_max_left ..))
    ((hy S c v).weaken cv.low (le_max_right ..))) ⟨?_,?_⟩
  · transfer [h]
    exact h.idx
  · intro p D
    have hu := cu.move p D
    have hv := cv.move p D
    transfer +merge [h,hu,hv]
    rw [hu.1,hu.2.1,hu.2.2,hv.1,hv.2.1,hv.2.2]
    exact h.same ..

theorem stable : DegreeEstimates.Stable RealizableData := by
  unfold DegreeEstimates.Stable
  eventually M =>
  intro X Y k e _ _ _ _
  refine ‡realizableData_split _ _ _ ?_
  transfer
  exact ⟨_,_,pair_split ..⟩

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
