module

public import OAI.NumberTheory.Langlands.AG.BuildTransport
public import OAI.NumberTheory.Langlands.AG.CarrierAPI
public import OAI.NumberTheory.Langlands.AG.GComparison
public import OAI.NumberTheory.Langlands.AG.QPPush

/-!
# BM library interface for constructing Chow theory
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

variable [ChowBM k]

variable (k) in
/-- Internal package of the BM part of the theory, including comparison
via models. Convenience for constructing the Biv layer. -/
class BMLibrary extends ModelBM k where
  laws : BMLaws (Space k)
  model : ChowModelAPI k
  carrier : CarrierAPI k
  cycles : letI := laws; CycleAPI k
  qpPush : QPPushAPI k
  comparison : GComparison k
  self_τ (X : Space k) [QP X] : τ (.self X) = G.rr X

attribute [scoped instance 100] BMLibrary.laws BMLibrary.model BMLibrary.carrier
  BMLibrary.cycles BMLibrary.qpPush BMLibrary.comparison

variable [BMLibrary k]

lemma self_τ (X : Space k) [QP X] (x : G.all X) :
    τ (.self X) x = G.rr X x := LinearMap.congr_fun (BMLibrary.self_τ X) x

/-- RR pushforward. -/
lemma rr_fwd [QP X] [QP Y] {f : X ⟶ Y} (hf : Proper f) (x : G.all X) :
    G.rr Y (fwd f x) = push f (G.rr X x) := by
  rw [← self_τ, ← self_τ]
  exact ((ModelArrow.self f).push hf.bproper x).symm

end ChowBuild
end OAI.NumberTheory.Langlands.AG
