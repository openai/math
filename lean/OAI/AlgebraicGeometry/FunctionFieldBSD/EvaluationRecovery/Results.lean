module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Eval
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Symbols
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warps
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Expansion

/-! Results of evaluation: detection recovery properties. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf

variable {k C ι : Type} [Field k] {d q : ℕ}

namespace Detection

/-- The two recovery conditions of `Vacuum`. -/
structure Recovers [CommRing C] [Algebra k C]
    (s : Stage k C q) (S : Slot k C ι)
    {σ : Type} [Fintype σ] (v : σ → ι → C) : Prop where
  E_ind : ∀ n, 1 ≤ n → n ≤ q → ∀ c : s.Z → σ → k,
    (∑ z, ∑ a, c z a • (s.zeta z • v a) ∈ S.H ⊔ S.V ⊔ s.fil n) →
    ∀ z, s.wt z < n → ∀ a, c z a = 0
  recover : Recovery s S v

end Detection

class RecoveryLaw : Prop where
  recovers :
    ∀ [Panel.ExpansionLaw] {k ι : Type} [Field k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]
      {d q : ℕ} (B : Board k d q) {A T w : ℕ} (s : B.Symbols A)
      (E : (B.D (q*A)).TB ι)
      {σ : Type} [Fintype σ] (b : Module.Basis σ k ↥(E.sec (B.baseD (q*A))))
      (m : ι → ℤ),
      E.Neutral → B.EvalGood A T E →
      Fits m (q*A) w →
      Fits ((Warp.pair B.Q.pos).merge m) (q*A) w →
      Fits ((Warp.full B.Q.pos).merge m) (q*A) w →
      Detection.Recovers (s.stage T w) (B.slot T m w E)
        (fun a => tip m w (B.secExp E (b a)))

end OAI.AlgebraicGeometry.FunctionFieldBSD
