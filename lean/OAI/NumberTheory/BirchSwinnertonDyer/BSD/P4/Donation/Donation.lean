module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation.Donors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Integral

/-!
# The relative one-sided estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation
open Common _root_.CategoryTheory CategoryTheory Log Module Filter

variable {C : Context} (P : Pool C)

private lemma quotient (V : Primary) (p : Nat.Primes) (l : Dual ℚ_[p] (V.tangent p))
    {ι : Type} [Fintype ι] {b : Basis ι ℚ_[p] (V.dR p)}
    (h : (P.jetD V p).IntegralAt (C.R.fi p) b)
    (hu : ∀ i, ‖l (V.tan p (b i))‖ ≤ 1) :
    ((P.jetJ V p).row l).over (C.R.fi p) := by
  have hr : ((P.incJ V).finite p).over (C.R.fi p) := fun _ _ => C.R.af_aAQ_mem p _
  have hrp : (P.incJ V).finite p ≫ (P.projJ V).finite p = 𝟙 _ := by
    let F := Raw.baseChange C.R.W.aAQ ⋙ Raw.baseChange (C.R.af p)
    change F.map _ ≫ F.map _ = _
    rw [← F.map_comp, P.incJ_projJ, F.map_id]
    rfl
  have e : (P.projJ V).finite p ≫ (P.jetJ V p).row l =
      (P.jetD V p).row (l.comp (V.tan p)) := by
    apply (P.jetD V p).col_ext
    intro x
    rw [← Category.assoc,P.jetD_projJ,Columns.col_row,Columns.col_row]; rfl
  rw [← Category.id_comp ((P.jetJ V p).row l), ← hrp, Category.assoc, e]
  exact hr.comp (h.row_of_eval (fun i => (C.R.tower p).scalar_mem ⟨_,hu i⟩))

variable (Y : GS ℚ) [Y.IsSplitSemiAV]

lemma rows {ι : Type} [Fintype ι] (b : Basis ι ℚ Y.Lie)
    (h : ∀ᶠ p in cofinite, Captures p Y b) :
    ∀ᶠ p in cofinite, ∀ i, (((P.lieFrame Y b).fin p).row i).over (C.R.fi p) := by
  filter_upwards [h, Pool.stored_jetD C Y.primary] with p hp h i
  obtain ⟨_,_,e,s,t⟩ := h
  rw [Pool.lieFrame_fin_row,Pool.finLie_row_basis]
  refine quotient P Y.primary p _ (t P) ?_
  intro j
  rw [OneMotive.tangentBasis,OneMotive.cofLieChart_empty,Basis.coord_apply,Basis.map_repr]
  exact hp _ (s j) i

lemma plus (B : Basin) {ι : Type} [Fintype ι] {b : Basis ι ℚ Y.Lie}
    (h : ∀ᶠ p in cofinite, Captures p Y b) :
    Lambda.Plus (B.lambda Y) := by
  rw [B.lambda_eq, ← B.pool.lieFrame_val Y b]
  exact (B.pool.lieFrame Y b).plus (rows _ _ _ h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation
