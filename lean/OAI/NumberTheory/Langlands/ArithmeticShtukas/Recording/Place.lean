module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Placed

/-!
# Placement, one leg with arbitrary lag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording

open FundamentalCurve WireSys Filter

private def count : Option Unit ↪ Bool :=
  ⟨channel (), by rintro (_|_) (_|_) <;> simp [channel]⟩

private def recount : Bool ↪ Option Unit :=
  ⟨fun b => if b then some () else none, by decide⟩

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws]
  {L : T.Lock} {D W : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
  {r : Recording L D p}

set_option backward.isDefEq.respectTransparency.types false in
lemma Placed.single {I : Type} (U : UFrame I) (k : I → ℤ)
    {μ : (L.prod (Option Unit)).Spec W} {cross : W.Junction (fun _ : I => D)}
    (g : I → (L.prod (Option Unit)).Spec D)
    (lags : ∀ i, r.Lags 1 (fun _ => k i) (g i))
    (rel : ∀ {X} (x : (L.prod (Option Unit)).pred X),
      cross.rel (μ.sp x) (fun i => (g i).sp x)) :
    r.Placed μ 1 U cross (fun i _ => Cyc.base p (k i)) := by
  refine .stem (fun i _ => k i) () (fun _ => (L.reindex count).spec)
    (fun i => (g i).comp (L.reindex recount).spec) ?_ ?_ ?_ ?_
  · exact ⟨fun _ n => (n rfl).elim,fun _ _ n => (n rfl).elim⟩
  · refine Eventually.of_forall fun i j X x => ?_
    change L.reindex count (L.axis j x) = _
    rw [L.reindex_axis]
    cases j <;> simp [liftTurn,turn,count]

  · refine Eventually.of_forall fun i => ⟨?_,?_⟩
    · intro X x
      change (g i).sp (L.reindex recount (L.axis false x)) = _
      rw [L.reindex_axis,lags]
      simp [recount,turn]
    · intro X x
      change (g i).sp (L.reindex recount (L.axis true x)) = _
      rw [L.reindex_axis,lags]
      simp [recount,turn]
  · intro X x
    have e : L.reindex recount (L.reindex count x) = x := by
      change ((L.product.reindex recount).comp (L.product.reindex count)) x = _
      rw [← L.product.reindex_trans]
      have : count.trans recount = .refl _ := by ext j; cases j <;> simp [count,recount,channel]
      rw [this,L.product.reindex_refl]
      rfl
    change cross.rel _ (fun i => (g i).sp (L.reindex recount (L.reindex count x)))
    rw [e]; exact rel x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording
