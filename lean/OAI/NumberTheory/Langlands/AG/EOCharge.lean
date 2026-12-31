module

public import OAI.NumberTheory.Langlands.AG.EO.Grading
public import OAI.NumberTheory.Langlands.AG.WKTest
public import OAI.NumberTheory.Langlands.AG.ChowCharge

/-!
# Equivariant charge with supports
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


open Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable {X Y Z : Space k}

lemma charge_base' [ChargeAPI k] {i : Z ⟶ X} {W : Space k} {j : W ⟶ Y}
    {f : Y ⟶ X} {g : W ⟶ Z} {s : Set X.Pt} {t : Set Y.Pt}
    (hi : Carries i s) (q : IsPullback g j i f) (e : ptMap f ⁻¹' s = t) (x : WK s) :
    (charge i s x).base q = charge j t (WK.pull f e.subset x) := by
  subst t; exact charge_base hi q x

namespace EO

open Langlands

variable {G : GD X} {H : GD Y} {s : Set X.Pt} {t : Set Y.Pt}

/-- Equivariant charge; use for closed support. -/
def charge : WK s G.steps →ₗ[ℚ] EO G s :=
  Classical.epsilon fun F => ∀ (T : Test G s) x,
    eval T (F x) = AG.charge (incl T.locus) T.locus (T.wk x)

variable [ChargeAPI k] [WK.StackAPI k]

lemma eval_charge (hs : IsClosed s) (T : Test G s) (x) :
    eval T (charge x) = AG.charge (incl T.locus) T.locus (T.wk x) := by
  let a (T : Test G s) := (AG.charge (incl T.locus) T.locus).comp T.wk
  have h (x) : Compatible (fun T => a T x) := by
    intro U V f o g q
    have e := q.flip.range_ptMap
    rw [incl, range_ptMap_onSet, incl, range_ptMap_onSet] at e
    dsimp only [a, LinearMap.comp_apply]
    rw [charge_base' (.of_closed (V.closed hs)) q e.symm, U.pull_wk o]
  let F : WK s G.steps →ₗ[ℚ] EO G s := {
    toFun x := mk _ (h x)
    map_add' _ _ := ext fun T => map_add (a T) _ _
    map_smul' _ _ := ext fun T => map_smul (a T) _ _
  }
  exact Classical.epsilon_spec (p := fun F : WK s G.steps →ₗ[ℚ] EO G s =>
    ∀ T x, eval T (F x) = a T x) ⟨F,fun _ _ => rfl⟩ T x

lemma op_charge (hs : IsClosed s) (x : WK s G.steps) :
    op (charge x) = AG.charge (incl s) s (WK.forget x) :=
  (eval_charge hs _ x).trans (congrArg _ (Test.wk_atlas x))

lemma pull_charge (hs : IsClosed s) {f : Y ⟶ X} (a : GD.Map H G f)
    (e : ptMap f ⁻¹' s = t) (x : WK s G.steps) :
    pull a e (charge x) = charge (WK.pullG a e.subset x) := by
  have ht : IsClosed t := e ▸ hs.preimage (continuous_ptMap f)
  exact ext fun T =>
    (eval_charge hs (T.post a e) x).trans
      ((eval_charge ht T _).trans (congrArg _ (T.wk_post a e x))).symm

end EO
end OAI.NumberTheory.Langlands.AG
