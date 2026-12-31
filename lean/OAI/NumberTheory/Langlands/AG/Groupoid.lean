module

public import OAI.NumberTheory.Langlands.AG.Tensor
public import OAI.NumberTheory.Langlands.AG.GD.Arrows
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! # Groupoid WK -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory Space

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
  {s : Set X.Pt} {t : Set Y.Pt} {u : Set Z.Pt} {f : X ⟶ Y} {g : Y ⟶ Z}

@[ext] lemma Arrows.Map.ext {G : Arrows X} {H : Arrows Y} {a b : Arrows.Map f G H}
    (h : ∀ ⦃A B⦄ ⦃φ : A ⟶ B⦄ ⦃x y⦄ (i : G.arr φ x y), a.arr i = b.arr i) :
    a = b := by cases a; cases b; congr; funext; exact h _

namespace WK

lemma pullF_trans {G : Arrows X} {H : Arrows Y} {I : Arrows Z} (a : Arrows.Map f G H)
    (b : Arrows.Map g H I) (hf : ptMap f ⁻¹' t ⊆ s) (hg : ptMap g ⁻¹' u ⊆ t)
    (hfg : ptMap (f ≫ g) ⁻¹' u ⊆ s) (x : WK u I) :
    pullF (a.trans b) hfg x = pullF a hf (pullF b hg x) := by
  induction x using WK.inductionOn <;> simp [*]
  rfl

lemma pullF_id {G : Arrows X} (hs : ptMap (𝟙 X) ⁻¹' s ⊆ s) (x : WK s G) :
    pullF G.id hs x = x := by
  induction x using WK.inductionOn <;> simp [*]
  rfl

/-- Pullback -/
def pullG (a : G.Map H f) (h : ptMap f ⁻¹' t ⊆ s) :
    WK t H.steps →ₗ[ℚ] WK s G.steps := pullF a.steps h

lemma pullG_trans (a : G.Map H f) (b : H.Map I g)
    (hf : ptMap f ⁻¹' t ⊆ s) (hg : ptMap g ⁻¹' u ⊆ t)
    (hfg : ptMap (f ≫ g) ⁻¹' u ⊆ s) (x : WK u I.steps) :
    pullG (a.trans b) hfg x = pullG a hf (pullG b hg x) := pullF_trans a.steps b.steps hf hg hfg x

lemma pullG_refl (hs : ptMap (𝟙 X) ⁻¹' s ⊆ s) (x : WK s G.steps) :
    pullG G.refl hs x = x := pullF_id ..

@[simp] lemma pullG_of (a : G.Map H f) (h : ptMap f ⁻¹' t ⊆ s)
    {P : WPerf Y H.steps} (hp : P.Supp t) :
    pullG a h (of P hp) = of (P.pullF a.steps) (hp.pullF _ h) := pullF_of ..

lemma pullG_mul {s' s'' : Set X.Pt} {t' t'' : Set Y.Pt} (a : G.Map H f)
    (hs : ptMap f ⁻¹' t ⊆ s) (hs' : ptMap f ⁻¹' t' ⊆ s')
    (hs'' : ptMap f ⁻¹' t'' ⊆ s'') (h : s ∩ s' ⊆ s'') (h' : t ∩ t' ⊆ t'')
    (x : WK t H.steps) (y : WK t' H.steps) :
    pullG a hs'' (mul h' x y) = mul h (pullG a hs x) (pullG a hs' y) := pullF_mul ..

lemma pullG_one (a : G.Map H f) :
    pullG (t := Set.univ) a (Set.Subset.refl Set.univ) 1 = 1 := pullF_one ..

lemma over_id : ptMap (𝟙 X) ⁻¹' s ⊆ s := fun _ h => by simpa using h

def forget : WK s G.steps →ₗ[ℚ] WK s := pullF G.plainSteps over_id

lemma forget_pullG (a : G.Map H f) (h : ptMap f ⁻¹' t ⊆ s) (x : WK t H.steps) :
    forget (pullG a h x) = pull f h (forget x) := by
  rw [forget, forget, pullG, pull]
  rw [← pullF_trans _ _ _ _ h, ← pullF_trans _ _ _ _ h]
  have eq : G.plainSteps.trans a.steps = (Arrows.plainMap f).trans H.plainSteps := by
    apply Arrows.Map.ext
    intro _ _ _ _ _ _
    exact GD.Step.ext (a.map_id _)
  exact congrArg (fun a => pullF a h x) eq

def discrete : WK s (GD.discrete X).steps ≃ₗ[ℚ] WK s :=
  LinearEquiv.ofLinearMap forget (pullF (GD.backSteps X) over_id)
    (LinearMap.ext fun x =>
      (pullF_trans _ _ over_id over_id over_id x).symm.trans (pullF_id _ _))
    (by
      apply LinearMap.ext; intro x
      refine (pullF_trans _ _ over_id over_id over_id x).symm.trans ?_
      refine Eq.trans ?_ (pullF_id over_id _)
      exact congrArg (fun a => pullF a over_id x)
        (Arrows.Map.ext (fun _ _ _ _ _ _ => Subsingleton.elim _ _)))

end WK
end OAI.NumberTheory.Langlands.AG
