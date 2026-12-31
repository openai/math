module

public import OAI.NumberTheory.Langlands.AG.Expansion
public import OAI.NumberTheory.Langlands.AG.Units
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-!
# Hauling an expansion through an equivalence
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory CategoryTheory.Limits
variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [HasPullbacks C]
  [ProperCancel C]
  {X Y T : C} {f : X ⟶ T} {g : Y ⟶ T} {u : X ⟶ Y} {α : Op f}
  {K : Type*} [Field K]
  {I : Type*} [Fintype I]

lemma Op.Expansion.haul {φ : A T →+* K}
    (hu : BEquiv u) (rg : BRep g) (w : u ≫ g = f)
    {s : I → (T ⟶ X)} {e : ∀ i, s i ≫ f = 𝟙 T}
    {t : I → (T ⟶ Y)} {d : ∀ i, t i ≫ g = 𝟙 T} {c}
    (h : Expansion φ (α.post u w) t d c)
    (hs : ∀ i, s i ≫ u = t i) :
    Expansion φ α s e c := by
  intro l hl
  have p := h.map ((thenAsₗ w).flip hu.op)
    (fun _ _ => (scale_thenAs hu.proper.rep rg w _ _ _).symm) l hl
  change l ((α.post u w).thenAs hu.op w) = ∑ i, c i * l ((point _ _).thenAs hu.op w) at p
  rw [post_thenEquiv rg] at p
  refine p.trans (Finset.sum_congr rfl fun i _ => ?_)
  have q : (point (s i) (e i)).post u w = point (t i) (d i) := by
    exact (point_post hu.proper rg w _ _ (by rw [Category.assoc,w,e])).trans
      (point_congr (hs i))
  rw [← q,post_thenEquiv rg]

variable {S X' Y' : C} {a : S ⟶ T} {x : X' ⟶ X} {y : Y' ⟶ Y}
  {f' : X' ⟶ S} {g' : Y' ⟶ S} {φ : A S →+* K}

lemma Op.Expansion.haul_base
    (hu : BEquiv u) (rg : BRep g) (w : u ≫ g = f)
    (P : IsPullback x f' f a) (Q : IsPullback y g' g a)
    {s : I → (S ⟶ X')} {e : ∀ i, s i ≫ f' = 𝟙 S}
    {t : I → (S ⟶ Y')} {d : ∀ i, t i ≫ g' = 𝟙 S} {c}
    (h : Expansion φ ((α.post u w).base Q) t d c)
    (hs : ∀ i, s i ≫ x ≫ u = t i ≫ y) :
    Expansion φ (α.base P) s e c := by
  obtain ⟨v,hv,z⟩ := Q.exists_lift (x ≫ u) f' (by rw [Category.assoc,w,P.w])
  have pv : IsPullback x v u y :=
    .of_bot (by rw [z,w]; exact P) hv.symm Q
  rw [post_base _ hu.proper rg Q pv z P] at h
  refine h.haul (hu.base pv) (rg.base Q) z fun i => Q.hom_ext ?_ ?_
  · rw [Category.assoc,hv,hs]
  · rw [Category.assoc,z,e,d]

end OAI.NumberTheory.Langlands.AG
