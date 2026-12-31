module

public import OAI.NumberTheory.Langlands.DG.Underlying
public import OAI.NumberTheory.Langlands.DG.Hull
import OAI.NumberTheory.Langlands.DG.ChangeCells
public import OAI.NumberTheory.Langlands.DG.Eff

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace cpx

open _root_.CategoryTheory Limits

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]

/-- Witness to clearing a cycle by forward translation, then precomposition. -/
def Pass (w : ∀ {a b : C}, (a ⟶ b) → Prop)
    (X : (cpx C).Obj) (a : C) (f : ∀ i, a ⟶ X.cell i) : Prop :=
  ∃ (y : X.idx → C)
    (η : ∀ i, X.cell i ⟶ y i) (d : ∀ i j, y i ⟶ y j)
    (a' t : C) (u : a ⟶ a') (v : t ⟶ a')
    (g : ∀ i, a' ⟶ y i) (z : ∀ i, t ⟶ y i),
    (∀ i j, ∑ k, d i k ≫ d k j = 0) ∧
    (∀ i j, X.shift i ≠ X.shift j + 1 → d i j = 0) ∧
    (∀ i, w (η i)) ∧
    (∀ i j, η i ≫ d i j = X.d i j ≫ η j) ∧
    w v ∧
    (∀ i, X.shift i ≠ 0 → g i = 0) ∧
    (∀ i, ∑ j, g j ≫ d j i = 0) ∧
    (∀ i, f i ≫ η i = u ≫ g i) ∧
    (∀ i, X.shift i ≠ 1 → z i = 0) ∧
    (∀ i, ∑ j, z j ≫ d j i = v ≫ g i)


private theorem formal {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (p : A ⥤ B) [p.Additive] {x x' t X Y : A}
    {f : x ⟶ X} {g : x' ⟶ Y} {u : x ⟶ x'} {v : t ⟶ x'} {η : X ⟶ Y}
    (w : f ≫ η = u ≫ g) (z : v ≫ g = 0)
    (v_unit : IsIso (p.map v)) (η_unit : IsIso (p.map η)) :
    p.map f = 0 := by
  have h : p.map g = 0 := by
    rw [← cancel_epi (p.map v),comp_zero,← p.map_comp,z,p.map_zero]
  rw [← cancel_mono (p.map η),zero_comp,← p.map_comp,w,p.map_comp,h,comp_zero]

theorem Cycle.after_along {X Y : (cpx C).Obj}
    (e : X.idx ≃ Y.idx) (sh : ∀ i, X.shift i = Y.shift (e i))
    (η : ∀ i, X.cell i ⟶ Y.cell (e i)) (w)
    {a k f g} (h : Cycle X k a f) (h' : Cycle Y k a g)
    (eq : ∀ i, f i ≫ η i = g (e i)) :
    h.cls ≫ (cpx C).π (along X Y e sh η w) = h'.cls := by
  change (cpx C).π _ ≫ _ = (cpx C).π _
  rw [← DGCat.π_zcomp]
  apply congrArg
  refine ent_ext fun _ i => ?_
  obtain ⟨i,rfl⟩ := e.surjective i
  rw [ent_along_comp]
  exact eq i


theorem Pass.eq_zero [MoritaLaw] {D : DGCat} [Stable D]
    {w : ∀ {a b : C}, (a ⟶ b) → Prop}
    {X a f} (t : Pass w X a f) (h : Cycle X 0 a f)
    (p : Enh (cpx C) D) (hw : ∀ {a b} (f : a ⟶ b), w f → IsIso (p.h.map ((ι C).map f))) :
    p.h.map h.cls = 0 := by
  obtain ⟨y,η,d,a',t,u,v,g,z,dd,grade,ok,comm,vok,g0,gs,eq,z0,zs⟩ := t
  let Y := mk X.idx y X.shift d grade dd
  have hg : Cycle Y 0 a' g := ⟨g0,gs⟩
  let η' := (cpx C).π (along X Y (Equiv.refl X.idx) (fun _ => rfl) η comm)
  have a : h.cls ≫ η' = (spot C 0).map u ≫ hg.cls := by
    rw [← Cycle.pre_cls]
    exact h.after_along _ _ _ _ (hg.pre u) eq
  have b : (spot C 0).map v ≫ hg.cls = 0 := by
    rw [← Cycle.pre_cls,Cycle.cls_zero]
    exact ⟨z,z0,zs⟩
  exact formal p.h a b (hw v vok)
    (isIso_along X y d grade dd η comm p (fun i => hw _ (ok i)))

end cpx
end OAI.NumberTheory.Langlands.DG
