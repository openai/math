module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span

/-! # Extending morphisms along resolving spans -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.Graph.Rep
open CategoryTheory

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {G H : Graph} {x : G.Rep C} {u : H.Map G}

variable {F K : C ⥤ D} [F.Additive] [K.Additive]

@[reassoc] theorem Span.intertwine {i j} {f : x.obj i ⟶ x.obj j} (h : x.Span f)
    (a : x.post F ⟶ x.post K) :
    F.map f ≫ a.app j = a.app i ≫ K.map f := by
  induction h with
  | edge e => exact a.naturality e
  | id => simp
  | zero => simp
  | add _ _ p q => simp [p,q]
  | neg _ p => simp [p]
  | comp _ _ p q =>
    rw [F.map_comp,K.map_comp,Category.assoc,q,← Category.assoc,p,Category.assoc]
  | inv p _ ih =>
    rw [← cancel_epi (F.map p.hom),← Category.assoc,← Category.assoc,ih,
      Category.assoc]
    simp

namespace Resolves

variable (r : x.Resolves u)
include r

theorem post_ext {a b : x.post F ⟶ x.post K}
    (e : ∀ j, a.app (u.obj j) = b.app (u.obj j)) : a = b := by
  ext i
  obtain ⟨j,p,h⟩ := r.cover i
  rw [← cancel_epi (F.map p.hom),h.intertwine a,h.intertwine b,e]

theorem post_extend (a : (x.pre u).post F ⟶ (x.pre u).post K) :
    ∃ b : x.post F ⟶ x.post K, ∀ j, b.app (u.obj j) = a.app j := by
  choose l p h using r.cover
  let b (i) : F.obj (x.obj i) ⟶ K.obj (x.obj i) :=
    F.map (p i).inv ≫ a.app (l i) ≫ K.map (p i).hom
  have t (i) : F.map (p i).hom ≫ b i = a.app (l i) ≫ K.map (p i).hom := by simp [b]
  have go {k i} (f : x.obj (u.obj k) ⟶ x.obj i) (s : x.Span f) :
      F.map f ≫ b i = a.app k ≫ K.map f := by
    have g : (x.pre u).Span (i := k) (j := l i) (f ≫ (p i).inv) :=
      r.full (s.comp (.inv _ (h i)))
    unfold b
    rw [← Category.assoc,← F.map_comp,g.intertwine_assoc a,K.map_comp]
    simp
  refine ⟨⟨b,?_⟩, fun j => ?_⟩
  · intro i j e
    change F.map _ ≫ _ = _ ≫ K.map _
    rw [← cancel_epi (F.map (p i).hom),← Category.assoc,← Category.assoc _ (b i),t,
      ← F.map_comp,go _ ((h i).comp (.edge e)),K.map_comp,Category.assoc]
  · have z := go (k := j) _ (.id _)
    rw [F.map_id,K.map_id,Category.id_comp,Category.comp_id] at z
    exact z

theorem post_extend_iso (a : (x.pre u).post F ≅ (x.pre u).post K) :
    ∃ b : x.post F ≅ x.post K, ∀ j, b.hom.app (u.obj j) = a.hom.app j := by
  obtain ⟨f,p⟩ := r.post_extend a.hom
  obtain ⟨g,q⟩ := r.post_extend a.inv
  refine ⟨⟨f,g,r.post_ext fun i => ?_,r.post_ext fun i => ?_⟩,p⟩
  · change f.app _ ≫ g.app _ = _
    rw [p,q]
    exact (isoAt a i).hom_inv_id
  · change g.app _ ≫ f.app _ = _
    rw [q,p]
    exact (isoAt a i).inv_hom_id

end Resolves

end OAI.NumberTheory.Langlands.DG.Graph.Rep
