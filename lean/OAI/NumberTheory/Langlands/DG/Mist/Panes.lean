module

public import OAI.NumberTheory.Langlands.DG.Mist
import OAI.NumberTheory.Langlands.DG.GermFamily.Glass
import OAI.NumberTheory.Langlands.DG.Pointwise

/-! # Coherent mist comparisons on countable diagrams -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.DG.Mist
open _root_.CategoryTheory Filter

variable {D : DGCat.{0}} {K : Shape}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

variable (m : Mist)
local notation "S" => m.s D
local notation "δ" => Strict.post (m.mistPi D) K

private lemma peek_eq (i : m.I) (x : Diag K D) :
    (((S).p i).post K).obj ((δ).obj x) = x := by
  erw [← Strict.comp_obj, ← Strict.comp_post, show ((S).p i).comp (m.mistPi D) = Strict.id D
    from rfl, Strict.id_post]
  rfl

private lemma panes {x y : Diag K D} (l : K.Little)
    (u : m.I → ∀ v, x.ob v ≅ y.ob v)
    (t : ((S).q.post K).obj ((δ).obj x) ⟶ ((S).q.post K).obj ((δ).obj y))
    (h : ∀ v, atV t v = m.blend (fun i => (u i v).hom)) :
    ∀ᶠ i in m.l, ∃ f : x ≅ y, ∀ v, atV f.hom v = (u i v).hom := by
  obtain ⟨a,rfl⟩ := (S).post_h_surjective l t
  let r i := (((S).p i).post K).h.map a
  have ev v : ∀ᶠ i : m.I in m.l, atV (r i) v = (u i v).hom := by
    specialize h v
    rw [atV_post] at h
    refine ((S).of_q_h h).mono fun i e => ?_
    exact (atV_post ..).trans (e.trans (m.peek _ i))
  let := l.obj
  let := m.inter
  refine (eventually_countable_forall.mpr ev).mono ?_
  intro i hi
  let f : x ⟶ y := Aligned.adjust (r i) (m.peek_eq ..) (m.peek_eq ..)
  have vert v : atV f v = (u i v).hom :=
    ((Aligned.adj (r i) (m.peek_eq ..) (m.peek_eq ..)).vertex v).eq.trans (hi v)
  have : IsIso f := isIso_of_atV f (fun v => by rw [vert]; infer_instance)
  exact ⟨asIso f,vert⟩

private lemma delta_eq (F : Enh D D) (x : Diag K D) :
    ((m.melt D).comp F).comp x =
      ((S).q.post K).obj ((δ).obj (F.comp x)) := by
  rw [DGCat.Obj.comp_assoc,melt,Strict.enh_comp,mist,Strict.comp_post,Strict.comp_obj]

attribute [local irreducible] preMap

/-- An asymptotically compatible family out of a single enhanced
comparison induces diagram comparisons. -/
lemma shards {F G : Enh D D}
    (u : m.I → ∀ v, F.ob v ≅ G.ob v)
    (t : (m.melt D).comp F ⟶ (m.melt D).comp G)
    (h : ∀ v, atV t v = m.blend (fun i => (u i v).hom))
    (l : K.Little) (x : Diag K D) :
    ∀ᶠ i in m.l, ∃ f : F.comp x ≅ G.comp x, ∀ v, atV f.hom v = (u i (x.ob v)).hom := by
  refine m.panes (x := F.comp x) (y := G.comp x) l (fun i v => u i (x.ob v))
    (Aligned.adjust (preMap x t) (m.delta_eq ..) (m.delta_eq ..)) ?_
  intro v
  exact ((Aligned.adj (preMap x t) (m.delta_eq ..) (m.delta_eq ..)).vertex v).eq.trans
    ((atV_preMap ..).trans (h _))

end OAI.NumberTheory.Langlands.DG.Mist
