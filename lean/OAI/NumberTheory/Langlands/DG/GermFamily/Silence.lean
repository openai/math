module

public import OAI.NumberTheory.Langlands.DG.GermReflect
public import OAI.NumberTheory.Langlands.DG.GermFamily.Stable
public import OAI.NumberTheory.Langlands.DG.DGSeq
import OAI.NumberTheory.Langlands.DG.SeqPost
import OAI.NumberTheory.Langlands.DG.SeqTri

/-!
# Germ preserves null diagrams

With countably-complete filters, objects with telescope zero sent by
the diagonal still have telescope zero.
-/

public section
namespace OAI.NumberTheory.Langlands.DG.GermFamily

open CategoryTheory Filter
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj q

-- Performance with definitional equalities through .h and post.
set_option backward.isDefEq.lazyProjDelta false
variable (s : GermFamily) [CountableInterFilter s.l]

lemma silenceSeq [∀ i, Stable (s.C i)] (X : Diag seq s.P)
    (h : ∀ i, seq.IsNull (((s.p i).post seq).obj X)) :
    seq.IsNull ((s.q.post seq).obj X) := by
  rw [seq.isNull_iff_contract]
  intro Y
  obtain ⟨y,rfl⟩ := s.q_surj_obj Y
  have u i := seq.isNull_iff_contract.mp (h i) ((s.p i).obj y)
  constructor
  · intro f hf
    choose g e using fun n => s.q_h_surjective (X.ob n) y (f n)
    have a n := s.of_q_h (f := X.step n ≫ g (n+1)) (g := g n)
      (by rw [Functor.map_comp,← s.q.post_step,e,e]; exact hf n)
    intro n
    rw [← e]
    have z : s.q.h.map (g n) = s.q.h.map 0 := by
      refine s.q_h_glue ((eventually_countable_forall.mpr a).mono (fun i r => ?_))
      rw [Functor.map_zero]
      exact (u i).eq_zero (fun n => (s.p i).h.map (g n))
        (fun m => by rw [Strict.post_step,← Functor.map_comp]; exact r m) n
    exact z.trans (Functor.map_zero ..)
  · intro f
    choose g e using fun n => s.q_h_surjective (X.ob n) y (f n)
    choose b w using fun i => (u i).solve (fun n => (s.p i).h.map (g n))
    choose c k using fun n => DGCat.pi_hom_exists (X := X.ob n) (Y := y) (fun i => b i n)
    refine ⟨fun n => s.q.h.map (c n), fun n => ?_⟩
    rw [← e,s.q.post_step,← Functor.map_comp,← Functor.map_add]
    refine congrArg _ (DGCat.pi_hom_ext fun i => ?_)
    rw [Functor.map_add,Functor.map_comp,k,k]
    have v := w i n
    rw [Strict.post_step] at v
    exact v

lemma diagonalSeq {D : DGCat.{0}} [Stable D] {X : Diag seq D} (h : seq.IsNull X) :
    seq.IsNull (((s.diagonal D).post seq).obj X) := by
  rw [diagonal,Strict.comp_post]
  let (i : (s.cst D).I) : Stable ((s.cst D).C i) := inferInstanceAs (Stable D)
  apply silenceSeq
  intro i
  rw [← Strict.comp_obj, ← Strict.comp_post,
    show ((s.cst D).p i).comp (s.diagPi D) = .id D from Strict.proj_pi _ _,
    Strict.id_post]
  exact h

lemma silenceTwr [∀ i, Stable (s.C i)] (X : Diag twr s.P)
    (h : ∀ i, twr.IsNull (((s.p i).post twr).obj X)) :
    twr.IsNull ((s.q.post twr).obj X) := by
  rw [twr.isNull_iff_contract]
  intro Y
  obtain ⟨y,rfl⟩ := s.q_surj_obj Y
  have u i := twr.isNull_iff_contract.mp (h i) ((s.p i).obj y)
  constructor
  · intro f hf
    choose g e using fun n => s.q_h_surjective y (X.ob n) (f n)
    have a n := s.of_q_h (f := g (n+1) ≫ X.back n) (g := g n)
      (by rw [Functor.map_comp,← s.q.post_back,e,e]; exact hf n)
    intro n
    rw [← e]
    have z : s.q.h.map (g n) = s.q.h.map 0 := by
      refine s.q_h_glue ((eventually_countable_forall.mpr a).mono (fun i r => ?_))
      rw [Functor.map_zero]
      exact (u i).eq_zero (fun n => (s.p i).h.map (g n))
        (fun m => by rw [Strict.post_back,← Functor.map_comp]; exact r m) n
    exact z.trans (Functor.map_zero ..)
  · intro f
    choose g e using fun n => s.q_h_surjective y (X.ob n) (f n)
    choose b w using fun i => (u i).solve (fun n => (s.p i).h.map (g n))
    choose c k using fun n => DGCat.pi_hom_exists (X := y) (Y := X.ob n) (fun i => b i n)
    refine ⟨fun n => s.q.h.map (c n), fun n => ?_⟩
    rw [← e,s.q.post_back,← Functor.map_comp,← Functor.map_add]
    refine congrArg _ (DGCat.pi_hom_ext fun i => ?_)
    rw [Functor.map_add,Functor.map_comp,k,k]
    have v := w i n
    rw [Strict.post_back] at v
    exact v

lemma diagonalTwr {D : DGCat.{0}} [Stable D] {X : Diag twr D} (h : twr.IsNull X) :
    twr.IsNull (((s.diagonal D).post twr).obj X) := by
  rw [diagonal,Strict.comp_post]
  let (i : (s.cst D).I) : Stable ((s.cst D).C i) := inferInstanceAs (Stable D)
  apply silenceTwr
  intro i
  rw [← Strict.comp_obj, ← Strict.comp_post,
    show ((s.cst D).p i).comp (s.diagPi D) = .id D from Strict.proj_pi _ _,
    Strict.id_post]
  exact h

omit [CountableInterFilter s.l] in
lemma diagonal_zero {D : DGCat.{0}} {x y : D.Obj} (h : ∀ f : x ⟶ y, f = 0) :
    ∀ f : (s.diagonal D).obj x ⟶ (s.diagonal D).obj y, f = 0 := by
  intro f
  obtain ⟨g,rfl⟩ := (s.cst D).q_h_surjective ((s.diagPi D).obj x) ((s.diagPi D).obj y) f
  have z : g = 0 := DGCat.pi_hom_ext (fun i => by rw [Functor.map_zero]; exact h _)
  rw [z]; exact Functor.map_zero ..

end OAI.NumberTheory.Langlands.DG.GermFamily
