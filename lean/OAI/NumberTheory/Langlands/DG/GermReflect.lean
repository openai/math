module

public import OAI.NumberTheory.Langlands.DG.GermTransfer
public import OAI.NumberTheory.Langlands.DG.Restrict
import OAI.NumberTheory.Langlands.DG.DegInd
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Returning from the germ for diagrams

For a countable shape and countably complete proper filter, if two diagrams
become isomorphic (in H⁰) in the germ, they are isomorphic.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open CategoryTheory Filter

private lemma project_chain {A B : Ch} (F : Chain A B) (n) (x : A) :
    F (A.project n x) = B.project n (F x) := by
  induction x using Gr.induction with
  | add _ _ a b => simp only [map_add,a,b]
  | pure m x hx =>
    by_cases h : n = m
    · subst m
      rw [Gr.project_eq hx, Gr.project_eq (F.deg hx)]
    · rw [Gr.project_zero hx h, Gr.project_zero (F.deg hx) h, map_zero]

private lemma gr_split {A B : Ch} (F : Chain A B) (h : Function.Surjective F) :
    ∃ g : B →ₗ[ℚ] A, (∀ x, F (g x) = x) ∧ ∀ n x, Deg n x → Deg n (g x) := by
  obtain ⟨r,e⟩ := F.val.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  refine ⟨Gr.lift (fun n => A.project n ∘ₗ r ∘ₗ (B.piece n).subtype), ?_, ?_⟩
  · intro x
    induction x using Gr.induction with
    | pure n x hx =>
      have p : F (r x) = x := LinearMap.congr_fun e x
      rw [Gr.lift_apply _ hx]
      exact (project_chain F n (r x)).trans (by rw [p, Gr.project_eq hx])
    | add _ _ a b => rw [map_add,map_add,a,b]
  · intro n x hx
    rw [Gr.lift_apply _ hx]
    exact Gr.project_deg ..

private lemma post_lift {C D : DGCat.{0}} {K : Shape} (F : Strict C D)
    (h : ∀ x y, Function.Surjective (@F.map x y))
    {x y : Diag K C} (a : (K ⤇ D).hom ((F.post K).obj x) ((F.post K).obj y))
    {n} (d : Deg n a) :
    ∃ b : (K ⤇ C).hom x y, Deg n b ∧ (F.post K).map b = a := by
  choose g e r using fun i j => gr_split F.map (h (x.ob i) (y.ob j))
  let f := fun i j => g i j ∘ₗ Diag.eval (i := i) (j := j) a
  have df i j : OfDeg n (f i j) := fun {_ _} hx => r _ _ _ _ (Diag.deg_eval d hx)
  refine ⟨Diag.co.symm (Shape.mkCo (fun {i j} => f i j) n df), ?_, ?_⟩
  · exact Diag.deg_co_iff.mp (Shape.deg_co.mpr (fun {i j} => df i j))
  · exact Diag.hom_ext fun {i j} z => e i j (Diag.eval a z)

namespace Reflect
variable {I : Type} {A B : DGCat.{0}} {C : I → DGCat.{0}}
  (l : Filter I) (F : Strict A B) (p : ∀ i, Strict A (C i))

structure Spec : Prop where
  lift {x y} (a : B.hom (F.obj x) (F.obj y)) {n} (d : Deg n a) :
    ∃ b : A.hom x y, Deg n b ∧ F.map b = a
  eq {x y} (a b : A.hom x y) (e : F.map a = F.map b) :
    ∀ᶠ i in l, (p i).map a = (p i).map b

variable {l F p} (s : Spec l F p) {x y : A.Obj}
include s

private lemma cycle (f : B.Z (F.obj x) (F.obj y)) :
    ∃ a : A.hom x y, F.map a = f.1 ∧
      ∀ᶠ i in l, (p i).map a ∈ (C i).Z ((p i).obj x) ((p i).obj y) := by
  obtain ⟨a,d,e⟩ := s.lift f.1 f.2.1
  refine ⟨a,e,(s.eq ((A.hom ..).d a) 0 ?_).mono (fun i h =>
    ⟨(p i).map.deg d, by change ((C i).hom ..).d _ = 0; rw [Chain.d, h, map_zero]⟩)⟩
  rw [map_zero, ← Chain.d, e]
  exact f.2.2

private lemma zig {f : B.Z (F.obj x) (F.obj y)} {g : B.Z (F.obj y) (F.obj x)}
    {a : A.hom x y} {b : A.hom y x} (fa : F.map a = f.1) (fb : F.map b = g.1)
    (fg : B.π f ≫ B.π g = 𝟙 _) :
    ∀ᶠ i in l, ∀ h k, (C i).π ⟨(p i).map a,h⟩ ≫ (C i).π ⟨(p i).map b,k⟩ = 𝟙 _ := by
  rw [← B.π_zcomp, ← B.π_zid] at fg
  obtain ⟨t,d,w⟩ := B.π_eq_iff.mp fg
  obtain ⟨c,dc,rfl⟩ := s.lift t d
  have e : F.map ((A.hom x x).d c) = F.map (A.comp b a - A.id x) := by
    rw [← Chain.d, map_sub, Strict.map_comp, Strict.map_id, fa,fb]
    exact w
  refine (s.eq _ _ e).mono ?_
  intro i h _ _
  rw [← (C i).π_zcomp, ← (C i).π_zid]
  refine (C i).π_eq_iff.mpr ⟨(p i).map c, (p i).map.deg dc, ?_⟩
  rw [Chain.d, h, map_sub, Strict.map_comp, Strict.map_id]
  rfl

private lemma iso (e : F.obj x ≅ F.obj y) :
    ∀ᶠ i in l, Nonempty ((p i).obj x ≅ (p i).obj y) := by
  obtain ⟨f,g,m,n⟩ := e
  obtain ⟨f,rfl⟩ := B.π_surjective f
  obtain ⟨g,rfl⟩ := B.π_surjective g
  obtain ⟨_,fa,h⟩ := cycle s f
  obtain ⟨_,fb,k⟩ := cycle s g
  filter_upwards [h,k,zig s fa fb m, zig s fb fa n] with i p q r t
  exact ⟨⟨_,_,r p q, t q p⟩⟩

end Reflect

structure Shape.Little (K : Shape) : Prop where
  obj : Countable K.Obj
  edge (i j) : Countable (K.edge i j)

namespace GermFamily
variable (s : GermFamily)

lemma reflect_diag {K : Shape} [CountableInterFilter s.l] (h : K.Little) {x y : Diag K s.P}
    (e : (s.q.post K).obj x ≅ (s.q.post K).obj y) :
    ∀ᶠ i in s.l, Nonempty (((s.p i).post K).obj x ≅ ((s.p i).post K).obj y) := by
  let := h.obj
  let := h.edge
  refine Reflect.iso ⟨fun {_ _} a {_} d => post_lift s.q (s.q_surj_map) a d, ?_⟩ e
  intro x y a b h
  have w : ∀ᶠ i in s.l, ∀ v t (z : K.edge v t),
      (s.p i).map (Diag.eval a z) = (s.p i).map (Diag.eval b z) := by
    simp only [eventually_countable_forall]
    intro v t z
    exact (s.q_eq ..).mp (congrArg (fun f => Diag.eval f z) h)
  exact w.mono (fun i h => Diag.hom_ext (fun {v t} => h v t))

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

lemma from_diagonal [s.l.NeBot] {D : DGCat.{0}} {x y : D.Obj}
    (e : (s.diagonal D).obj x ≅ (s.diagonal D).obj y) : Nonempty (x ≅ y) := by
  let t := s.cst D
  change t.q.obj ((s.diagPi D).obj x) ≅ t.q.obj ((s.diagPi D).obj y) at e
  obtain ⟨f,h⟩ := t.q_h_surjective ((s.diagPi D).obj x) ((s.diagPi D).obj y) e.hom
  have w := t.reflect_iso f (by rw [h]; infer_instance)
  let : t.l.NeBot := inferInstanceAs s.l.NeBot
  obtain ⟨i,hi⟩ := w.exists
  exact ⟨@asIso _ _ _ _ ((t.p i).h.map f) hi⟩

lemma from_diagonal_post [s.l.NeBot] [CountableInterFilter s.l] {K : Shape} (h : K.Little)
    {D : DGCat.{0}} {x y : Diag K D}
    (e : Nonempty (((s.diagonal D).post K).obj x ≅ ((s.diagonal D).post K).obj y)) :
    Nonempty (x ≅ y) := by
  rw [diagonal, Strict.comp_post, Strict.comp_obj, Strict.comp_obj] at e
  let : (s.cst D).l.NeBot := inferInstanceAs s.l.NeBot
  let : CountableInterFilter (s.cst D).l := inferInstanceAs (CountableInterFilter s.l)
  obtain ⟨i,w⟩ := ((s.cst D).reflect_diag h e.some).exists
  rw [← Strict.comp_obj, ← Strict.comp_obj] at w
  rw [← Strict.comp_post, show ((s.cst D).p i).comp _ = Strict.id D from rfl, Strict.id_post] at w
  exact w

lemma q_h_glue {x y : s.P.Obj} {f g : x ⟶ y}
    (h : ∀ᶠ i in s.l, (s.p i).h.map f = (s.p i).h.map g) :
    s.q.h.map f = s.q.h.map g := by
  obtain ⟨f,rfl⟩ := s.P.π_surjective f
  obtain ⟨g,rfl⟩ := s.P.π_surjective g
  simp only [Strict.h_map_π] at h ⊢
  let R (i) := (s.C i).π ((s.p i).zmap f) = (s.C i).π ((s.p i).zmap g)
  have w i : ∃ t : (s.C i).hom (x i) (y i), Deg (-1) t ∧ (R i →
      ((s.C i).hom ..).d t = (s.p i).map f.1 - (s.p i).map g.1) := by
    by_cases e : R i
    · obtain ⟨t,d,m⟩ := (s.C i).π_eq_iff.mp e
      exact ⟨t,d,fun _ => m⟩
    · exact ⟨0,Deg.zero _ _,fun z => (e z).elim⟩
  choose t d m using w
  refine s.cat.π_eq_iff.mpr ⟨s.q.map (Gr.piMk t _ d),
    s.q.map.deg (Gr.deg_piMk ..),?_⟩
  change _ = s.q.map f.1 - s.q.map g.1
  erw [← map_sub, Chain.d, s.q_eq]
  exact h.mono m

end GermFamily
end OAI.NumberTheory.Langlands.DG
