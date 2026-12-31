module

public import OAI.NumberTheory.Langlands.DG.Shape.Hom.Move

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v w
open CategoryTheory Diag

variable {K L M : Shape} {C : DGCat.{u}} {D : DGCat.{v}} {E : DGCat.{w}}

/-- Extensionality of a strict functor targeting a diagram category. -/
theorem Diag.strict_ext {F G : Strict C (K ⤇ D)}
    (o : ∀ X, (F.obj X).ob = (G.obj X).ob)
    (t : ∀ X {i j} (a : K.edge i j), (F.obj X).on a ≍ (G.obj X).on a)
    (m : ∀ {X Y} (x : C.hom X Y) {i j} (a : K.edge i j),
      eval (F.map x) a ≍ eval (G.map x) a) : F = G := by
  have h (X) : F.obj X = G.obj X := Diag.ext (o X) (t X)
  exact Strict.ext h fun x => hom_heq (h _) (h _) (m x)

namespace Shape.Hom

variable (r : K.Hom L)

/-- Restriction of shape. -/
@[instance_reducible]
def pull (D : DGCat) : Strict (L ⤇ D) (K ⤇ D) := r.move (.id D)

theorem pull_ob (f : Diag L D) (i : K.Obj) :
    ((r.pull D).obj f).ob i = f.ob (r.obj i) := rfl

theorem pull_on (f : Diag L D) {i j} (a : K.edge i j) :
    ((r.pull D).obj f).on a = f.on (r.map a) :=
  r.move_on (.id D) f a

theorem eval_pull {f g : Diag L D} (x : (L ⤇ D).hom f g) {i j} (a : K.edge i j) :
    eval ((r.pull D).map x) a = eval x (r.map a) :=
  r.eval_move (.id D) x a

theorem pull_arm (f : Diag L D) {i j} {a : K.edge i j} (h : K.Arrow a) :
    ((r.pull D).obj f).arm h = f.arm (r.arrow h) :=
  congrArg D.π (Subtype.ext (r.pull_on _ _))

/-- Composition of shape maps. -/
@[instance_reducible]
def comp (s : L.Hom M) (r : K.Hom L) : K.Hom M where
  toHom := s.raw.comp r.raw
  inv a h _ g := by
    have e := r.inv a h ((s.pull _).obj g)
    rw [s.pull_arm] at e
    exact e

theorem move_comp (s : L.Hom M) (F : Strict C D) (G : Strict D E) :
    (s.comp r).move (G.comp F) = (r.move G).comp (s.move F) := by
  refine strict_ext (fun _ => rfl) ?_ ?_
  · intro x i j a
    rw [Strict.comp_obj,move_on,move_on,move_on]
    rfl
  · intro _ _ x i j a
    rw [Strict.comp_map,eval_move,eval_move,eval_move]
    rfl

theorem comp_pull (s : L.Hom M) (D : DGCat) :
    (s.comp r).pull D = (r.pull D).comp (s.pull D) :=
  move_comp r s (.id D) (.id D)

theorem id_pull (K : Shape) (D : DGCat) : (id K).pull D = .id _ := by
  refine strict_ext (fun _ => rfl) ?_ ?_
  · intro x i j a
    rw [pull_on]
    rfl
  · intro _ _ x i j a
    rw [eval_pull]
    rfl

theorem vert_move (F : Strict C D) (i : K.Obj) :
    (vert D i).comp (r.move F) = F.comp (vert C (r.obj i)) := by
  refine Strict.ext (fun _ => rfl) ?_
  intro _ _ x
  rw [Strict.comp_map,Strict.comp_map,vert_map,vert_map,eval_move,r.map_point]

theorem vert_pull (D : DGCat) (i : K.Obj) :
    (vert D i).comp (r.pull D) = vert D (r.obj i) :=
  vert_move r (.id D) i

theorem id_comp : (id L).comp r = r := rfl
theorem comp_id : r.comp (id K) = r := rfl
theorem comp_assoc {N : Shape} (t : M.Hom N) (s : L.Hom M) :
    (t.comp s).comp r = t.comp (s.comp r) := rfl

end Shape.Hom

namespace Strict

variable (F : Strict C D)

/-- Strict postcomposition. -/
@[instance_reducible]
def post (K : Shape) : Strict (K ⤇ C) (K ⤇ D) := (Shape.Hom.id K).move F

theorem post_ob (f : Diag K C) (i : K.Obj) :
    ((F.post K).obj f).ob i = F.obj (f.ob i) := rfl

theorem post_on (f : Diag K C) {i j} (a : K.edge i j) :
    ((F.post K).obj f).on a = F.map (f.on a) :=
  Shape.Hom.move_on (.id K) F f a

theorem eval_post {f g : Diag K C} (x : (K ⤇ C).hom f g) {i j} (a : K.edge i j) :
    eval ((F.post K).map x) a = F.map (eval x a) :=
  Shape.Hom.eval_move (.id K) F x a

theorem post_arm (f : Diag K C) {i j} {a : K.edge i j} (h : K.Arrow a) :
    ((F.post K).obj f).arm h = F.h.map (f.arm h) := by
  rw [DGCat.Obj.arm,DGCat.Obj.arm,h_map_π]
  exact congrArg D.π (Subtype.ext (F.post_on f a))

theorem comp_post (G : Strict D E) (K : Shape) :
    (G.comp F).post K = (G.post K).comp (F.post K) :=
  Shape.Hom.move_comp (.id K) (.id K) F G

theorem id_post (C : DGCat) (K : Shape) : (id C).post K = .id _ := Shape.Hom.id_pull K C

theorem post_pull (r : K.Hom L) :
    (F.post K).comp (r.pull C) = (r.pull D).comp (F.post L) := by
  have h : _ = r.move F :=
    (Shape.Hom.move_comp (.id K) r (.id C) F).symm
  exact h.trans (Shape.Hom.move_comp r (.id L) F (.id D))

theorem vert_post (i : K.Obj) :
    (vert D i).comp (F.post K) = F.comp (vert C i) :=
  Shape.Hom.vert_move (.id K) F i

end Strict
end OAI.NumberTheory.Langlands.DG
