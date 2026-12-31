module

public import OAI.NumberTheory.Langlands.DG.SeqBind
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverBox

/-!
# Boards for detecting arrows

The pelican (joint kernel traveler) tests transformations at generators
and at tail ticks. We treat both as vertices in graphs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory DG

/-- A graph of evaluations. -/
structure Rail (C D : DGCat.{0}) where
  shape : Graph
  see : shape.Obj → C.Obj ⥤ D.Obj
  jump : ∀ {i j}, shape.edge i j → (see i ⟶ see j)
  add (i) : (see i).Additive

namespace Rail

attribute [instance] add

variable {C D E : DGCat.{0}}
variable (r : Rail C D) (s : Rail D E)

abbrev spot (x : C.Obj) (i) := (r.see i).obj x

structure Focus (x y : C.Obj) : Prop where
  ext {u v : x ⟶ y} :
    (∀ i, (r.see i).map u = (r.see i).map v) → u = v
  lift (f : ∀ i, r.spot x i ⟶ r.spot y i)
      (nat : ∀ {i j} (e : r.shape.edge i j),
        (r.jump e).app x ≫ f j = f i ≫ (r.jump e).app y) :
    ∃ u : x ⟶ y, ∀ i, (r.see i).map u = f i
  noNeg : C.NoNeg x y

@[instance_reducible] def comp : Rail C E where
  shape := r.shape.box s.shape
  see i := r.see i.1 ⋙ s.see i.2
  jump e := match e with
    | Graph.BoxEdge.horizontal e j => Functor.whiskerRight (r.jump e) (s.see j)
    | Graph.BoxEdge.vertical i e => Functor.whiskerLeft (r.see i) (s.jump e)
  add _ := by infer_instance


variable {r s}

theorem Focus.comp {x y : C.Obj} (h : r.Focus x y)
    (k : ∀ i j, s.Focus (r.spot x i) (r.spot y j)) : (r.comp s).Focus x y where
  ext e := h.ext (fun i => (k i i).ext (fun j => e (i,j)))
  lift f nat := by
    choose u hu using fun i => (k i i).lift (fun j => f (i,j))
      (fun e => nat (Graph.BoxEdge.vertical i e))
    obtain ⟨a,t⟩ := h.lift u (fun {i j} e => (k i j).ext fun l => by
      rw [Functor.map_comp,Functor.map_comp,hu,hu]
      exact nat (Graph.BoxEdge.horizontal e l))
    exact ⟨a,fun ⟨i,j⟩ => by
      change (s.see j).map ((r.see i).map a) = _
      rw [t]
      exact hu i j⟩
  noNeg := h.noNeg

/-- Single-position board. -/
@[instance_reducible] def single (C : DGCat.{0}) : Rail C C where
  shape := ⟨Unit,fun _ _ => Empty⟩
  see _ := 𝟭 _
  jump e := Empty.elim e
  add _ := by infer_instance

theorem focus_single {x y : C.Obj} (h : C.NoNeg x y) : (single C).Focus x y where
  ext e := e ()
  lift f _ := ⟨f (),fun _ => rfl⟩
  noNeg := h


variable {A : Type} [SmallCategory A]

/-- Observe functors at generators. -/
@[instance_reducible] def atGen (g : A ⥤ C.Obj) (D : DGCat.{0}) : Rail (C ⇉ D) D where
  shape := ⟨A,fun x y => x ⟶ y⟩
  see a := (vert D (K := C.bar) (g.obj a)).h
  jump f :=
    { app := fun x => x.h.map (g.map f)
      naturality := fun _ _ α => (atV_nat α _).symm }
  add _ := by infer_instance

theorem focus_atGen {g : A ⥤ C.Obj} {x y : Enh C D}
    (h : Ties g x y) : (atGen g D).Focus x y where
  ext e := h.ext e
  lift f n := h.lift ⟨f,fun _ _ => n⟩
  noNeg := h.noNeg

end Rail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
