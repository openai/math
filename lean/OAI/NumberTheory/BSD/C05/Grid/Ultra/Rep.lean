module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact

/-!
# Transport of diagrams

Entrywise compatibility with transport from a family of diagrams.
This is purely algebraic and only requires exactness for preservation of (left) exact sequences.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05

namespace Rep

variable {ι : Type*} {C : ι → Stage} {D : Stage} {Q : Shape}

/-- A link on diagrams: links at the objects, natural in all structure maps. -/
@[ext] structure Link (P : Transport C D) (X : ∀ i, Rep Q (C i)) (x : Rep Q D) where
  app (j) : P.Link (fun i => (X i).obj j) (x.obj j)
  rel_map {j k} (a) (h : Q.Has j a k) :
    (app j).relHom (app k) (fun i => (X i).map a h) (x.map a h)

variable {P : Transport C D} {X Y Z : ∀ i, Rep Q (C i)} {x y z : Rep Q D}

/-- Objectwise admission suffices to transport an entire diagram. -/
theorem exists_link (P : Transport C D) {X : ∀ i, Rep Q (C i)}
    (h : ∀ j, P.adm fun i => (X i).obj j) :
    ∃ x, Nonempty (Link P X x) := by
  let x : Rep Q D := {
    obj j := P.obj (h j)
    map {j k} a g := P.map (h j) (h k) (fun i => (X i).map a g)
    map_one j := by simp only [map_one, P.map_id]
    map_mul {_ k _ _ _} g g' := by
      simp only [map_mul _ g g', P.map_comp _ (h k)] }
  exact ⟨x, ⟨⟨fun j => P.root (h j), fun _ _ => P.root_rel_map _ _ _⟩⟩⟩

namespace Link

variable (l : Link P X x) (m : Link P Y y) (n : Link P Z z)

@[implicit_reducible]
def pre {R : Shape} (p : R.Hom Q) :
    Link P (fun i => (X i).pre p) (x.pre p) where
  app j := l.app (p.vtx j)
  rel_map _ g := l.rel_map _ (p.has g)

def mapHom (f : ∀ i, X i ⟶ᵣ Y i) : x ⟶ᵣ y where
  app j := (l.app j).map (m.app j) (fun i => (f i).app j)
  naturality {j k} a h :=
    let r v := (l.app v).rel_map (m.app v) (fun i => (f i).app v)
    ((r k).comp (l.rel_map a h)).congr_eq ((m.rel_map a h).comp (r j))
      fun i => (f i).naturality a h

theorem rel_mapHom (f : ∀ i, X i ⟶ᵣ Y i) (j) :
    (l.app j).relHom (m.app j) (fun i => (f i).app j) ((l.mapHom m f).app j) := rfl

def mapIso (e : ∀ i, X i ≅ᵣ Y i) : x ≅ᵣ y where
  app j := (l.app j).mapIso (m.app j) (fun i => (e i).app j)
  naturality := (l.mapHom m (fun i => (e i).hom)).naturality

theorem rel_mapIso (e : ∀ i, X i ≅ᵣ Y i) (j) :
    (l.app j).relIso (m.app j) (fun i => (e i).app j) ((l.mapIso m e).app j) := rfl

variable [P.Exact] {f : ∀ i, X i ⟶ᵣ Y i} {g : ∀ i, Y i ⟶ᵣ Z i}

theorem mapHom_lexact (h : ∀ i, (f i).LExact (g i)) :
    (l.mapHom m f).LExact (m.mapHom n g) := fun j =>
  ⟨(l.rel_mapHom m f j).injective fun i => (h i j).1,
   (l.rel_mapHom m f j).exact (m.rel_mapHom n g j) fun i => (h i j).2⟩

end Link
end Rep
end OAI.NumberTheory.BSD.C05
