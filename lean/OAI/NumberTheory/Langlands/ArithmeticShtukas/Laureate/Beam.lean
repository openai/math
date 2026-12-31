module

public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Signals: squares with unspecified exit path
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG

open DG.Brand

variable {C : Type} [Category C] {M : Type} {X Y X' Y' X'' Y'' : C}
variable {f : M → (X ⟶ Y)} {g : M → (X' ⟶ Y')} {k : M → (X'' ⟶ Y'')}
variable {u v : Brand C}

/-- Compatible families, given an entry path. -/
def Beam (u : Brand C) (f : M → (X ⟶ Y)) (g : M → (X' ⟶ Y')) :=
  Fits u X X' ∧ ∃ w, Fits w Y Y' ∧ ∀ i, Across u w (f i) (g i)

abbrev Flash (u : Brand C) (a : X ⟶ Y) (b : X' ⟶ Y') :=
  Beam u (fun _ : Unit => a) (fun _ => b)

namespace Beam

lemma out (h : Beam u f g) : Nonempty (Y ≅ Y') :=
  ⟨h.2.choose_spec.1.iso⟩

lemma trans (h : Beam u f g) (s : Beam v g k) : Beam (u * v) f k :=
  let ⟨a,_,b,r⟩ := h
  let ⟨a',_,b',r'⟩ := s
  ⟨a.trans a',_,b.trans b',fun i => (r i).trans (r' i)⟩

lemma symm (h : Beam u f g) : Beam u⁻¹ g f :=
  let ⟨a,_,b,r⟩ := h
  ⟨a.symm,_,b.symm,fun i => (r i).symm⟩

lemma map (h : Beam u f g) {D : Type} [Category D] (F : C ⥤ D) :
    Beam (Brand.map F u) (fun i => F.map (f i)) (fun i => F.map (g i)) :=
  let ⟨a,_,b,r⟩ := h
  ⟨a.map _,_,b.map _,fun i => (r i).map F⟩

lemma pre {p : X'' ⟶ X} {q : Y'' ⟶ X'} (h : Beam u f g) (s : Across v u p q) :
    Beam v (fun i => p ≫ f i) (fun i => q ≫ g i) :=
  let ⟨_,_,b,r⟩ := h
  ⟨s.left,_,b,fun i => s.comp (r i)⟩

end Beam

namespace Flash

variable {a : X ⟶ Y} {b : X' ⟶ Y'} {c : X'' ⟶ Y''}

lemma of_across (h : Across u v a b) : Flash u a b :=
  ⟨h.left,_,h.right,fun _ => h⟩

lemma trans (h : Flash u a b) (s : Flash v b c) : Flash (u * v) a c := Beam.trans h s

lemma then_across {w} (h : Flash u a b) (s : Across v w b c) : Flash (u * v) a c :=
  h.trans (of_across s)

lemma after {w} (h : Flash u b c) (s : Across v w a b) : Flash (v * u) a c :=
  (of_across s).trans h

lemma pre {p : X'' ⟶ X} {q : Y'' ⟶ X'} (h : Flash u a b) (s : Across v u p q) :
    Flash v (p ≫ a) (q ≫ b) := Beam.pre h s

end Flash

section

variable {D : DGCat.{0}} {E : DGCat.{0}}

lemma Beam.push {X Y X' Y' : D.Obj}
    {f : M → (X ⟶ Y)} {g : M → (X' ⟶ Y')} {u}
    (h : Beam u f g) (F : Enh D E) :
    Beam (Brand.push F u) (fun i => F.h.map (f i)) (fun i => F.h.map (g i)) :=
  h.map _

lemma beamVertex {F G : Enh D E} {w} (h : Fits w F G)
    {X Y : D.Obj} (f : M → (X ⟶ Y)) :
    Beam (vertex X w) (fun i => F.h.map (f i)) (fun i => G.h.map (f i)) :=
  ⟨h.vertex _,_,h.vertex _,fun i => vertex_natural h (f i)⟩

end

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
