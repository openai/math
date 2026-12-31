module

public import OAI.CategoryTheory.Langlands.Form.Transport
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod

/-!
# Cones of expressions

A cloud in a family of `TriCat` models is an object family represented as
the cone of a common expression in the generators.

* `Fraction.cloud`: for a common fraction, one can take the cone as well.
  Uses Schur elimination and the octahedral axiom.
* `Cloud.map`: a functor family respecting generators up to
  sums on objects and fractions on arrows preserves clouds.
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Form

open NumberTheory.Langlands

open _root_.CategoryTheory Limits
open scoped ZeroObject

section
variable {C D : TriCat}
  {A B X Y Z X' Y' Z' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}

/-- Is a cone of the given map. -/
def IsCone (f : X ⟶ Y) (Z : C) : Prop := ∃ g : Y ⟶ Z, C.tri f g

lemma exists_cone (f : X ⟶ Y) : ∃ Z, IsCone f Z := C.cone f

lemma IsCone.of_iso (h : IsCone f Z) (e : Z ≅ Z') : IsCone f Z' := by
  obtain ⟨g, t⟩ := h
  exact ⟨g ≫ e.hom, t.of_iso (.refl _) (.refl _) e⟩

lemma IsCone.iso (h : IsCone f Z) (h' : IsCone f Z') : Nonempty (Z ≅ Z') := by
  obtain ⟨_, t⟩ := h
  obtain ⟨_, t'⟩ := h'
  exact (t.cone_iso t').nonempty

lemma IsCone.conj (h : IsCone f Z) (a : X ≅ X') (b : Y ≅ Y')
    (w : f ≫ b.hom = a.hom ≫ f') : IsCone f' Z := by
  obtain ⟨g, t⟩ := h
  exact ⟨b.inv ≫ g, t.of_iso a b (.refl _) w⟩

lemma IsCone.map (h : IsCone f Z) {F : C ⥤ D} (hf : TriCat.Exact F) :
    IsCone (F.map f) (F.obj Z) := by
  obtain ⟨_, t⟩ := h
  exact ⟨_, hf t⟩

lemma isCone_biprod_iso (d : A ⟶ B) [IsIso d] :
    IsCone (biprod.map d f) Z ↔ IsCone f Z := by
  suffices H : ∀ U : C, IsCone (biprod.map d f) U → IsCone f U by
    refine ⟨H Z, fun h => ?_⟩
    obtain ⟨_, t⟩ := exists_cone (biprod.map d f)
    obtain ⟨e⟩ := (H _ t).iso h
    exact t.of_iso e
  rintro U ⟨g, t⟩
  have hcom : C.tri (biprod.inl ≫ biprod.map d f) biprod.snd :=
    (C.biprod_tri B Y).of_iso (asIso d).symm (.refl _) (.refl _)
  obtain ⟨a, b, h, h₁, -⟩ := (C.biprod_tri A X).oct t hcom
  have e : f = a := by simpa using biprod.inr ≫= h₁
  exact ⟨b, e.symm ▸ h⟩

lemma Reads.isCone {d : A ⟶ B} {l : X ⟶ B} {r : A ⟶ Y}
    (h : Reads d l r f) (k : IsCone f Z) :
    IsCone (Biprod.ofComponents d r (-l) 0) Z := by
  obtain ⟨L, R, e⟩ := h.gaussian
  have := h.1
  exact ((isCone_biprod_iso d).mpr k).conj L R.symm (by simp [← e])

end

section
variable {G : Type*} [Quiver G] {C D : TriCat} {x y : Term G}
  {M : G ⥤q C} {N : G ⥤q D} {Z : C}

lemma Expr.isConeMap (a : Expr x y)
    {F : C ⥤ D} (hf : TriCat.Exact F)
    (e : ∀ x, F.obj (M.obj x) ≅ N.obj x)
    (he : ∀ {x y : G} (f : x ⟶ y), F.map (M.map f) ≫ (e y).hom = (e x).hom ≫ N.map f)
    (h : IsCone (a.eval M) Z) :
    IsCone (a.eval N) (F.obj Z) := by
  have := hf.additive
  exact (h.map hf).conj _ _ (a.map_eval F e he)

lemma Expr.isConeReflect (a : Expr x y)
    {F : C ⥤ D} (hf : TriCat.Exact F) [F.Full] [F.Faithful]
    (e : ∀ x, F.obj (M.obj x) ≅ N.obj x)
    (he : ∀ {x y : G} (f : x ⟶ y), F.map (M.map f) ≫ (e y).hom = (e x).hom ≫ N.map f)
    (h : IsCone (a.eval N) (F.obj Z)) :
    IsCone (a.eval M) Z := by
  obtain ⟨_, k⟩ := exists_cone (a.eval M)
  obtain ⟨u⟩ := (a.isConeMap hf e he k).iso h
  exact k.of_iso (F.preimageIso u)

end

variable {G : Type*} [Quiver G] {I : Type*} {C : I → TriCat}

/-- One expression represents every family member. -/
def Cloud (M : ∀ i, G ⥤q C i) (Z : ∀ i, C i) : Prop :=
  ∃ (x y : Term G) (a : Expr x y), ∀ i, IsCone (a.eval (M i)) (Z i)

variable {M : ∀ i, G ⥤q C i} {Z : ∀ i, C i}

lemma Fraction.cloud {x y : Term G} {f : ∀ i, x.eval (M i) ⟶ y.eval (M i)}
    (h : Fraction M x y f) (k : ∀ i, IsCone (f i) (Z i)) : Cloud M Z := by
  obtain ⟨p, q, d, l, r, h⟩ := h
  refine ⟨_, _, .block d r (.neg l) .zero, fun i => ?_⟩
  rw [Expr.eval_block]
  exact (h i).isCone (k i)

namespace Cloud

lemma term (M : ∀ i, G ⥤q C i) (x : Term G) : Cloud M (fun i => x.eval (M i)) :=
  ⟨.zero, x, .zero, fun i => ⟨𝟙 _, (C i).id₂ _⟩⟩

lemma reindex (h : Cloud M Z) {J : Type*} (u : J → I) :
    Cloud (C := fun j => C (u j)) (fun j => M (u j)) (fun j => Z (u j)) := by
  obtain ⟨_, _, a, h⟩ := h
  exact ⟨_, _, a, fun j => h (u j)⟩

lemma of_iso (h : Cloud M Z) {Z' : ∀ i, C i} (e : ∀ i, Z i ≅ Z' i) : Cloud M Z' := by
  obtain ⟨_, _, a, h⟩ := h
  exact ⟨_, _, a, fun i => (h i).of_iso (e i)⟩

/-- Cloud transport criterion. Here `ρ` gives the action on vertices up to
the isomorphisms `e`; the action on arrows, conjugated by these,
must be by fractions across the whole family. -/
lemma map (h : Cloud M Z) {H : Type*} [Quiver H] {D : I → TriCat}
    (N : ∀ i, H ⥤q D i)
    (F : ∀ i, C i ⥤ D i) (hf : ∀ i, TriCat.Exact (F i))
    (ρ : G → Term H)
    (e : ∀ i x, (F i).obj ((M i).obj x) ≅ (ρ x).eval (N i))
    (he : ∀ {x y : G} (f : x ⟶ y), Fraction N (ρ x) (ρ y)
      (fun i => (e i x).inv ≫ (F i).map ((M i).map f) ≫ (e i y).hom)) :
    Cloud N (fun i => (F i).obj (Z i)) := by
  let σ (i : I) {x y : G} (f : x ⟶ y) :=
    (e i x).inv ≫ (F i).map ((M i).map f) ≫ (e i y).hom
  obtain ⟨_, _, a, h⟩ := h
  refine (Fraction.subEval ρ N σ he a).cloud (fun i => ?_)
  have := (hf i).additive
  exact ((h i).map (hf i)).conj _ _
    (a.map_subEval ρ (N i) (σ i) (F i) (e i) (by simp [σ]))


lemma reflect {D : I → TriCat} {N : ∀ i, G ⥤q D i}
    (F : ∀ i, C i ⥤ D i) (hf : ∀ i, TriCat.Exact (F i))
    [∀ i, (F i).Full] [∀ i, (F i).Faithful]
    (e : ∀ i x, (F i).obj ((M i).obj x) ≅ (N i).obj x)
    (he : ∀ i {x y : G} (f : x ⟶ y),
      (F i).map ((M i).map f) ≫ (e i y).hom = (e i x).hom ≫ (N i).map f)
    (h : Cloud N (fun i => (F i).obj (Z i))) :
    Cloud M Z := by
  obtain ⟨_, _, a, h⟩ := h
  exact ⟨_, _, a, fun i => a.isConeReflect (hf i) (e i) (he i) (h i)⟩

end Cloud
end OAI.CategoryTheory.Langlands.Form
