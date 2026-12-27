module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Indices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Vertical
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Reading the localization triangle

A Leg diagram on places V consists of global to local arrows in complexes.
Inflate to
`loop product → compact → global → product → local`
on Tri V, using the fiber. We also do this in families (shape J × Leg V).
For finite V, this preserves strict comparisons by quasi-isomorphisms.
The comparisons produced don't just match the vertices and arrows: by
construction the map at the loop vertex is loop of that at product,
and the map at compact is induced by the square. Thus matching recovers
the localization triangle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

variable {V : Type}

namespace Leg
instance [Finite V] : Finite (Leg V) := by
  apply Finite.of_surjective (fun x : Option V ↦ x.elim star place)
  rintro (_ | v)
  · exact ⟨none,rfl⟩
  · exact ⟨some v,rfl⟩
end Leg

inductive Node (V : Type)
  | lag
  | compact
  | glob
  | allLoc
  | one (v : V)

inductive Node.Line : Node V → Node V → Type
  | inc : Line lag compact
  | pr : Line compact glob
  | res : Line glob allLoc
  | atOne (v : V) : Line allLoc (one v)

instance : Quiver (Node V) := ⟨Node.Line⟩

abbrev Tri (V : Type) := Paths (Node V)

attribute [local instance] Abelian.hasFiniteBiproducts
open CochainComplex.mappingFiber

/-- Product choice. -/
abbrev Palette (V : Type) (D : Type*) [Category* D] [Abelian D] :=
  ∀ f : V → CochainComplex D ℤ, LimitCone (Discrete.functor f)

variable {D : Type*} [Category* D] [Abelian D]

namespace Palette

def auto (V : Type) [Finite V] (D : Type*) [Category* D] [Abelian D] :
    Palette V D :=
  fun _ ↦ getLimitCone _

abbrev locals (X : ChDiagram (Leg V) D) (v : V) :=
  X.obj (.place v)

variable (P : Palette V D)

def prod (X : ChDiagram (Leg V) D) := (P (locals X)).cone.pt

def out (X : ChDiagram (Leg V) D) (v : V) :
    P.prod X ⟶ X.obj (.place v) :=
  (P (locals X)).cone.π.app ⟨v⟩

def lift {A : CochainComplex D ℤ} (X : ChDiagram (Leg V) D) (f : ∀ v, A ⟶ locals X v) :
    A ⟶ P.prod X :=
  (P _).isLimit.lift (Fan.mk _ f)


@[reassoc] lemma lift_out {A : CochainComplex D ℤ} (X : ChDiagram (Leg V) D)
    (f : ∀ v, A ⟶ locals X v) (v : V) :
    P.lift X f ≫ P.out X v = f v :=
  (P _).isLimit.fac (Fan.mk _ f) ⟨v⟩

variable {X Y : ChDiagram (Leg V) D}

lemma ext {A : CochainComplex D ℤ} {f g : A ⟶ P.prod X}
    (h : ∀ v, f ≫ P.out X v = g ≫ P.out X v) : f = g :=
  (P _).isLimit.hom_ext (fun v ↦ h v.as)

def loc (X : ChDiagram (Leg V) D) : X.obj .star ⟶ P.prod X :=
  P.lift X (fun v ↦ X.map (.loc v))

@[reassoc] lemma loc_out (v : V) :
    P.loc X ≫ P.out X v = X.map (.loc v) :=
  P.lift_out ..

def onto (f : X ⟶ Y) : P.prod X ⟶ P.prod Y :=
  P.lift Y (fun v ↦ P.out X v ≫ f.app (.place v))

@[reassoc] lemma onto_out (f : X ⟶ Y) (v : V) :
    P.onto f ≫ P.out Y v = P.out X v ≫ f.app (.place v) :=
  P.lift_out ..

@[reassoc] lemma loc_nat (f : X ⟶ Y) :
    f.app .star ≫ P.loc Y = P.loc X ≫ P.onto f :=
  P.ext (by intro; rw [Category.assoc, loc_out, Category.assoc, onto_out,
    loc_out_assoc, f.naturality])


@[simp] lemma onto_id : P.onto (𝟙 X) = 𝟙 _ :=
  P.ext (by simp [onto_out])

lemma onto_comp {Z : ChDiagram (Leg V) D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.onto (f ≫ g) = P.onto f ≫ P.onto g :=
  P.ext (by simp [onto_out, onto_out_assoc])


def obj (X : ChDiagram (Leg V) D) : Node V → CochainComplex D ℤ
  | .lag => loop (P.prod X)
  | .compact => mappingFiber (P.loc X)
  | .glob => X.obj .star
  | .allLoc => P.prod X
  | .one v => X.obj (.place v)

def diagram (X : ChDiagram (Leg V) D) : Node V ⥤q CochainComplex D ℤ where
  obj := P.obj X
  map
    | .inc => ι (P.loc X)
    | .pr => π (P.loc X)
    | .res => P.loc X
    | .atOne v => P.out X v

def app (f : X ⟶ Y) (i : Node V) : P.obj X i ⟶ P.obj Y i :=
  match i with
  | .lag => loopMap (P.onto f)
  | .compact => map _ _ _ _ (P.loc_nat f)
  | .glob => f.app .star
  | .allLoc => P.onto f
  | .one v => f.app (.place v)


lemma path_nat {C : Type*} [Category* C] (A B : Tri V ⥤ C)
    (a : ∀ i, A.obj i ⟶ B.obj i)
    (h : ∀ {i j : Node V} (s : i ⟶ j), A.map ((Paths.of _).map s) ≫ a ((Paths.of _).obj j) =
      a ((Paths.of _).obj i) ≫ B.map ((Paths.of _).map s)) :
    ∀ ⦃i j⦄ (s : i ⟶ j), A.map s ≫ a j = a i ≫ B.map s := by
  apply Paths.induction
  · simp
  · intro i j k f g v
    rw [A.map_comp, B.map_comp, Category.assoc, h, ← Category.assoc, v, Category.assoc]


lemma app_line (f : X ⟶ Y) {i j : Node V} (s : i ⟶ j) :
    (P.diagram X).map s ≫ P.app f j =
      P.app f i ≫ (P.diagram Y).map s := by
  cases s
  · change ι (P.loc X) ≫ map _ _ _ _ (P.loc_nat f) = loopMap (P.onto f) ≫ ι (P.loc Y)
    simp [ι, loopMap, ← mappingFiber.map_comp]
  · exact (map_π _ _ _ _ (P.loc_nat f)).symm
  · exact (P.loc_nat f).symm
  · exact (P.onto_out f _).symm


lemma app_id (i : Node V) : P.app (𝟙 X) i = 𝟙 _ := by
  cases i <;> simp [app, obj]

lemma app_comp {Z : ChDiagram (Leg V) D} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Node V) :
    P.app (f ≫ g) i = P.app f i ≫ P.app g i := by
  cases i <;> simp [app, obj, onto_comp, loopMap, ← mappingFiber.map_comp]

/-- Extend a localization diagram by its fiber triangle. -/
def inflate : ChDiagram (Leg V) D ⥤ ChDiagram (Tri V) D where
  obj X := Paths.lift (P.diagram X)
  map {X Y} f := {
    app := P.app f
    naturality := path_nat (Paths.lift (P.diagram X)) (Paths.lift (P.diagram Y)) (P.app f) (by
      intro i j s
      erw [Paths.lift_toPath, Paths.lift_toPath]
      exact P.app_line f s)
  }
  map_id X := NatTrans.ext (funext (P.app_id))
  map_comp f g := NatTrans.ext (funext (P.app_comp f g))

lemma edge (X : ChDiagram (Leg V) D) {i j : Node V} (s : i ⟶ j) :
    (P.inflate.obj X).map ((Paths.of _).map s) = (P.diagram X).map s :=
  Paths.lift_toPath ..


section
variable {E : Type*} [Category* E]

lemma iso_fans {A B : V → E} {M N : E} {a : ∀ i, M ⟶ A i} {b : ∀ i, N ⟶ B i}
    (h : IsLimit (Fan.mk _ a)) (k : IsLimit (Fan.mk _ b)) (f : M ⟶ N)
    (s : ∀ i, A i ⟶ B i) (hs : ∀ i, IsIso (s i)) (w : ∀ i, f ≫ b i = a i ≫ s i) :
    IsIso f := by
  let Z := Fan.mk N (fun i ↦ b i ≫ inv (s i))
  let g : N ⟶ M := h.lift Z
  have v (i) : g ≫ a i = b i ≫ inv (s i) := h.fac Z ⟨i⟩
  refine ⟨g,h.hom_ext (fun ⟨i⟩ ↦ ?_), k.hom_ext (fun ⟨i⟩ ↦ ?_)⟩
  · change (f ≫ g) ≫ a i = 𝟙 _ ≫ a i
    rw [Category.assoc, v, ← Category.assoc, w]; simp
  · change (g ≫ f) ≫ b i = 𝟙 _ ≫ b i
    rw [Category.assoc, w, ← Category.assoc, v]; simp


variable [Finite V] [Abelian E]

def mappedFan (F : CochainComplex D ℤ ⥤ E) [F.Additive] (X : ChDiagram (Leg V) D) :
    IsLimit (Fan.mk _ (fun v ↦ F.map (P.out X v))) :=
  Fan.isLimitMapConeEquiv F (locals X) (P _).cone (isLimitOfPreserves F (P _).isLimit)


lemma onto_iso (F : CochainComplex D ℤ ⥤ E) [F.Additive] (f : X ⟶ Y)
    (h : ∀ x, IsIso (F.map (f.app x))) : IsIso (F.map (P.onto f)) :=
  iso_fans (P.mappedFan F X) (P.mappedFan F Y) _
    (fun v ↦ F.map (f.app (.place v))) (fun _ ↦ h _)
    (fun v ↦ by rw [← F.map_comp, ← F.map_comp, P.onto_out])

end

variable [Finite V]

lemma onto_quasi (f : X ⟶ Y) (h : ∀ x, QuasiIso (f.app x)) : QuasiIso (P.onto f) :=
  ⟨fun i ↦ (quasiIsoAt_iff_isIso_homologyMap ..).mpr <|
    P.onto_iso (homologyFunctor D _ i) f (fun _ ↦ by
      change IsIso (homologyMap _ _)
      infer_instance)⟩

lemma inflate_quasi (f : X ⟶ Y) (h : ∀ x, QuasiIso (f.app x)) (i : Tri V) :
    QuasiIso ((P.inflate.map f).app i) := by
  have := P.onto_quasi f h
  cases i
  · exact (quasiIso_loopMap_iff _).mpr this
  · exact quasiIso_map _ _ _ _ (P.loc_nat f)
  · exact h _
  · exact this
  · exact h _


variable (J : Type*) [Category* J]

/-- Inflation in families. -/
def amplify : ChDiagram (J × Leg V) D ⥤ ChDiagram (J × Tri V) D :=
  Functor.curry ⋙ post J P.inflate ⋙ Functor.uncurry

variable {J}

lemma amplify_quasi {A B : ChDiagram (J × Leg V) D} (f : A ⟶ B)
    (h : ∀ x, QuasiIso (f.app x)) (z : J × Tri V) :
    QuasiIso (((P.amplify J).map f).app z) :=
  P.inflate_quasi ((Functor.curry.map f).app z.1) (fun x ↦ h (z.1,x)) z.2

lemma amplify_dq {A B : ChDiagram (J × Leg V) D} (d : DQRel A B) :
    DQRel ((P.amplify J).obj A) ((P.amplify J).obj B) := by
  induction d with
  | step f h => exact .step _ (P.amplify_quasi f h)
  | symm _ v => exact v.symm
  | trans _ _ v w => exact v.trans w

end Palette
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
