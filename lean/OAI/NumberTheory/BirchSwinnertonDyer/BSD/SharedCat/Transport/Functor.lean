module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep.Cuts

/-!
# Transport along exact functors
-/

@[expose] public section

noncomputable section

universe w v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {I : Type w} {C : I → Type u} {D : Type u'}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable [Category.{v'} D] [Abelian D]
variable {R : Transport C D}


section Post

variable {E : Type*} [Category* E] [Abelian E] (F : D ⥤ E)
variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Post-compose by an exact functor. -/
@[instance_reducible]
def post (R : Transport C D) (F : D ⥤ E) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] : Transport C E where
  P := R.P
  F := R.F ⋙ F
  leftExact := comp_preservesFiniteLimits _ _
  rightExact := comp_preservesFiniteColimits _ _

namespace Rep

variable {X Y : ∀ i, C i} {A B : D}

/-- Post-compose a representation. -/
def post (x : R.Rep X A) : (R.post F).Rep X (F.obj A) :=
  ⟨x.property, F.mapIso x.iso⟩

variable {x : R.Rep X A} {y : R.Rep Y B}

lemma Hom.post {f : ∀ i, X i ⟶ Y i} {a : A ⟶ B} (h : x.Hom y f a) :
    (x.post F).Hom (y.post F) f (F.map a) := by
  apply Hom.of_comm
  exact (F.map_comp _ _).symm.trans ((congrArg F.map h.comm).trans (F.map_comp _ _))

lemma Sub.post {S : ∀ i, Subobject (X i)} {T : Subobject A} (h : x.Sub S T) :
    (x.post F).Sub S (T.fmap F) := by
  rw [Subobject.fmap_def]
  simpa only [Subobject.image_arrow] using (h.arrow.post F).image

end Rep

end Post

/-- A total exact functor on families. -/
@[instance_reducible]
def total (F : (∀ i, C i) ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Transport C D where
  P := ⊤
  F := (⊤ : ObjectProperty (∀ i, C i)).ι ⋙ F
  leftExact := comp_preservesFiniteLimits _ _
  rightExact := comp_preservesFiniteColimits _ _

section

variable (F : (∀ i, C i) ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

@[instance_reducible]
def totalObj (X : ∀ i, C i) : (total F).Rep X (F.obj X) :=
  ⟨trivial, Iso.refl _⟩

lemma total_map {X Y} (f : X ⟶ Y) : (totalObj F X).Hom (totalObj F Y) f (F.map f) := by
  apply Rep.Hom.of_comm
  change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp

lemma total_fmap {X} (S : Subobject X) : (totalObj F X).Sub S.evalPi (S.fmap F) := by
  rw [Subobject.fmap_def]
  have h := (total_map F S.arrow).image
  refine h.congr fun i => ?_
  rw [← Subobject.evalPi_image, Subobject.image_arrow]

lemma total_sub (X : ∀ i, C i) (S : ∀ i, Subobject (X i)) :
    (totalObj F X).Sub S ((Subobject.pi S).fmap F) :=
  (total_fmap F _).congr fun _ => Subobject.evalPi_pi ..

end

section Eval

variable (i : I) (F : C i ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance : PreservesFiniteLimits (Pi.eval C i ⋙ F) :=
  comp_preservesFiniteLimits _ _

local instance : PreservesFiniteColimits (Pi.eval C i ⋙ F) :=
  comp_preservesFiniteColimits _ _

/-- Transport through a single index. -/
@[instance_reducible]
def eval : Transport C D := total (Pi.eval C i ⋙ F)

@[instance_reducible]
def evalObj (X : ∀ i, C i) : (eval i F).Rep X (F.obj (X i)) :=
  totalObj (Pi.eval C i ⋙ F) X

lemma eval_map (X Y : ∀ i, C i) (f : ∀ j, X j ⟶ Y j) :
    (evalObj i F X).Hom (evalObj i F Y) f (F.map (f i)) :=
  total_map (Pi.eval C i ⋙ F) _

lemma eval_sub (X : ∀ i, C i) (S : ∀ j, Subobject (X j)) :
    (evalObj i F X).Sub S ((S i).fmap F) := by
  have h := total_sub (Pi.eval C i ⋙ F) X S
  rw [Subobject.fmap_comp] at h
  erw [show (Subobject.pi S).fmap (Pi.eval C i) = S i from Subobject.evalPi_pi ..] at h
  exact h

variable {i F}
variable {X Y : ∀ i, C i} {A B : D}
variable {x : (eval i F).Rep X A} {y : (eval i F).Rep Y B}

@[instance_reducible]
def Rep.evalIso (x : (eval i F).Rep X A) : F.obj (X i) ≅ A :=
  x.iso

lemma Rep.Hom.eval_comm {f : ∀ j, X j ⟶ Y j} {a : A ⟶ B} (h : x.Hom y f a) :
    F.map (f i) ≫ y.evalIso.hom = x.evalIso.hom ≫ a :=
  h.comm

lemma Rep.Sub.eval_push {S : ∀ j, Subobject (X j)} {T : Subobject A} (h : x.Sub S T) :
    ((S i).fmap F).push x.evalIso.hom = T := by
  have k : (evalObj i F X).Hom x (fun _ => 𝟙 _) x.evalIso.hom := x.hom_iso
  exact ((eval_sub i F X S).push k).eq_of h (by simp)

end Eval

section Single

variable {E : Type*} [Category* E] [Abelian E]
variable (F : E ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Transport through an exact functor. -/
abbrev ofFunctor : Transport (fun _ : Unit => E) D :=
  eval (C := fun _ => E) () F

@[instance_reducible]
def functorObj (X : E) : (ofFunctor F).Rep (fun _ => X) (F.obj X) :=
  evalObj (C := fun _ => E) () F _

lemma functor_map {X Y : E} (f : X ⟶ Y) :
    (functorObj F X).Hom (functorObj F Y) (fun _ => f) (F.map f) :=
  eval_map (C := fun _ => E) () F _ _ _

lemma functor_sub {X : E} (S : Subobject X) :
    (functorObj F X).Sub (fun _ => S) (S.fmap F) :=
  eval_sub (C := fun _ => E) () F _ _

end Single

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport
