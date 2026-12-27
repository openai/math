module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

/-- An affine test over R (i.e. R-algebra). -/
structure Test (R : Type) [CommRing R] where
  ring : Type
  [commRing : CommRing ring]
  ι : R →+* ring

attribute [instance] Test.commRing

variable {R : Type} [CommRing R]

instance : CoeSort (Test R) Type := ⟨Test.ring⟩

namespace Test

abbrev of {S : Type} [CommRing S] (f : R →+* S) : Test R := ⟨S,f⟩

@[ext] structure Hom (S T : Test R) where
  φ : S →+* T
  w : φ.comp S.ι = T.ι

instance : Category (Test R) where
  Hom := Hom
  id S := ⟨.id S, rfl⟩
  comp i j := ⟨j.φ.comp i.φ, ringHom_triangle i.w j.w⟩

variable {S T U : Test R}

@[ext] theorem hom_ext {i j : S ⟶ T} (h : i.φ = j.φ) : i = j := Hom.ext h

@[simp] theorem id_φ (S : Test R) : (𝟙 S : S ⟶ S).φ = .id S := rfl

@[simp] theorem comp_φ (i : S ⟶ T) (j : T ⟶ U) : (i ≫ j).φ = j.φ.comp i.φ := rfl

/-- A test under S, as test over S. -/
abbrev Hom.asTest (i : S ⟶ T) : Test S := of i.φ

abbrev under (S : Test R) (T : Test S) : Test R := of (T.ι.comp S.ι)

def «to» (S : Test R) (T : Test S) : S ⟶ S.under T := ⟨T.ι, rfl⟩

def underMap (S : Test R) {A B : Test S} (i : A ⟶ B) : S.under A ⟶ S.under B :=
  ⟨i.φ, right_whisker _ i.w⟩

@[simp] lemma to_underMap (S : Test R) {A B : Test S} (i : A ⟶ B) :
    S.to A ≫ S.underMap i = S.to B := hom_ext i.w

abbrev self (R : Type) [CommRing R] : Test R := of (.id _)

def fromBase (S : Test R) : self R ⟶ S := ⟨S.ι, rfl⟩

instance (S : Test R) : Unique (self R ⟶ S) where
  default := S.fromBase
  uniq i := hom_ext i.w

/-- Induction for arrows with fixed source. -/
@[elab_as_elim]
theorem under_induction {S : Test R} {P : ∀ {T : Test R}, (S ⟶ T) → Prop}
    (h : ∀ A : Test S, P (S.to A)) {T} (i : S ⟶ T) : P i := by
  rcases T with @⟨T,_,g⟩
  rcases i with ⟨i,e⟩
  change S →+* T at i
  change i.comp S.ι = g at e
  subst g
  exact h (of i)

end Test

structure TestFun (R : Type) [CommRing R] where
  pt : Test R → Type
  map {S T : Test R} (i : S ⟶ T) : pt S → pt T
  map_id {S : Test R} (x : pt S) : map (𝟙 S) x = x
  map_map {S T U : Test R} (i : S ⟶ T) (j : T ⟶ U) (x : pt S) : map j (map i x) = map (i ≫ j) x

attribute [simp] TestFun.map_id TestFun.map_map

variable {S T U : Test R}

namespace Sch

variable (X : Sch R)

abbrev mapT (i : S ⟶ T) : X.pt S.ι → X.pt T.ι := X.map i.φ i.w

@[simp] lemma mapT_id (x : X.pt S.ι) : X.mapT (𝟙 S) x = x := X.map_id _

@[simp] lemma mapT_mapT (i : S ⟶ T) (j : T ⟶ U) (x : X.pt S.ι) :
    X.mapT j (X.mapT i x) = X.mapT (i ≫ j) x := X.map_map i.φ i.w j.φ j.w _

lemma NatHom.naturalityT {X Y : Sch R} (f : X ⟶ Y) (i : S ⟶ T) (x : X.pt S.ι) :
    f.app _ (X.mapT i x) = Y.mapT i (f.app _ x) := f.naturality i.φ i.w _

@[instance_reducible] def testFun : TestFun R where
  pt S := X.pt S.ι
  map := X.mapT
  map_id := X.mapT_id
  map_map := X.mapT_mapT

end Sch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
