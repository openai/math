module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.TopFam.TopFamOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Cone

/-!
# Diagrams of families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Plate

set_option autoImplicit false


namespace Dia

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  {D E : Dia (TopFam B)} {k : ℤ}

abbrev fiber (D : Dia (TopFam B)) (b : B) : Dia TopCat.{0} :=
  D.map (TopFam.evalFunctor b)

abbrev Hom.fiber (f : D.Hom E k) (b : B) :
    (D.fiber b).Hom (E.fiber b) k :=
  f.map (TopFam.evalFunctor b)

abbrev Iso.fiber (e : D.Iso E) (b : B) :
    (D.fiber b).Iso (E.fiber b) :=
  e.map (TopFam.evalFunctor b)

abbrev totalT (D : Dia (TopFam B)) : Dia TopCat.{0} :=
  D.map (TopFam.totalFunctor B)

abbrev Hom.totalT (f : D.Hom E k) :
    (D.totalT).Hom (E.totalT) k :=
  f.map (TopFam.totalFunctor B)

abbrev Iso.totalT (e : D.Iso E) :
    (D.totalT).Iso (E.totalT) :=
  e.map (TopFam.totalFunctor B)

abbrev pullT (D : Dia (TopFam B)) (g : C → B) (hg : Continuous g) : Dia (TopFam C) :=
  D.map (TopFam.pullFunctor g hg)

abbrev Hom.pullT (f : D.Hom E k) (g : C → B) (hg : Continuous g) :
    (D.pullT g hg).Hom (E.pullT g hg) k :=
  f.map (TopFam.pullFunctor g hg)

abbrev Iso.pullT (e : D.Iso E) (g : C → B) (hg : Continuous g) :
    (D.pullT g hg).Iso (E.pullT g hg) :=
  e.map (TopFam.pullFunctor g hg)

section
variable {D E : Dia TopCat.{0}}

abbrev constT (D : Dia TopCat.{0}) (B : Type) [TopologicalSpace B] : Dia (TopFam B) :=
  D.map (TopFam.constFunctor B)

abbrev Hom.constT (f : D.Hom E k) (B : Type) [TopologicalSpace B] :
    (D.constT B).Hom (E.constT B) k :=
  f.map (TopFam.constFunctor B)

abbrev Iso.constT (e : D.Iso E) (B : Type) [TopologicalSpace B] :
    (D.constT B).Iso (E.constT B) :=
  e.map (TopFam.constFunctor B)

abbrev forgetT (D : Dia TopCat.{0}) (B : Type) [TopologicalSpace B] :
    (D.constT B).totalT ⟶ᵈ D :=
  D.nat (TopFam.constForgetNat B)

end

variable (D)

abbrev inclT (b : B) : D.fiber b ⟶ᵈ D.totalT :=
  D.nat (TopFam.inclNat b)

abbrev shiftT {b b' : B} (e : b = b') : (D.fiber b).Iso (D.fiber b') :=
  D.natIso (TopFam.shiftIso e)

lemma shiftT_rfl (b : B) : D.shiftT (rfl : b = b) = .refl (D.fiber b) :=
  Iso.ext (congrArg D.nat (show (TopFam.shiftIso (rfl : b = b)).hom = 𝟙 _ from
    NatTrans.ext (funext fun X => X.shift_id b)))

abbrev backT (g : C → B) (hg : Continuous g) :
    (D.pullT g hg).totalT ⟶ᵈ D.totalT :=
  D.nat (TopFam.backNat g hg)

abbrev pullShiftT {g g' : C → B} (hg : Continuous g) (hg' : Continuous g')
    (e : ∀ c, g c = g' c) :
    (D.pullT g hg).Iso (D.pullT g' hg') :=
  D.natIso (TopFam.pullShiftIso hg hg' e)

abbrev resetT : (D.pullT _root_.id continuous_id).Iso D :=
  D.natIso (TopFam.resetIso B)

/-- Fiber inclusion into a pullback total, with endpoint adjustment. -/
abbrev enterT (g : C → B) (hg : Continuous g) (c : C) {b : B} (e : b = g c) :
    D.fiber b ⟶ᵈ (D.pullT g hg).totalT :=
  D.nat ((TopFam.shiftIso e).hom ≫
    Functor.whiskerLeft (TopFam.pullFunctor g hg) (TopFam.inclNat c))

lemma enterT_eq (g : C → B) (hg : Continuous g) (c : C) {b : B} (e : b = g c) :
    D.enterT g hg c e = (D.shiftT e).hom ≫ᵈ (D.pullT g hg).inclT c :=
  rfl

lemma enterT_rfl (g : C → B) (hg : Continuous g) (c : C) :
    D.enterT g hg c rfl = (D.pullT g hg).inclT c := by
  rw [enterT_eq, shiftT_rfl]
  rfl

lemma inclT_backT (g : C → B) (hg : Continuous g) (c : C) :
    (D.pullT g hg).inclT c ≫ᵈ D.backT g hg = D.inclT (g c) :=
  rfl

lemma enterT_backT (g : C → B) (hg : Continuous g) (c : C) {b : B} (e : b = g c) :
    D.enterT g hg c e ≫ᵈ D.backT g hg = D.inclT b := by
  subst b
  rw [enterT_rfl]
  exact D.inclT_backT ..

variable {D}

lemma inclT_natural (f : D.Hom E k) (b : B) :
    f.fiber b ≫ᵈ E.inclT b = f.totalT.pre (D.inclT b) :=
  naturality ..

lemma backT_natural (f : D.Hom E k) (g : C → B) (hg : Continuous g) :
    (f.pullT g hg).totalT ≫ᵈ E.backT g hg = f.totalT.pre (D.backT g hg) :=
  naturality f (TopFam.backNat g hg)

lemma enterT_natural (f : D.Hom E k) (g : C → B) (hg : Continuous g)
    (c : C) {b : B} (e : b = g c) :
    f.fiber b ≫ᵈ E.enterT g hg c e =
      (f.pullT g hg).totalT.pre (D.enterT g hg c e) :=
  naturality ..

section Tensor
variable (D E)

lemma pullT_tensor (g : C → B) (hg : Continuous g) :
    (D.tensor E).pullT g hg = (D.pullT g hg).tensor (E.pullT g hg) :=
  rfl

lemma fiber_tensor (b : B) :
    (D.tensor E).fiber b = (D.fiber b).tensor (E.fiber b) :=
  rfl

abbrev totalCmpT : (D.tensor E).totalT ⟶ᵈ D.totalT.tensor E.totalT :=
  D.tensorCmp E (TopFam.totalFunctor B)

lemma inclT_cmp (b : B) :
    (D.tensor E).inclT b ≫ᵈ D.totalCmpT E = (D.inclT b).tensor (E.inclT b) :=
  rfl

end Tensor

open TopologicalSpace

@[instance_reducible]
def FiberedT (D : Dia (TopFam B)) : Prop := ∀ i, (D.X i).Fibered

@[instance_reducible]
def ThreadedT (D : Dia (TopFam B)) : Prop := ∀ i, (D.X i).Threaded

lemma FiberedT.threaded (h : D.FiberedT) : D.ThreadedT :=
  fun i => (h i).threaded

lemma ThreadedT.fibered [MetrizableSpace B] [OpenLC B] (h : D.ThreadedT) : D.FiberedT :=
  fun i => (h i).fibered

lemma FiberedT.pull (h : D.FiberedT) (g : C → B) (hg : Continuous g) :
    (D.pullT g hg).FiberedT :=
  fun i => (h i).pull _ _

lemma ThreadedT.pull (h : D.ThreadedT) (g : C → B) (hg : Continuous g) :
    (D.pullT g hg).ThreadedT :=
  fun i => (h i).pull _ _

lemma fiberedT_const (D : Dia TopCat.{0}) (B : Type) [TopologicalSpace B] :
    (D.constT B).FiberedT :=
  fun _ => TopFam.fibered_const ..

variable {X Y : TopFam B}

lemma FiberedT.tensor (h : D.FiberedT) (k : E.FiberedT) : (D.tensor E).FiberedT :=
  fun i => (h i.1).prod (k i.2)

lemma FiberedT.cone (h : D.FiberedT) (k : E.FiberedT) (f : D ⟶ᵈ E) :
    f.cone.FiberedT := by
  rintro (i|i)
  · exact h i
  · exact k i

lemma FiberedT.of (h : X.Fibered) : (of X).FiberedT :=
  fun _ => h

lemma FiberedT.pair (h : X.Fibered) (k : Y.Fibered) (u : X ⟶ Y) :
    (pair u).FiberedT :=
  .cone (.of h) (.of k) _

lemma ThreadedT.tensor (h : D.ThreadedT) (k : E.ThreadedT) : (D.tensor E).ThreadedT :=
  fun i => (h i.1).prod (k i.2)

lemma ThreadedT.cone (h : D.ThreadedT) (k : E.ThreadedT) (f : D ⟶ᵈ E) :
    f.cone.ThreadedT := by
  rintro (i|i)
  · exact h i
  · exact k i

lemma ThreadedT.of (h : X.Threaded) : (of X).ThreadedT :=
  fun _ => h

lemma ThreadedT.pair (h : X.Threaded) (k : Y.Threaded) (u : X ⟶ Y) :
    (pair u).ThreadedT :=
  .cone (.of h) (.of k) _

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
