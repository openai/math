module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Eliminate
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Tactic.Abel

/-!
# Realizing an explicit homotopy equivalence

Includes passage through an additive functor, and restriction to subobjects.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P4.Graph

noncomputable section

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]
  {I : Type*} [AddCommGroup I] [One I] {X Y : I → C}

def Square (d : Up X) : Prop := ∀ i, d i ≫ d (i+1) = 0

variable {d : Up X} {e : Up Y}

namespace Move

open Classical in
def homotopyAux {Q : CochainComplex C I} (g : Q ⟶ Q) (h : Down Q.X)
    (hh : ∀ i, g.f (i+1) =
      𝟙 _ - h i ≫ Q.d i (i+1) - Q.d (i+1) (i+1+1) ≫ h (i+1)) :
    Homotopy g (𝟙 Q) where
  hom i j := if w : j+1 = i then eqToHom (congrArg Q.X w.symm) ≫ (-h j) else 0
  zero i j hw := _root_.dite_eq_right hw
  comm k := by
    obtain ⟨i, rfl⟩ : ∃ i, i+1 = k := ⟨_, sub_add_cancel _ _⟩
    rw [hh, dNext_eq _ (i' := i+1+1) rfl, prevD_eq _ (j' := i) rfl]
    simp
    abel

/-- Interpret as a homotopy equivalence, allowing any complexes realizing
the given terms and differentials. -/
def realize (Q R : CochainComplex C I) {f : Up Q.X} {g : Up R.X}
    (m : Move f g) (h : ∀ i, Q.d i (i+1) = f i) (k : ∀ i, R.d i (i+1) = g i) :
    HomotopyEquiv Q R where
  hom := CochainComplex.ofHom m.hom (fun i => by rw [h, k, m.commute_hom])
  inv := CochainComplex.ofHom m.inv (fun i => by rw [k, h, m.commute_inv])
  homotopyHomInvId := homotopyAux _ m.left (fun i => by rw [h,h]; exact m.hom_inv i)
  homotopyInvHomId := homotopyAux _ m.right (fun i => by rw [k,k]; exact m.inv_hom i)

section

variable (Q R : CochainComplex C I) {f : Up Q.X} {g : Up R.X}
    (m : Move f g) (h : ∀ i, Q.d i (i+1) = f i) (k : ∀ i, R.d i (i+1) = g i)

@[simp] lemma realize_hom_f : (m.realize Q R h k).hom.f = m.hom := rfl

@[simp] lemma realize_inv_f : (m.realize Q R h k).inv.f = m.inv := rfl

end

end Move

section Map

variable (F : C ⥤ D)

def mapUp (d : Up X) : Up (fun i => F.obj (X i)) := fun i => F.map (d i)

variable [F.Additive]

lemma Square.map (hd : Square d) : Square (mapUp F d) := by
  intro i; simp [mapUp, ← F.map_comp, hd i]

@[simps]
def Move.map (m : Move d e) : Move (mapUp F d) (mapUp F e) where
  hom i := F.map (m.hom i)
  inv i := F.map (m.inv i)
  left i := F.map (m.left i)
  right i := F.map (m.right i)
  commute_hom i := by simpa [mapUp] using congrArg F.map (m.commute_hom i)
  commute_inv i := by simpa [mapUp] using congrArg F.map (m.commute_inv i)
  hom_inv i := by simpa [mapUp] using congrArg F.map (m.hom_inv i)
  inv_hom i := by simpa [mapUp] using congrArg F.map (m.inv_hom i)

end Map

section Restrict

variable {U : ∀ i, Subobject (X i)} {V : ∀ i, Subobject (Y i)}

def Stable (d : Up X) (U : ∀ i, Subobject (X i)) : Prop :=
  ∀ i, (U (i+1)).Factors ((U i).arrow ≫ d i)

def Stable.restrict (h : Stable d U) : Up (fun i => (U i : C)) :=
  fun i => (U (i+1)).factorThru _ (h i)

omit [Preadditive C] in
@[reassoc (attr := simp)]
lemma Stable.restrict_arrow (h : Stable d U) (i : I) :
    h.restrict i ≫ (U (i+1)).arrow = (U i).arrow ≫ d i :=
  Subobject.factorThru_arrow (h := h i) ..

lemma Stable.square (h : Stable d U) (hd : Square d) : Square h.restrict := by
  intro i
  rw [← cancel_mono (U (i+1+1)).arrow]
  simp [hd i]

namespace Move

/-- The four maps restrict to the given subobjects. -/
structure Restricts (m : Move d e) (U : ∀ i, Subobject (X i)) (V : ∀ i, Subobject (Y i)) :
    Prop where
  hom : ∀ i, (V i).Factors ((U i).arrow ≫ m.hom i)
  inv : ∀ i, (U i).Factors ((V i).arrow ≫ m.inv i)
  left : ∀ i, (U i).Factors ((U (i+1)).arrow ≫ m.left i)
  right : ∀ i, (V i).Factors ((V (i+1)).arrow ≫ m.right i)

variable (m : Move d e) (hu : Stable d U) (hv : Stable e V) (h : m.Restricts U V)

def restrict : Move hu.restrict hv.restrict where
  hom i := (V i).factorThru _ (h.hom i)
  inv i := (U i).factorThru _ (h.inv i)
  left i := (U i).factorThru _ (h.left i)
  right i := (V i).factorThru _ (h.right i)
  commute_hom i := by
    rw [← cancel_mono (V (i+1)).arrow]
    simp [m.commute_hom]
  commute_inv i := by
    rw [← cancel_mono (U (i+1)).arrow]
    simp [m.commute_inv]
  hom_inv i := by
    rw [← cancel_mono (U (i+1)).arrow]
    simp [m.hom_inv]
  inv_hom i := by
    rw [← cancel_mono (V (i+1)).arrow]
    simp [m.inv_hom]

@[reassoc (attr := simp)]
lemma restrict_hom (i : I) :
    (m.restrict hu hv h).hom i ≫ (V i).arrow = (U i).arrow ≫ m.hom i :=
  Subobject.factorThru_arrow (h := h.hom i) ..

@[reassoc (attr := simp)]
lemma restrict_inv (i : I) :
    (m.restrict hu hv h).inv i ≫ (U i).arrow = (V i).arrow ≫ m.inv i :=
  Subobject.factorThru_arrow (h := h.inv i) ..

@[reassoc (attr := simp)]
lemma restrict_left (i : I) :
    (m.restrict hu hv h).left i ≫ (U i).arrow = (U (i+1)).arrow ≫ m.left i :=
  Subobject.factorThru_arrow (h := h.left i) ..

@[reassoc (attr := simp)]
lemma restrict_right (i : I) :
    (m.restrict hu hv h).right i ≫ (V i).arrow = (V (i+1)).arrow ≫ m.right i :=
  Subobject.factorThru_arrow (h := h.right i) ..

end Move

end Restrict

end

end BSD.P4.Graph

end OAI.NumberTheory.BirchSwinnertonDyer
