module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WireBasic

/-!
# Frame isomorphisms

Forgetting the indexing matrices. Tracks arrows represented by matrices
and equal energies. Operations via frame law.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame

open scoped Ac

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K]
variable {X Y Z X' Y' : PureWire c}

/-- Wire arrow, also asserting same energies. -/
structure Has (F : Frame c K) (X Y : PureWire c) (f : Mor (F X) (F Y)) : Prop where
  matches' : X.Matches Y
  exists_map : ∃ m, F.map X Y m = f

structure Iso (F : Frame c K) (X Y : PureWire c) extends IsoA (F X) (F Y) where
  has_hom : F.Has X Y hom
  has_inv : F.Has Y X inv

variable {F : Frame c K}

def Iso.symm (e : F.Iso X Y) : F.Iso Y X :=
  ⟨e.toIsoA.symm, e.has_inv, e.has_hom⟩

theorem has_map (he : X.Matches Y) (m : X.Mat Y) :
    F.Has X Y (F.map X Y m) := ⟨he, m, rfl⟩

theorem Iso.matches' (e : F.Iso X Y) : X.Matches Y :=
  e.has_hom.matches'

namespace Law

variable (h : F.Law)
include h

theorem has_aid (X : PureWire c) : F.Has X X (aid _) :=
  ⟨.refl _, X.idMat, h.map_id X⟩

theorem has_seq {f g} (hf : F.Has X Y f) (hg : F.Has Y Z g) :
    F.Has X Z (f ≫ₐ g) := by
  rcases hf with ⟨hf, a, rfl⟩
  rcases hg with ⟨hg, b, rfl⟩
  exact ⟨hf.trans hg, _, h.map_seq hf hg a b⟩

theorem has_tensor {f g} (hf : F.Has X X' f) (hg : F.Has Y Y' g) :
    F.Has (X.tensor Y) (X'.tensor Y')
      ((F.mul X Y).inv ≫ₐ f ⊗ₐ g ≫ₐ (F.mul X' Y').hom) := by
  rcases hf with ⟨hf, a, rfl⟩
  rcases hg with ⟨hg, b, rfl⟩
  rw [h.mul_nat hf hg, IsoA.inv_hom_seq]
  exact has_map (hf.tensor hg) ..

def refl (X : PureWire c) : F.Iso X X :=
  ⟨.refl _, h.has_aid X, h.has_aid X⟩

def trans (e : F.Iso X Y) (f : F.Iso Y Z) : F.Iso X Z :=
  ⟨e.toIsoA.trans f.toIsoA, h.has_seq e.has_hom f.has_hom, h.has_seq f.has_inv e.has_inv⟩

def tensor (e : F.Iso X X') (f : F.Iso Y Y') : F.Iso (X.tensor Y) (X'.tensor Y') where
  toIsoA := (F.mul X Y).symm.trans ((e.toIsoA.tensor f.toIsoA).trans (F.mul X' Y'))
  has_hom := h.has_tensor e.has_hom f.has_hom
  has_inv := by
    change F.Has _ _ (((F.mul _ _).inv ≫ₐ _) ≫ₐ _)
    rw [Mor.seq_assoc]
    exact h.has_tensor e.has_inv f.has_inv

end Law

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame
