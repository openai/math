module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Rep
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Leg.Slide

/-!
# Central legs
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED
open scoped Ac Scalar

variable {C : Ac.{0}} [Scalar C] {X Y Z : C}
variable {R : Type} [CommRing R] [Algebra K0 R]
variable [Tensor C] [TensorScalar C] {B : C}

namespace Rep

def left (r : Rep R B) (X : C) : Rep R (X ⊗ₒ B) where
  toFun a := X ◁ₐ r a
  map_zero' := by simp
  map_one' := by
    rw [map_one]
    exact tMap_aid ..
  map_add' _ _ := by rw [map_add, tMap_add]
  map_mul' a b := by rw [map_mul]; exact wl_seq _ (r b) (r a)
  commutes' a := by rw [r.commutes]; exact TensorScalar.left ..

variable (r : Rep R B)

theorem left_apply (X : C) (a) : r.left X a = X ◁ₐ r a := rfl

abbrev Own (f : Leg B X Y) := (r.left X).Over (r.left Y) f

/-- A leg central relative to the base B: intertwines all
operators respecting the represented scalars, even with spectators. -/
structure Central (f : Leg B X Y) : Prop where
  own : r.Own f
  swap {Z : C} (P : Leg B Z Z) (h : r.Own P) :
    X ◁ₐ P ≫ₐ Leg.slide Z f = Leg.slide Z f ≫ₐ Y ◁ₐ P

theorem central_pure (f : Mor X Y) : r.Central (f ▷ₐ B) where
  own _ := by rw [left_apply, left_apply, wl_seq_wr, wr_seq_wl]
  swap _ _ := by rw [Leg.slide_pure, wl_seq_wr, wr_seq_wl]

theorem central (a) (X : C) : r.Central (r.left X a) where
  own := (r.left X).over _
  swap P h := by
    rw [left_apply, Leg.slide_tensor, ← wl_seq, ← wl_seq]
    exact congrArg _ (h a).symm

namespace Central

variable {r}

theorem seq {f : Leg B X Y} {g : Leg B Y Z} (hf : r.Central f) (hg : r.Central g) :
    r.Central (f ≫ₐ g) where
  own := hf.own.seq hg.own
  swap P h := by
    rw [Leg.slide_seq, ← Mor.seq_assoc, hf.swap P h, Mor.seq_assoc, hg.swap P h, Mor.seq_assoc]

theorem add {f g : Leg B X Y} (hf : r.Central f) (hg : r.Central g) :
    r.Central (f + g) where
  own a := by rw [Mor.seq_add, Mor.add_seq, hf.own, hg.own]
  swap P h := by rw [map_add, Mor.seq_add, Mor.add_seq, hf.swap P h, hg.swap P h]

theorem zero : r.Central (0 : Leg B X Y) where
  own _ := by simp
  swap _ _ := by simp

theorem sum {I : Type*} [Fintype I] {f : I → Leg B X Y} (h : ∀ i, r.Central (f i)) :
    r.Central (∑ i, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

theorem smul {f : Leg B X Y} (hf : r.Central f) (a : K0) : r.Central (a • f) := by
  rw [Scalar.smul_mor]
  have h := r.central (algebraMap K0 R a) Y
  rw [AlgHom.commutes] at h
  exact hf.seq h

end Central

end Rep

end OAI.ArithmeticGeometry.Langlands.Script.Generic
