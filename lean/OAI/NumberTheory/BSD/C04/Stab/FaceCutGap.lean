module

public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.C04.Face.Cap

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

namespace Face
variable {ι R : Type*} [Zero R] [Preorder R]

/-- Thickness as a nonnegative number. -/
def thickness (F : Face ι R) (w : Wall ι) : Thick R := ⟨F.thick w, F.nonneg w⟩

@[simp] theorem val_thickness (F : Face ι R) (w : Wall ι) :
    (F.thickness w).val = F.thick w := rfl

end Face

section
variable {ι R I : Type*} {C : Stage}

/-- Sum of wall images for all walls in the face. -/
def WallAct.faceCut [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    [AddCommGroup I] {deg : WallPos ι R →+ I} {X : I → C.Obj}
    (D : WallAct deg X) (F : Face ι R) (i : I) : (X i).Cut :=
  F.support.sup fun w => (D.single w (F.thickness w)).range i

abbrev WallSys.faceCut [Finite ι] [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] [Algebra R ℝ] {c : ℝ}
    (W : WallSys ι R C c) :=
  W.D.faceCut

end

/-- Simultaneous restrictions at sufficiently positive widths. -/
class FaceCutGap : Prop where
  cut {ι R : Type} [Finite ι] [Field R] [LinearOrder R]
      [StarRing R] [TrivialStar R] [StarOrderedRing R] [Algebra R ℝ]
      {C : Stage} [C.Strict] {c : ℝ}
      (W : WallSys ι R C c) (F : Face ι R)
      {A} (h : (A - F.cost).PD) :
    (W.faceCut F A).quot.vol = c * algebraMap R ℝ (F.cap A) ∧
      ∀ {p : WallPos ι R} (_ : ∀ w ∈ p.val.support, F.Free w) {B} (_ : A + p.weight = B),
        ((W.D p).run A B).comap (W.faceCut F B) = W.faceCut F A

namespace WallSys
variable [FaceCutGap] {ι R : Type} [Finite ι] [Field R] [LinearOrder R]
    [StarRing R] [TrivialStar R] [StarOrderedRing R] [Algebra R ℝ]
    {C : Stage} [C.Strict] {c : ℝ}
    (W : WallSys ι R C c) (F : Face ι R)

theorem vol_quot_faceCut {A} (h : (A - F.cost).PD) :
    (W.faceCut F A).quot.vol = c * algebraMap R ℝ (F.cap A) :=
  (FaceCutGap.cut W F h).1

theorem comap_faceCut {A} (h : (A - F.cost).PD)
    {p : WallPos ι R} (hp : ∀ w ∈ p.val.support, F.Free w) {B} (e : A + p.weight = B) :
    ((W.D p).run A B).comap (W.faceCut F B) = W.faceCut F A :=
  (FaceCutGap.cut W F h).2 hp e

end WallSys

end OAI.NumberTheory.BSD
