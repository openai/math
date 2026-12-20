module
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Local
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.C03.SpecArrow.Defs

/-! # Matrix action in local windows -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable (W : Coh) [W.Coords] {X Y : Mold} {r : RP}

/-- Matrix action on zone S through duration h, with target shift c.
Meaningful for `0 ≤ h` and `A.Local S c`. -/
def patch (S : Zone r) (h c : ℝ) (A : X.Mat Y) : W.C.Arr :=
  W.project S ((W.place r).red h ((W.place r).shift c (W.lit.obj Y))) ⊚
    (W.place r).shadow h (W.lit.obj X) ((W.place r).shift c (W.lit.obj Y))
      (W.lit.map (A.model S h c))

lemma patch_on (S : Zone r) (h c : ℝ) (A : X.Mat Y) :
    W.patch S h c A :ₒ (W.place r).red h (W.lit.obj X)
      ⟶ (W.place r).red h ((W.place r).shift c (W.lit.obj Y)) := by
  unfold patch
  exact ⟨((W.place r).shadow_on ..).src, (W.project_on ..).tgt⟩

@[simp] lemma patch_src (S : Zone r) (h c : ℝ) (A : X.Mat Y) :
    (W.patch S h c A).src = (W.place r).red h (W.lit.obj X) :=
  (W.patch_on ..).src

@[simp] lemma patch_tgt (S : Zone r) (h c : ℝ) (A : X.Mat Y) :
    (W.patch S h c A).tgt = (W.place r).red h ((W.place r).shift c (W.lit.obj Y)) :=
  (W.patch_on ..).tgt

lemma patch_zero_on (S : Zone r) (h : ℝ) (A : X.Mat Y) :
    W.patch S h 0 A :ₒ (W.place r).red h (W.lit.obj X)
      ⟶ (W.place r).red h (W.lit.obj Y) := by
  simpa only [Place.shift, Place.zero, one_mul] using W.patch_on S h 0 A

end OAI.NumberTheory.BSD.RADCOM.Coh
