module

public import OAI.NumberTheory.BSD.C04.Wall.Restrict
public import OAI.NumberTheory.BSD.C04.Herm.SliceGood

/-!
# Restrict wall actions to a slice
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage

variable {ι κ σ R : Type*} {C : Stage}
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]

lemma Herm.Slice.add_weight (s : Herm.Slice ι κ R) (p : WallPos ι R) (A) :
    s.w (A + WallPos.weight p) = s.w A + WallPos.weight (WallPos.pad s.e p) := by
  rw [s.add, WallPos.weight_pad]

namespace WallAct

variable {X : Herm κ R → C.Obj}

section Basic
variable (D : WallAct WallPos.weight X) (s : Herm.Slice ι κ R)

/-- Restrict a wall action to a slice. -/
def slice : WallAct WallPos.weight (fun A => X (s.w A)) :=
  D.restrict s.w _ (WallPos.pad s.e) s.add_weight

lemma slice_run (p : WallPos ι R) (A B) :
    (D.slice s p).run A B = (D (WallPos.pad s.e p)).run (s.w A) (s.w B) :=
  GOp.run_restrict₂_of_injective _ (by rw [D.deg]; exact s.add_weight p) s.w_injective ..

lemma slice_range (p : WallPos ι R) (A) :
    (D.slice s p).range A = (D (WallPos.pad s.e p)).range (s.w A) :=
  D.restrict_range _ _ _ s.add_weight ..

lemma slice_ker (p : WallPos ι R) (A) :
    (D.slice s p).ker A = (D (WallPos.pad s.e p)).ker (s.w A) :=
  D.restrict_ker _ _ _ s.add_weight ..

variable (a : Wall ι) (t : Thick R)

lemma slice_single_run (A B) :
    ((D.slice s).single a t).run A B = (D.single (a.pad s.e) t).run (s.w A) (s.w B) := by
  simp only [single, slice_run, WallPos.pad_single]

lemma slice_single_range (A) :
    ((D.slice s).single a t).range A = (D.single (a.pad s.e) t).range (s.w A) := by
  simp only [single, slice_range, WallPos.pad_single]

lemma slice_single_ker (A) :
    ((D.slice s).single a t).ker A = (D.single (a.pad s.e) t).ker (s.w A) := by
  simp only [single, slice_ker, WallPos.pad_single]

lemma triangleAt_slice (A) (i j : ι) :
    (D.slice s).TriangleAt A i j ↔ D.TriangleAt (s.w A) (s.e i) (s.e j) := by
  simp only [TriangleAt, slice_single_range, Wall.pad_wall, Col.pad_pair, Col.pad_axis]

lemma slice_refl : D.slice (.refl _ _) = D := by
  apply WallAct.ext
  funext p
  exact GOp.ext (by simp) (by funext; simp [slice_run]; rfl)

lemma slice_slice (u : Herm.Slice σ ι R) : (D.slice s).slice u = D.slice (u.trans s) := by
  apply WallAct.ext
  funext p
  exact GOp.ext (by simp) (by funext; simp [slice_run]; rfl)

end Basic

variable {D : WallAct WallPos.weight X} {s : Herm.Slice ι κ R}
variable [Finite ι] [Finite κ] {k : R}

lemma coverAt_slice (hs : s.Ok k) (a b : Wall ι) (A) :
    (D.slice s).CoverAt a b A ↔ D.CoverAt (a.pad s.e) (b.pad s.e) (s.w A) := by
  simp only [CoverAt, GOp.Cover, slice_single_range, Wall.sq_pad, ← Herm.pad_smul, ← s.sub, hs.pd]

lemma Triangle.slice (h : D.Triangle) (hs : s.Ok k) : (D.slice s).Triangle := by
  intro A i j hne hi hj
  rw [triangleAt_slice]
  exact h _ (s.e.injective.ne hne) (hs.split hi) (hs.split hj)

lemma Cover.slice (h : D.Cover) (hs : s.Ok k) : (D.slice s).Cover := by
  intro a b hab A
  rw [coverAt_slice hs]
  exact h ((Wall.pad_alt_pad ..).mpr hab) _

end WallAct

namespace WallSys

variable [Finite ι] [Finite κ] [Algebra R ℝ]
variable {c : ℝ} {s : Herm.Slice ι κ R} {k : R}

def slice (W : WallSys κ R C c) (hs : s.Ok k) : WallSys ι R C (c * algebraMap R ℝ k) where
  obj A := W.obj (s.w A)
  D := W.D.slice s
  vol A := by rw [W.vol, hs.delta, map_mul, mul_assoc]
  cover := W.cover.slice hs

end WallSys
end OAI.NumberTheory.BSD
