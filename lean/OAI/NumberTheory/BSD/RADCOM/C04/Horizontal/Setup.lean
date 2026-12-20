module
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Block
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Coords
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Frame
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

structure WidthFrames (X : AG.Space KB) where
  data : HMat ℕ → ℕ → FinFrame X

namespace WidthFrames

open Sheet

variable {X : AG.Space KB} (F : WidthFrames X)

def grade (A : HMat ℕ) : ℕ := (Classical.epsilon A.PD).card

/-- The shape representing sections at A. -/
def mold (A : HMat ℕ) : Mold :=
  .atom (grade A) (fun D => (F.data A D).size) fun D => (F.data A D).frame.proj

abbrev frame (A : HMat ℕ) (D : ℕ) : Frame X ((F.mold A).ix D) :=
  (F.data A D).frame

lemma grade_mold (A) : (F.mold A).grade = grade A := rfl

lemma projector (A D) : (F.mold A).id D = (F.frame A D).proj := rfl

def join (A B : HMat ℕ) : Mold.Mat (F.mold A * F.mold B) (F.mold (A+B)) :=
  fun D => Matrix.of fun k ij =>
    (F.frame (A+B) D).coord ((F.frame A D).sec ij.1 * (F.frame B D).sec ij.2) k

def unit : Mold.Mat 1 (F.mold 0) :=
  fun D => Matrix.of fun k _ => (F.frame 0 D).coord 1 k

def mat (A B : HMat ℕ) (f : ℕ → X.Fn →ₗ[KB] X.Fn) :
    (F.mold A).Mat (F.mold B) :=
  fun D => (F.frame A D).mat (F.frame B D) (f D)

variable (W : Coh) [W.Coords]

def raw (A : HMat ℕ) : W.C.Ob := W.lit.obj (F.mold A)

def blocks : WidthBlocks W.C where
  obj := F.raw W
  unit := W.lift 1 (F.raw W 0) (W.lit.map F.unit)
  join A B := W.lift (F.raw W A * F.raw W B) (F.raw W (A+B))
    (W.lit.map (F.join A B))

/-- Normalization arrow. -/
def normArr (A : HMat ℕ) : W.C.Arr :=
  (F.blocks W).normalizer A

def realize (A : HMat ℕ) : W.C.Ob := (F.normArr W A).tgt

def send (A B : HMat ℕ) (f : ℕ → X.Fn →ₗ[KB] X.Fn) : W.G.Arr :=
  W.η.arr (F.normArr W B) ⊚ W.lit.map (F.mat A B f) ⊚ (W.η.arr (F.normArr W A)).inv

lemma send_on (A B : HMat ℕ) (f : ℕ → X.Fn →ₗ[KB] X.Fn) :
    F.send W A B f :ₒ W.η.ob (F.realize W A) ⟶ W.η.ob (F.realize W B) := by
  constructor <;> simp [send, realize, Sheet.Map.tgt_arr]

end WidthFrames
end OAI.NumberTheory.BSD.RADCOM
