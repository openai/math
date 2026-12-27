module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Side

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid

variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
variable {ι : Type}

/-- Given points qᵢ in B, the Bloch group of the biextension of (A,B)
consists of a point of A with a frame over the point and qᵢ for each i. -/
@[ext] structure BlochPt (P : FrameGrid R A B) (q : ι → B) where
  base : A
  frame : ι → P.E
  fst (i) : P.fst (frame i) = base
  snd (i) : P.snd (frame i) = q i

namespace BlochPt
variable {P : FrameGrid R A B} {q : ι → B}

attribute [simp] fst snd

instance : Zero (P.BlochPt q) := ⟨⟨0, fun i => P.h.zero (q i), by simp, by simp⟩⟩

instance : Add (P.BlochPt q) :=
  ⟨fun x y => ⟨x.base + y.base, fun i => P.h.add (x.frame i) (y.frame i), by simp, by simp⟩⟩

instance : Neg (P.BlochPt q) :=
  ⟨fun x => ⟨-x.base, fun i => P.h.neg (x.frame i), by simp, by simp⟩⟩

@[simp] theorem zero_base : (0 : P.BlochPt q).base = 0 := rfl
@[simp] theorem zero_frame (i) : (0 : P.BlochPt q).frame i = P.h.zero (q i) := rfl

@[simp] theorem add_base (x y : P.BlochPt q) : (x+y).base = x.base+y.base := rfl
@[simp] theorem add_frame (x y : P.BlochPt q) (i) :
    (x+y).frame i = P.h.add (x.frame i) (y.frame i) := rfl

@[simp] theorem neg_base (x : P.BlochPt q) : (-x).base = -x.base := rfl
@[simp] theorem neg_frame (x : P.BlochPt q) (i) : (-x).frame i = P.h.neg (x.frame i) := rfl

instance : AddCommGroup (P.BlochPt q) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_zero _ := by ext <;> simp
  zero_add _ := by ext <;> simp
  add_assoc _ _ _ := by ext <;> simp [add_assoc,P.h.assoc]
  add_comm _ _ := BlochPt.ext (add_comm ..) (funext (fun _ => P.h.comm (by simp)))
  neg_add_cancel _ := by
    ext
    · simp
    · rw [add_frame, neg_frame, P.h.comm (by simp), P.h.add_neg]
      simp

variable (P q)

def proj : P.BlochPt q →+ A where
  toFun := base
  map_zero' := rfl
  map_add' _ _ := rfl

def slot (i : ι) : P.BlochPt q →+ P.h.Slice (q i) where
  toFun x := ⟨x.frame i,x.snd i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def torus : (ι → Additive Rˣ) →+ P.BlochPt q where
  toFun t := ⟨0, fun i => (P.h_torus (q i) (t i)).val, by simp, by simp⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

variable {P q}

@[simp] theorem proj_apply (x : P.BlochPt q) : proj P q x = x.base := rfl
@[simp] theorem slot_val (x : P.BlochPt q) (i) : (slot P q i x).val = x.frame i := rfl
@[simp] theorem torus_base (t) : (torus P q t).base = 0 := rfl
@[simp] theorem torus_frame (t) (i) :
    (torus P q t).frame i = (t i).toMul • P.h.zero (q i) := rfl

@[simp] theorem zsmul_base (n : ℤ) (x : P.BlochPt q) : (n • x).base = n • x.base :=
  map_zsmul (proj P q) n x

@[simp] theorem nsmul_base (n : ℕ) (x : P.BlochPt q) : (n • x).base = n • x.base :=
  map_nsmul (proj P q) n x

@[simp] theorem zsmul_frame (n : ℤ) (x : P.BlochPt q) (i) :
    (n • x).frame i = P.h.mul n (x.frame i) := by
  rw [← slot_val, map_zsmul, Side.val_zsmul, slot_val]

@[simp] theorem nsmul_frame (n : ℕ) (x : P.BlochPt q) (i) :
    (n • x).frame i = P.h.mul n (x.frame i) := by
  rw [← zsmul_frame, natCast_zsmul]

@[simp] theorem sum_frame {J : Type} [Fintype J] (x : J → P.BlochPt q) (i) :
    (∑ j, x j).frame i = P.h.sum (q i) (fun j => (x j).frame i) := by
  rw [← slot_val, map_sum, Side.val_sum]
  rfl

@[simp] theorem sum_base {J : Type*} (s : Finset J) (x : J → P.BlochPt q) :
    (∑ j ∈ s, x j).base = ∑ j ∈ s, (x j).base := map_sum (proj P q) x s

theorem torus_add_frame (x : P.BlochPt q) (t i) :
    (torus P q t + x).frame i = (t i).toMul • x.frame i := by
  simp [← P.smul_h]

theorem torus_injective (P : FrameGrid R A B) (q : ι → B) :
    Function.Injective (torus P q) := by
  intro t u e
  funext i
  apply Additive.toMul.injective
  exact P.smul_injective _ congr(($e).frame i)

theorem exists_torus_add {x y : P.BlochPt q} (e : x.base = y.base) :
    ∃ t, torus P q t + x = y := by
  use fun i => .ofMul (P.ratio (y.frame i) (x.frame i))
  ext
  · simp [e]
  · rw [torus_add_frame]
    simp [e]

theorem exists_torus {x : P.BlochPt q} (e : x.base = 0) :
    ∃ t, torus P q t = x := by
  simpa using exists_torus_add (x:=0) (y:=x) e.symm

@[instance_reducible]
def congrPt {q' : ι → B} (h : ∀ i, q i = q' i) : P.BlochPt q ≃+ P.BlochPt q' where
  toFun x := ⟨x.base,x.frame,x.fst, fun i => (x.snd i).trans (h i)⟩
  invFun x := ⟨x.base,x.frame,x.fst, fun i => (x.snd i).trans (h i).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end BlochPt
end FrameGrid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
