module

public import OAI.NumberTheory.Langlands.DG.Grading
public import Mathlib.LinearAlgebra.TensorProduct.Map

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open TensorProduct

namespace Gr

/-- Tensor product grading via Euler operators. -/
def tensor (G H : Gr) : Gr where
  carrier := G ⊗[ℚ] H
  wt := TensorProduct.map G.wt .id + TensorProduct.map .id H.wt
  ind P hp ha x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      induction x using Gr.induction with
      | pure i x hx =>
        induction y using Gr.induction with
        | pure j y hy =>
          apply hp (i+j)
          rw [LinearMap.add_apply,map_tmul,map_tmul,hx,hy,
            LinearMap.id_apply,LinearMap.id_apply,←smul_tmul',tmul_smul,
            Int.cast_add,add_smul]
        | add _ _ h k => rw [tmul_add]; exact ha _ _ h k
      | add _ _ h k => rw [add_tmul]; exact ha _ _ h k
    | add => exact ha _ _ ‹_› ‹_›

def pair {G H : Gr} : G →ₗ[ℚ] H →ₗ[ℚ] G.tensor H := TensorProduct.mk _ _ _

theorem wt_pair {G H : Gr} (x : G) (y : H) :
    (G.tensor H).wt (pair x y) = pair (G.wt x) y + pair x (H.wt y) := by
  change (TensorProduct.map G.wt .id + TensorProduct.map .id H.wt : Module.End ℚ (G ⊗[ℚ] H)) (x ⊗ₜ[ℚ] y) =
    (G.wt x) ⊗ₜ[ℚ] y + x ⊗ₜ[ℚ] H.wt y
  rw [LinearMap.add_apply,map_tmul,map_tmul]
  rfl

def combine {G H : Gr} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : G →ₗ[ℚ] H →ₗ[ℚ] V) : (G.tensor H) →ₗ[ℚ] V := TensorProduct.lift f

@[simp] theorem combine_pair {G H : Gr} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : G →ₗ[ℚ] H →ₗ[ℚ] V) (x y) : combine f (pair x y) = f x y :=
  TensorProduct.lift.tmul _ _

@[elab_as_elim] theorem tensor_induction {G H : Gr} {motive : G.tensor H → Prop} (z : G.tensor H)
    (pair : ∀ (i) (x : G), Deg i x → ∀ (j) (y : H), Deg j y → motive (Gr.pair x y))
    (add : ∀ x y, motive x → motive y → motive (x+y)) : motive z := by
  refine TensorProduct.inductionOn (motive := motive) z ?_ add
  · intro x y
    change motive (Gr.pair x y)
    induction x using Gr.induction with
    | pure i x hx =>
      induction y using Gr.induction with
      | pure j y hy => exact pair i x hx j y hy
      | add _ _ h k => rw [map_add]; exact add _ _ h k
    | add _ _ h k => rw [map_add]; exact add _ _ h k

end Gr

theorem Deg.pair {G H : Gr} {x : G} {y : H} {i j} (hx : Deg i x) (hy : Deg j y) :
    Deg (i+j) (Gr.pair x y) := by
  rw [Deg,Gr.wt_pair,hx,hy,map_smul,map_smul, Int.cast_add, add_smul]
  rfl

theorem Gr.tensor_ofDeg {G H J : Gr} {n : ℤ} {f : G.tensor H →ₗ[ℚ] J}
    (h : ∀ i x, Deg i x → ∀ j y, Deg j y → Deg (n+(i+j)) (f (Gr.pair x y))) :
    OfDeg n f := by
  rw [ofDeg_iff]
  intro z
  induction z using Gr.tensor_induction with
  | pair i x hx j y hy =>
    rw [h _ _ hx _ _ hy,hx.pair hy,map_smul,Int.cast_add n,add_smul]
  | add _ _ h k =>
    rw [map_add,map_add,map_add,map_add,h,k,smul_add]
    abel

namespace Gr

def tensor_map {G H G' H' : Gr} (f : G →ₗ[ℚ] G') (g : H →ₗ[ℚ] H') :
    G.tensor H →ₗ[ℚ] G'.tensor H' :=
  TensorProduct.map f g

@[simp] theorem tensor_map_pair {G H G' H' : Gr} (f : G →ₗ[ℚ] G') (g : H →ₗ[ℚ] H') (x y) :
    tensor_map f g (pair x y) = pair (f x) (g y) :=
  map_tmul f g x y

end Gr

namespace Ch

def tensorD (A B : Ch) : A.toGr.tensor B →ₗ[ℚ] A.toGr.tensor B :=
  Gr.tensor_map A.d .id + Gr.tensor_map (A.signs 1) B.d

theorem tensorD_pair (A B : Ch) {i} {x : A} (hx : Deg i x) (y : B) :
    A.tensorD B (Gr.pair x y) = Gr.pair (A.d x) y + sign i • Gr.pair x (B.d y) := by
  simp [tensorD, Gr.signs_apply _ hx]

/-- Tensor product of complexes, direct-sum totalization. -/
abbrev tensor (A B : Ch) : Ch where
  toGr := A.toGr.tensor B
  d := A.tensorD B
  d_deg := by
    have h : OfDeg 1 (A.tensorD B) := by
      apply Gr.tensor_ofDeg
      intro i x hx j y hy
      rw [tensorD_pair _ _ hx]
      exact Deg.add (by simpa only [show i+1+j = 1+(i+j) by omega] using hx.d.pair hy)
        ((by simpa only [show i+(j+1) = 1+(i+j) by omega] using hx.pair hy.d :
          Deg (1+(i+j)) _).smul _)
    intro n z hz
    rw [add_comm]
    exact h hz
  dd z := by
    induction z using Gr.tensor_induction with
    | pair i x hx j y hy =>
      rw [tensorD_pair _ _ hx,map_add,tensorD_pair _ _ hx.d,map_smul,tensorD_pair _ _ hx]
      simp [sign_add]
    | add _ _ h k => rw [map_add,map_add,h,k,add_zero]

theorem d_pair (A B : Ch) {i} {x : A} (hx : Deg i x) (y : B) :
    (A.tensor B).d (Gr.pair x y) = Gr.pair (A.d x) y + sign i • Gr.pair x (B.d y) :=
  tensorD_pair A B hx y

end Ch
end OAI.NumberTheory.Langlands.DG
