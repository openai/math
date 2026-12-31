module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafTensor

/-! # Tensor product of adic systems -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory
open scoped TensorProduct

variable {S : Site} {X Y : Spc}

namespace Sh

variable {F G H F' G' : Sh S X}

def preTensor (u : F.Hom F') (v : G.Hom G') : F.Pair G (F'.tensor G') where
  pt p := ((((F'.tmul G').pt p).flip.comp (v.pt p)).flip.comp (u.pt p))
  mem hx hy := (F'.tmul G').mem (u.mem hx) (v.mem hy)

def Hom.tensor (u : F.Hom F') (v : G.Hom G') : (F.tensor G).Hom (F'.tensor G') :=
  (preTensor u v).tensorLift

lemma Hom.tensor_tmul (u : F.Hom F') (v : G.Hom G') :
    (F.tmul G).Comm (F'.tmul G') u v (u.tensor v) :=
  fun p x y => (preTensor u v).tensorLift_tmul p x y

lemma pull_tmul (u : Y ⟶ X) :
    (F.tmul G).pull u = (F.pull u).tmul (G.pull u) := rfl

lemma Killed.tensor {n : ℕ} (h : F.Killed n) (G : Sh S X) :
    (F.tensor G).Killed n := by
  intro p z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    exact (map_nsmul ((F.tmul G).pt p |>.flip y) n x).symm.trans
      (by rw [h,map_zero])
  | add _ _ hx hy => rw [smul_add,hx,hy,add_zero]

end Sh

namespace Adic

variable {ℓ : ℕ} (A B : Adic ℓ S X)

@[instance_reducible]
def tensor : Adic ℓ S X where
  obj n := (A.obj n).tensor (B.obj n)
  step n := (A.step n).tensor (B.step n)
  killed n := (A.killed n).tensor _

def tmul : A.Pair B (A.tensor B) where
  app n := (A.obj n).tmul (B.obj n)
  comm n := (A.step n).tensor_tmul _

lemma pull_tensor (f : Y ⟶ X) :
    (A.tensor B).pull f = (A.pull f).tensor (B.pull f) := rfl

lemma pull_tmul (f : Y ⟶ X) :
    (A.tmul B).pull f = (A.pull f).tmul (B.pull f) := rfl

variable {A B} {C A' B' : Adic ℓ S X}

def Pair.tensorLift (m : A.Pair B C) : (A.tensor B).Hom C where
  app n := (m.app n).tensorLift
  comm n := Sh.tensor_ext (fun p x y => by
    rw [Sh.Hom.comp_pt,AddMonoidHom.comp_apply,Sh.Pair.tensorLift_tmul,
      Sh.Hom.comp_pt,AddMonoidHom.comp_apply]
    exact (m.comm n p x y).trans (by
      rw [← (m.app n).tensorLift_tmul]
      exact congrArg _ ((A.step n).tensor_tmul (B.step n) p x y).symm))

lemma Pair.tensorLift_tmul (m : A.Pair B C) :
    (A.tmul B).Comm m A.id B.id m.tensorLift :=
  fun n p x y => (m.app n).tensorLift_tmul p x y
lemma tensor_ext {f g : (A.tensor B).Hom C}
    (e : ∀ n p (x : (A.obj n).pt p) (y : (B.obj n).pt p),
      (f.app n).pt p (x ⊗ₜ[ℤ] y) = (g.app n).pt p (x ⊗ₜ[ℤ] y)) :
    f = g :=
  Hom.ext (funext fun n => Sh.tensor_ext (e n))

def preTensor (u : A.Hom A') (v : B.Hom B') :
    A.Pair B (A'.tensor B') where
  app n := Sh.preTensor (u.app n) (v.app n)
  comm n p x y :=
    ((A'.step n).tensor_tmul (B'.step n) p ((u.app _).pt p x) ((v.app _).pt p y)).trans
      (by rw [u.comm_pt,v.comm_pt]; rfl)

def Hom.tensor (u : A.Hom A') (v : B.Hom B') : (A.tensor B).Hom (A'.tensor B') :=
  (preTensor u v).tensorLift

lemma Hom.tensor_tmul (u : A.Hom A') (v : B.Hom B') :
    (A.tmul B).Comm (A'.tmul B') u v (u.tensor v) :=
  fun n => (u.app n).tensor_tmul (v.app n)

end Adic

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
