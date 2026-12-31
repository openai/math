module

public import OAI.NumberTheory.Langlands.DG.VecBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open CategoryTheory Limits

variable {X Y Z : vec.Obj}

def act : vec.hom X Y →ₗ[ℚ] X →ₗ[ℚ] Y := Gr.app

theorem act_id (x : X) : act (vec.id X) x = x := rfl

theorem act_comp (g : vec.hom Y Z) (f : vec.hom X Y) (x) :
    act (vec.comp g f) x = act g (act f x) := rfl

theorem act_d {f : vec.hom X Y} {n} (h : Deg n f) (x) :
    act ((vec.hom X Y).d f) x = Y.d (act f x) - sign n • act f (X.d x) :=
  Ch.app_d _ _ h x

theorem ext {f g : vec.hom X Y} (h : ∀ x, act f x = act g x) : f = g :=
  Gr.hom_ext h

theorem act_deg {f : vec.hom X Y} {n} :
    Deg n f ↔ OfDeg n (act f) := Gr.deg_hom_iff

def lift (f : X →ₗ[ℚ] Y) (n : ℤ) (h : OfDeg n f) : vec.hom X Y := Gr.mkHom f n h

theorem lift_deg (f : X →ₗ[ℚ] Y) (n : ℤ) (h : OfDeg n f) : Deg n (lift f n h) :=
  Gr.deg_mkHom ..

theorem act_lift (f : X →ₗ[ℚ] Y) (n : ℤ) (h : OfDeg n f) : act (lift f n h) = f := rfl

def chain (f : vec.Z X Y) : Chain X Y where
  val := act f.1
  deg := by intro n x d; simpa only [zero_add] using act_deg.mp f.2.1 d
  d x := by
    have h := act_d f.2.1 x
    rw [f.2.2,map_zero,LinearMap.zero_apply,sign_zero,one_smul] at h
    exact sub_eq_zero.mp h.symm

theorem chain_eq (f : vec.Z X Y) : act f.1 = (chain f).val := rfl

def cycle (f : Chain X Y) : vec.Z X Y :=
  let d : OfDeg 0 f.val := by intro n x h; rw [zero_add]; exact f.deg h
  ⟨lift f.val 0 d,lift_deg .., ext (by
    intro x
    rw [act_d (lift_deg ..),act_lift,f.d,sign_zero,one_smul,
      sub_self,map_zero,LinearMap.zero_apply])⟩

theorem act_cycle (f : Chain X Y) : act (cycle f).1 = f.val := rfl

theorem chain_cycle (f : Chain X Y) : chain (cycle f) = f := rfl

theorem cycle_chain (f : vec.Z X Y) : cycle (chain f) = f := rfl

theorem chain_id (X : vec.Obj) : chain (vec.zid X) = Chain.id X := rfl

theorem chain_comp (g : vec.Z Y Z) (f : vec.Z X Y) :
    chain (vec.zcomp g f) = (chain g).comp (chain f) := rfl

end Vec
end OAI.NumberTheory.Langlands.DG
