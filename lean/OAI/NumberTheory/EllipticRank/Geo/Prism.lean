module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

/-- Additive projection (for coding by fixed points in the finite case). -/
structure Prism (X : Type) [AddCommGroup X] where
  pro : X →+ X
  idem (x) : pro (pro x) = pro x

namespace Prism

variable {X Y ι : Type} [AddCommGroup X] [AddCommGroup Y]
variable (P P' : Prism X) (Q Q' : Prism Y)

abbrev Fix := {x // P.pro x = x}

def mass := Nat.card P.Fix

def raw (x : X) : P.Fix := ⟨P.pro x,P.idem x⟩

def write (f : P.Fix) (x : X) := x - P.pro x + f.val

@[simp] theorem pro_write (f x) : P.pro (P.write f x) = f.val := by
  rw [write,map_add,map_sub,P.idem,f.property,sub_self,zero_add]

@[simp] theorem raw_write (f x) : P.raw (P.write f x) = f := Subtype.ext (P.pro_write ..)

@[simp] theorem write_raw (x) : P.write (P.raw x) x = x := sub_add_cancel ..

@[simp] theorem overwrite (f g x) : P.write f (P.write g x) = P.write f x := by
  rw [write,pro_write,write,write]
  abel

def Apart := ∀ x, P.pro (P'.pro x) = 0

theorem pro_apart (h : P.Apart P') (g x) : P.pro (P'.write g x) = P.pro x := by
  have : P.pro g.val = 0 := by rw [← g.property,h]
  rw [write,map_add,map_sub,h,this,sub_zero,add_zero]

theorem raw_apart (h : P.Apart P') (g x) : P.raw (P'.write g x) = P.raw x :=
  Subtype.ext (P.pro_apart P' h ..)

theorem write_comm (h : P.Apart P') (h' : P'.Apart P) (f g x) :
    P.write f (P'.write g x) = P'.write g (P.write f x) := by
  rw [write,P.pro_apart P' h]
  conv_rhs => rw [write,P'.pro_apart P h']
  unfold write
  abel

def black (X : Type) [AddCommGroup X] : Prism X := ⟨0, fun _ => rfl⟩

@[simp] theorem mass_black : (black X).mass = 1 := by
  let e : Unit ≃ (black X).Fix :=
    ⟨fun _ => ⟨0,rfl⟩,fun _ => (),fun _ => rfl,fun f => Subtype.ext f.property⟩
  simp [mass,←Nat.card_congr e]

theorem apart_black : P.Apart (black X) := fun _ => map_zero _

theorem black_apart : (black X).Apart P := fun _ => rfl

def full (X : Type) [AddCommGroup X] : Prism X := ⟨AddMonoidHom.id _, fun _ => rfl⟩

@[simp] theorem mass_full : (full X).mass = Nat.card X :=
  Nat.card_congr ⟨Subtype.val,fun x => ⟨x,rfl⟩,fun _ => rfl,fun _ => rfl⟩

def prod : Prism (X × Y) where
  pro := P.pro.prodMap Q.pro
  idem x := Prod.ext (P.idem x.1) (Q.idem x.2)

@[simp] theorem mass_prod : (P.prod Q).mass = P.mass * Q.mass := by
  unfold mass
  rw [← Nat.card_prod]
  apply Nat.card_congr
  exact (show (P.prod Q).Fix ≃ P.Fix × Q.Fix from
    ⟨fun f => (⟨_,congrArg Prod.fst f.property⟩,⟨_,congrArg Prod.snd f.property⟩),
     fun g => ⟨(g.1.val,g.2.val),Prod.ext g.1.property g.2.property⟩,
     fun _ => rfl,fun _ => rfl⟩)

theorem apart_prod {P P' : Prism X} {Q Q' : Prism Y} (h : P.Apart P') (g : Q.Apart Q') :
    (P.prod Q).Apart (P'.prod Q') :=
  fun _ => Prod.ext (h _) (g _)

def repeatOn (ι : Type) : Prism (ι → X) where
  pro := {
    toFun := fun x i => P.pro (x i)
    map_zero' := funext (fun _ => map_zero _)
    map_add' := fun _ _ => funext (fun _ => map_add _ _ _)
  }
  idem _ := funext (fun _ => P.idem _)

theorem apart_repeatOn {P P' : Prism X} (h : P.Apart P') :
    (P.repeatOn ι).Apart (P'.repeatOn ι) :=
  fun _ => funext (fun _ => h _)

@[simp] theorem mass_repeatOn [Finite ι] :
    (P.repeatOn ι).mass = P.mass ^ Nat.card ι := by
  let e : (P.repeatOn ι).Fix ≃ (ι → P.Fix) :=
    ⟨fun f i => ⟨_,congrFun f.property i⟩,fun g => ⟨_,funext (fun i => (g i).property)⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [mass,Nat.card_congr e,Nat.card_fun]
  rfl

def other : Prism X where
  pro := AddMonoidHom.id _ - P.pro
  idem x := by
    change (x - P.pro x) - P.pro (x - P.pro x) = x - P.pro x
    rw [map_sub,P.idem,sub_self,sub_zero]

@[simp] theorem other_pro (x) : P.other.pro x = x - P.pro x := rfl

theorem apart_other : P.Apart P.other := fun _ => by simp [P.idem]
theorem other_apart : P.other.Apart P := fun _ => by simp [P.idem]

theorem mass_other : P.mass * P.other.mass = Nat.card X := by
  unfold mass
  rw [←Nat.card_prod]
  let e : X ≃ P.Fix × P.other.Fix := {
    toFun := fun x => (P.raw x, P.other.raw x)
    invFun := fun fg => fg.1.val + fg.2.val
    left_inv := fun x => by
      change P.pro x + (x - P.pro x) = x
      abel
    right_inv := by
      rintro ⟨f,g⟩
      have hv : P.pro g.val = 0 := by rw [←g.property,P.apart_other]
      have hu : P.other.pro f.val = 0 := by rw [←f.property,P.other_apart]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · change P.pro (_ + _) = _
        rw [map_add,f.property,hv,add_zero]
      · change P.other.pro (_ + _) = _
        rw [map_add,g.property,hu,zero_add]
  }
  exact Nat.card_congr e.symm

/-- Section/retraction certifies alphabet. -/
theorem mass_of {Z : Type} (read : X → Z) (lift : Z → X)
    (eq : ∀ x, P.pro x = lift (read x)) (rt : ∀ z, read (lift z) = z) :
    P.mass = Nat.card Z :=
  Nat.card_congr (show P.Fix ≃ Z from
    ⟨fun f => read f.val,fun z => ⟨lift z,by rw [eq,rt]⟩,
      fun f => Subtype.ext ((eq _).symm.trans f.property),rt⟩)

end Prism
end OAI.NumberTheory.EllipticRank.Geo
