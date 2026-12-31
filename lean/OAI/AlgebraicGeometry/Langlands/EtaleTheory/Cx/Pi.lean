module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Augment

/-! # Products -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

namespace Cx
open Function

variable {I : Type 1}

@[instance_reducible]
def pi (A : I → Cx) : Cx where
  X n := .of (∀ i, (A i).X n)
  d n := AddMonoidHom.piMap (fun i => (A i).d n)
  d_d n x := funext fun i => (A i).d_d n (x i)

namespace Pi

variable {A B C : I → Cx} {D : Cx}

def eval (i : I) : (pi A).Hom (A i) where
  f _ := Pi.evalAddMonoidHom _ i
  comm _ _ := rfl

def lift (f : ∀ i, D.Hom (A i)) : D.Hom (pi A) where
  f n := AddMonoidHom.pi (fun i => (f i).f n)
  comm n x := funext fun i => (f i).comm n x

def map (f : ∀ i, (A i).Hom (B i)) : (pi A).Hom (pi B) where
  f n := AddMonoidHom.piMap (fun i => (f i).f n)
  comm n x := funext fun i => (f i).comm n (x i)

lemma ses {f : ∀ i, (A i).Hom (B i)} {g : ∀ i, (B i).Hom (C i)}
    (h : ∀ i, SES (f i) (g i)) : SES (map f) (map g) :=
  fun n => ShortExact.piMap (fun i => h i n)

def pair (p : ∀ i, (A i).Pair (B i) (C i)) : (pi A).Pair (pi B) (pi C) where
  cup e := bi (fun x y i => (p i).cup e (x i) (y i))
    (fun x x' y => funext fun i => DFunLike.congr_fun (map_add ((p i).cup e) (x i) (x' i)) (y i))
    (fun x y y' => funext fun i => map_add ((p i).cup e (x i)) (y i) (y' i))
  d_cup e x y := funext fun i => (p i).d_cup e (x i) (y i)

def H (n : ℕ) : (pi A).H n →+ (∀ i, (A i).H n) :=
  AddMonoidHom.pi (fun i => (eval i).H n)

lemma H_bijective (n : ℕ) : Bijective (H (A := A) n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro c
    induction c using Cx.induction with
    | cls x hx =>
      intro h
      have h (i) : (A i).cls (x i) (congrFun hx i) = 0 := congrFun h i
      cases n with
      | zero =>
        have : x = 0 := funext fun i => (A i).eq_zero_of_cls (h i)
        subst x; exact (pi A).cls_zero
      | succ n =>
        choose y hy using fun i => (A i).exact_of_cls (h i)
        exact ((pi A).cls_congr (funext hy).symm).trans ((pi A).cls_d y)
  · intro c
    have rep (i) (d : (A i).H n) : ∃ x hx, (A i).cls x hx = d := by
      induction d using Cx.induction; exact ⟨_,_,rfl⟩
    choose x hx e using fun i => rep i (c i)
    exact ⟨(pi A).cls x (funext hx), funext e⟩

lemma H_map (f : ∀ i, (A i).Hom (B i)) (n) (c) (i) :
    H n ((map f).H n c) i = (f i).H n (H n c i) := by
  induction c using Cx.induction; rfl

lemma gap (f : ∀ i, (A i).Hom (B i)) (n) (h : ∀ i, (f i).Gap n) :
    (map f).Gap n where
  inj := fun _ _ e => (H_bijective n).1 <| funext fun i =>
    (h i).inj (by rw [← H_map, ← H_map, e])
  surj := by
    intro l e c
    choose x hx using fun i => (h i).surj e (H l c i)
    obtain ⟨y,rfl⟩ := (H_bijective l).2 x
    exact ⟨y, (H_bijective l).1 <| funext fun i => by rw [H_map, hx]⟩

lemma qi (f : ∀ i, (A i).Hom (B i)) (h : ∀ i, (f i).QI) : (map f).QI :=
  (map f).qi_iff.mpr fun n => gap f n fun i => (f i).qi_iff.mp (h i) n

end Pi
end Cx
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
