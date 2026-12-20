module

public import OAI.NumberTheory.BSD.C02.Rack
public import OAI.NumberTheory.BSD.C02.Mat

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C02

universe u

variable {I : Type u} {K : Type} [Field K] {S : Type}

structure Panel (a : Atmos I K) (C : Catalog S) where
  T : Rack C → Row I → Type (max 1 u)
  [semilat : ∀ R A, SemilatticeSup (T R A)]
  [bot : ∀ R A, OrderBot (T R A)]
  post : ∀ {R B A}, Mat a B A → T R A → T R B
  o : ∀ R A, T R A
  via : ∀ {R S A}, Rack.Iso R S → T R A → T S A
  ten : ∀ {R S A B}, T R A → T S B → T (R*S) (A*B)

  post_one {R A} (x : T R A) : post (1 : Mat a A A) x = x
  post_mul {R A B D} (m : Mat a D B) (n : Mat a B A) (x : T R A) :
    post (m*n) x = post m (post n x)
  post_zero {R A B} (x : T R A) : post (0 : Mat a B A) x = ⊥
  post_add {R A B} (m n : Mat a B A) (x : T R A) :
    post (m+n) x ≤ post m x ⊔ post n x
  post_sup {R A B} (m : Mat a B A) (x y : T R A) :
    post m (x ⊔ y) = post m x ⊔ post m y
  post_scalar {R A} {z : I → K} (hz : a.Weigh z 0) (x : T R A) :
    post (Mat.scalar A hz) x ≤ x
  post_o {A B} (R) {m : Mat a B A} (hm : m.Integral) :
    post m (o R A) ≤ o R B

  via_refl {R A} (x : T R A) : via (.refl R) x = x
  via_trans {R S U A} (r : Rack.Iso R S) (s : Rack.Iso S U) (x : T R A) :
    via (r.trans s) x = via s (via r x)
  via_mono {R S A} (r : Rack.Iso R S) : Monotone (via r : T R A → _)
  via_post {R S A B} (r : Rack.Iso R S) (m : Mat a B A) (x : T R A) :
    via r (post m x) = post m (via r x)
  via_o {R S A} (r : Rack.Iso R S) : via r (o R A) = o S A

  via_prod_ten {R R' S S' A B} (r : Rack.Iso R R') (s : Rack.Iso S S')
      (x : T R A) (y : T S B) :
    via (r.prod s) (ten x y) = ten (via r x) (via s y)
  post_kron_ten {R S A A' B B'} (m : Mat a A' A) (n : Mat a B' B)
      (x : T R A) (y : T S B) :
    post (m.kron n) (ten x y) = ten (post m x) (post n y)
  ten_o (R S A B) : ten (o R A) (o S B) = o (R*S) (A*B)
  ten_sup_left {R S A B} (x x' : T R A) (y : T S B) :
    ten (x ⊔ x') y = ten x y ⊔ ten x' y
  ten_comm {R S A B} (x : T R A) (y : T S B) :
    post (Mat.perm a (Row.prodComm A B)) (via (Rack.Iso.swap R S) (ten x y)) = ten y x
  ten_assoc {R S U A B D} (x : T R A) (y : T S B) (z : T U D) :
    post (Mat.perm a (Row.prodAssoc A B D)) (via (Rack.Iso.assoc R S U) (ten (ten x y) z)) =
      ten x (ten y z)
  ten_o_one {R A} (x : T R A) :
    post (Mat.perm a (Row.prodUnit A)) (via (Rack.Iso.rightUnit R) (ten x (o 1 1))) = x

attribute [instance] Panel.semilat Panel.bot

namespace Panel
variable {a : Atmos I K} {C : Catalog S} (P : Panel a C)
variable {R : Rack C} {A B : Row I}

def act (g : Change a A B) (x : P.T R A) : P.T R B :=
  P.post g.hom x

def sum (x : P.T R A) (y : P.T R B) : P.T R (A+B) :=
  P.post (Mat.inl a A B) x ⊔ P.post (Mat.inr a A B) y

def pad (R : Rack C) (x : P.T 1 A) : P.T R A :=
  P.post (Mat.perm a (Row.prodUnit A)) (P.via (Rack.Iso.leftUnit R) (P.ten x (P.o R 1)))

def shift [CharZero K] [a.Air] (x : P.T R A) (s : ℝ) : P.T R A :=
  P.act (Change.token a A s) x

end Panel
end OAI.NumberTheory.BSD.C02
