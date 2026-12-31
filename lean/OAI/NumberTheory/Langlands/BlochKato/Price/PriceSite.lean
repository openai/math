module

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Stable tensor sites

Matrix-ring presentation of additive symmetric-monoidal categories.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price

/-- Natural isomorphism as a pair of operations on arrows. -/
structure Between {T A : Type} [Mul T] [Mul A] (F G f g : T → A) : Prop where
  fr (x y : T) : f x * F y = f (x * y)
  fl (x y : T) : G x * f y = f (x * y)
  gr (x y : T) : g x * G y = g (x * y)
  gl (x y : T) : F x * g y = g (x * y)
  fg (x y : T) : f x * g y = G (x * y)
  gf (x y : T) : g x * f y = F (x * y)

/-- Stable nonunital algebra data before coherence. The orthogonal copies of
the tensor unit, when needed, are recorded separately as a `Frame`. -/
structure Draft (O : Type) [CommRing O] where
  R : Type
  [ring : NonUnitalRing R]
  [mod : Module O R]
  [tower : IsScalarTower O R R]
  [comm : SMulCommClass O R R]
  Obj : R → Prop
  obj_zero : Obj 0
  idem {x} : Obj x → x * x = x
  obj_add {x y} : Obj x → Obj y → x * y = 0 → y * x = 0 → Obj (x + y)
  units (x y : R) : ∃ e, Obj e ∧ (e * x = x ∧ x * e = x) ∧ e * y = y ∧ y * e = y
  e : R
  t : R →ₗ[O] R →ₗ[O] R
  tt (a b x y) : t a b * t x y = t (a * x) (b * y)
  obj_e : Obj e
  obj_t {x y} : Obj x → Obj y → Obj (t x y)
  te : t e e = e

attribute [instance] Draft.ring Draft.mod Draft.tower Draft.comm

variable {O : Type} [CommRing O]

/-- A stable site; use with Frame for additive tensor categories. -/
structure Site (O : Type) [CommRing O] extends Draft O where
  L : R →ₗ[O] R
  Linv : R →ₗ[O] R
  Rho : R →ₗ[O] R
  Rinv : R →ₗ[O] R
  B : R →ₗ[O] R →ₗ[O] R
  A : R →ₗ[O] R →ₗ[O] R →ₗ[O] R
  Ainv : R →ₗ[O] R →ₗ[O] R →ₗ[O] R
  left : Between (fun x => t e x) id L Linv
  right : Between (fun x => t x e) id Rho Rinv
  braid : Between (T := R × R) (fun x => t x.1 x.2) (fun x => t x.2 x.1)
    (fun x => B x.1 x.2) (fun x => B x.2 x.1)
  assoc : Between (T := R × R × R)
    (fun x => t (t x.1 x.2.1) x.2.2)
    (fun x => t x.1 (t x.2.1 x.2.2))
    (fun x => A x.1 x.2.1 x.2.2)
    (fun x => Ainv x.1 x.2.1 x.2.2)
  pentagon {x y z w} : Obj x → Obj y → Obj z → Obj w →
    t x (A y z w) * A x (t y z) w * t (A x y z) w =
    A x y (t z w) * A (t x y) z w
  hexagon {x y z} : Obj x → Obj y → Obj z →
    A y z x * B x (t y z) * A x y z =
    t y (B x z) * A y x z * t (B x y) z
  triangle {x y} : Obj x → Obj y →
    t x (L y) * A x e y = t (Rho x) y
  Le : L e = e
  Re : Rho e = e
  Be : B e e = e
  Ae : A e e e = e

structure Frame (D : Draft O) where
  c : ℕ → D.R
  r : ℕ → D.R
  ce (j) : c j * D.e = c j
  er (j) : D.e * r j = r j
  rc (i j) : r i * c j = if i = j then D.e else 0
  cr (j) : D.Obj (c j * r j)
  c0 : c 0 = D.e
  r0 : r 0 = D.e

abbrev Site.Frame (D : Site O) := Price.Frame D.toDraft

/-- Strict map, preserving objects; need not preserve a chosen frame. -/
structure Site.Hom (D E : Site O) where
  map : D.R →ₗ[O] E.R
  mul (x y) : map (x * y) = map x * map y
  obj {x} : D.Obj x → E.Obj (map x)
  t (x y) : map (D.t x y) = E.t (map x) (map y)
  e : map D.e = E.e
  L (x) : map (D.L x) = E.L (map x)
  Rho (x) : map (D.Rho x) = E.Rho (map x)
  B (x y) : map (D.B x y) = E.B (map x) (map y)
  A (x y z) : map (D.A x y z) = E.A (map x) (map y) (map z)

instance {D E : Site O} : CoeFun (D.Hom E) (fun _ => D.R → E.R) :=
  ⟨fun f => f.map⟩

end OAI.NumberTheory.Langlands.BlochKato.Price
