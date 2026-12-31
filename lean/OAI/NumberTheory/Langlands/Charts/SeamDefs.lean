module

public import OAI.NumberTheory.Langlands.Row.RowIso
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Priced seams (P1, realization:prices)

We use *paired* charts: one index `x` denotes both the lower chart `x` and its upper partner.
A shift acts oppositely on the partners. Relation `Left x f y` means `f` may be used cost-free
on the lower side, also after tensoring etc.; likewise `Right x f y` on the upper side
(i.e., `f.op` witnesses from upper `y` to upper `x`). One can verify witnesses by supplying
a relation closed under contexts; composition closure and linearity are not required from users.

`P x f y J` is the unnormalized exponential `exp (p_J(x,f,ȳ)/J)`, not the log price.
We only need degeneration to faces for triangular two-block matrices.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u
open scoped Ac

/-- A chart language, freely supporting the basic operations.

An isomorphism `e : A.Iso B` of rows induces `act e` transporting both partners. -/
structure Charts (C : Ac.{u}) [Tensor C] [Rows C] where
  carrier : Row C → Type u
  origin : ∀ A, carrier A
  shift {A} : carrier A → ℝ → carrier A
  act {A B} : A.Iso B → carrier A → carrier B
  sum {A B} (h : Row.Same A B) : carrier A → carrier B → carrier h.sum
  mul {A B} : carrier A → carrier B → carrier (A * B)

namespace Charts

variable {C : Ac} [Tensor C] [Rows C]

instance : CoeFun (Charts C) (fun _ => Row C → Type _) := ⟨carrier⟩

variable (H : Charts C)

/-- Candidate witness relation. Only its restriction to pairs of same-grade rows matters. -/
structure Rel where
  holds {A B : Row C} : H A → Mor A.obj B.obj → H B → Prop

variable {H}

instance : CoeFun H.Rel (fun _ => ∀ {A B}, H A → Mor A.obj B.obj → H B → Prop) := ⟨Rel.holds⟩

namespace Rel
variable (R : H.Rel)

/-- Closed under the contexts `_ ⊕ z`, `z ⊕ _`, `_ ⊗ z`, `z ⊗ _`, shifting. -/
structure Stable : Prop where
  sum_left {A B D} {x : H A} {y : H B} {f} (h : A.Same D) (k : B.Same D) (z : H D) :
    R x f y → R (H.sum h x z) (bip.map f (aid _)) (H.sum k y z)
  sum_right {A B D} {x : H A} {y : H B} {f} (h : D.Same A) (k : D.Same B) (z : H D) :
    R x f y → R (H.sum h z x) (bip.map (aid _) f) (H.sum k z y)
  mul_left {A B D} {x : H A} {y : H B} {f} (h : A.Same B) (z : H D) :
    R x f y → R (H.mul x z) (f ⊗ₐ aid _) (H.mul y z)
  mul_right {A B D} {x : H A} {y : H B} {f} (h : A.Same B) (z : H D) :
    R x f y → R (H.mul z x) (aid _ ⊗ₐ f) (H.mul z y)
  shift {A B} {x : H A} {y : H B} {f} (h : A.Same B) (t : ℝ) :
    R x f y → R (H.shift x t) f (H.shift y t)

/-- Witnesses in both directions. -/
def Iso {A B} (x : H A) (e : A.Iso B) (y : H B) : Prop :=
  R x e.hom y ∧ R y e.inv x

/-- The basic structural witnesses. -/
structure Structural : Prop where
  origin {A B : Row C} (h : A.Same B) (f : Mor A.obj B.obj) : R (H.origin A) f (H.origin B)
  act {A B} (e : A.Iso B) (x : H A) : R.Iso x e (H.act e x)
  inl {A B} (h : A.Same B) (x : H A) (y : H B) : R x bip.inl (H.sum h x y)
  inr {A B} (h : A.Same B) (x : H A) (y : H B) : R y bip.inr (H.sum h x y)
  fst {A B} (h : A.Same B) (x : H A) (y : H B) : R (H.sum h x y) bip.fst x
  snd {A B} (h : A.Same B) (x : H A) (y : H B) : R (H.sum h x y) bip.snd y
  diag {A} (x : H A) : R x (bip.inl + bip.inr) (H.sum .rfl x x)
  codiag {A} (x : H A) : R (H.sum .rfl x x) (bip.fst + bip.snd) x
  mul_one {A} (x : H A) : R.Iso (H.mul x (H.origin 1)) (.mulOne _) x
  one_mul {A} (x : H A) : R.Iso (H.mul (H.origin 1) x) (.oneMul _) x
  mul_comm {A B} (x : H A) (y : H B) :
    R.Iso (H.mul x y) (.mulComm ..) (H.mul y x)
  mul_assoc {A B D} (x : H A) (y : H B) (z : H D) :
    R.Iso (H.mul (H.mul x y) z) (.mulAssoc ..) (H.mul x (H.mul y z))
  mul_origin (A B) :
    R.Iso (H.mul (H.origin A) (H.origin B)) (.refl _) (H.origin (A * B))
  mul_shift {A B} (x : H A) (y : H B) (s t : ℝ) :
    R.Iso (H.mul (H.shift x s) (H.shift y t)) (.refl _) (H.shift (H.mul x y) (s + t))
  shift_zero {A} (x : H A) : R.Iso (H.shift x 0) (.refl _) x
  shift_shift {A} (x : H A) (s t : ℝ) :
    R.Iso (H.shift (H.shift x s) t) (.refl _) (H.shift x (s + t))
  shift_mono {A} (x : H A) {s t : ℝ} : s ≤ t → R (H.shift x s) (aid _) (H.shift x t)

end Rel

variable (H)

/-- Unnormalized price, already exponentiated. -/
structure Price where
  p {A B} : H A → Mor A.obj B.obj → H B → ℝ → ℝ

namespace Price
variable {H}

instance : CoeFun H.Price (fun _ => ∀ {A B}, H A → Mor A.obj B.obj → H B → ℝ → ℝ) := ⟨p⟩

variable (P : H.Price)

/-- Lower witness criterion: price cannot increase, also in larger contexts. -/
structure LeftOK (R : H.Rel) : Prop extends R.Stable where
  mono {A B D} (h : A.Same B) (k : B.Same D) {x : H A} {y : H B} {f} (w : R x f y)
      (g : Mor B.obj D.obj) (z : H D) {J : ℝ} (hJ : 0 < J) :
    P x (f ≫ₐ g) z J ≤ P y g z J

/-- Upper witness criterion. -/
structure RightOK (R : H.Rel) : Prop extends R.Stable where
  mono {A B D} (h : A.Same B) (k : D.Same A) {x : H A} {y : H B} {f} (w : R x f y)
      (g : Mor D.obj A.obj) (z : H D) {J : ℝ} (hJ : 0 < J) :
    P z (g ≫ₐ f) y J ≤ P z g x J

def Left : H.Rel where holds x f y := ∃ R, P.LeftOK R ∧ R x f y
def Right : H.Rel where holds x f y := ∃ R, P.RightOK R ∧ R x f y

/-- Priced seam. Rules only required within grades.
Both the sewing and log-convexity inequalities are stated without logarithms, on prices
raised to the power `J`. -/
structure Good : Prop where
  lower : P.Left.Structural
  upper : P.Right.Structural
  nonneg {A B} (h : A.Same B) (x : H A) (f : Mor A.obj B.obj) (y : H B) {J : ℝ} (hJ : 0 < J) :
    0 ≤ P x f y J
  zero {A B} (h : A.Same B) (x : H A) (y : H B) {J : ℝ} (hJ : 0 < J) :
    P x 0 y J = 0
  shift_left {A B} (h : A.Same B) (x : H A) (f : Mor A.obj B.obj) (y : H B)
      (t : ℝ) {J : ℝ} (hJ : 0 < J) :
    P (H.shift x t) f y J = Real.exp (t / J) * P x f y J
  shift_right {A B} (h : A.Same B) (x : H A) (f : Mor A.obj B.obj) (y : H B)
      (t : ℝ) {J : ℝ} (hJ : 0 < J) :
    P x f (H.shift y t) J = Real.exp (-t / J) * P x f y J
  partner {A} (x : H A) {J : ℝ} (hJ : 0 < J) :
    P x (aid _) x J = A.dim
  sum {A B D E} (h : A.Same B) (k : D.Same E) (l : A.Same D)
      (x : H A) (x' : H B) (f : Mor A.obj D.obj) (g : Mor B.obj E.obj)
      (y : H D) (y' : H E) {J : ℝ} (hJ : 0 < J) :
    P (H.sum h x x') (bip.map f g) (H.sum k y y') J = P x f y J + P x' g y' J
  face {A B D E} (h : A.Same B) (k : D.Same E) (l : A.Same D)
      (x : H A) (x' : H B) (u : Mor h.sum.obj k.sum.obj) (y : H D) (y' : H E)
      (tri : bip.inr ≫ₐ u ≫ₐ bip.fst = 0 ∨ bip.inl ≫ₐ u ≫ₐ bip.snd = 0)
      {J : ℝ} (hJ : 0 < J) :
    P x (bip.inl ≫ₐ u ≫ₐ bip.fst) y J + P x' (bip.inr ≫ₐ u ≫ₐ bip.snd) y' J ≤
      P (H.sum h x x') u (H.sum k y y') J
  mul {A B D E} (h : A.Same D) (k : B.Same E)
      (x : H A) (x' : H B) (f : Mor A.obj D.obj) (g : Mor B.obj E.obj)
      (y : H D) (y' : H E) {J : ℝ} (hJ : 0 < J) :
    P (H.mul x x') (f ⊗ₐ g) (H.mul y y') J = P x f y J * P x' g y' J
  sew {A B D} (h : A.Same B) (k : B.Same D)
      (x : H A) (f : Mor A.obj B.obj) (g : Mor B.obj D.obj) (y : H D)
      {J K : ℝ} (hJ : 0 < J) (hK : 0 < K) :
    P x (f ≫ₐ g) y (J + K) ^ (J + K) ≤ P x f (H.origin B) J ^ J * P (H.origin B) g y K ^ K
  convex {A B} (h : A.Same B) (x : H A) (f : Mor A.obj B.obj) (y : H B)
      {J K : ℝ} (hJ : 0 < J) (hK : 0 < K) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a + b = 1) :
    P x f y (a * J + b * K) ^ (a * J + b * K) ≤ P x f y J ^ (a * J) * P x f y K ^ (b * K)

/-- Normalized comparison in the identity channel. -/
noncomputable def Q {A} (x y : H A) (J : ℝ) : ℝ := P x (aid _) y J / A.dim

end Price
end Charts
end OAI.NumberTheory.Langlands

