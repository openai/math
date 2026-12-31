module

public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.AR.Ladder

/-!
# Boxes and reading prices

Interface. Box realization of restriction maps for **all floors**.
The reading prices shift the fixed-window tariff to new floors.

We require shrink maps, but impose just their interaction with reading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I V Ω : Type} {n : I → ℝ}

structure Boxes (e : V → I) (R : AR n) where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  base (v : V) : AF (R.L (e v)) C
  box (X : R.C) (a : V → ℝ) : C
  read (v : V) (X : R.C) (a : V → ℝ) (l t : ℝ) : Mor (base v (R.win (e v) X l t)) (box X a)
  shrink {X Y : R.C} (f : Mor X Y) (a b : V → ℝ) : Mor (box X a) (box Y b)

namespace Boxes

attribute [instance] abel measured

variable {e : V → I} {R S : AR n} {a t : V → ℝ}

abbrev Stack (e : V → I) (R : AR n) (X : R.C) (a t : V → ℝ) :=
  ∀ v, Sb (R.win (e v) X (a v) (t v))

def climb (F : Hom R S) {X} (D : Stack e R X a t) : Stack e S (F.row X) a t :=
  fun v => F.winSub (e v) (D v)

variable [Fintype V]

def span (M : Boxes e R) {X} (D : Stack e R X a t) : Sb (M.box X a) :=
  Finset.univ.sup fun v =>
    (M.read v X a (a v) (t v)).push ((M.base v).sub (D v))

def dot (n : I → ℝ) (e : V → I) (a : V → ℝ) := ∑ v, n (e v) * a v

def degree (n : I → ℝ) (e : V → I) (a : V → ℝ) := -dot n e a

def residue {X} (D : Stack e R X a t) (U : Sb (R.gen X)) (v : V) : ℝ :=
  gap (D v) (R.sp (e v) U (a v) (t v))

def score {X} (D : Stack e R X a t) (U : Sb (R.gen X)) : EReal :=
  -R.d X U + ((degree n e a * rk U + dot n e (residue D U) : ℝ) : EReal)

variable (Z : Ladder n Ω)

def drill : ℕ → ∀ i, ∀ X, Stack e (Z.R i) X a t → EReal
  | 0, _, _, D => ⨅ U, score D U
  | N+1, i, _, D => drill N (i+1) _ (climb (Z.step i).toHom D)

def price (i) {X} (D : Stack e (Z.R i) X a t) : EReal :=
  ⨅ N, drill Z N i X D

structure Proper (i) (M : Boxes e (Z.R i)) : Prop where
  scales v : (M.base v).Scales (n (e v))
  len X a : len M.C (M.box X a) = max (degree n e a) 0 * len _ ((Z.R i).gen X)
  ch v X {a l t l' t'} (hl : l ≤ l') (ht : t ≤ t') (hla : l' ≤ a v) :
    (M.base v).map (((Z.R i).win (e v) X).ch l t l' t') ≫ₐ M.read v X a l' t' = M.read v X a l t
  natural v {X Y} (f : Mor X Y) {a b} (hab : a ≤ b) {l} (hla : l ≤ a v) (t) :
    M.read v X a l t ≫ₐ M.shrink f a b =
      (M.base v).map ((((Z.R i).win (e v)).map f).seg l t) ≫ₐ M.read v Y b l t
  span {X a t} (D : Stack e (Z.R i) X a t) (ha : 0 ≤ degree n e a) (ht : a ≤ t) :
    (rk (M.span D) : EReal) = price Z i D

end Boxes

def BoxesThm : Prop :=
  ∀ {I V Ω : Type} {n : I → ℝ} [Fintype V] {e : V → I},
    Function.Injective e →
    ∀ (Z : Ladder n Ω) (L : Panel.Law Ω), Z.Good L →
    ∃ (M : Boxes e (Z.R 0)) (_ : LengthComplete M.C)
      (D : Ac.{0}) (_ : Abel D) (_ : Measured D) (_ : LengthComplete D)
      (P : Panel Ω M.C D)
      (s : ∀ v, AF ((Z.R 1).L (e v)) D)
      (b : ∀ v, AI (((Z.step 0).loc (e v)).seq (s v)) ((M.base v).seq P.J)),
      M.Proper Z 0 ∧ P.rate = L.rate ∧ (∀ v, (s v).Scales (n (e v))) ∧
      ∀ v g X, (s v).map (((Z.step 0).locOp (e v) g).app X) ≫ₐ ((b v).app X).hom =
        ((b v).app X).hom ≫ₐ (P.action g).app (M.base v X)

end OAI.NumberTheory.Langlands.AR
