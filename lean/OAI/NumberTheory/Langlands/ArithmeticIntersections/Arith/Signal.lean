module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Joint

/-!
# Signals on bundles

A rational commutative action on a bundle, yielding stable heights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open FundamentalCurve Forms CategoryTheory
open scoped Ac

variable {k : Type} [Field k] {R S : Arith}

section
variable (s : k →+* R.k)

/-- Generic endomorphism algebra of a bundle. -/
abbrev Bundle.End (X : R.Bundle) := R.End s X.gen

variable (t : k →+* S.k)

/-- The map respects the given scalars on generic bundles. -/
def Between (m : AddMap R S) : Prop :=
  ∀ (a : k) (X : R.Bundle),
    m.g.map (R.genericScalar s a X.gen) = S.genericScalar t a (m.g X.gen)

variable {s t} {m : AddMap R S}

def Between.end (h : Between s t m) (X : R.Bundle) :
    X.End s →ₐ[k] (m.bundle X).End t where
  __ := m.g.endHom X.gen
  commutes' a := h a X

lemma Between.hom_end (h : Between s t m) (X : R.Bundle) (f : X.End s) :
    KEnd.hom (h.end X f) = m.g.map (KEnd.hom f) := rfl

end

/-- A commutative action. -/
structure Signal (s : k →+* R.k) (A : CommAlgCat.{0} k) where
  carrier : R.Bundle
  act : A →ₐ[k] carrier.End s

namespace Signal

variable {s : k →+* R.k} {t : k →+* S.k}
  {A B C : CommAlgCat.{0} k} (x : Signal s A)

abbrev rank : ℝ := x.carrier.rank

abbrev meter := x.carrier.meter s

abbrev q [Points k] := x.meter.q x.act

/-- The action is rational, with positive-rank carrier. -/
structure Good : Prop where
  pos : 0 < x.rank
  rat : x.meter.Rational x.act

/-- Read an element as an arrow. -/
def hom (a : A) := KEnd.hom (x.act a)

lemma hom_one : x.hom 1 = aid _ := by simp [hom]; rfl

lemma hom_mul (a b : A) : x.hom (a*b) = x.hom b ≫ₐ x.hom a := by
  rw [hom, map_mul]; rfl

lemma hom_pow (a : A) (n : ℕ) : x.hom (a^n) = x.hom a ^n := by simp [hom]

lemma hom_zero : x.hom 0 = 0 := by simp [hom]

lemma hom_add (a b : A) : x.hom (a + b) = x.hom a + x.hom b := by simp [hom]

lemma hom_neg (a : A) : x.hom (-a) = -x.hom a := by simp [hom]

lemma hom_algebraMap (c : k) :
    x.hom (algebraMap k A c) = R.genericScalar s c x.carrier.gen := by
  rw [hom, AlgHom.commutes]; rfl

lemma hom_smul (c : k) (a : A) :
    x.hom (c • a) = R.genericScalar s c x.carrier.gen ≫ₐ x.hom a := by
  rw [Algebra.smul_def, mul_comm, hom_mul, hom_algebraMap]

/-- Restriction. -/
@[implicit_reducible] def comp (f : B ⟶ A) : Signal s B where
  carrier := x.carrier
  act := x.act.comp f.hom

lemma Good.comp {x : Signal s A} (h : x.Good) (f : B ⟶ A) :
    (x.comp f).Good := ⟨h.pos, h.rat.comp f⟩

lemma hom_comp (f : B ⟶ A) (b : B) : (x.comp f).hom b = x.hom (f b) := rfl

/-- Map along an additive functor compatible with coefficients. -/
@[implicit_reducible] def map (m : AddMap R S) (h : Between s t m) : Signal t A where
  carrier := m.bundle x.carrier
  act := (h.end x.carrier).comp x.act

lemma hom_map (m : AddMap R S) (h : Between s t m) (a : A) :
    (x.map m h).hom a = m.g.map (x.hom a) := rfl

/-- Replace carrier via a generic isomorphism. -/
@[implicit_reducible] def replace (X : R.Bundle) (e : IsoA x.carrier.gen X.gen) : Signal s A where
  carrier := X
  act := (KEnd.conj (R.genericScalar s) e).toAlgHom.comp x.act

lemma hom_replace (X e) (a : A) :
    (x.replace X e).hom a = e.inv ≫ₐ x.hom a ≫ₐ e.hom := rfl

/-- Append a spectator. -/
@[implicit_reducible] def left (Y : R.Bundle) : Signal s A where
  carrier := x.carrier.tensor Y
  act := (KEnd.left _ _ _).comp x.act

@[implicit_reducible] def right (X : R.Bundle) : Signal s A where
  carrier := X.tensor x.carrier
  act := (KEnd.right _ _ _).comp x.act

variable (y : Signal s B)

/-- Joint action. -/
@[implicit_reducible] def tensor : Signal s (Meter.pairRing A B) where
  carrier := x.carrier.tensor y.carrier
  act := Meter.joint (x.left y.carrier).act (y.right x.carrier).act (fun _ _ => KEnd.commute _ _)

lemma tensor_left (a) :
    (x.tensor y).act (Meter.left A B a) = (x.left y.carrier).act a :=
  Meter.joint_left (x.left y.carrier).act (y.right x.carrier).act (fun _ _ => KEnd.commute _ _) _

lemma tensor_right (b) :
    (x.tensor y).act (Meter.right A B b) = (y.right x.carrier).act b :=
  Meter.joint_right (x.left y.carrier).act (y.right x.carrier).act (fun _ _ => KEnd.commute _ _) _

lemma hom_tensor_left (a) :
    (x.tensor y).hom (Meter.left A B a) = x.hom a ▷ₐ y.carrier.gen := by
  rw [hom, tensor_left]; rfl

lemma hom_tensor_right (b) :
    (x.tensor y).hom (Meter.right A B b) = x.carrier.gen ◁ₐ y.hom b := by
  rw [hom, tensor_right]; rfl

/-- Comparison along an algebra map (with a change of carrier). -/
def Matches (f : A ⟶ B) : Prop :=
  ∃ e : IsoA x.carrier.gen y.carrier.gen, x.carrier.Rat y.carrier e.hom ∧
    ∀ a, x.hom a ≫ₐ e.hom = e.hom ≫ₐ y.hom (f a)

variable [Points k]

/-- Real independent pairing. -/
def cross (p : Phi A) (q : Phi B) : ℝ :=
  (x.tensor y).q.bil (Phi.map (Meter.left A B) p) (Phi.map (Meter.right A B) q)
