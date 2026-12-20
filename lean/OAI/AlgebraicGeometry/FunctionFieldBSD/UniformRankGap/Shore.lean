module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Polar
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassMeasures

/-!
# Boundary behavior of a twisted class

We often work with a class whose restriction to any positive thickening
of the distinguished curve is neutral. Then it makes sense to talk about
its regularity bound on D. This also bounds its restriction on any
positive thickening up to a thickness-dependent shift.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open Scheme Scheme.TC

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

abbrev tcD (n : ℕ) := (P.ι n).tcMap

def Calm (A : P.X.TC) : Prop := ∀ ⦃n⦄, 0 < n → (P.tcD n A).Neutral

structure Shore (A : P.X.TC) (b : ℤ) : Prop where
  calm : P.Calm A
  bound : (P.tcD 1 A).Bound (P.HD 1) b

lemma calm_of_neutral {A : P.X.TC} (ha : A.Neutral) : P.Calm A := fun _ _ => ha.pull _

lemma tcD_tag (n : ℕ) (t) : P.tcD n (tag P.F.H t) = tag (P.HD n) t :=
  tcMap_tag ..

lemma tcD_thin {m n : ℕ} (h : m ≤ n) (A : P.X.TC) :
    (P.X.thickIncl P.F.x h).tcMap (P.tcD n A) = P.tcD m A := by
  rw [tcD, ← comp_tcMap, cutIncl_ι]

def hD (n : ℕ) (A : P.X.TC) (i : ℤ) := (P.tcD n A).h (P.ι n ≫ P.π) i

def eulerD (n : ℕ) (A : P.X.TC) := (P.tcD n A).euler (P.ι n ≫ P.π)

variable {P} {A B : P.X.TC} {a b : ℤ}

lemma Calm.mul (ha : P.Calm A) (hb : P.Calm B) : P.Calm (A * B) := by
  intro n h
  rw [map_mul]
  exact (ha h).mul (hb h)

lemma Calm.tag (ha : P.Calm A) (t : ℤ) : P.Calm (A * tag P.F.H t) :=
  ha.mul (P.calm_of_neutral (neutral_tag ..))

lemma Shore.mono (ha : P.Shore A a) (le : a ≤ b) : P.Shore A b :=
  ⟨ha.calm,ha.bound.mono le⟩

lemma Calm.isBC_thin (ha : P.Calm A) {m n : ℕ} (hn : 0 < n) (le : m ≤ n) :
    ∃ u : ModSh.Map (P.X.thickIncl P.F.x le).map𝒪
      (P.tcD n A).sheaf (P.tcD m A).sheaf, u.IsBC := by
  rw [← P.tcD_thin le A]
  exact (ha hn).isBC _

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
