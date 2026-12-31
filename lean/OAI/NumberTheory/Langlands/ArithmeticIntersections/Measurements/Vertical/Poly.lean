module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Means

/-!
# Polynomial computations in raw and model algebras
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}


namespace Assembly.Model

variable {d : Assembly.Data p N L} (M : Assembly.Model d)

instance (w t) : NormedAlgebra (QpBar p) (M.A w t) :=
  NormedAlgebra.restrictScalars (QpBar p) (Cp p) (M.A w t)

instance (w t) : IsScalarTower (QpBar p) (Cp p) (M.A w t) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

lemma map_algebraMap {u v : d.W} {t} (h : u ≤ v) (x : QpBar p) :
    M.map (t := t) h (algebraMap _ _ x) = algebraMap _ _ x :=
  ((M.map h).restrictScalars _).commutes x

lemma map_aeval {u v : d.W} {t} (h : u ≤ v)
    {J : Type*} (f : J → M.A u t) (Q : MvPolynomial J (QpBar p)) :
    M.map h (MvPolynomial.aeval f Q) =
      MvPolynomial.aeval ((M.map h) ∘ f) Q := by
  exact MvPolynomial.comp_aeval_apply f ((M.map h).restrictScalars _) Q

end Assembly.Model

namespace Raw

lemma algebraMap_eq (rank : Ω → ℕ) (x : QpBar p) :
    algebraMap _ (Raw p Ls) x = Raw.sc rank (algebraMap _ (Cp p) x) := by
  rw [Raw.sc_algMap]
  rfl

lemma aeval_apply {J : Type*} (f : J → Raw p Ls) (Q : MvPolynomial J (QpBar p)) (n : Ω) :
    MvPolynomial.aeval f Q n = MvPolynomial.aeval (fun j => f j n) Q :=
  MvPolynomial.comp_aeval_apply f
    (Pi.evalAlgHom (QpBar p) (fun i => Signal p (Ls i)) n) Q

end Raw

namespace World

variable [RawLaw] [Assembly.Theorem]
variable [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {u v w : World D} {t b : ℝ} {Y Z : Raw p Ls} {a : Apt N}

variable {J : Type*} {f : J → Raw p Ls} {x : J → D.model.A w t}

lemma means_const (c : QpBar p) :
    w.Means t (algebraMap _ _ c) (algebraMap _ _ c) := by
  rw [Raw.algebraMap_eq D.rank]
  exact Means.sc _

lemma means_poly (Q : MvPolynomial J (QpBar p)) (h : ∀ j, w.Means t (f j) (x j)) :
    w.Means t (MvPolynomial.aeval f Q) (MvPolynomial.aeval x Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]
    exact means_const _
  | add Q R h k => rw [map_add,map_add]; exact h.add k
  | mul_X Q j k =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact k.mul (h j)

omit [Assembly.Theorem] in
lemma compact_poly (Q : MvPolynomial J (QpBar p)) (h : ∀ j, w.Compact (f j)) :
    w.Compact (MvPolynomial.aeval f Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C,Raw.algebraMap_eq D.rank]
    exact Assembly.Data.compact_sc (d := D.rawData) _
  | add Q R h k => rw [map_add]; exact h.add k
  | mul_X Q j k => rw [map_mul,MvPolynomial.aeval_X]; exact k.mul (h j)

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
