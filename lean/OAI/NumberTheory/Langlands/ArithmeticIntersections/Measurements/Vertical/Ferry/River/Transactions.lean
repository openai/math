module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.River
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Append
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Actions
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ferry.Carries.Basics

/-!
# Transactions at scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
open Catalogue Oscillator Literal OC

namespace Ferry

variable {o : Bool} {s : Scale} {p : ℕ} [Fact p.Prime] {N : Type}

open Filter

universe u

variable {Ω : Type} {I : Type u} {f : Frame s}

namespace River

variable (R : River Ω I f p N) {L M : Ω → Type}
variable [∀ ω, Finite (L ω)] [∀ ω, Finite (M ω)]

variable [Process] [Helpers]

lemma record (w : Ω → Book N) (v : (ω : Ω) → L ω → M ω) :
    R.Addresses (fun ω _ => Sale.record (o := o) (w ω) (v ω))
      (fun ω i => (R.scene i).D.record (w ω) (v ω)) :=
  fun _ h => Eventually.of_forall fun _ _ => (Carries.record _ _).mono h.le

lemma empty :
    R.Addresses (fun ω _ => Sale.empty (o := o) (L := L ω)) (fun _ _ => ⊥) :=
  fun _ h => Eventually.of_forall fun _ _ => Carries.empty.mono h.le

namespace Addresses

variable {R}
variable {S T : (ω : Ω) → I → Sale o s p N (L ω)} {x y : R.Grid L}

omit [Process] [Helpers] in
lemma congr (h : R.Addresses S x) (he : ∀ᶠ ω in R.U, ∀ i, x ω i = y ω i) :
    R.Addresses S y := by
  intro ε hε
  filter_upwards [h ε hε, he] with ω hω he i
  rw [← he]
  exact hω i

omit [Helpers] in
lemma pull (h : R.Addresses S x) (g : (ω : Ω) → M ω → L ω) :
    R.Addresses (fun ω i => (S ω i).pull (g ω))
      (fun ω i => (x ω i).pull (g ω)) :=
  fun ε hε => (h ε hε).mono fun _ hω i => (hω i).pull _

lemma rename (h : R.Addresses S x) (e : Ω → Equiv.Perm Var) :
    R.Addresses (fun ω i => (S ω i).rename (e ω)) x :=
  fun ε hε => (h ε hε).mono fun _ hω i => (hω i).rename _

lemma vert (h : R.Addresses S x) (t : Ω → ℝ) :
    R.Addresses (fun ω i => (S ω i).vert (t ω))
      (fun ω i => (R.scene i).D.vertState (t ω) (x ω i)) :=
  fun ε hε => (h ε hε).mono fun _ hω i => (hω i).vert _

lemma append (h : R.Addresses S x) (k : R.Addresses T y)
    (hf : ∀ ω i, (S ω i).Fresh (T ω i)) :
    R.Addresses (fun ω i => (S ω i).append (T ω i) (hf ω i)) (fun ω i => x ω i ⊔ y ω i) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with ω hω kω i
  exact ((hω i).append (kω i) _).mono (add_halves ε).le

/-- Can add an anchor as an explicit initial record. -/
lemma anchor (h : R.Addresses S x)
    {w : Ω → Book N} {v : (ω : Ω) → L ω → M ω}
    (held : ∀ᶠ ω in R.U, ∀ i, (R.scene i).D.record (w ω) (v ω) ≤ x ω i) :
    R.Addresses (fun ω i =>
      (Sale.record (w ω) (v ω)).append (S ω i) (Sale.fresh_record ..)) x :=
  ((R.record w v).append h _).congr (held.mono fun _ hω i => sup_eq_right.mpr (hω i))

end Addresses

end River

end Ferry
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
