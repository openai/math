module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Positive.Code

/-!
# Component semantics for projections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Positive

open Oscillator Filter
open scoped NNRat
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {I J : Type}
variable {Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} [∀ n, Finite (Ls n)]

variable {D : Stage p N κ} {w v : World D} {X Y : I → Raw p Ls}
variable {B : Kind N} {A : Atom N I} {F : Code N I}

lemma eval_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (x : I → R) (t : Term I) : aeval (φ ∘ x) t = φ (aeval x t) :=
  (MvPolynomial.comp_aeval_apply x φ.toIntAlgHom _).symm

omit [∀ n, Finite (Ls n)] in
lemma eval_apply (t : Term I) (n) :
    aeval X t n = aeval (fun i => X i n) t :=
  (eval_map (Pi.evalRingHom (fun n => Signal p (Ls n)) n) X t).symm

namespace Atom

/-- Atom-level test. -/
def Test (A : Atom N I) (c : LocalScene p N) (P : Probe c.D.data L)
    (K : Kit c.s p N L) (Z : I → Signal p L) : Prop :=
  A.kind.Test c P K (aeval Z A.term)

lemma holds_iff :
    A.Holds w X ↔ ∀ᶠ n in D.U, A.Test (D.c n) (D.bg n) (w.k n) (fun i => X i n) := by
  simp only [Holds, Kind.Holds, Test, eval_apply]

lemma Test.congr {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
    {Z Z'} (h : A.Test c P K Z) (e : ∀ i ∈ A.term.vars, Z i = Z' i) :
    A.Test c P K Z' := by
  have eq : aeval Z A.term = aeval Z' A.term :=
    MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => e i hi) rfl
  rwa [Test, ← eq]

lemma Holds.congr (h : A.Holds w X) (e : ∀ i, ∀ᶠ n in D.U, X i n = Y i n) : A.Holds w Y := by
  have k : ∀ᶠ n in D.U, ∀ i ∈ A.term.vars, X i n = Y i n :=
    (eventually_all_finset _).mpr fun i _ => e i
  rw [holds_iff] at *
  exact (h.and k).mono fun _ z => z.1.congr z.2

end Atom

lemma Code.Holds.congr (h : F.Holds w X) (e : ∀ i, ∀ᶠ n in D.U, X i n = Y i n) : F.Holds w Y :=
  h.imp fun _ k b => (k b).congr (by rintro (_|_); exact e _; exact .of_forall fun _ => rfl)

end Parapet.Positive

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
