module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CoreTest
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowSignal
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Primes

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Data of a tag test. -/
structure TagTest (Q : DigitPrime K) (s : Scale Q.q sa)
    {k : Type} [Field k] (A : SpectralAlgebra k s.m) (E : Type)
    extends CoreTest K A E where
  q_ne : (Q.q : k) ≠ 0
  l : ℝ
  mem : l ∈ s.core.carrier

variable {Q : DigitPrime K} {s : Scale Q.q sa}
variable {k : Type} [Field k] {A : SpectralAlgebra k s.m} {E ι : Type}

/-- Initial conditions. -/
structure TagTest.Good (t : TagTest Q s A E)
    (V : View Plane E) (lows : ι → Low Q E) : Prop where
  available : t.toCoreTest.Available V
  low (i : ι) {P : Momentum} {f : ℝ}
    (h : P.s = (f : EReal))
    (hmem : t.l * f ∈ (lows i).S.carrier)
    (hgap : ((3 / 4 : ℝ) : EReal) < P.coord (lows i).dest) :
    A.Pass 1 (t.eval (lows i).x) P

namespace TagTest

variable {F : Type}

/-- Restrict a test to base labels. -/
def project (t : TagTest Q s A E) (f : E → F) : TagTest Q s A F where
  toCoreTest := t.toCoreTest.project f
  q_ne := t.q_ne
  l := t.l
  mem := t.mem

@[simp] lemma project_l (t : TagTest Q s A E) (f : E → F) : (t.project f).l = t.l := rfl

@[simp] lemma project_toCoreTest (t : TagTest Q s A E) (f : E → F) :
    (t.project f).toCoreTest = t.toCoreTest.project f := rfl

variable {t : TagTest Q s A E} {f : E → F} {V : View Plane E} {W : View Plane F}
variable {lows : ι → Low Q E}

/-- Initial conditions inherited if each low signal of the base system occurs
in the extension (and the views are compatible). -/
lemma Good.project_of_mem (h : t.Good V lows)
    (hf : W.comap f ≤ V.center) {ι' : Type} {base : ι' → Low Q F}
    (hlows : ∀ i, ∃ j, lows j = (base i).comap f) :
    (t.project f).Good W base where
  available := h.available.project hf
  low i := by
    obtain ⟨j, hj⟩ := hlows i
    intro P r hr hmem hgap
    have claim := h.low j hr
    rw [hj] at claim
    exact claim hmem hgap

lemma Good.project {base : ι → Low Q F} (h : t.Good V (fun i => (base i).comap f))
    (hf : W.comap f ≤ V.center) : (t.project f).Good W base :=
  h.project_of_mem hf (fun i => ⟨i, rfl⟩)

lemma Good.mono (h : t.Good V lows) {V' : View Plane E} (hV : V' ≤ V.center) :
    t.Good V' lows where
  available := h.available.mono hV
  low := h.low

end TagTest
end OAI.NumberTheory.ExtendedRiemannHypothesis
