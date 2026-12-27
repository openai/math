module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Poly


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open Spectrum

variable {d G : Type} {R : Type*} [CommRing R] [Algebra ℚ R] {f : Filtration d R}

namespace Dictionary

variable (D : Dictionary G R) {N : ℕ} (s : Step f N)

def thin (c : ℕ) : Submodule ℚ (Poly d G) :=
  Submodule.span ℚ {p | ∃ a L, p = .z a * L ∧
    SmallAddr a (c*N) ∧ Poly.LocalRel (D.eval s) D.basic c L}

lemma thin_mono {c c'} (hc : c ≤ c') : D.thin s c ≤ D.thin s c' := by
  apply Submodule.span_mono
  rintro _ ⟨a,L,rfl,h,e,d,b,l⟩
  exact ⟨a,L,rfl,h.mono (Nat.mul_le_mul_right _ hc),
    e,d.mono hc,fun x hx i => (b x hx i).trans hc,l⟩

lemma thin_le_cert (c) : D.thin s c ≤ D.cert s c (c*N) := by
  apply Submodule.span_mono
  rintro _ ⟨a,L,rfl,h,r⟩
  refine ⟨.z a,L,rfl,?_,?_,r⟩
  · simp [Poly.z,Poly.DegreeLE]
  · simpa [Poly.z,Poly.SupportLE,SmallAddr] using h

end Dictionary


def Letterbox (P : Presentation d) (soft : Set P.Letter)
    (s : ∀ N, Step f N) (val : ℕ → P.Letter → R) : Prop :=
  ∀ (S : Finset P.Letter) (E : Finset P.EqIdx), ∃ c : ℕ,
    ∀ N, 0 < N → Offer f N (c*N) (c*N^2) c fun G D =>
      ∃ p : P.Letter → Poly d G,
        (∀ v ∈ S, D.eval (s N) (p v) = val N v ∧
          D.Profile N (P.shift v + window N c) c 1 (p v) ∧
          (v ∈ soft → (p v).LinearLE D.basic 0)) ∧
        ∀ e ∈ E, MvPolynomial.aeval p (P.rel e) ∈ D.thin (s N) c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
