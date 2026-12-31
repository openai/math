module

public import OAI.NumberTheory.Langlands.BlochKato.Producers
public import OAI.NumberTheory.Langlands.BlochKato.Channel

/-!
# Arithmetic refinement of the SR producer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticGeometry.Langlands


open GlobalLanglandsGroup

variable [PeriodRings] [LocalWDData]
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [HasLoc K]

variable {K} in
open Module in
/-- Readings made from these classes. Integral matrices simultaneously
for all widths; their characteristic-zero meaning, in fixed bases. -/
def Movie.Native {n m : ℕ} (B : Movie K n m)
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
    {X : FRep (QpBar p) (AbsGal ℚ)} (c : Fin m → X.Z1) : Prop :=
  ∃ (j : B.D.K →+* QpBar p)
    (x : Basis (Fin n) (QpBar p) X)
    (z : Basis (Fin m) (QpBar p) (Fin m → QpBar p))
    (d : Fin m → X.Z1),
    Isometry j ∧ (∀ a, ι (j (B.D.ι a)) = B.D.σ a) ∧
    (∀ i, X.mkH1 (d i) = X.mkH1 (c i)) ∧
    ∀ g, ∃ (f : X × X × (Fin m → QpBar p) →ₗ[QpBar p] X)
        (V : Matrix (Fin n) (Fin n) (integers B.D.K))
        (O : Matrix (Fin n) (Fin n ⊕ Fin n ⊕ Fin m) (integers B.D.K)),
      (∀ h v s, f (h, v, s) = X.ρ g h + (∑ i, s i • (d i) g) + v) ∧
      V.map (fun a : integers B.D.K => j a) = LinearMap.toMatrix x x (X.ρ g) ∧
      O.map (fun a : integers B.D.K => j a) =
        LinearMap.toMatrix (x.prod (x.prod z)) x f ∧
      ∀ k, B.τ.V k ((B.C.F k).proj g) = V.map (Word.mk k) ∧
            B.Y.O k ((B.C.F k).proj g) = O.map (Word.mk k)

def ChannelProducer : Prop :=
  ∀ (O : Origins K) {S : Roll K}, S.Records →
    ∀ {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal ℚ)} {ι : QpBar p ≃+* ℂ},
      X.Geometric → X.Simple → X.HasWeight ι (-1) →
      ∀ {m : ℕ}, 0 < m → ∀ c : Fin m → X.Z1,
        (∀ i, (c i).extension.Geometric) →
        LinearIndependent (QpBar p) (X.mkH1 ∘ c) →
        _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Satake ι X (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.aut K (.id ℚ) ι X) ∧
        ∃ B : Movie K X.dim m,
          B.SR S ((X.ordL ι ∅ : ℝ) / X.dim) ∧ B.Produced O ∧ B.D.ℓ.val = p ∧
          Channel ι X B.C.base.proj B.τ.T (B.C.baseScore S) ∧
          B.Native ι c

variable {K}

lemma ChannelProducer.forget (sr : ChannelProducer K) : SRProducer K := by
  intro O S r p _ X ι gx sx wx m pos c ex li
  obtain ⟨B,ok,prod,res,-⟩ := (sr O r gx sx wx pos c ex li).2
  exact ⟨B,ok,prod,res⟩

end OAI.NumberTheory.Langlands.BlochKato
