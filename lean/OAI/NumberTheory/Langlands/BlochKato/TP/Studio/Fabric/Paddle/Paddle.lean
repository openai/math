module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom

/-!
# Propagation witnesses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R : Type} [Ring R]
variable {P S B : Type}
  [AddCommGroup P] [Lattice P]
  [AddCommGroup S] [PartialOrder S] [Turn S]
  [AddCommGroup B] [Lattice B]
  (F : Fabric R (Twist P S)) (t : Bed P S B)

/-- For each allowed edge, arbitrarily large payments admitting disjoint guards.
Separated from the condition that payments are monic modulo that edge: this portion
can be checked directly by geometry and inherited. -/
def Paddle (a : Roads S) : Prop :=
  ∀ ⦃i j x⦄, i ≠ j → 0 ≤ x → a i j x → ∀ b : B, 0 ≤ b →
    ∃ p q g h, 0 ≤ p ∧ 0 ≤ q ∧ b ≤ t.pole p ∧ b ≤ t.pole q ∧ g ⊓ h = 0 ∧
      F.Guard {mark i p, seam i j x} (mark j g) ∧
      F.Guard {mark i q, seam i j x} (mark j h)

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B]
variable {F t} {a : Roads S}

lemma Paddle.passes (hp : F.Paddle t a) (ok : t.OK) (cov : F.Covered)
    (mon : ∀ ⦃i j x⦄, i ≠ j → 0 ≤ x → a i j x → ∀ p, 0 ≤ p →
      F.Monic {seam i j x} (mark i p)) : F.Passes t a := by
  intro i j x hij hx ha b hb
  obtain ⟨p,q,g,h,hp,hq,wp,wq,hgh,hg,hh⟩ := hp hij hx ha b hb
  exact ⟨_,Debit.step cov ok ⟨mon hij hx ha _ hp,hg⟩ ⟨mon hij hx ha _ hq,hh⟩ hgh wp wq⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
