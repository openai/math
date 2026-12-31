module

public import OAI.NumberTheory.Langlands.AG.ChowRat.Cross
public import OAI.NumberTheory.Langlands.AG.Classifier
public import OAI.NumberTheory.Langlands.AG.Pick
public import OAI.NumberTheory.Langlands.AG.SmoothModel

/-!
# Supported branch characters via WK
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Pearl

open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
variable [Orientation k]
variable {X Y : Space k} {d e : ℕ}


open ChowRat
variable {Z E : Space k}

/-- To read off coherent meaning of a WK class on an ordinary branch envelope:
on any QP probe B on the envelope its alternating coherent class is the
usual pullback of ξ (via diagonal Tor), restricted to the selected sheet. -/
def Realizes (f : Z ⟶ X) (i : Z ⟶ E) (π : E ⟶ X)
    (ξ : G.all Z) (P : WK (Set.range (ptMap i))) : Prop :=
  ∀ {B U S : Space k} [QP B] (v : B ⟶ E)
    {u : B ⟶ X} (_ev : v ≫ π = u)
    {a : U ⟶ Z} {j : U ⟶ B} (_sheet : IsPullback a j i v)
    {b : S ⟶ Z} {q : S ⟶ B} (branch : IsPullback b q f u)
    (g : U ⟶ S) (_ea : g ≫ b = a) (_ej : g ≫ q = j)
    (D : WK (doubleSet X)) (_hD : diagonalClass D),
    QP U ∧ ClosedImm j ∧ OpenImm g ∧
    toG j (WK.pull v Set.Subset.rfl P) = G.pull g _ _ (diagTor branch D ξ)

variable [ChowModelAPI k]
variable (k)

/-- Companion to Cross. -/
structure BranchCharacter : Prop where
  ordinary {X Z E : Space k} [QP X] [QP Z] {d}
      (hs : Smooth (toPt X)) (hd : PureDim X d)
      {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}
      (h : IsClassifier f i π) :
      -- Together with Cross.character gives existence/uniqueness of realizations
      Function.Bijective (charge i (Set.range (ptMap i))) ∧
      ∀ (α : Op f) (ξ : G.all Z), α.eval (rrClass X) = G.rr Z ξ →
        ∀ P, (Realizes f i π ξ P ↔ charge i (Set.range (ptMap i)) P = α.pick h.w)
  -- to compare realizations against WK on perfected envelopes
  perfected {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
      {X Z E : Space k} [PerfectLocal p X] {d}
      (m : SmoothModel p X d)
      {f : Z ⟶ X} {i : Z ⟶ E} {π : E ⟶ X}
      (h : IsClassifier f i π) :
      Function.Bijective (charge i (Set.range (ptMap i)))

end Pearl
end OAI.NumberTheory.Langlands.AG
