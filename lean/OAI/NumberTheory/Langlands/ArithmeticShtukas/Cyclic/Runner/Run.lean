module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.TurnTheorem
public import OAI.NumberTheory.Langlands.LabelCoeff
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Above

/-!
# Cyclic theorem specializing to label coefficients

We state the `Runner` property at a prime and choice of scope.
Given any list of legs and basic (normalized) Hecke eigenfunction,
one gets a successful system of turn states with the Satake
roots in any prescribed order. This can also be used at
`B.mate`, the conjugate eigenfunction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications AG AG.Space

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)
variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p.val l.ground.k S.n S.Emb]
  [Crossing p.val l.ground.k S.n S.Emb]
  [ChainOrientation p.val l.ground.k S.n S.Emb]
  [TileOrientation p.val l.ground.k S.n S.Emb]
  [HaveLocale]

/-- Existence of turn states with normalization. -/
def Runner : Prop :=
  ∀ (d : Lists S.n S.Emb) (B : Basic F S.n S.conductor S.b)
    (r : AbovePrime F p → Fin S.n → ℂˣ),
    (∀ v, Finset.univ.val.map (fun i => (r v i : ℂ)) = B.roots v.1) →
    ∃ t : TurnStates d (r ∘ l.above) (markedTurns (l.setting Unit).wtRep),
      Successful S.hn (l.setting Unit).wtRep (l.weightsUnit (B.weight l)) t


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
