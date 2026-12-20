module
public import OAI.NumberTheory.EllipticRank.Oscillator.Raw

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous NSA Growth HX
set_option synthInstance.maxSize 4096

variable (z : Archive)
variable {I : NSA.Obj.{0}}

/-- Looser than block support on non-Active lanes:
allows the radix mixtures needed in packing. -/
@[internal] def stringKey (tag : Actor z.E ⟶ᵢ I) : z.lanes ⟶ᵢ I ×ᵢ Scratch :=
  ★(fun i => (tag i.2.1.1, i.2.2.1.2.2))

/-- Raw cut invariant under blocks and digit transfers. -/
def Strung (tag : Actor z.E ⟶ᵢ I) (U : z.rawDeck.Sub) : Prop :=
  ∀ A : z.main.mat,
    z.main.Pass z.scope.w z.scope.double A →
    (∀ i j, A i j ≠ 0 → z.stringKey tag i = z.stringKey tag j) →
    (z.main.vx z.scope.w z.scope.double A).image U ≤
      (z.scope.wind z.scope.width).image (U.prod U)

/-- Support prediction at exact G-resolution. -/
def HasStrings [z.Ukulele] : Prop :=
  ∀ {I : NSA.Obj.{0}} (tag : Actor z.E ⟶ᵢ I) (U : z.rawDeck.Sub),
    z.Strung tag U → ∀ A : ActorMat z.E, NF.Audition A →
    (∀ i j, A i j ≠ 0 → tag i = tag j) →
    (z.packed (awaken z.E A)).image U ≤ U

end OAI.NumberTheory.RankCircuits.Archive
