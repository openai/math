module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Performance

/-!
# Replayed width entrances

A letter to a row: old entrance bakes at the year selected by the row,
row entrance bakes again on the projected route. Use a law that for
these baked projected routes with bridging angles, the moving pieces
of the shift are fed to their row counterparts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith LatticeModifications Supply Couture Rush Gig
open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
variable (W : Palace S)

/-- Needed only for keyed horizontal sources and visits; this general two-site
form suffices for sampling a projecting Beat entrance. -/
def Projection : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
    {X : WireSys W.bg.N} {p : Nat.Primes} {e : (W.B.prime p).Eval}
    {d : RankDress X.op W.M}
    {b : U.Branch V} {c : U'.Branch V'} {f : I' → I} {g : J' → J}
    {w : J → ℝ}
    {r : Route I J X (W.o p e).sys},
    W.hall.Keyed (W.hall.look d) → b.Bridges c f g →
    (∀ᶠ i in U'.f, W.hall.Baked d (b.over (f i)) (W.poster p e ∘ w) (r (f i))) →
    W.hall.Done d c (W.poster p e ∘ w ∘ g) (fun i j => r (f i) (g j)) →
    (W.hall.shift d b (W.poster p e ∘ w) r).Feeds f g
      (W.hall.shift d c (W.poster p e ∘ w ∘ g) (fun i j => r (f i) (g j)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
