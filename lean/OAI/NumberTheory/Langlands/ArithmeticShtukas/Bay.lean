module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Display
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Angles

/-!
# Paying on a steady rise

Now fix one island `z` (it is understood to be good) and one Counter.
To every station with records `r` and wage height H we
associate a display for the counter. On valid terrain with
a Gentle height we request uniform pane certificates, angles,
paid incidence along movements, and height independence.

For the EP payout comparison we will also need an epic spoke
into the actual wage. Only needed at a specific final station;
not treated here.

Scale one throughout.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.CategoryTheory _root_.Filter DG
open scoped _root_.Topology Ac
open LatticeModifications Place Supply Emission Rush

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} [QLinear B.N] {g : Foundry B S} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {m : Actual B p} {t : Timbral m} {hp : m.Polished} {s : g.Shop}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

set_option backward.isDefEq.lazyProjDelta false

namespace Alps.Rise

structure TallPort (x : Rise l y I) (μ : Mist l y t)
    (f : Face) (d : Deck U) (r : x.Forms t) (H : I → ℝ) :
    Prop extends x.Port t f d r, x.Tall μ f d r H

end Alps.Rise

namespace Tyrol

open Alps Alps.Rise Wall Teller

variable {R : Roster} {D : Wall.Shape R}
variable (M : Model t hp s l y) {f : Face}

open Lab Venue in
/-- Criterion for paying even through a composite movement at given budget index
and certified stalls. -/
structure ThroughWheel {σ : Type} [Finite σ] (Q : Counter D σ) (n : ℕ) where
  rel {A B : Venue (orthant σ)} (X : Stall Q A) (Y : Stall Q B) (f : A.C ⟶ B.C) : Prop
  comp {A B C : Venue (orthant σ)} {X : Stall Q A} {Y : Stall Q B} {Z : Stall Q C} {f g} :
    X.Certified n → Y.Certified n → Z.Certified n →
    rel X Y f → rel Y Z g → rel X Z (f ≫ g)
  collect {A B : Venue (orthant σ)} {X : Stall Q A} {Y : Stall Q B} {s f} :
    X.Certified n → Y.Certified n → rel X Y f →
    Q.dir.Eligible s → f.collect 1 (Y.wage s) = X.wage s

abbrev Model.stop (f : Face) (z : Island l y)
    (U : UFrame I) (c : Cabin) (r : (steady z c I).Forms t) :=
  M.pod U (steady z c I) f r

structure Bay (Q : Counter D f) (z : Island l y) where
  stay {I : Type} (U : UFrame I) (c : Cabin)
    (r : (steady z c I).Forms t) (H : I → ℝ) (d : Deck U) :
    Display Q (M.stop f z U c r).v
  replay {I J : Type} {U : UFrame I} {V : UFrame J} (p : V.Reindex U)
    (c : Cabin) (r : (steady z c I).Forms t)
    (α : (steady z c I).Reads) (β : (steady z c J).Reads) :
    ((M.stop f z U c r).v α).C ⟶
      ((M.stop f z V c ((steady z c I).form r p)).v β).C

namespace Bay

variable {M} {Q : Counter D f} {z : Island l y}
variable (Y : Bay M Q z)

abbrev stall (U : UFrame I) (c : Cabin)
    (r : (steady z c I).Forms t) (H : I → ℝ) (d : Deck U) :=
  (Y.stay U c r H d).suite

structure Replays (p : V.Reindex U) (c : Cabin) (r : (steady z c I).Forms t)
    (H : I → ℝ) (d : Deck U) (d' : Deck V) : Prop where
  passport (α β) : Policy.Replay p α β →
    ((M.stop f z U c r).v α).Passport
      ((M.stop f z V c ((steady z c I).form r p)).v β) (.id _) 1
      (Y.replay p c r α β)
  passes (a) : ∃ b, ∀ α β, Policy.Replay p α β →
    ((M.stop f z U c r).pic α).Sends
      ((M.stop f z V c ((steady z c I).form r p)).pic β)
      (Y.replay p c r α β) a b
  spoke (α β) : Policy.Replay p α β →
    (Y.stall U c r H d α).Spoke
      (Y.stall V c ((steady z c I).form r p) (H ∘ p) d' β)
      (Y.replay p c r α β)

abbrev row (V : UFrame J) (c : Cabin)
    (r : (steady z c (Σ _ : I, J)).Forms t) (H : (Σ _ : I, J) → ℝ) (di : I → Deck V)
    (α : (steady z c (Σ _ : I, J)).Reads) (i : I) :
    Stall Q (M.booths f V (steady z c _) r α i) :=
  Y.stall V c ((steady z c _).form r (rowIn J i)) (H ∘ rowIn J i) (di i)
    (α.pre (rowIn J i))

/-- Comparable heights give comparisons in both directions.
A deck inclusion gives a comparison in the forward direction;
we also require one backward if cofinal (when we expect an iso). -/
structure Rolls (μ : Mist l y t) (T : Rail M f) {n : ℕ} (W : ThroughWheel Q n) : Prop where
  height {I : Type} {U : UFrame I} {c} {d : Deck U} {r H H' α} :
    (steady z c I).TallPort μ f d r H → (steady z c I).TallPort μ f d r H' →
    H ≤ H' →
    (Y.stall U c r H d α).Certified n → (Y.stall U c r H' d α).Certified n →
    W.rel (Y.stall U c r H d α) (Y.stall U c r H' d α) (𝟙 _) ∧
    W.rel (Y.stall U c r H' d α) (Y.stall U c r H d α) (𝟙 _)
  hop {I : Type} {U : UFrame I} {c} {d d' : Deck U} {r r' H α} :
    (steady z c I).Incl t f d r d' r' →
    (steady z c I).TallPort μ f d r H → (steady z c I).TallPort μ f d' r' H →
    (Y.stall U c r H d α).Certified n → (Y.stall U c r' H d' α).Certified n →
    W.rel (Y.stall U c r H d α) (Y.stall U c r' H d' α) (T.hop U _ r r' α) ∧
    (Cofinal d d' → ∀ [IsIso (T.hop U (steady z c I) r r' α)],
      W.rel (Y.stall U c r' H d' α) (Y.stall U c r H d α) (inv (T.hop U _ r r' α)))

structure Valid (μ : Mist l y t) (T : Rail M f) (n : ℕ) : Prop where
  honest {I : Type} {U : UFrame I} {c} {d : Deck U} {r H} :
    (steady z c I).TallPort μ f d r H →
    (Y.stay U c r H d).TrueAt (M.stop f z U c r).gen n
  angles {I : Type} {U : UFrame I} {c} {d : Deck U} {r H} :
    (steady z c I).TallPort μ f d r H →
    Angles z c (Y.stay U c r H d).v
  wheel [OfficeLaw] [Lab.BookLaw] [Price.InitialAPI] [SealLaw] :
    ∃ W : ThroughWheel Q n, Y.Rolls μ T W
  recore {I : Type} {U : UFrame I} {c k : Cabin} {ρ : k.Reindex c}
    {d : Deck U} {r r' H α β} :
    (steady z c I).TallPort μ f d r H → (steady z k I).TallPort μ f d r' H →
    M.paint (steady z c I) ρ r = r' → Policy.Recore ρ α β →
    (Y.stall U c r H d α).Spoke (Y.stall U k r' H d β)
      (M.recore U (steady z c I) f ρ r r' α β)
  replay {I J : Type} {U : UFrame I} {V : UFrame J} {p' : V.Reindex U}
    {c} {d : Deck U} {d' : Deck V} {r H} :
    (steady z c I).TallPort μ f d r H →
    (steady z c J).TallPort μ f d' ((steady z c I).form r p') (H ∘ p') →
    d.Sync p' d' →
    Y.Replays p' c r H d d'
  spray {I J : Type} {U : UFrame I} {V : UFrame J} {c} {d : Deck (U.bindConst V)}
    {di r H α} :
    (steady z c _).Choir t f d di r →
    (steady z c _).TallPort μ f d r H →
    (∀ᶠ i in U.f,
      (steady z c J).TallPort μ f (di i) ((steady z c _).form r (rowIn J i)) (H ∘ rowIn J i)) →
    (Y.stall (U.bindConst V) c r H d α).Spray U (Y.row V c r H di α)
      (T.scan U V (steady z c _) r α)

end Bay
end Tyrol
end OAI.NumberTheory.Langlands.ArithmeticShtukas
