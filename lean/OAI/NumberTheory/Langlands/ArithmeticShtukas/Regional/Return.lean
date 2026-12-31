module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Wide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Message

/-!
# Return ticket at an identity office
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith LatticeModifications Supply Couture Rush Gig
open Filter

variable {I : Type} {U : UFrame I}

abbrev postbox (U : UFrame I) := (UFrame.Branch.id U).trans (wide U)

lemma bridge_postbox {K : Type} {Z : UFrame K} {I' : K → Type}
    {U' : ∀ k, UFrame (I' k)}
    (π : (Z.bind U').Reindex U) (k) :
    (postbox U).Bridges (postbox (U' k)) (π.piece k) ((stretch π).piece k) := by
  unfold postbox
  rw [UFrame.Branch.id_trans,UFrame.Branch.id_trans]
  exact bridgeStretch π k

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
variable {W : Palace S}
variable {X : WireSys W.bg.N}
variable {p : Nat.Primes} {e : (W.B.prime p).Eval}
variable {l : S.Scope p} {a : S.QuakeShape}

variable {K : Type} {Z : UFrame K}
variable {I' : K → Type} {U' : ∀ k, UFrame (I' k)}
variable {π : (Z.bind U').Reindex U}

variable {P : Seat W X U}

abbrev addressee (P : Seat W X U) (e : (W.B.prime p).Eval)
    (T : I → Terrain l fun _ => a) (r : Route I I X (W.o p e).sys) :=
  P.Ticket e (postbox U) (T ∘ Sigma.fst) (size I) (fun i j => r i j.1)

abbrev sent (P : Seat W X U) (e : (W.B.prime p).Eval)
    (r : Route I I X (W.o p e).sys) :=
  Projected P e (postbox U) (size I) (fun i j => r i j.1)

theorem return_ticket
    (law : Projection W)
    (key : W.hall.Keyed P.look)
    {r : Route I I X (W.o p e).sys}
    {T : I → Terrain l fun _ => a}
    {d : ∀ k, Deck (U' k)}
    (done : sent P e r)
    (sync : ∀ᶠ k in Z.f, P.deck.Sync (π.piece k) (d k))
    (renew : ∀ᶠ k in Z.f,
      sent (P.row (π.piece k) (d k)) e (Seat.rowRoute π π r k))
    {n} (ticket : addressee P e T r n) :
    ∀ᶠ k in Z.f,
      addressee (P.row (π.piece k) (d k)) e (T ∘ π.piece k)
        (Seat.rowRoute π π r k)
        (n.pull ((stageSample (stretch π)).piece k)) := by
  have t := ticket_projects
    (T := T ∘ Sigma.fst) (σ := stretch π) (b' := fun k => postbox (U' k))
    law key done sync (.of_forall (bridge_postbox π))
    renew ticket
  exact t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
