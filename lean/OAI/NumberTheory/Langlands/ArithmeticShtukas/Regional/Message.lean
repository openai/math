module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Sampling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Projection

/-!
# Sampling admissions at Beat entrances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith LatticeModifications Supply Couture Rush Gig
open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
variable {W : Palace S}
variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {X : WireSys W.bg.N}
variable {p : Nat.Primes} {e : (W.B.prime p).Eval}
variable {l : S.Scope p} {a : S.QuakeShape}

variable {K : Type} {Z : UFrame K}
variable {I' J' : K → Type} {U' : ∀ k, UFrame (I' k)} {V' : ∀ k, UFrame (J' k)}
variable {π : (Z.bind U').Reindex U} {σ : (Z.bind V').Reindex V}

variable {P : Seat W X U}
variable {b : U.Branch V}
variable {T : J → Terrain l fun _ => a}
variable {w : J → ℝ}
variable {r : Route I J X (W.o p e).sys}

abbrev Projected (P : Seat W X U) (e : (W.B.prime p).Eval)
    (b : U.Branch V) (w : J → ℝ) (r : Route I J X (W.o p e).sys) : Prop :=
  W.hall.Done P.dress (staged b) (W.poster p e ∘ w ∘ Sigma.fst)
    (fun i j => r i j.1)

variable {b' : ∀ k, (U' k).Branch (V' k)}
variable {d : ∀ k, Deck (U' k)}

theorem ticket_projects
    (law : Projection W)
    (key : W.hall.Keyed P.look)
    (done : Projected P e b w r)
    (sync : ∀ᶠ k in Z.f, P.deck.Sync (π.piece k) (d k))
    (bridge : ∀ᶠ k in Z.f, b.Bridges (b' k) (π.piece k) (σ.piece k))
    (renew : ∀ᶠ k in Z.f,
      Projected (P.row (π.piece k) (d k)) e (b' k)
        (w ∘ σ.piece k) (Seat.rowRoute π σ r k))
    {n} (ticket : P.Ticket e b T w r n) :
    ∀ᶠ k in Z.f, (P.row (π.piece k) (d k)).Ticket e (b' k)
      (T ∘ σ.piece k) (w ∘ σ.piece k)
      (Seat.rowRoute (W := W) (e := e) π σ r k)
      (n.pull ((stageSample σ).piece k)) := by
  have ae := π.tendsto.eventually done
  rw [Z.eventually_bind] at ae
  refine ticket.sample ?_ sync
  filter_upwards [ae,bridge,renew] with k h m u
  exact law (w := w ∘ Sigma.fst) (r := fun i j => r i j.1) key m.staged h u

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
