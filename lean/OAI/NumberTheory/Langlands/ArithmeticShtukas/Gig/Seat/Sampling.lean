module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Performance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Row

/-!
# Sampling a performance
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Theme Emission Couture Rush Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Seat

variable {P : Seat W X U} {e : (W.B.prime p).Eval}
  {b : U.Branch V} {T : J → Terrain l y} {w : J → ℝ}
  {k : Route I J X (W.o p e).sys} {q : ℝ}
  {K : Type} {Z : UFrame K} {I' J' : K → Type}
  {U' : ∀ a, UFrame (I' a)} {V' : ∀ a, UFrame (J' a)}
  {π : (Z.bind U').Reindex U} {σ : (Z.bind V').Reindex V}
  {b' : ∀ a, (U' a).Branch (V' a)}
  {d : ∀ a, Deck (U' a)}

abbrev rowRoute (π : (Z.bind U').Reindex U) (σ : (Z.bind V').Reindex V)
    (k : Route I J X (W.o p e).sys) (a : K) :
    Route (I' a) (J' a) X (W.o p e).sys :=
  fun i j => k (π.piece a i) (σ.piece a j)

lemma Ticket.sample {n} (t : P.Ticket e b T w k n)
    (feed : ∀ᶠ a in Z.f,
      (P.showtime e b w k).Feeds (π.piece a) ((stageSample σ).piece a)
        ((P.row (π.piece a) (d a)).showtime e (b' a)
          (w ∘ σ.piece a) (rowRoute (W := W) (e := e) π σ k a)))
    (sy : ∀ᶠ a in Z.f, P.deck.Sync (π.piece a) (d a)) :
    ∀ᶠ a in Z.f,
      (P.row (π.piece a) (d a)).Ticket e (b' a)
        (T ∘ σ.piece a) (w ∘ σ.piece a) (rowRoute (W := W) (e := e) π σ k a)
        (n.pull ((stageSample σ).piece a)) :=
  by
    have h := Embark.pieces (k' := fun a =>
      (P.row (π.piece a) (d a)).showtime e (b' a)
        (w ∘ σ.piece a) (rowRoute (W := W) (e := e) π σ k a))
        (f := π) (e := stageSample σ) (b' := fun a => staged (b' a)) t feed sy
    exact h


lemma Performance.baked_sample {qb : K → ℝ}
    (h : P.Performance e b T w k q)
    (rows : ∀ᶠ a in Z.f,
      (P.row (π.piece a) (d a)).Performance e (b' a)
        (T ∘ σ.piece a) (w ∘ σ.piece a) (rowRoute π σ k a) (qb a)) :
    ∀ᶠ a in Z.f, ∀ᶠ i in (U' a).f,
      W.hall.Baked P.dress ((staged b).over (π.piece a i))
        (W.poster p e ∘ w ∘ Sigma.fst) (fun j => k (π.piece a i) j.1) ∧
      W.hall.Baked P.dress ((staged (b' a)).over i)
        ((W.poster p e ∘ w ∘ Sigma.fst) ∘ (stageSample σ).piece a)
        ((fun j => k (π.piece a i) j.1) ∘ (stageSample σ).piece a) := by
  have r := π.tendsto.eventually h.done
  rw [Z.eventually_bind] at r
  filter_upwards [r,rows] with a e s
  exact e.and s.done

end Seat

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
