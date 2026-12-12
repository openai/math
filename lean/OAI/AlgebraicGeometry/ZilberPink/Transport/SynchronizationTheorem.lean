module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.Synchronization
public import OAI.AlgebraicGeometry.ZilberPink.Transport.Normalize
import OAI.AlgebraicGeometry.ZilberPink.Transport.SeedSum
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index

/-! Synchronization from gates and sampling. -/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
open Grid ValuedLattice Nonstandard OAI.NumberTheory.Transcendence PeriodBounds

variable [Tangent.Current]

def Gates : Prop :=
  ∀ᵂ M, ∀ [RegisterKit M] {S : Scale}, S.Good →
    ∀ {P : Protocol S} {W : P.Lineup}, Timed W →
    ∀ {R : ★ Region}, Fit S R →
    ∀ {n : Ix} {x : S.PhaseSection n} {y}, Seed W R x y → PiecewiseMinimality y

private inductive Offered [M : World] [Arith M] [RegisterKit M]
    {S : Scale} {P : Protocol S} (W : P.Lineup) (R : ★ Region) :
    {A : Wire} → P.Sample A → Prop
  | mk {n : Ix} {x : S.PhaseSection n} {y} : Seed W R x y → Offered W R y

private lemma offer_empty :
    ∀ᵂ M, ∀ [RegisterKit M] [IndexWorld M] {S : Scale} {P : Protocol S}
      (W : P.Lineup) (R : ★ Region), 0 ≤ S.ρ →
      ∃ A, ∃ y : P.Sample A, Offered W R y := by
  eventually M =>
  intro _ _ S P W R r
  refine ⟨_, ⊥, .mk (n := Ix.empty) ⟨inferInstance,.unit _ inferInstance,?_,?_⟩⟩
  · intro q
    have e : chime W R (Scale.PhaseSection.unit S Ix.empty) q = Wire.Register.cold _ P.t _ := by
      transfer
      exact Subsingleton.elim ..
    rw [e]
    exact q.seat.bench.rep_cold _
  · intro q
    rw [Pi.bot_apply,size_bot]
    exact Wire.mass_nonneg r _

theorem sync_of (gates : Gates) (sampling : Sampling) : Synchronization := by
  eventually M =>
  have := ‡IndexWorld.event
  intro _ S good P W timed R fit
  have r : 0 ≤ S.ρ := good.k.log.nonneg
  let s : Pool P.samples :=
    { gen := Offered W R
      small := by
        rintro _ _ ⟨hx⟩
        exact fit.small _ hx.fin
      merge := by
        rintro _ _ _ _ ⟨hx⟩ ⟨hy⟩
        obtain ⟨_,hz,e⟩ := ‡merge_seed r timed hx hy
        exact ⟨_,_,.mk hz,e⟩ }
  obtain ⟨L,h⟩ := normalize (‡sampling good P) r s (‡offer_empty W R r) (by
    rintro _ _ ⟨hx⟩
    have := hx.fin
    exact .of ⟨_,IndexWorld.card _⟩ fit.len (‡gates good timed fit hx))
  exact ⟨L,fun hx => h (Offered.mk hx)⟩

end OAI.AlgebraicGeometry.ZilberPink.Transport.Protocol
