module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Packet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Dial

/-!
# Blackboard readiness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

set_option autoImplicit false

open P2 Geo Filter

namespace Surface

variable (X : Surface)

/-- Public Blackboard target at a stage: realize a fine and a coarse
packet for menus of points, over sufficiently large number fields.
`S` is an exceptional set of rational primes.
`T` is the test set of rational primes.
`z`, `w` are the fine and coarse menus.
`e`, `f` locate the endpoints (D-torsion points) on those menus.
The packets share a dial. Translation by the distinguished torsion point
`τ` advances it by one tick. At the test places the fine packet certifies
walks between close points. For the coarse packet, a match with tolerance
at most `exp (-s.P)` gives a skip. For existence with a fixed exceptional
set, see the theorem
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.blackboard`. -/
def BlackboardReady (S : Finset Nat.Primes) {k : Knob} (s : Stage k) : Prop :=
  ∀ T : Finset Nat.Primes, T.Nonempty → Disjoint S T →
  ∀ (Γ : Type) [AddCommGroup Γ] (incl : Γ →+ X.Pt),
    Function.Injective incl → (∀ x, x ∈ Set.range incl ↔ s.D • x = 0) →
  ∀ τ : Γ, addOrderOf τ = s.r →
  ∀ (I J : Type) [Finite I] [Finite J]
    (z : I → X.Pt) (w : J → X.Pt) (e : Γ → I) (f : Γ → J),
    (∀ t, z (e t) = incl t) →
    (∀ t, w (f t) = incl t) →
    (∀ i, X.ht (z i) ≤ (s.D:ℝ)⁻¹) →
    (∀ j, X.ht (w j) ≤ s.P ^ (0.6 - 100*k.a)) →
  ∀ᶠ K : Level in atTop,
    ∃ (d : Dial s) (trans : Γ →+ d.Y) (bins : IPlace K → d.Bin)
      (b : BinGame s K d.Y)
      (p : Packet .fine b I) (q : Packet .coarse b J),
      trans τ = d.tick 1 ∧
      (∀ v, b.bin v = (bins v).read) ∧
      (∀ v, v ∈ b.test ↔ v.p ∈ T) ∧
      p.base = e 0 ∧ q.base = f 0 ∧
      (∀ t, p.Endpt (e t) (trans t)) ∧
      (∀ t, q.Endpt (f t) (trans t)) ∧
      (∀ (r : Request b) i i' (u : AbsPlace), u.res K = .finite r.v →
        X.Close u (r.v.abs r.π) (z i) (z i') → p.Walk r i i') ∧
      (∀ (v : FPlace K), v ∈ b.test → ∀ π : K, π ≠ 0 → v.abs π ≤ Real.exp (-s.P) →
        ∀ j j' (u : AbsPlace), u.res K = .finite v →
        X.Close u (v.abs π) (w j) (w j') → q.Skips v j j')

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface
