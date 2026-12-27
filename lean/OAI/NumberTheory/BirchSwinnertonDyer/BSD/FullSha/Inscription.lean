module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Dial
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Plan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Cassette
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Toll
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Contact

/-!
# Movement data structures

An `Inscription` supplies a `Script` for a scaling of any signed edge.
Scripts package arithmetic inputs to branch transfer:
packet data tracking arch bins and deep congruences;
endpoint plans for successful branches at horizontal pins;
and a toll and walks paying for mixing within inertia orbits.

There are no actual points needed in the data. Construction
of the data from points (raw seed) is in other files.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 Obs

variable {k : Knob} {K₀ K K' : Level} {p : Nat.Primes}
section
variable {Γ : Type} [AddCommGroup Γ]

namespace Script

variable {s : Stage k} {h : K₀ ≤ K}

/-- At one horizontal pin on one branch, the plan can transfer
the branch's tuple to endpoints at this pin. The endpoints encode
our target shift function plus a function of the vertical tag. -/
def Hit (h' : K ≤ K')
    (q : Pins K p → (Fin s.m → ℤ) →+ Γ) (e : Fin s.m → ℤ)
    {d : Dial s} {b : Geo.BinGame s K' d.Y}
    (plan : Geo.Plan b (Cassette s Γ))
    (tuple : Branch h → plan.Tuple)
    (u : Pins K' p) (target : Cassette s Γ → d.Y) (σ : Branch h) : Prop :=
  ∃ f : Γ → d.Y, plan.Match u.finite (tuple σ)
    (fun a => target a + f (Cassette.tag (q (σ.target (u.down h'))) e a))

end Script

/-- Movement data, obtained after the edge choice and edge scaling. -/
structure Script (s : Stage k) (p : Nat.Primes) (h : K₀ ≤ K) (h' : K ≤ K')
    (q : Pins K p → (Fin s.m → ℤ) →+ Γ) (e : Fin s.m → ℤ) where
  d : Dial s
  game : Geo.BinGame s K' d.Y
  bins : IPlace K' → d.Bin
  bin (v) : game.bin v = (bins v).read
  test (u : Pins K' p) : u.finite ∈ game.test
  plan : Geo.Plan game (Cassette s Γ)
  tuple : Branch h → plan.Tuple
  toll : Toll s K' (resource K) (Branch h)
  credit (u) (σ τ) : Linked h' u σ τ → toll.credit u σ = toll.credit u τ
  walks (u σ) : toll.Active u σ →
    ∃ v : FPlace K', u = .finite v ∧ v ∈ game.test ∧
    ∀ τ, Linked h' u σ τ → tuple σ = tuple τ ∨
      ∃ κ, toll.License u σ κ (OrbitSmall h h' u) ∧ plan.Walk v κ (tuple σ) (tuple τ)
  drum : Drum s p K'
  target : drum.Point → Cassette s Γ → d.Y
  slope (i a b c) : target i (a,b+c) = target i (a,b) + if drum.bit i then d.tick c else 0
  high (i : drum.Point) :
    (Nat.card {σ // ¬ Script.Hit h' q e plan tuple i.1 (target i) σ} : ℝ) ≤
      Nat.card (Branch h) * s.P ^ (-400 : ℝ)

end

/-- Readiness data obtained from one raw seed.
Only the edge and subsequent choices need vary. -/
structure Inscription (s : Stage k) (p : Nat.Primes) (K₀ : Level) where
  K : Level
  le : K₀ ≤ K
  unram : K.Unram p
  Γ : Type
  [group : AddCommGroup Γ]
  [bits : BitSpace Γ]
  short : Real.log (Nat.card Γ) ≤ (k.u : ℝ)^8 * Real.log s.P
  q : Pins K p → (Fin s.m → ℤ) →+ Γ
  script (e : Fin s.m → ℤ) (hne : e ≠ 0) (hb : ∀ i, |e i| ≤ 1) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ s.base ∧
      ∃ (K' : Level) (h' : K ≤ K'), Nonempty (Script s p le h' q (c • e))

attribute [instance] Inscription.group Inscription.bits

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
