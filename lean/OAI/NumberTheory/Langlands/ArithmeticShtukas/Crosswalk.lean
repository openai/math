module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galaxy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lander
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Amp

/-!
# Covariance experiment

Single station, packet stage, fixed width policy.

* Candidate raw measurement `Y` at each (good) donor.
* `act`: motion.
* Take a reference path to a long lag by a primary and a helper visit
  meeting in a vista.
* The specialization of the object gives, at each lag (and possibly
  other parameters), the reading `table` of vista caps on
  cyclic states. Horizontal law: at the ordinary creator, this is
  independent of donor.
* Take any comparison path to that same vista (same helper visit,
  different lag or primary donor), and a motion `e`
  such that

  ```
  reference motion ≈ e * comparison motion
  ```

* Law: `table` calculated at the **refunded** creator state of this
  comparison lag, converges to

  ```
  amplitude * raw measurement of acted object.
  ```

  For simplicity vista reference = reference lag.
  Thus limiting amplitude = amp(lag(e)).
* Here `table` is available even without a boundedness hypothesis on
  all of its coefficients.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {s : Stage g.d.N} {S : Finset Nat.Primes}

namespace Galaxy

variable (G : Galaxy g K)

/-- Linear reading of cyclic states. -/
abbrev Table := ∀ (d : Donor K) (hd : d.p ∉ g.S₀), (G.orbit d hd).V →ₗ[ℂ] ℂ

def Horizontal (m : G.Table) : Prop :=
  ∀ d hd d' hd', m d hd (G.orbit d hd).z = m d' hd' (G.orbit d' hd').z

end Galaxy

namespace Lander

/-- Right action offset comparison. -/
def Compares (x z : Lander g K s I) (U : UFrame I)
    (e : s.Packet → TimeGroup K) : Prop :=
  Tendsto (fun i => x.motion i * (z.motion i)⁻¹) U.f (𝓝 e)

/-- Path with primary `x`, helper `y`. -/
structure Path (S : Finset Nat.Primes) (U : UFrame I)
    (x y : Lander g K s I) (v : I → Vista g K) : Prop extends x.Parks y U v where
  prime : x.d.p ∉ S
  helper_prime : y.d.p ∉ S

end Lander

/-- Comparison law at fixed generic station and fixed width policy. -/
structure Crosswalk (G : Galaxy g K) (S : Finset Nat.Primes) (s : Stage g.d.N)
    {X : Type*} (Y : Donor K → X → ℂ)
    (act : X → (s.Packet → TimeGroup K) → X) : Prop where
  one : ∀ d : Donor K, d.p ∉ S → ∀ a, Y d (act a 1) = Y d a
  play : ∀ {I : Type} {U : UFrame I} {x y : Lander g K s I} {v},
    Lander.Path S U x y v → (∀ i, (v i).r = x.lag i) → ∀ a : X,
    ∃ (J : Type) (V : UFrame J) (r : V.Reindex U) (m : J → G.Table),
      (∀ᶠ j in V.f, G.Horizontal (m j)) ∧
      ∀ z, Lander.Path S U z y v →
      ∀ e, g.Stabilizes s e → x.Compares z U e → ∀ hd,
      Tendsto (fun j => m j z.d hd (G.refund z.d hd (z.turns (r j))))
        V.f (𝓝 (g.amp (g.lag s e) * Y z.d (act a e)))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
