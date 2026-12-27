module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ActorImpl

/-!
# Actors

A small set of transports testing morphisms. This low-level file
presents an abstract type and three families of elements.
See `ActorZip` for the API identifying actors as *all* (suitably
Tate-scaled) tensor-compatible natural isomorphisms of diagram-Betti.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Mesh

open Rzn in
/-- Wave for the de Rham actor. -/
@[expose] noncomputable def Mesh.drWave (σ : AlgAut) : ℂˣ :=
  Units.mk0 (σ tpi / tpi) (div_ne_zero ((map_ne_zero _).2 tpi_ne_zero) tpi_ne_zero)

/-- The set of actors of wave `w` over the Galois element `g`. -/
noncomputable def Actor : GalAbs ℚ → ℂˣ → Type := by
  exact (actorModel drWave (fun _ => rfl)).code

/-- Hodge actor. -/
noncomputable def Actor.pulse (p : Pulse) : Actor 1 p.wave := by
  exact (actorModel drWave (fun _ => rfl)).pulse p

/-- Galois actor. -/
noncomputable def Actor.gal (ℓ : Nat.Primes) (g : GalAbs ℚ) : Actor g (galWave ℓ g) := by
  exact (actorModel drWave (fun _ => rfl)).gal ℓ g

/-- De Rham actor. -/
noncomputable def Actor.dr (σ : AlgAut) : Actor 1 (drWave σ) := by
  exact (actorModel drWave (fun _ => rfl)).dr σ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
