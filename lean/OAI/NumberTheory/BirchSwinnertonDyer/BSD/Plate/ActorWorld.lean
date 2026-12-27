module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Zip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Taxi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry

/-!
# Actors as transports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open scoped Common.Analytic
open ExtQ Mesh QP

/-- Complex-linear Zip with prescribed Tate scaling. These are the actors;
we use the name `OpenActor` for raw data and reserve `Actor` for an
abstract (and small) equivalent. -/
structure OpenActor (g : GalAbs ℚ) (w : ℂˣ) where
  z : Zip (arch (.id Qbar)) (arch (placeAlg g)) ℂ (pure ())
  auto : z.auto () = RingEquiv.refl ℂ
  mark : z.abs (gm Qbar) () ((gmMark _).winding ℂ) =
    (w : ℂ)⁻¹ • (gmMark (arch (placeAlg g))).winding ℂ

namespace OpenActor

variable {g : GalAbs ℚ} {w : ℂˣ}

theorem ext {a b : OpenActor g w} (h : a.z = b.z) : a = b := by
  cases a; cases b; congr

theorem good (a : OpenActor g w) : a.z.Good (fun _ => (w : ℂ)⁻¹) :=
  a.z.good_of_marked a.mark

theorem linear (a : OpenActor g w) (D) : (a.z.move D ()).Linear ℂ := by
  have h : _ := Filter.eventually_pure.mp (a.z.semi D)
  rw [a.auto] at h
  exact h

section tests

local notation "e" => RingHom.id Qbar

def IsPulse (p : Pulse) (a : OpenActor 1 p.wave) : Prop :=
  ∀ D x, a.z.move D () ((D.pt (arch e)).inflate ℂ x) =
    (D.pt (arch e)).inflate ℂ ((D.realize e).H.pulse p x)

def IsGal (ℓ : Nat.Primes) (g : GalAbs ℚ) (a : OpenActor g (galWave ℓ g)) : Prop :=
  ∀ D x, a.z.move D () ((D.pt (arch e)).inflate ℂ x) =
    (D.pt (arch (placeAlg g))).inflate ℂ
      (changeL (padArch ℓ) (D.taxi ℓ g (r := e) rfl) x)

def IsDR (σ : AlgAut) (a : OpenActor 1 w) : Prop :=
  ∀ D x, a.z.move D () ((D.pt (arch e)).inflate ℂ (changeV σ.ring x)) =
    (D.pt (arch e)).inflate ℂ ((D.realize e).form.act σ x)

end tests
end OpenActor

/-- Equivalence of an abstract actor system with `OpenActor`, and
identification of its distinguished elements. -/
structure ActorView
    (d : AlgAut → ℂˣ) (A : GalAbs ℚ → ℂˣ → Type)
    (ph : (p : Pulse) → A 1 p.wave)
    (pg : (ℓ : Nat.Primes) → (g : GalAbs ℚ) → A g (galWave ℓ g))
    (pd : (σ : AlgAut) → A 1 (d σ)) where
  view {g w} : A g w ≃ OpenActor g w
  pulse (p) : (view (ph p)).IsPulse p
  gal (ℓ g) : (view (pg ℓ g)).IsGal ℓ g
  dr (σ) : (view (pd σ)).IsDR σ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
