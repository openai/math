module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Taxi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGeometry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.ActorZip

/-! # Low-import API for crossing by actors -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor

open ExtQ

variable {g : GalAbs ℚ} {k : ℂˣ} {R S : Type} [CommRing R] [CommRing S]
  {r s : R →+* Qbar} (a : Actor g k) (h : (placeAlg g).comp r = s)

/-- Action on ℂ cohomology. Also `cross_eq` in CrossZip. -/
noncomputable def cross (a : Actor g k) (h : (placeAlg g).comp r = s) (D : Dia (QP R)) :
    ((D.pt (arch r)).B ℂ).Hom ((D.pt (arch s)).B ℂ) := by
  exact (a.zip h).move D ()

theorem cross_bijective (D) : Function.Bijective (a.cross h D) := by
  exact Filter.eventually_pure.mp ((a.zip h).bij D)

theorem cross_linear (D) : (a.cross h D).Linear ℂ := by
  exact a.zip_linear h D

theorem cross_natural {D E : Dia (QP R)} {n} (f : D.Hom E n) (x) :
    a.cross h D ((f.pt (arch r)).B ℂ x) = (f.pt (arch s)).B ℂ (a.cross h E x) := by
  exact Filter.eventually_pure.mp ((a.zip h).natural f) x

theorem cross_bc (f : S →+* R) (D : Dia (QP S)) :
    a.cross h (D.bc f) = a.cross (r := r.comp f) (s := s.comp f) (by rw [← h]; rfl) D := by
  exact a.zip_bc h f D

variable (D : Dia (QP R))

theorem cross_pulse (p r x) :
    (pulse p).cross (r := r) (s := r) rfl D ((D.pt (arch r)).inflate ℂ x) =
      (D.pt (arch r)).inflate ℂ ((D.realize r).H.pulse p x) := by
  exact zip_pulse p D r x

theorem cross_dr (σ r x) :
    (dr σ).cross (r := r) (s := r) rfl D ((D.pt (arch r)).inflate ℂ (changeV σ.ring x)) =
      (D.pt (arch r)).inflate ℂ ((D.realize r).form.act σ x) := by
  exact zip_dr σ D r x

theorem cross_gal (ℓ x) :
    (gal ℓ g).cross h D ((D.pt (arch r)).inflate ℂ x) =
      (D.pt (arch s)).inflate ℂ (changeL (padArch ℓ) (D.taxi ℓ g h) x) := by
  exact zip_gal ℓ D h x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor
