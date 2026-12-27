module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.ActorAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Rzn.Sum

/-!
# Actors acting
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor

open Mesh ExtQ QP

variable {g : GalAbs ℚ} {w : ℂˣ}

/-- Actors are exactly the complex-linear Zip with prescribed winding action. -/
def view : Actor g w ≃ OpenActor g w := hasView.some.view

variable (a : Actor g w) {R S : Type} [CommRing R] [CommRing S]
variable {r s : R →+* Qbar}

private def restrict {s t : S →+* ℂ} {A : Type} [CommRing A]
    {I : Type} {l : Filter I} (z : Zip s t A l) (r : R →+* S) :
    Zip (s.comp r) (t.comp r) A l where
  move D := z.move (D.bc r)
  auto := z.auto
  semi D := z.semi (D.bc r)
  bij D := z.bij (D.bc r)
  natural f := z.natural (f.bc r)
  cupping D E := by
    have c := z.cupping_via (D.tensorCmp E (baseChange r))
    simp only [Dia.Hom.pt, ← Dia.cupAlong_comp] at c
    exact c

/-- Restrict actor's action to diagrams over a smaller base. -/
def zip (a : Actor g w) (h : (placeAlg g).comp r = s) :
    Zip (arch r) (arch s) ℂ (pure ()) := by
  subst s
  exact restrict (view a).z r

theorem zip_move (r : R →+* Qbar) (D : Dia (QP R)) :
    (a.zip (r := r) rfl).move D () = (view a).z.move (D.bc r) () := by
  rfl

variable (h : (placeAlg g).comp r = s)

theorem zip_auto : (a.zip h).auto () = RingEquiv.refl ℂ := by
  subst s
  exact (view a).auto

theorem zip_linear (D) : ((a.zip h).move D ()).Linear ℂ := by
  have e := Filter.eventually_pure.mp ((a.zip h).semi D)
  rw [zip_auto] at e
  exact e

theorem zip_good : (a.zip h).Good (fun _ => (w : ℂ)⁻¹) := by
  subst s
  exact (view a).z.good_desc r (restrict (view a).z r)
    (fun _ => Filter.eventually_pure.mpr rfl) rfl (view a).good

theorem zip_bc (f : S →+* R) (D : Dia (QP S)) :
    (a.zip h).move (D.bc f) () =
      (a.zip (r := r.comp f) (s := s.comp f) (by rw [← h]; rfl)).move D () := by
  subst s
  rfl

theorem zip_self : a.zip (r := .id Qbar) rfl = (view a).z := by
  rfl

theorem zip_pulse (p) (D : Dia (QP R)) (r) (x) :
    ((pulse p).zip (r := r) (s := r) rfl).move D () ((D.pt (arch r)).inflate ℂ x) =
      (D.pt (arch r)).inflate ℂ ((D.realize r).H.pulse p x) := by
  have e := (D.hom_bc_seat r (.id Qbar)).mh.pulse
    (D.realize r).good ((D.bc r).realize _).good p x
  rw [LinearMap.baseChange_id] at e
  exact (hasView.some.pulse p (D.bc r) x).trans
    (congrArg ((D.pt (arch r)).inflate ℂ) e.symm)

theorem zip_dr (σ) (D : Dia (QP R)) (r) (x) :
    ((dr σ).zip (r := r) (s := r) rfl).move D () ((D.pt (arch r)).inflate ℂ (changeV σ.ring x)) =
      (D.pt (arch r)).inflate ℂ ((D.realize r).form.act σ x) := by
  have e := (D.hom_bc_seat r (.id Qbar)).act σ x
  rw [LinearMap.baseChange_id] at e
  exact (hasView.some.dr σ (D.bc r) x).trans
    (congrArg ((D.pt (arch r)).inflate ℂ) e.symm)

private theorem taxi_eq (ℓ) (D : Dia (QP R)) :
    D.taxi ℓ g (r := r) rfl =
      (D.bc r).taxi ℓ g (r := .id Qbar) rfl := by
  refine LinearMap.ext fun x => ?_
  apply Dia.inflate_injective
  rw [D.inflate_taxi, Dia.leg_rfl]
  refine Eq.symm ?_
  refine ((D.bc r).inflate_taxi ℓ g (r := .id Qbar) rfl x).trans ?_
  rw [Dia.leg_rfl]
  rw [D.gal_bc]
  rfl

theorem zip_gal (ℓ) (D : Dia (QP R)) (h : (placeAlg g).comp r = s) (x) :
    ((gal ℓ g).zip h).move D () ((D.pt (arch r)).inflate ℂ x) =
      (D.pt (arch s)).inflate ℂ (changeL (padArch ℓ) (D.taxi ℓ g h) x) := by
  subst s
  rw [taxi_eq]
  exact hasView.some.gal ℓ g (D.bc r) x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor
