module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphGeometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Coupled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Ground
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.RealizeGal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest

/-!
# Absolute cords of diagrams over ℚ

The Galois flights are given at a fixed label by `Dia.gact`. In the
absolute mesh the cord is honest and coupled to `realize`.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Mesh Function
open scoped TensorProduct

namespace Dia

section
variable {R : Type} [CommRing R] (D : Dia (QP R))
  (ℓ : Nat.Primes) (g : GalAbs ℚ) {r s : R →+* Qbar}

theorem leg_apply (h : (placeAlg g).comp r = s) (x) :
    D.leg ℓ g h x =
      (D.ptTransport (congrArg arch h.symm)).hom.B ℚ_[ℓ.val]
        (D.gal ℚ_[ℓ.val] r qbarComplex.toRingHom (arch (placeAlg g)) x) := by
  subst s
  rw [ptTransport_rfl,Iso.hom_refl,leg_rfl,Hom.B,Hom.ev_id]
  rfl

theorem leg_gact (h : (placeAlg g).comp r = r) :
    D.leg ℓ g h = D.gact r ℚ_[ℓ.val] g := by
  ext x
  rw [leg_apply]
  exact (D.gact_of_mem_fixer r ℚ_[ℓ.val] h x).symm

end

variable (D : Dia (QP ℚ)) (ℓ : Nat.Primes) (g : GalAbs ℚ)

theorem inflate_cordQ_gal (x) :
    (D.pt (arch (placeQ ()))).inflate ℚ_[ℓ.val] (D.cordQ.gal ℓ g x) =
      D.gact (placeQ ()) ℚ_[ℓ.val] g ((D.pt _).inflate _ x) := by
  rw [cordQ_gal,inflate_taxi,leg_gact]

theorem inflateN_cordNQ_gal (n x) :
    (D.pt (arch (placeQ ()))).inflateN ℚ_[ℓ.val] n ((D.cordNQ n).gal ℓ g x) =
      (D.gact (placeQ ()) ℚ_[ℓ.val] g).slice n ((D.pt _).inflateN _ n x) := by
  rw [cordNQ_gal,inflate_taxiN,leg_gact]

private theorem cordQ_gal_mul (h) :
    D.cordQ.gal ℓ (g*h) = D.cordQ.gal ℓ g * D.cordQ.gal ℓ h := by
  refine LinearMap.ext fun x => inflate_injective _ _ ?_
  rw [Module.End.mul_apply,inflate_cordQ_gal,inflate_cordQ_gal,inflate_cordQ_gal]
  exact D.gact_mul _ _
    (D.fixer_le_venue _ (joinsQ g).eq) (D.fixer_le_venue _ (joinsQ h).eq) _

open Filter

private theorem cordQ_contAt (x) (e : Module.Dual ℚ_[ℓ.val] _) :
    ContinuousAt (fun g => e (D.cordQ.gal ℓ g x)) 1 := by
  let u := LinearEquiv.ofBijective _ (D.ride_bijective (placeQ ()) ℓ)
  refine ContinuousAt.congr (D.continuousAt_gact (placeQ ()) ℓ.val
    (e ∘ₗ u.symm.toLinearMap) ((D.pt _).inflate _ x))
      (Eventually.of_forall fun g => ?_)
  dsimp only
  rw [← inflate_cordQ_gal]
  exact congrArg e (u.symm_apply_apply _)

private theorem cordQ_cont (x) (e : Module.Dual ℚ_[ℓ.val] _) :
    Continuous (fun g => e (D.cordQ.gal ℓ g x)) := by
  refine continuous_iff_continuousAt.mpr fun g =>
    ((D.cordQ_contAt ℓ (D.cordQ.gal ℓ g x) e).comp_of_eq
      (f := fun k => k*g⁻¹)
      (continuous_id.mul continuous_const).continuousAt
      (mul_inv_cancel g)).congr (Eventually.of_forall fun k => ?_)
  dsimp only [Function.comp_apply]
  rw [← Module.End.mul_apply, ← cordQ_gal_mul, inv_mul_cancel_right]

theorem cordQ_realOp (h : (starRingEnd ℂ).comp (arch (placeQ ())) = arch (placeQ ())) :
    D.cordQ.RealOp ((D.ptConj h).hom.B ℚ).overQ where
  gal ℓ := by
    refine LinearMap.ext fun x => inflate_injective _ _ ?_
    rw [inflate_B,inflate_cordQ_gal,gact_conj _ _ _ h]
  filtration := by
    rw [cordQ_hodge]
    exact (D.isRealOp_conj (placeQ ()) h).filtration

theorem cordQ_honest : D.cordQ.Honest where
  mh := (D.cord_mh placeQ ()).chosen
  bar := by rw [cordQ_hodge]; exact D.bar_realize _
  flight ℓ g := (D.cord_flight placeQ ℓ g (joinsQ g)).chosen
  one ℓ := LinearMap.ext fun x => inflate_injective _ _ (by
    rw [inflate_cordQ_gal,gact_one,Module.End.one_apply])
  mul := D.cordQ_gal_mul
  cont := D.cordQ_cont
  real := (D.cordQ_realOp (Subsingleton.elim _ _)).chosen

theorem cordNQ_honest (n) : (D.cordNQ n).Honest :=
  D.cordQ_honest.of_injective (D.cord_incl placeQ n) (DG.sliceIn_injective ..)

theorem cordQ_real (h : (starRingEnd ℂ).comp (arch (placeQ ())) = arch (placeQ ())) :
    D.cordQ.real = ((D.ptConj h).hom.B ℚ).overQ :=
  (D.cordQ_realOp h).eq

theorem cordNQ_real (n) (h : (starRingEnd ℂ).comp (arch (placeQ ())) = arch (placeQ ())) :
    (D.cordNQ n).real = ((D.ptConj h).hom.B ℚ).sliceQ n := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have hi : (D.cordNQ n).HomQ D.cordQ (Cord.into _ n) := D.cord_incl placeQ n
  have e := hi.real (D.cordNQ_honest n) D.cordQ_honest x
  rw [D.cordQ_real h] at e
  exact e

theorem cordQ_coupled : D.cordQ.Coupled (D.realize (placeQ ())) where
  honest := D.cordQ_honest
  H := D.cordQ_hodge.symm
  ρ g := LinearMap.ext fun x => inflate_injective _ _
    ((D.inflate_realize_ρ _ g x).trans (D.inflate_cordQ_gal ⟨2,Nat.prime_two⟩ g x).symm)
  dr := D.fly_cord_dr placeQ ()

theorem cordNQ_coupled (n) : (D.cordNQ n).Coupled (D.realizeN (placeQ ()) n) :=
  D.cordQ_coupled.of_injective (D.cord_incl placeQ n)
    ((D.graded_realize _).hom_in n) (DG.sliceIn_injective ..)

end Dia

namespace QP

variable (X : QP ℚ)

theorem cordQ_honest : X.cordQ.Honest :=
  (Dia.of X).cordQ_honest

theorem cordNQ_honest (n) : (X.cordNQ n).Honest :=
  (Dia.of X).cordNQ_honest n

theorem cordQ_coupled : X.cordQ.Coupled (X.realize (placeQ ())) :=
  (Dia.of X).cordQ_coupled

theorem cordNQ_coupled (n) : (X.cordNQ n).Coupled (X.realizeN (placeQ ()) n) :=
  (Dia.of X).cordNQ_coupled n

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
