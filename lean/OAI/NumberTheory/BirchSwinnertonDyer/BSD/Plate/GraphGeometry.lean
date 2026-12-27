module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Kit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Criteria

/-!
# Cord of diagram cohomology

Each vertex takes rational Betti cohomology.
The Plate realizations give the mesh its actions, including the
Hodge and Galois actions. Keeping these actions on a single cord
lets us record their compatibility on extensions.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open Mesh

variable {R V : Type} [CommRing R] (D : Dia (QP R)) (b : V → R →+* Qbar)

open scoped TensorProduct

private theorem Dia.exists_ride :
    ∃ k : Cord.GKit (geo b) (fun v => (D.pt (arch (b v))).B ℚ),
      ∀ v w (e : Arrow b v w) x,
        (D.pt (arch (b w))).inflate ℂ (k.all.fly e x) =
          e.act.cross e.h.eq D ((D.pt (arch (b v))).inflate ℂ x) := by
  let i (v) := LinearEquiv.ofBijective _ (D.inflate_bijective ℂ (arch (b v)))
  let c : Cord.Kit (geo b) (fun v => (D.pt (arch (b v))).B ℚ) :=
    ⟨fun v => (D.realize (b v)).finite, fun {v w} (e : Arrow b v w) =>
      i v ≪≫ₗ LinearEquiv.ofBijective (e.act.cross_linear e.h.eq D).map
        (e.act.cross_bijective e.h.eq D) ≪≫ₗ (i w).symm⟩
  have eq (v w) (e : Arrow b v w) x :
      (D.pt (arch (b w))).inflate ℂ (c.fly e x) =
        e.act.cross e.h.eq D ((D.pt (arch (b v))).inflate ℂ x) :=
    (i w).apply_symm_apply _
  have h (n) : c.cord.Hom c.cord (fun v => ((D.pt (arch (b v))).B ℚ).partLinear ℚ n) := by
    refine ⟨fun e x => ?_⟩
    apply inflate_injective
    simp only [Cord.Kit.cord]
    rw [inflate_part, eq, eq, inflate_part, DG.Hom.part_apply₀]
  obtain ⟨k,hk⟩ := c.exists_graded h
  exact ⟨k, by rw [hk]; exact eq⟩

/-- Graded data underlying the cords. -/
noncomputable def Dia.cordKit :
    Cord.GKit (geo b) (fun v => (D.pt (arch (b v))).B ℚ) := by
  exact (D.exists_ride b).choose

@[expose] section
noncomputable section

namespace Dia

/-- Cord on total cohomology. -/
abbrev cord : Cord (geo b) :=
  (D.cordKit b).all.cord

/-- Cord on degree n cohomology. -/
abbrev cordN (n : ℤ) : Cord (geo b) :=
  ((D.cordKit b).degree n).cord

theorem cord_incl (n) :
    (D.cordN b n).Hom (D.cord b)
      (fun v => Cord.into ((D.pt (arch (b v))).B ℚ) n) :=
  (D.cordKit b).incl n

theorem cord_proj (n) :
    (D.cord b).Hom (D.cordN b n)
      (fun v => ((D.pt (arch (b v))).B ℚ).sliceProjLinear ℚ n) :=
  (D.cordKit b).proj n

theorem cord_part (n) :
    (D.cord b).Hom (D.cord b)
      (fun v => ((D.pt (arch (b v))).B ℚ).partLinear ℚ n) :=
  (D.cordKit b).part n

abbrev cordQ (D : Dia (QP ℚ)) : Cord meshQ :=
  D.cord placeQ

abbrev cordNQ (D : Dia (QP ℚ)) (n : ℤ) : Cord meshQ :=
  D.cordN placeQ n

/-- Flight across any arrow. Also see `Actor.cross_eq` in CrossZip. -/
theorem fly_cord {v w} (e : Arrow b v w) (x) :
    (D.pt (arch (b w))).inflate ℂ ((D.cord b).fly e x) =
      e.act.cross e.h.eq D ((D.pt (arch (b v))).inflate ℂ x) :=
  (D.exists_ride b).choose_spec v w e x

theorem fly_cordN (n) {v w} (e : Arrow b v w) (x) :
    (D.pt (arch (b w))).inflateN ℂ n ((D.cordN b n).fly e x) =
      (e.act.cross e.h.eq D).slice n ((D.pt (arch (b v))).inflateN ℂ n x) := by
  apply Subtype.ext
  change _ = (e.act.cross e.h.eq D) ((D.pt (arch (b v))).inflateN ℂ n x)
  rw [coe_inflateN, coe_inflateN]
  exact (congrArg ((D.pt (arch (b w))).inflate ℂ) ((D.cord_incl b n).comm e x)).trans
    (D.fly_cord b e _)

theorem fly_cord_dr (v σ x) :
    (D.cord b).fly (v := v) (.dr σ) (ExtQ.changeV σ.ring x) =
      (D.realize (b v)).form.act σ x := by
  apply inflate_injective
  rw [fly_cord]
  exact Actor.cross_dr D σ (b v) x

theorem cord_mh (v) :
    (D.cord b).MH v (D.realize (b v)).H where
  good := (D.realize (b v)).good
  loop p := LinearMap.ext fun x => inflate_injective _ ℂ <|
    (D.fly_cord b (.loop p) x).trans (Actor.cross_pulse D p (b v) x)

theorem cord_flight {v w} (ℓ g) (h : Joins b v w g) :
    (D.cord b).Flight v w ℓ g (D.taxi ℓ g h.eq) where
  joins := h
  gal := LinearMap.ext fun x => inflate_injective _ ℂ <|
    (D.fly_cord b (.gal ℓ g h) x).trans (Actor.cross_gal h.eq D ℓ x)

theorem cordN_mh (n v) :
    (D.cordN b n).MH v (D.realizeN (b v) n).H :=
  (D.cord_incl b n).mh_inj (D.cord_mh b v) (D.realizeN (b v) n).good
    ((D.graded_realize (b v)).hom_in (l := ⊤) n).mh (DG.sliceIn_injective ..)

theorem cordN_flight (n) {v w} (ℓ g) (h : Joins b v w g) :
    (D.cordN b n).Flight v w ℓ g (D.taxiN ℓ g h.eq n) :=
  (D.cord_flight b ℓ g h).retract (D.cord_incl b n)
    (((D.pt (arch (b w))).B ℚ).sliceProjLinear ℚ n)
    (DG.proj_comp_sliceIn ((D.pt (arch (b w))).B ℚ) ℚ n)

variable (D : Dia (QP ℚ))

theorem cordQ_hodge : D.cordQ.hodge = (D.realize (placeQ ())).H :=
  (D.cord_mh placeQ ()).eq

theorem cordQ_gal (ℓ g) : D.cordQ.gal ℓ g = D.taxi ℓ g (joinsQ g).eq :=
  (D.cord_flight placeQ ℓ g (joinsQ g)).eq

theorem cordNQ_hodge (n) : (D.cordNQ n).hodge = (D.realizeN (placeQ ()) n).H :=
  (D.cordN_mh placeQ n ()).eq

theorem cordNQ_gal (n ℓ g) : (D.cordNQ n).gal ℓ g = D.taxiN ℓ g (joinsQ g).eq n :=
  (D.cordN_flight placeQ n ℓ g (joinsQ g)).eq

end Dia

namespace QP

/-- Same kit, explicitly on the Betti spaces of the variety.

When working in the interface where cohomology of varieties is expressed
via singletons, it may help to stick to `(Dia.of X).cordKit` to save the
definitional equality check. Similarly for `cord`, `cordN`. -/
abbrev cordKit (X : QP R) (b : V → R →+* Qbar) :
    Cord.GKit (geo b) (fun v => Sing.Betti (X.pt (arch (b v))) ℚ) :=
  (Dia.of X).cordKit b

abbrev cord (X : QP R) (b : V → R →+* Qbar) : Cord (geo b) :=
  (X.cordKit b).all.cord

abbrev cordN (X : QP R) (b : V → R →+* Qbar) (n : ℤ) : Cord (geo b) :=
  ((X.cordKit b).degree n).cord

abbrev cordQ (X : QP ℚ) : Cord meshQ :=
  X.cord placeQ

abbrev cordNQ (X : QP ℚ) (n : ℤ) : Cord meshQ :=
  X.cordN placeQ n

/-- Degree one. -/
abbrev cordOne (X : QP ℚ) : Cord meshQ :=
  X.cordNQ 1

end QP

end
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
