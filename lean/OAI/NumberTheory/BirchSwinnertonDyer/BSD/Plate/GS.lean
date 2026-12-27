module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSF

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Sing

/-- Derived cubical singular theory. -/
abbrev GS (M : Type) [AddCommGroup M] : Theory TopCat.{0} :=
  (GSF M).rTh

namespace GS

variable {X Y : TopCat.{0}}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R R' : Type} [CommRing R] [CommRing R']

section
variable (M)

theorem obj_eq (X) : (GS M).obj X = (CoSheaf X M).RΓ := rfl

theorem pull_eq (f : X ⟶ Y) :
    (GS M).pull f = (CoSheaf.pull (.top f) M).RΓ := rfl

theorem ge (X) : ((GS M).obj X).GE 0 :=
  (CoSheaf.ge X M).RΓ

end

abbrev coeff (u : M →+ N) : (GS M).Hom (GS N) :=
  (GSF.coeff u).rTh

theorem coeff_app (u : M →+ N) (X) :
    (coeff u).app X = (CoSheaf.coeff X u).RΓ := rfl

@[simp] theorem coeff_id (M : Type) [AddCommGroup M] :
    coeff (.id M) = (GS M).id :=
  (congrArg SheafFamily.Map.rTh (GSF.coeff_id M)).trans
    ((GSF M).id_rTh)

theorem coeff_comp (u : N →+ L) (v : M →+ N) :
    coeff (u.comp v) = (coeff u).comp (coeff v) :=
  (congrArg SheafFamily.Map.rTh (GSF.coeff_comp u v)).trans
    ((GSF.coeff u).comp_rTh (GSF.coeff v))

theorem coeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R') (hu : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff u).Semilinear σ :=
  (GSF.coeff_semilinear u σ hu).rTh

theorem coeff_linear (u : M →+ N) (R : Type) [CommRing R] [Module R M] [Module R N]
    (hu : ∀ (r : R) x, u (r • x) = r • u x) : (coeff u).Linear R :=
  coeff_semilinear u (.id R) hu

theorem coeff_ring (σ : R →+* R') : (coeff σ.toAddMonoidHom).Semilinear σ :=
  coeff_semilinear _ _ (map_mul σ)

/-! ### Comparison ladder -/

section
variable (M)

abbrev fromCS : (CS M).Hom (GS M) :=
  (GSF.cnst M).rTh

abbrev fromSing : (Sing M).Hom (GS M) :=
  (GSF M).unitToTh.comp (GSF.toΓ M)

theorem fromCS_app (X) :
    (fromCS M).app X = (CoSheaf.cnst X M).RΓ := rfl

theorem fromSing_app (X) :
    (fromSing M).app X = (CoSheaf X M).η.Γ.comp (CoSheaf.toΓ X M) := rfl

theorem fromCS_cnst (X : TopCat.{0}) (a : M) :
    (fromCS M).app X (CS.cnst M X a) = (fromSing M).app X (Sing.cnst X M a) :=
  (GSF.cnst M).rTh_unitToTh X (Sheaf.constantSection X M a)

variable (R) [Module R M]

theorem fromCS_linear : (fromCS M).Linear R :=
  (GSF.cnst_linear M R).rTh

theorem fromSing_linear : (fromSing M).Linear R :=
  ((GSF M).unitToTh_linear R).comp (GSF.toΓ_linear M R)

end

theorem fromCS_coeff (u : M →+ N) :
    (fromCS N).comp (CS.coeff u) = (coeff u).comp (fromCS M) :=
  SheafFamily.Map.rTh_sq' (GSF.cnst_coeff u)

theorem fromSing_coeff (u : M →+ N) :
    (fromSing N).comp (Sing.tCoeff u) = (coeff u).comp (fromSing M) :=
  (SheafFamily.Map.rTh_sq_ΓTh (GSF.toΓ_coeff u).symm).symm

/-! ### Pairings -/

abbrev cupWith (p : M →+ N →+ L) : (GS M).Pair (GS N) (GS L) :=
  (GSF.cupWith p).rTh

variable (R) in
abbrev cup : (GS R).Pair (GS R) (GS R) :=
  cupWith .mul

theorem cupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) x y, p (r • x) y = r • p x y)
    (hr : ∀ (r : R) x y, p x (r • y) = r • p x y) :
    (cupWith p).Bilinear R :=
  (GSF.cupWith_bilinear p R hl hr).rTh

variable (R) in
theorem cup_bilinear : (cup R).Bilinear R := (GSF.cup_bilinear R).rTh

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem cupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (cupWith p).CommSq (cupWith p') (coeff u) (coeff v) (coeff w) :=
  (GSF.cupWith_coeff p p' u v w h).rTh

theorem cup_coeff (σ : R →+* R') :
    (cup R).CommSq (cup R') (coeff σ.toAddMonoidHom) (coeff σ.toAddMonoidHom)
      (coeff σ.toAddMonoidHom) :=
  cupWith_coeff _ _ _ _ _ (map_mul σ)

theorem cupWith_app (p : M →+ N →+ L) (X) :
    (cupWith p).app X = (CoSheaf.cupWith X p).RΓ := rfl

theorem fromCS_cupWith (p : M →+ N →+ L) :
    (CS.cupWith p).CommSq (cupWith p) (fromCS M) (fromCS N) (fromCS L) :=
  (GSF.cnst_cupWith p).rTh

theorem fromSing_cupWith (p : M →+ N →+ L) :
    (Sing.tCupWith p).CommSq (cupWith p) (fromSing M) (fromSing N) (fromSing L) :=
  (GSF.toΓ_cupWith p).trans (GSF.cupWith p).commSq_unitToTh

section
variable (R)

theorem cup_eq : cup R = cupWith .mul := rfl

theorem fromCS_cup :
    (CS.cup R).CommSq (cup R) (fromCS R) (fromCS R) (fromCS R) :=
  fromCS_cupWith (M:=R) (N:=R) (L:=R) .mul

theorem fromSing_cup :
    (Sing.tCup R).CommSq (cup R) (fromSing R) (fromSing R) (fromSing R) :=
  fromSing_cupWith (M:=R) (N:=R) (L:=R) .mul
end

end GS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
