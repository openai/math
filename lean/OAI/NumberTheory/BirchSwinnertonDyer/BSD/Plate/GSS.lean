module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSSF

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open CategoryTheory Sing Sing.Shape

/-- Derived smooth cubical singular theory. -/
abbrev GSS (M : Type) [AddCommGroup M] : Theory StageCat :=
  (GSSF M).rTh

namespace GSS

variable {X Y : StageCat}
  {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  {R R' : Type} [CommRing R] [CommRing R']

section
variable (M)

theorem obj_eq (X) : (GSS M).obj X = (SmCoSheaf X.stage M).RΓ := rfl

theorem pull_eq (f : X ⟶ Y) :
    (GSS M).pull f = (sPull (sm_cMap f.smooth) M).RΓ := rfl

theorem ge (X) : ((GSS M).obj X).GE 0 :=
  (sheaf_GE (smShape X.stage) M).RΓ

end

abbrev coeff (u : M →+ N) : (GSS M).Hom (GSS N) :=
  (GSSF.coeff u).rTh

theorem coeff_app (u : M →+ N) (X) :
    (coeff u).app X = (sCoeff (smShape X.stage) u).RΓ := rfl

@[simp] theorem coeff_id (M : Type) [AddCommGroup M] :
    coeff (.id M) = (GSS M).id :=
  (congrArg SheafFamily.Map.rTh (GSSF.coeff_id M)).trans
    ((GSSF M).id_rTh)

theorem coeff_comp (u : N →+ L) (v : M →+ N) :
    coeff (u.comp v) = (coeff u).comp (coeff v) :=
  (congrArg SheafFamily.Map.rTh (GSSF.coeff_comp u v)).trans
    ((GSSF.coeff u).comp_rTh (GSSF.coeff v))

theorem coeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R') (hu : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff u).Semilinear σ :=
  (GSSF.coeff_semilinear u σ hu).rTh

theorem coeff_linear (u : M →+ N) (R : Type) [CommRing R] [Module R M] [Module R N]
    (hu : ∀ (r : R) x, u (r • x) = r • u x) : (coeff u).Linear R :=
  coeff_semilinear u (.id R) hu

theorem coeff_ring (σ : R →+* R') : (coeff σ.toAddMonoidHom).Semilinear σ :=
  coeff_semilinear _ _ (map_mul σ)

/-! ### Comparison ladder -/

section
variable (M)

abbrev fromCS : ((CS M).pre StageCat.space).Hom (GSS M) :=
  (GSSF.cnst M).rTh

abbrev fromSS : (SS M).Hom (GSS M) :=
  (GSSF M).unitToTh.comp (GSSF.toΓ M)

theorem fromCS_app (X) :
    (fromCS M).app X = (sCnst (smShape X.stage) M).RΓ := rfl

theorem fromSS_app (X) :
    (fromSS M).app X = (SmCoSheaf X.stage M).η.Γ.comp (Sing.Shape.toΓ (smShape X.stage) M) := rfl

theorem fromCS_cnst (X : StageCat) (a : M) :
    (fromCS M).app X (CS.cnst M (StageCat.space.obj X) a) =
      (fromSS M).app X ((smShape X.stage).cCnst M a) :=
  (GSSF.cnst M).rTh_unitToTh X (Sheaf.constantSection X M a)

variable (R) [Module R M]

theorem fromCS_linear : (fromCS M).Linear R :=
  (GSSF.cnst_linear M R).rTh

theorem fromSS_linear : (fromSS M).Linear R :=
  ((GSSF M).unitToTh_linear R).comp (GSSF.toΓ_linear M R)

end

theorem fromCS_coeff (u : M →+ N) :
    (fromCS N).comp ((CS.coeff u).pre StageCat.space) = (coeff u).comp (fromCS M) :=
  SheafFamily.Map.rTh_sq' (GSSF.cnst_coeff u)

theorem fromSS_coeff (u : M →+ N) :
    (fromSS N).comp (SS.coeff u) = (coeff u).comp (fromSS M) :=
  (SheafFamily.Map.rTh_sq_ΓTh (GSSF.toΓ_coeff u).symm).symm

/-! ### Vertical comparison -/

section
variable (M)

abbrev restrict : ((GS M).pre StageCat.space).Hom (GSS M) :=
  (GSSF.restrict M).rTh

theorem restrict_app (X) :
    (restrict M).app X = (sPull (sm_cforget X.stage) M).RΓ := rfl

variable (R) in
theorem restrict_linear [Module R M] : (restrict M).Linear R :=
  (GSSF.restrict_linear M R).rTh

theorem restrict_fromCS :
    (restrict M).comp ((GS.fromCS M).pre StageCat.space) = fromCS M :=
  ((GSSF.restrict M).comp_rTh ((GSF.cnst M).pre StageCat.space)).symm.trans
    (congrArg SheafFamily.Map.rTh (GSSF.restrict_cnst M))

theorem restrict_fromSing :
    (restrict M).comp ((GS.fromSing M).pre StageCat.space) =
      (fromSS M).comp (SS.restrict M) :=
  without_expected_type SheafFamily.Map.rTh_sq_ΓTh (GSSF.restrict_toΓ M)

end

theorem restrict_coeff (u : M →+ N) :
    (restrict N).comp ((GS.coeff u).pre StageCat.space) =
      (coeff u).comp (restrict M) :=
  SheafFamily.Map.rTh_sq' (GSSF.restrict_coeff u)

/-! ### Pairings -/

abbrev cupWith (p : M →+ N →+ L) : (GSS M).Pair (GSS N) (GSS L) :=
  (GSSF.cupWith p).rTh

variable (R) in
abbrev cup : (GSS R).Pair (GSS R) (GSS R) :=
  cupWith .mul

theorem cupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) x y, p (r • x) y = r • p x y)
    (hr : ∀ (r : R) x y, p x (r • y) = r • p x y) :
    (cupWith p).Bilinear R :=
  (GSSF.cupWith_bilinear p R hl hr).rTh

variable (R) in
theorem cup_bilinear : (cup R).Bilinear R := (GSSF.cup_bilinear R).rTh

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem cupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (cupWith p).CommSq (cupWith p') (coeff u) (coeff v) (coeff w) :=
  (GSSF.cupWith_coeff p p' u v w h).rTh

theorem cup_coeff (σ : R →+* R') :
    (cup R).CommSq (cup R') (coeff σ.toAddMonoidHom) (coeff σ.toAddMonoidHom)
      (coeff σ.toAddMonoidHom) :=
  cupWith_coeff _ _ _ _ _ (map_mul σ)

theorem cupWith_app (p : M →+ N →+ L) (X) :
    (cupWith p).app X = (sCupWith (smShape X.stage) p).RΓ := rfl

theorem fromCS_cupWith (p : M →+ N →+ L) :
    ((CS.cupWith p).pre StageCat.space).CommSq (cupWith p) (fromCS M) (fromCS N) (fromCS L) :=
  (GSSF.cnst_cupWith p).rTh

theorem fromSS_cupWith (p : M →+ N →+ L) :
    (SS.cupWith p).CommSq (cupWith p) (fromSS M) (fromSS N) (fromSS L) :=
  (GSSF.toΓ_cupWith p).trans (GSSF.cupWith p).commSq_unitToTh

section
variable (R)

theorem cup_eq : cup R = cupWith .mul := rfl

theorem fromCS_cup :
    ((CS.cup R).pre StageCat.space).CommSq (cup R) (fromCS R) (fromCS R) (fromCS R) :=
  fromCS_cupWith (M:=R) (N:=R) (L:=R) .mul

theorem fromSS_cup :
    (SS.cup R).CommSq (cup R) (fromSS R) (fromSS R) (fromSS R) :=
  fromSS_cupWith (M:=R) (N:=R) (L:=R) .mul
end

theorem restrict_cupWith (p : M →+ N →+ L) :
    ((GS.cupWith p).pre StageCat.space).CommSq (cupWith p)
      (restrict M) (restrict N) (restrict L) :=
  (GSSF.restrict_cupWith p).rTh

variable (R) in
theorem restrict_cup :
    ((GS.cup R).pre StageCat.space).CommSq (cup R) (restrict R) (restrict R) (restrict R) :=
  restrict_cupWith (M:=R) (N:=R) (L:=R) .mul

end GSS
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
