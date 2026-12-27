module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BettiTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.SmoothCo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Categories

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

/-! Theories of smooth cubes. -/

open CategoryTheory Sing Sing.Shape

/-- Smooth analogue of Sing. -/
@[instance_reducible]
def SS (M : Type) [AddCommGroup M] : Theory StageCat where
  obj X := SmCo X.stage M
  pull f := smPull f.smooth M
  pull_id X a := DFunLike.congr_fun (cPull_id (smShape X.stage) M) a
  pull_comp f g a := (cPull_cPull (sm_cMap f.smooth) (sm_cMap g.smooth) a).symm

namespace SS
variable {X Y : StageCat}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

theorem obj_eq (X : StageCat) (M : Type) [AddCommGroup M] :
    (SS M).obj X = SmCo X.stage M := rfl

theorem pull_eq (f : X ⟶ Y) (M : Type) [AddCommGroup M] :
    (SS M).pull f = smPull f.smooth M := rfl

instance [Module R M] (X : StageCat) : Module R ((SS M).obj X) :=
  (inferInstance : Module R (SmCo X.stage M))

instance [Module R M] : (SS M).Linear R where
  obj X := (inferInstance : (SmCo X.stage M).Linear R)
  pull f := cPull_linear (sm_cMap f.smooth) _ _

@[instance_reducible]
def coeff (u : M →+ N) : (SS M).Hom (SS N) where
  app X := cCoeff (smShape X.stage) u
  natural f a := (cPull_cCoeff (sm_cMap f.smooth) u a).symm

theorem coeff_app (u : M →+ N) (X : StageCat) :
    (coeff u).app X = cCoeff (smShape X.stage) u := rfl

theorem coeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff u).Semilinear σ :=
  fun X => cCoeff_semilinear (smShape X.stage) u σ h

theorem coeff_linear (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (coeff u).Linear R :=
  coeff_semilinear u _ h

theorem coeff_ring (σ : R →+* R') : (coeff σ.toAddMonoidHom).Semilinear σ :=
  coeff_semilinear _ _ (map_mul σ)

@[simp] theorem coeff_id (M : Type) [AddCommGroup M] :
    coeff (.id M) = (SS M).id :=
  Theory.Hom.ext fun X a => DFunLike.congr_fun (cCoeff_id (smShape X.stage) M) a

theorem coeff_comp (u : N →+ L) (v : M →+ N) :
    coeff (u.comp v) = (coeff u).comp (coeff v) :=
  Theory.Hom.ext fun _ a => (cCoeff_cCoeff u v a).symm

@[instance_reducible]
def cupWith (p : M →+ N →+ L) :
    (SS M).Pair (SS N) (SS L) where
  app X := cCupWith (smShape X.stage) p
  natural f := cPull_cCupWith (sm_cMap f.smooth) p

theorem cupWith_app (p : M →+ N →+ L) (X : StageCat) :
    (cupWith p).app X = cCupWith (smShape X.stage) p := rfl

theorem cupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (cupWith p).Bilinear R :=
  fun X => cCupWith_bilinear (smShape X.stage) p R hl hr

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem cupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (cupWith p).CommSq (cupWith p') (coeff u) (coeff v) (coeff w) :=
  fun _ => cCoeff_cCupWith p p' u v w h

@[instance_reducible]
def cup (R : Type) [CommRing R] := cupWith (M := R) .mul

theorem cup_bilinear (R : Type) [CommRing R] : (cup R).Bilinear R :=
  cupWith_bilinear _ _ (fun r a b => smul_mul_assoc r a b)
    (fun r a b => mul_smul_comm r a b)

/-- Restrict to smooth cubes. -/
@[instance_reducible]
def restrict (M : Type) [AddCommGroup M] :
    ((Sing M).pre StageCat.space).Hom (SS M) where
  app X := toSm X.stage M
  natural f a := (smPull_toSm f.smooth a).symm

theorem restrict_app (M : Type) [AddCommGroup M] (X : StageCat) :
    (restrict M).app X = toSm X.stage M := rfl

theorem restrict_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (restrict M).Linear R :=
  fun X => toSm_linear X.stage M R

theorem restrict_coeff (u : M →+ N) :
    (restrict N).comp ((tCoeff u).pre StageCat.space) = (coeff u).comp (restrict M) :=
  Theory.Hom.ext fun X => cPull_cCoeff (sm_cforget X.stage) u

theorem restrict_cupWith (p : M →+ N →+ L) :
    ((tCupWith p).pre StageCat.space).CommSq (cupWith p)
      (restrict M) (restrict N) (restrict L) :=
  fun X => cPull_cCupWith (sm_cforget X.stage) p

end SS

/-- Smooth analogue of RawTh. -/
@[instance_reducible]
def SmRawTh (M : Type) [AddCommGroup M] : Theory StageCat where
  obj X := SmRaw X.stage M
  pull f := smRawPull f.smooth M
  pull_id X a := DFunLike.congr_fun (rPull_id (smShape X.stage) M) a
  pull_comp f g a := (rPull_rPull (sm_map f.smooth) (sm_map g.smooth) a).symm

namespace SmRawTh
variable {X Y : StageCat}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

theorem obj_eq (X : StageCat) (M : Type) [AddCommGroup M] :
    (SmRawTh M).obj X = SmRaw X.stage M := rfl

theorem pull_eq (f : X ⟶ Y) (M : Type) [AddCommGroup M] :
    (SmRawTh M).pull f = smRawPull f.smooth M := rfl

instance [Module R M] (X : StageCat) : Module R ((SmRawTh M).obj X) :=
  (inferInstance : Module R (SmRaw X.stage M))

instance [Module R M] : (SmRawTh M).Linear R where
  obj X := (inferInstance : (SmRaw X.stage M).Linear R)
  pull f := rPull_linear (sm_map f.smooth) _ _

@[instance_reducible]
def coeff (u : M →+ N) : (SmRawTh M).Hom (SmRawTh N) where
  app X := rCoeff (smShape X.stage) u
  natural f a := (rPull_rCoeff (sm_map f.smooth) u a).symm

theorem coeff_app (u : M →+ N) (X : StageCat) :
    (coeff u).app X = rCoeff (smShape X.stage) u := rfl

theorem coeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff u).Semilinear σ :=
  fun X => rCoeff_semilinear (smShape X.stage) u σ h

theorem coeff_linear (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (coeff u).Linear R :=
  coeff_semilinear u _ h

theorem coeff_ring (σ : R →+* R') : (coeff σ.toAddMonoidHom).Semilinear σ :=
  coeff_semilinear _ _ (map_mul σ)

@[simp] theorem coeff_id (M : Type) [AddCommGroup M] :
    coeff (.id M) = (SmRawTh M).id :=
  Theory.Hom.ext fun X a => DFunLike.congr_fun (rCoeff_id (smShape X.stage) M) a

theorem coeff_comp (u : N →+ L) (v : M →+ N) :
    coeff (u.comp v) = (coeff u).comp (coeff v) :=
  Theory.Hom.ext fun _ a => (rCoeff_rCoeff u v a).symm

@[instance_reducible]
def cupWith (p : M →+ N →+ L) :
    (SmRawTh M).Pair (SmRawTh N) (SmRawTh L) where
  app X := rCupWith (smShape X.stage) p
  natural f := rPull_rCupWith (sm_map f.smooth) p

theorem cupWith_app (p : M →+ N →+ L) (X : StageCat) :
    (cupWith p).app X = rCupWith (smShape X.stage) p := rfl

theorem cupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (cupWith p).Bilinear R :=
  fun X => rCupWith_bilinear (smShape X.stage) p R hl hr

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem cupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (cupWith p).CommSq (cupWith p') (coeff u) (coeff v) (coeff w) :=
  fun _ => rCoeff_rCupWith p p' u v w h

@[instance_reducible]
def cup (R : Type) [CommRing R] := cupWith (M := R) .mul

theorem cup_bilinear (R : Type) [CommRing R] : (cup R).Bilinear R :=
  cupWith_bilinear _ _ (fun r a b => smul_mul_assoc r a b)
    (fun r a b => mul_smul_comm r a b)

/-- Restrict to smooth cubes. -/
@[instance_reducible]
def restrict (M : Type) [AddCommGroup M] :
    ((RawTh M).pre StageCat.space).Hom (SmRawTh M) where
  app X := toSmRaw X.stage M
  natural f a := (smRawPull_toSmRaw f.smooth a).symm

theorem restrict_app (M : Type) [AddCommGroup M] (X : StageCat) :
    (restrict M).app X = toSmRaw X.stage M := rfl

theorem restrict_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (restrict M).Linear R :=
  fun X => toSmRaw_linear X.stage M R

theorem restrict_coeff (u : M →+ N) :
    (restrict N).comp ((trCoeff u).pre StageCat.space) = (coeff u).comp (restrict M) :=
  Theory.Hom.ext fun X => rPull_rCoeff (sm_forget X.stage) u

theorem restrict_cupWith (p : M →+ N →+ L) :
    ((trCupWith p).pre StageCat.space).CommSq (cupWith p)
      (restrict M) (restrict N) (restrict L) :=
  fun X => rPull_rCupWith (sm_forget X.stage) p

end SmRawTh

namespace SS

variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]

@[instance_reducible]
def quotient (M : Type) [AddCommGroup M] : (SmRawTh M).Hom (SS M) where
  app X := smQ X.stage M
  natural f a := (smPull_smQ f.smooth a).symm

theorem quotient_app (M : Type) [AddCommGroup M] (X : StageCat) :
    (quotient M).app X = smQ X.stage M := rfl

theorem quotient_linear (M R : Type) [AddCommGroup M] [CommRing R] [Module R M] :
    (quotient M).Linear R :=
  fun X => cq_linear (smShape X.stage) M R

theorem quotient_qi (M : Type) [AddCommGroup M] (X : StageCat) :
    ((quotient M).app X).QI :=
  smQ_qi X.stage M

theorem quotient_coeff (u : M →+ N) :
    (quotient N).comp (SmRawTh.coeff u) = (coeff u).comp (quotient M) :=
  Theory.Hom.ext fun _ a => (cCoeff_cq u a).symm

theorem quotient_cupWith (p : M →+ N →+ L) :
    (SmRawTh.cupWith p).CommSq (cupWith p)
      (quotient M) (quotient N) (quotient L) :=
  fun _ a b => (cCupWith_cq p a b).symm

theorem restrict_tQ (M : Type) [AddCommGroup M] :
    (restrict M).comp ((tQ M).pre StageCat.space) =
      (quotient M).comp (SmRawTh.restrict M) :=
  Theory.Hom.ext fun X => toSm_q X.stage

end SS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
