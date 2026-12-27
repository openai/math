module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SmoothTheory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GSF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Plate.Sing

/-!
Sheaf family on smooth cubes. Local comparison.
-/

open _root_.Topology Topology
open scoped unitInterval

section SmLocal

open Shape

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Stage X} {B : Stage Y} {C : Stage Z} {f : X → Y} {g : Y → Z}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R : Type} [CommRing R]

theorem sm_reflects (h : A.Window B f) :
    (smShape A).Reflects (smShape B) f := by
  intro n c hc
  have : Nonempty X := ⟨c 0⟩
  have g := SmoothCube.post (A := B) hc (fun _ => h.smoothAt_inv ⟨_,rfl⟩)
  have e : Function.invFun f ∘ f ∘ c = c := funext fun _ =>
    Function.leftInverse_invFun h.openEmbedding.injective _
  rwa [e] at g

theorem sm_homotopy {g : ℝ × X → Y}
    (hg : ((Room ℝ).prod A).Smooth B g) :
    (smShape A).Map (smShape B).path (fun x t => g (t,x)) := by
  rintro n c ⟨u,hu,e⟩
  have ht : (boxRoom (n+1)).Smooth (boxRoom n) (fun x i => x i.succ) :=
    Stage.smooth_room_iff.mpr (by fun_prop)
  have h0 : (boxRoom (n+1)).Smooth (Room ℝ) (fun x => x 0) :=
    Stage.smooth_room_iff.mpr (by fun_prop)
  refine ⟨_,(h0.prodMk (ht.trans hu)).trans hg,fun x => ?_⟩
  exact congrArg (fun y => g (x 0,y)) (e x.tail)

theorem sm_cCnstDG_qi (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [AddCommGroup M] :
    ((smShape (Room E)).cCnstDG M).QI := by
  have h : ((Room ℝ).prod (Room E)).Smooth (Room E) (fun z => (1-z.1) • z.2) :=
    Stage.smooth_room_iff.mpr (by fun_prop)
  exact cCnstDG_qi (sm_forget _) 0 (fun _ => SmoothCube.const _ _)
    _ (sm_homotopy h) (by simp) (by simp) M

theorem sm_sCnst_qi (A : Stage X) (M : Type) [AddCommGroup M] (x : X) :
    ((smShape A).sCnst M x).QI := by
  refine sCnst_qi_of_basis (fun v hv => ?_)
  obtain ⟨f,h,e,sub⟩ := A.exists_window hv
  exact ⟨_,_,_,f,sm_cMap h.smooth,sub,h.isOpen_range.mem_nhds ⟨_,e⟩,
    h.openEmbedding.isEmbedding,sm_reflects h,sm_cCnstDG_qi _ _⟩

abbrev SmCoSheaf (A : Stage X) (M : Type) [AddCommGroup M] :=
  (smShape A).sheaf M

end SmLocal
end BSD.Plate.Sing

namespace BSD.Plate
open Sing.Shape

open CategoryTheory
open Sing TopologicalSpace

/-- Smooth cubical cochain sheaf family. -/
@[instance_reducible]
def GSSF (M : Type) [AddCommGroup M] : SheafFamily StageCat.space where
  obj X := SmCoSheaf X.stage M
  pull f := sPull (sm_cMap f.smooth) M
  pull_id X x s := by
    change sPull (Sing.Shape.CMap.refl (S := smShape X.stage)) M x (s x) = _
    rw [sPull_id]; rfl
  pull_comp f g x s := (sPull_sPull (sm_cMap f.smooth) (sm_cMap g.smooth) x _).symm

namespace GSSF

variable {X Y : StageCat}
variable {M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
variable {R R' : Type} [CommRing R] [CommRing R']

instance [Module R M] (X : StageCat) (x : X) : Module R (((GSSF M).obj X).stalk x) :=
  inferInstanceAs (Module R ((SmCoSheaf X.stage M).stalk x))

instance [Module R M] : (GSSF M).Linear R where
  obj X := inferInstanceAs ((SmCoSheaf X.stage M).Linear R)
  pull f := sPull_linear (sm_cMap f.smooth) M R

theorem obj_eq (X : StageCat) (M : Type) [AddCommGroup M] :
    (GSSF M).obj X = SmCoSheaf X.stage M := rfl

theorem pull_eq (f : X ⟶ Y) (M : Type) [AddCommGroup M] :
    (GSSF M).pull f = sPull (sm_cMap f.smooth) M := rfl

@[instance_reducible]
def coeff (u : M →+ N) : (GSSF M).Hom (GSSF N) where
  app X := sCoeff (smShape X.stage) u
  natural f x s := (sPull_sCoeff (sm_cMap f.smooth) u x (s _)).symm

theorem coeff_app (u : M →+ N) (X : StageCat) :
    (coeff u).app X = sCoeff (smShape X.stage) u := rfl

theorem coeff_semilinear [Module R M] [Module R' N]
    (u : M →+ N) (σ : R →+* R')
    (h : ∀ (r : R) x, u (r • x) = σ r • u x) :
    (coeff u).Semilinear σ :=
  fun X => sCoeff_semilinear (smShape X.stage) u σ h

theorem coeff_linear (u : M →+ N) (R : Type) [CommRing R]
    [Module R M] [Module R N] (h : ∀ (r : R) x, u (r • x) = r • u x) :
    (coeff u).Linear R :=
  coeff_semilinear u _ h

theorem coeff_ring (σ : R →+* R') : (coeff σ.toAddMonoidHom).Semilinear σ :=
  coeff_semilinear _ _ (map_mul σ)

@[simp] theorem coeff_id (M : Type) [AddCommGroup M] :
    coeff (.id M) = (GSSF M).id :=
  SheafFamily.Map.ext fun X x a => by
    change sCoeff (smShape X.stage) (.id M) x a = a
    rw [sCoeff_id]; rfl

theorem coeff_comp (u : N →+ L) (v : M →+ N) :
    coeff (u.comp v) = (coeff u).comp (coeff v) :=
  SheafFamily.Map.ext fun _ x a => (sCoeff_sCoeff u v x a).symm

@[instance_reducible]
def cupWith (p : M →+ N →+ L) :
    (GSSF M).Pair (GSSF N) (GSSF L) where
  app X := sCupWith (smShape X.stage) p
  natural f := sPull_sCupWith (sm_cMap f.smooth) p

theorem cupWith_app (p : M →+ N →+ L) (X : StageCat) :
    (cupWith p).app X = sCupWith (smShape X.stage) p := rfl

theorem cupWith_bilinear (p : M →+ N →+ L) (R : Type) [CommRing R]
    [Module R M] [Module R N] [Module R L]
    (hl : ∀ (r : R) a b, p (r • a) b = r • p a b)
    (hr : ∀ (r : R) a b, p a (r • b) = r • p a b) :
    (cupWith p).Bilinear R :=
  fun X => sCupWith_bilinear (smShape X.stage) p R hl hr

variable {M' N' L' : Type} [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup L']

theorem cupWith_coeff (p : M →+ N →+ L) (p' : M' →+ N' →+ L')
    (u : M →+ M') (v : N →+ N') (w : L →+ L')
    (h : ∀ a b, w (p a b) = p' (u a) (v b)) :
    (cupWith p).CommSq (cupWith p') (coeff u) (coeff v) (coeff w) :=
  fun _ => sCoeff_sCupWith p p' u v w h

abbrev cup (R : Type) [CommRing R] :
    (GSSF R).Pair (GSSF R) (GSSF R) :=
  cupWith .mul

theorem cup_app (R : Type) [CommRing R] (X : StageCat) :
    (cup R).app X = sCupWith (smShape X.stage) .mul := rfl

theorem cup_eq (R : Type) [CommRing R] : cup R = cupWith .mul := rfl

theorem cup_bilinear (R : Type) [CommRing R] : (cup R).Bilinear R :=
  cupWith_bilinear _ R (fun r a b => smul_mul_assoc r a b)
    (fun r a b => mul_smul_comm r a b)

theorem cup_coeff (σ : R →+* R') :
    (cup R).CommSq (cup R') (coeff σ.toAddMonoidHom)
      (coeff σ.toAddMonoidHom) (coeff σ.toAddMonoidHom) :=
  cupWith_coeff (.mul : R →+ R →+ R) (.mul : R' →+ R' →+ R')
    σ.toAddMonoidHom σ.toAddMonoidHom σ.toAddMonoidHom (map_mul σ)

/-! Comparison span before R. -/

variable (M) in
@[instance_reducible] def cnst : ((CSF M).pre StageCat.space).Hom (GSSF M) where
  app X := sCnst (smShape X.stage) M
  natural f x s := (sPull_sCnst (sm_cMap f.smooth) x (s _)).symm

variable (M) in
theorem cnst_app (X) : (cnst M).app X = sCnst (smShape X.stage) M := rfl

variable (M R) in
theorem cnst_linear [Module R M] : (cnst M).Linear R :=
  fun X => sCnst_linear (smShape X.stage) M R

theorem cnst_coeff (u : M →+ N) :
    (cnst N).comp ((CSF.coeff u).pre StageCat.space) = (coeff u).comp (cnst M) :=
  SheafFamily.Map.ext fun _ x m => (sCoeff_sCnst _ u x m).symm

theorem cnst_cupWith (p : M →+ N →+ L) :
    ((CSF.cupWith p).pre StageCat.space).CommSq (cupWith p) (cnst M) (cnst N) (cnst L) :=
  fun _ x m n => (sCupWith_sCnst _ p x m n).symm

variable (M) in
theorem cnst_qi (X : StageCat) (x : X) :
    ((cnst M).app X x).QI :=
  sm_sCnst_qi X.stage M x

variable (M) in
@[instance_reducible] def toΓ : (SS M).Hom (GSSF M).ΓTh where
  app X := Sing.Shape.toΓ (smShape X.stage) M
  natural f a := (sPull_toΓ (sm_cMap f.smooth) a).symm

variable (M) in
theorem toΓ_app (X) : (toΓ M).app X = Sing.Shape.toΓ (smShape X.stage) M := rfl

variable (M R) in
theorem toΓ_linear [Module R M] : (toΓ M).Linear R :=
  fun X => Sing.Shape.toΓ_linear (smShape X.stage) M R

theorem toΓ_coeff (u : M →+ N) :
    (toΓ N).comp (SS.coeff u) = (coeff u).ΓTh.comp (toΓ M) :=
  Theory.Hom.ext fun _ a => (sCoeff_toΓ u a).symm

theorem toΓ_cupWith (p : M →+ N →+ L) :
    (SS.cupWith p).CommSq (cupWith p).ΓTh (toΓ M) (toΓ N) (toΓ L) :=
  fun _ a b => (sCupWith_toΓ p a b).symm

variable (M) in
theorem toΓ_bijective (X : StageCat) :
    Function.Bijective ((toΓ M).app X) :=
  have := X.stage.metrizableSpace
  Sing.Shape.toΓ_bijective (smShape X.stage) M

theorem toΓ_cnst (X : StageCat) (m : M) :
    (toΓ M).app X ((smShape X.stage).cCnst M m) =
      (cnst M).ΓTh.app X (Sheaf.constantSection X M m) := rfl

variable (M) in
/-- Restriction from continuous to smooth. -/
@[instance_reducible] def restrict :
    ((GSF M).pre StageCat.space).Hom (GSSF M) where
  app X := sPull (sm_cforget X.stage) M
  natural {X Y} f x s :=
    (sPull_sPull (sm_cforget X.stage) (space_cMap f.continuous) x (s _)).trans
      (sPull_sPull (sm_cMap f.smooth) (sm_cforget Y.stage) x (s _)).symm

variable (M) in
theorem restrict_app (X) : (restrict M).app X = sPull (sm_cforget X.stage) M := rfl

variable (M R) in
theorem restrict_linear [Module R M] : (restrict M).Linear R :=
  fun X => sPull_linear (sm_cforget X.stage) M R

theorem restrict_coeff (u : M →+ N) :
    (restrict N).comp ((GSF.coeff u).pre StageCat.space) = (coeff u).comp (restrict M) :=
  SheafFamily.Map.ext fun X => sPull_sCoeff (sm_cforget X.stage) u

theorem restrict_cupWith (p : M →+ N →+ L) :
    ((GSF.cupWith p).pre StageCat.space).CommSq (cupWith p)
      (restrict M) (restrict N) (restrict L) :=
  fun X => sPull_sCupWith (sm_cforget X.stage) p

variable (M)

theorem restrict_qi (X : StageCat) (x : X) :
    ((restrict M).app X x).QI :=
  have := X.stage.openLC
  sPull_qi (sm_cforget X.stage) (sm_sCnst_qi _ _ _) (CoSheaf.cnst_qi _ _)

theorem restrict_cnst :
    (restrict M).comp ((GSF.cnst M).pre StageCat.space) = cnst M :=
  SheafFamily.Map.ext fun X => sPull_sCnst (sm_cforget X.stage)

theorem restrict_toΓ :
    (restrict M).ΓTh.comp ((GSF.toΓ M).pre StageCat.space) =
      (toΓ M).comp (SS.restrict M) :=
  Theory.Hom.ext fun X => sPull_toΓ (sm_cforget X.stage)

end GSSF
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
