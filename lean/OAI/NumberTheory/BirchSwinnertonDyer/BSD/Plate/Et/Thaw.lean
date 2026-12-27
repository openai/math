module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pair.RPair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.RQI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Storm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Et.Rain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Sheaf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Erase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvCells
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalTopology

/-!
# The étale germs of singular cochains

Over an algebraically closed field, at an embedding σ we have singular
cochains with finite coefficients. At a (possibly different) embedding τ
the associated analytic sheaf via étale germs is quasi-isomorphic to
constants, by Artin's effacement method.

At σ=τ, this associated sheaf has a natural map `thaw` to the singular
cochain sheaf, also a quasi-isomorphism. On sections, from singular
cochains, we get the canonical map.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory
open scoped BSD.Common.Analytic

namespace BSD.Plate.Et

open Sing

variable {k : Type} [Field k] (A : Type) [AddCommGroup A] (σ τ : k →+* ℂ)

lemma erase [IsAlgClosed k] [Finite A] : Erases σ τ A := by
  intro X x n hn b hb
  obtain ⟨Y,f,h,⟨y,rfl⟩,e⟩ := X.erase σ τ x b hn hb
  exact ⟨⟨Y,f,y,rfl,h⟩,e⟩

lemma graft_snow_qi [IsAlgClosed k] [Finite A] (X) (x) :
    ((graft τ (snow A σ).ge (snow A σ).s).app X x).QI :=
  graftS_qi σ τ A (erase A σ τ) X x

@[instance_reducible] def melt : Sheet σ where
  obj X := CoSheaf (X.space.pt σ) A
  pull f := CoSheaf.pull (an σ f) A
  id _ := CoSheaf.pull_id _ _
  comp f g := CoSheaf.pull_comp (an σ g) (an σ f) A
  et f _ := CoSheaf.pull_bijective (an σ f) A (f.hom.isLocalHomeomorph_app σ)
  ge _ := CoSheaf.ge _ _

@[instance_reducible] def runoff : (snow A σ).T.Hom (melt A σ).Γ where
  app X := CoSheaf.toΓ (X.space.pt σ) A
  natural f a := (CoSheaf.pull_toΓ (an σ f) a).symm


variable (X : QP k)

@[instance_reducible] def thaw :
    ((free σ (snow A σ).ge).obj X).Hom (CoSheaf (X.space.pt σ) A) :=
  ((melt A σ).counit.app X).comp
    ((freeMap σ (snow A σ).ge (melt A σ).nn (runoff A σ)).app X)

lemma thaw_ofFree (a) :
    (thaw A σ X).Γ ((ofFree σ (snow A σ).ge).app X a) =
      CoSheaf.toΓ (X.space.pt σ) A a := by
  change (melt A σ).counit.Γ.app X
    ((freeMap σ (snow A σ).ge (melt A σ).nn (runoff A σ)).Γ.app X _) = _
  rw [freeMap_ofFree, Sheet.counit_ofFree]
  rfl

lemma thaw_graft (x : X.space.pt σ) :
    (thaw A σ X x).comp ((graft σ (snow A σ).ge (snow A σ).s).app X x) =
      CoSheaf.cnst (X.space.pt σ) A x := by
  apply DG.Hom.ext
  intro a
  exact DFunLike.congr_fun (thaw_ofFree A σ X (cnst _ A a)) x

lemma thaw_qi [IsAlgClosed k] [Finite A] (x : X.space.pt σ) :
    (thaw A σ X x).QI := by
  apply (graft_snow_qi A σ σ X x).comp_right_iff.mp
  rw [thaw_graft]
  have := X.space.openLC_pt σ
  exact CoSheaf.cnst_qi A x


end BSD.Plate.Et

namespace BSD.Plate.Et

open Theory Cloud

variable {k : Type} [Field k] {τ : k →+* ℂ}

namespace Sheet

variable {S T : Sheet τ}

@[instance_reducible] def RΓ (S : Sheet τ) : Theory (QP k) where
  obj X := (S.obj X).RΓ
  pull f := (S.pull f).RΓ
  pull_id _ _ := by rw [S.id,Sheaf.Map.RΓ_id]; rfl
  pull_comp _ _ _ := by rw [S.comp,Sheaf.Map.RΓ_comp]; rfl

lemma ge_RΓ (S : Sheet τ) : NN S.RΓ := fun X => (S.ge X).RΓ

@[instance_reducible] def η (S : Sheet τ) : S.Γ.Hom S.RΓ where
  app X := (S.obj X).η.Γ
  natural f a := ((S.pull f).RΓ_η a).symm

@[instance_reducible] def Hom.RΓ (u : S.Hom T) : S.RΓ.Hom T.RΓ where
  app X := (u.app X).RΓ
  natural {X Y} f x := by
    change (u.app X).RΓ ((S.pull f).RΓ x) = (T.pull f).RΓ ((u.app Y).RΓ x)
    rw [← DG.Hom.comp_apply, ← Sheaf.Map.RΓ_comp, u.natural, Sheaf.Map.RΓ_comp]
    rfl

lemma RΓ_η (u : S.Hom T) (X x) :
    u.RΓ.app X (S.η.app X x) = T.η.app X (u.Γ.app X x) :=
  (u.app X).RΓ_η _


@[instance_reducible] def Pair.RΓ {U : Sheet τ} (p : S.Pair T U) :
    S.RΓ.Pair T.RΓ U.RΓ where
  app X := (p.app X).RΓ
  natural {X Y} f :=
    (p.app Y).RΓ_natural₀ (p.app X) (S.pull f) (T.pull f) (U.pull f) (p.natural f)

lemma Pair.η {U : Sheet τ} (p : S.Pair T U) :
    p.Γ.CommSq p.RΓ S.η T.η U.η :=
  fun X x y => ((p.app X).RΓ_η x y).symm

lemma Pair.map_mul (p : S.Pair S S) (q : T.Pair T T) (f : S.Hom T)
    (h : ∀ X x a b, f.app X x (p.app X x a b) =
      q.app X x (f.app X x a) (f.app X x b)) :
    p.RΓ.CommSq q.RΓ f.RΓ f.RΓ f.RΓ :=
  fun X => (p.app X).RΓ_natural₀ (q.app X) (f.app X) (f.app X) (f.app X) (h X)

end Sheet


namespace ClimateFactory

variable (τ) {A : Type} [AddCommGroup A]

@[instance_reducible] def unit (X : Cloud k A) : X.T.Hom (free τ X.ge).RΓ :=
  (free τ X.ge).η.comp (ofFree τ X.ge)

@[instance_reducible] def lift (X : Cloud k A) : Cloud k A where
  T := (free τ X.ge).RΓ
  ge := (free τ X.ge).ge_RΓ
  s := X.s.map (unit τ X)

@[instance_reducible] def arm (X : Cloud k A) : Arrow X (lift τ X) where
  hom := unit τ X
  respects _ _ := rfl

variable (A) in
@[instance_reducible] def hub : Cloud k A where
  T := (plain τ A).RΓ
  ge := (plain τ A).ge_RΓ
  s := (plainStamp τ A).map (plain τ A).η

@[instance_reducible] def leg (X : Cloud k A) : Arrow (hub τ A) (lift τ X) where
  hom := (graft τ X.ge X.s).RΓ
  respects P a := Sheet.RΓ_η (graft τ X.ge X.s) P ((plainStamp τ A).app P a)

variable {X Y : Cloud k A} (u : Arrow X Y)

abbrev push : (lift τ X).T.Hom (lift τ Y).T :=
  (freeMap τ X.ge Y.ge u.hom).RΓ

lemma arm_square :
    u.pass.Square (push τ u).pass (arm τ X).pass (arm τ Y).pass := by
  apply Pass.square_direct
  intro P a
  change _ = (freeMap τ X.ge Y.ge u.hom).RΓ.app P
    ((free τ X.ge).η.app P ((ofFree τ X.ge).app P a))
  rw [Sheet.RΓ_η, freeMap_ofFree]
  rfl


lemma freeMap_graft (P) :
    ((freeMap τ X.ge Y.ge u.hom).app P).comp ((graft τ X.ge X.s).app P) =
      (graft τ Y.ge Y.s).app P := by
  apply Sheaf.Map.ext
  intro x
  apply DG.Hom.ext
  intro a
  change stalkMap u.hom x (res X.T x (X.s.app P a)) = res Y.T x (Y.s.app P a)
  rw [map_res,u.respects]

lemma leg_square :
    (Pass.id (hub τ A).T).Square (push τ u).pass (leg τ X).pass (leg τ Y).pass := by
  rw [← pass_id]
  apply Pass.square_direct
  intro P a
  change _ = ((freeMap τ X.ge Y.ge u.hom).app P).RΓ (((graft τ X.ge X.s).app P).RΓ a)
  symm
  rw [← DG.Hom.comp_apply, ← Sheaf.Map.RΓ_comp, freeMap_graft]
  rfl


lemma test : Test k := fun u hu D => u.eval_qi D (fun _ => hu _)

private theorem qi_RΓ {P : QP k} {S T : Sheaf (P.space.pt τ)} (f : S.Hom T)
    (h : ∀ x, (f x).QI) : f.RΓ.QI := Sheaf.Map.QI.RΓ h

lemma push_iso (e : u.pass.Iso) : (push τ u).pass.Iso :=
  test _ fun P => qi_RΓ τ ((freeMap τ X.ge Y.ge u.hom).app P)
    (qi_freeMap τ X.ge Y.ge u.hom (Pass.Iso.vertex _ e) P)

variable (A)

@[instance_reducible] def weather : Weather k A where
  Hub := hub τ A
  R := lift τ
  η := arm τ
  β := leg τ
  map f := ⟨_,arm_square τ f,leg_square τ f,push_iso τ f⟩


open Sing

lemma thaw_unit (P : QP k) :
    (thaw A τ P).RΓ.comp ((unit τ (snow A τ)).app P) =
      (CoSheaf (P.space.pt τ) A).η.Γ.comp (CoSheaf.toΓ (P.space.pt τ) A) := by
  apply DG.Hom.ext
  intro x
  exact ((thaw A τ P).RΓ_η ((ofFree τ (snow A τ).ge).app P x)).trans
    (congrArg _ (thaw_ofFree A τ P x))

private theorem qi_flabby {P : QP k} (S : Sheaf (P.space.pt τ))
    (h : ∀ U, Function.Surjective (S.res U)) : S.η.Γ.QI := Sheaf.Flabby.η (fun _ _ => h _)

variable [IsAlgClosed k] [Finite A]

lemma qi_unit_snow (P : QP k) : ((unit τ (snow A τ)).app P).QI := by
  apply (qi_RΓ τ (thaw A τ P) (thaw_qi A τ P)).comp_left_iff.mp
  rw [thaw_unit]
  have := P.space.metrizableSpace_pt τ
  exact (qi_flabby τ _ (fun U => CoSheaf.res_surjective U A)).comp
    (DG.Hom.qi_of_bijective _ (CoSheaf.toΓ_bijective _ _))

lemma here : (weather τ A).Local (snow A τ) :=
  test _ (qi_unit_snow τ A)

lemma dense (σ : k →+* ℂ) : (weather τ A).Dense (snow A σ) :=
  test _ fun P =>
    qi_RΓ τ ((graft τ (snow A σ).ge (snow A σ).s).app P) (graft_snow_qi A σ τ P)


end ClimateFactory

namespace ClimateFactory

variable (τ) {A : Type} [CommRing A]
variable {X : Cloud k A} (p : X.Mul)

abbrev liftMul : (lift τ X).Mul :=
  (freePair τ X.ge X.ge X.ge p).RΓ

variable (A) in
abbrev hubMul : (hub τ A).Mul :=
  (plainPair τ A).RΓ

lemma arm_mul : across (arm τ X) p (liftMul τ p) := by
  intro P a b
  change (free τ X.ge).η.app P ((ofFree τ X.ge).app P (p.app P a b)) = _
  rw [← freePair_ofFree τ X.ge X.ge X.ge p]
  exact (freePair τ X.ge X.ge X.ge p).η P _ _

lemma leg_mul (h : ∀ P, ∀ a b : A,
      p.app P (X.s.app P a) (X.s.app P b) = X.s.app P (a*b)) :
    across (leg τ X) (hubMul τ A) (liftMul τ p) := by
  apply (plainPair τ A).map_mul (freePair τ X.ge X.ge X.ge p) (graft τ X.ge X.s)
  intro P x a b
  change res X.T x (X.s.app P ((a : A)*(b : A))) = stalkPair p x
    (res X.T x (X.s.app P a)) (res X.T x (X.s.app P b))
  rw [pair_res,h]

variable [IsAlgClosed k] (A) [Finite A]

def tamp : Tamp A τ where
  w := weather τ A
  here := here τ A
  localChange {B} _ _ _ := here τ B
  dense := dense τ A
  solid := ⟨hubMul τ A,fun σ => ⟨liftMul τ (ice A σ),arm_mul τ _,leg_mul τ _ (stampS_cup σ A)⟩⟩

end ClimateFactory
end BSD.Plate.Et

end OAI.NumberTheory.BirchSwinnertonDyer
