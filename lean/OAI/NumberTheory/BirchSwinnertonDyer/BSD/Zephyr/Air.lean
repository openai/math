module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr.Relative
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.BaseSite

/-!
# Equivalence on reduced abelian sheaves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr

open _root_.CategoryTheory CategoryTheory Limits Opposite Probe
open BSDSpec.Zephyr hiding Pre
open BSDSpec.Laurent
open scoped ENNReal

variable {P Q : Probe.{0}} {F : P.C ⥤ Q.C}

def pale (X : P.RAb) : Glow P :=
  ⟨X.toPre, X.sheaf, fun _ h => ⟨⟨⟨0⟩, fun _ => (X.reduced h).allEq ..⟩⟩⟩

namespace Way

@[instance_reducible]
def group (F : P.C ⥤ Q.C) (X : P.RAb) (T : Q.C) : AddCommGroup (Family F X.toPre T) :=
  let W := Family F X.toPre T
  letI : Zero W := ⟨⟨fun _ => 0, fun _ _ => X.res_zero _⟩⟩
  letI : Add W := ⟨fun x y =>
    ⟨fun a => x.atMap a + y.atMap a, fun _ _ => by simp [Family.stable]⟩⟩
  letI : Sub W := ⟨fun x y =>
    ⟨fun a => x.atMap a - y.atMap a, fun _ _ => by simp [Family.stable]⟩⟩
  letI : Neg W := ⟨fun x =>
    ⟨fun a => -x.atMap a, fun _ _ => by simp [Family.stable]⟩⟩
  letI : SMul ℕ W := ⟨fun n x =>
    ⟨fun a => n • x.atMap a, fun _ _ => by simp [Family.stable]⟩⟩
  letI : SMul ℤ W := ⟨fun n x =>
    ⟨fun a => n • x.atMap a, fun _ _ => by simp [Family.stable]⟩⟩
  Function.Injective.addCommGroup (fun (x : W) (U : P.C) (a : F.obj U ⟶ T) => x.atMap a)
    (fun _ _ h => Family.ext h) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

variable (b : Way F)

/-- The right Kan extension. -/
def air : P.RAb ⥤ Q.RAb where
  obj X := {
    toPre := extend F X.toPre
    addGroup := group F X
    res_add _ _ _ := rfl
    sheaf := b.extend_sheaf X.sheaf
    reduced := fun h => by
      obtain ⟨i⟩ := b.unique_family (pale X) h
      exact ⟨fun x y => (i.uniq x).trans (i.uniq y).symm⟩ }
  map f :=
    ⟨fun x => ⟨fun a => f (x.atMap a), fun _ _ => by rw [f.natural, x.stable]⟩,
     fun _ _ => rfl,
     fun _ _ => Family.ext (by funext; exact f.app_add ..)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction. -/
def ground : Q.RAb ⥤ P.RAb where
  obj X := {
    toPre := down F X.toPre
    addGroup _ := X.addGroup _
    res_add _ := X.res_add _
    sheaf := b.sheaf X.sheaf
    reduced := fun h => X.reduced (b.quiet_obj h) }
  map f := ⟨fun x => f x, fun _ _ => f.natural .., fun _ _ => f.app_add ..⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def eval : b.air ⋙ b.ground ⟶ 𝟭 _ where
  app X := ⟨_, (counit F X.toPre).natural, fun _ _ => rfl⟩
  naturality _ _ _ := rfl

def coeval : 𝟭 _ ⟶ b.ground ⋙ b.air where
  app X := ⟨fun x => ⟨fun a => X.res a x, fun _ _ => (X.res_comp ..).symm⟩,
    fun _ _ => Family.ext (by funext; exact X.res_comp ..),
    fun _ _ => Family.ext (by funext; exact X.res_add ..)⟩
  naturality _ _ f := RAb.hom_ext _ _ fun _ => Family.ext (by funext; exact f.natural ..)

instance : IsIso b.eval :=
  have _h (X) : IsIso (b.eval.app X) := (RAb.isIso_iff _).mpr (b.counit_bijective (pale X))
  NatIso.isIso_of_isIso_app _

instance : IsIso b.coeval := by
  have h (X) : IsIso (b.coeval.app X) := by
    refine (RAb.isIso_iff _).mpr fun T => ⟨?_, ?_⟩
    · intro x y e
      exact b.sep X.sheaf fun U a => congrArg (·.atMap a) e
    · intro y
      obtain ⟨x, e⟩ := b.assemble X.sheaf _ (fun _ _ _ _ => (y.stable ..).symm)
      exact ⟨x, Family.ext (by funext; exact e ..)⟩
  exact NatIso.isIso_of_isIso_app _

instance : b.air.IsEquivalence :=
  .mk' b.ground (asIso b.eval).symm (asIso b.coeval).symm

lemma ground_entropy (X : Q.RAb) : X.entropy = (b.ground.obj X).entropy :=
  b.rel_eq X.toPre (fun _ _ => True) (fun _ x => x = 0)
    (by simp) (by rintro _ _ _ _ rfl; exact X.res_zero _)

lemma air_entropy (X : P.RAb) : X.entropy = (b.air.obj X).entropy :=
  (RAb.entropy_iso ((asIso b.eval).app X).symm).trans (b.ground_entropy _).symm

end Way

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Zephyr
