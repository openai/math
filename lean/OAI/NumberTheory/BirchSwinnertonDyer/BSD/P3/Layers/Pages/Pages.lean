module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Focus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.EndgameDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Negative

/-!
# Backs on a rectangle

Use the compact and any-seat cochains of the atlas to form the
back, with hooks given by the inclusion of a single place (including
the change of dial). Thus comparison up to the number of axes gives
exactly the focus used in the layers theorem. Both actual rectangular comparison
and formal comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Layers

open BSDSpec.Laurent.Layers Common Cascade
open Raw hiding Route
open BSDSpec.Laurent.Impact
open mappingFiber

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  {C : P4.Context} (A : Atlas K S) (D : Sheet C) (J : Finset ℝ)

namespace Pages

/-! ### Shared lemmas -/

section

variable {A : Type*} [Category* A]
  {X X' Y Y' Z Z' : A}

lemma via {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    {e : Y ≅ X} {e' : Y' ≅ X'} {k : Y ⟶ Z} {k' : Y' ⟶ Z'}
    (h : b ≫ e'.hom = e.hom ≫ a) (h' : k ≫ c = b ≫ k') :
    a ≫ e'.inv ≫ k' = (e.inv ≫ k) ≫ c := by
  rw [← cancel_epi e.hom, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id_assoc, h']

lemma via_eval {a : X ⟶ X'} {c : Y ⟶ X}
    {e : Z ≅ Z'} {f : Y ⟶ Z} {f' : Y ⟶ Z'} {k : Z ⟶ X'}
    (h : c ≫ a = f ≫ k) (h' : f ≫ e.hom = f') :
    c ≫ a = f' ≫ e.inv ≫ k := by
  rw [h, ← h', Category.assoc, Iso.hom_inv_id_assoc]

end

abbrev finiteRep (x : EFin K S ℤ) : FRep (GalS K S) :=
  ⟨x.obj, inferInstance, inferInstance⟩

abbrev coefficient {x y : EFin K S ℤ} (f : x ⟶ y) : finiteRep x ⟶ finiteRep y :=
  ⟨f.hom⟩

variable {B : Type*} [Category* B]

def trim (X : FRep (GalS K S) ⥤ B) : EFin K S ℤ ⥤ B where
  obj x := X.obj (finiteRep x)
  map f := X.map (coefficient f)
  map_id _ := X.map_id _
  map_comp f g := X.map_comp (coefficient f) (coefficient g)

instance [Preadditive B] (X : FRep (GalS K S) ⥤ B) [X.Additive] : (trim X).Additive where
  map_add := fun {_ _ f g} ↦ X.map_add (f := coefficient f) (g := coefficient g)

lemma loop_low [Abelian B] {W : ModuleCat ℤ ⥤ B} [W.Additive]
    {X : CochainComplex (ModuleCat ℤ) ℤ} {Y : CochainComplex B ℤ}
    {e : (W.mapHomologicalComplex _).obj X ⟶ Y}
    {d : ℤ} (hd : d ≤ 3) (hle : d ≤ J.card)
    (h : Attains (shortRange J) (fun i ↦ homologyMap e i)) :
    Attains d (fun i ↦ homologyMap (loopOver W e) i) where
  iso i hi := loopOver_iso W e (i-1) i (by omega) (h.iso _ (by unfold shortRange; omega))
  mono i hi := loopOver_mono W e (i-1) i (by omega) (h.mono _ (by unfold shortRange; omega))

lemma compact_low [Abelian B]
    {X Y : CochainComplex B ℤ} (φ : X ⟶ Y)
    {V : Type} {Z : V → CochainComplex B ℤ} (p : Parts Z Y)
    (i : ℤ) (hx : IsZero (X.X i)) (hz : ∀ v, IsZero ((Z v).X (i-1))) :
    IsZero ((mappingFiber φ).X i) :=
  fiber_zero_term φ i hx ((p.map (eval _ _ (i-1))).isZero_iff.mpr hz)

/-! ### Restricting the backs

Initially work with all finite coefficients. This matches the types
of the comparisons on a rectangle. Then restrict to the stage on
admissible coefficients. In the process also aligning our chosen
model of the arithmetic sides.
-/

namespace Wide

variable {P : Type 1} [LargeCategory P] [Abelian P] {r : Ref K}

abbrev leg (S : Finset Nat.Primes) (r : Ref K) (v : SPlace K S) :=
  FRep.resFunctor (GalS.loc S r v.val)

def little (X : Side (Broad.loc S r ℤ) P) : Side (leg S r) P where
  center := select _ X.center
  zone v := select _ (X.zone v)
  hook v := {
    app := fun x ↦ (X.hook v).app x.obj
    naturality := fun _ _ f ↦ (X.hook v).naturality f.hom }

def scopes (X : Side (leg S r) P) : Side (eRes S r) P where
  center := trim X.center
  zone := X.zone
  hook v := {
    app := fun x ↦ (X.hook v).app (finiteRep x)
    naturality := fun _ _ f ↦ (X.hook v).naturality (coefficient f) }

/-- Restrict a route on finite coefficients to admissible ones. -/
def shrink (W : ModuleCat ℤ ⥤ P) [W.Additive]
    (X : Side (Broad.loc S r ℤ) (ModuleCat ℤ)) (Y : Side (leg S r) P)
    (e : Route (wired W (little X)) Y) :
    Route (wired W (Broad.narrow X)) (scopes Y) where
  center := {
    app := fun x ↦ e.center.app (finiteRep x)
    naturality := fun _ _ f ↦ e.center.naturality (coefficient f) }
  zone := e.zone
  hook v := NatTrans.ext (funext fun x ↦ NatTrans.congr_app (e.hook v) (finiteRep x))

lemma polished (X : Side (leg S r) P)
    (ac : X.center.Additive) (az : ∀ v, (X.zone v).Additive)
    (zc : ∀ x i, i < 0 → IsZero ((X.center.obj x).X i))
    (zz : ∀ v x i, i < 1 → IsZero (((X.zone v).obj x).X i))
    (hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), FRep.SES f g →
      IsSES (X.center.map f) (X.center.map g))
    (hz : ∀ v {x y z} (f : x ⟶ y) (g : y ⟶ z), FRep.SES f g →
      IsSES ((X.zone v).map f) ((X.zone v).map g)) :
    Polished (scopes X) where
  ready := makeReady _ (inferInstance : (trim X.center).Additive) az
    (fun x ↦ zc (finiteRep x)) zz
  center {_ _ _ f g} h := hc (coefficient f) (coefficient g) (FRep.ses_iff_strict.mpr h)
  zone v := fun h ↦ hz v _ _ (FRep.ses_iff_strict.mpr h)

lemma compare (W : ModuleCat ℤ ⥤ P) [W.Additive]
    (X : Side (Broad.loc S r ℤ) (ModuleCat ℤ)) (Y : Side (leg S r) P)
    (e : Route (wired W (little X)) Y) (d : ℤ) (hle : d ≤ J.card)
    (hc : ∀ x : FRep (GalS K S), Admissible S x.obj →
      Attains J.card (fun i ↦ homologyMap (e.center.app x) i))
    (hz : ∀ v x, Attains d (fun i ↦ homologyMap ((e.zone v).app x) i)) :
    Low (shrink W X Y e) d where
  center_low x := ((hc (finiteRep x) x.adm).lower hle).iso
  center_top x := (hc (finiteRep x) x.adm).mono d hle
  zone_low v x := (hz v x).iso
  zone_top v x := (hz v x).mono d le_rfl

abbrev stageSky (S : Finset Nat.Primes) (r : Ref K) (W : ModuleCat ℤ ⥤ P) [W.Additive] :=
  wired W (little (Broad.ambient S r ℤ))

end Wide

/-! ### Actual rectangle -/
namespace Real

def includeAt (N : FRep (GalS K S)) (v : SPlace K S) :=
  (A.toAny D J N v.val).inv ≫ (A.placesParts D J N).ι v

def hook (N : FRep (GalS K S)) (v : SPlace K S) :=
  corner (A.loc D J N) (includeAt A D J N v)

lemma hook_natural {N N' : FRep (GalS K S)} (f : N ⟶ N') (v : SPlace K S) :
    loopMap ((A.anyFunctor D J v.val).map
        ((FRep.resFunctor (GalS.loc S A.ref v.val)).map f)) ≫ hook A D J N' v =
      hook A D J N v ≫ (A.compactFunctor D J).map f :=
  corner_natural _ (includeAt A D J N v) _ (includeAt A D J N' v)
    _ _ _ (A.loc_naturality D J f)
    (via (A.toAny_naturality D J v.val f) (A.ι_placesMap D J f v))

def backWide : Side (Wide.leg S A.ref) (Book C) where
  center := A.compactFunctor D J
  zone v := A.anyFunctor D J v.val ⋙ loops _
  hook v := {
    app := fun x ↦ hook A D J x v
    naturality := fun _ _ f ↦ hook_natural A D J f v }

lemma hook_eval (N : FRep (GalS K S)) (v : SPlace K S) :
    D.CW.map (corner (N.obj.ambientLocMap A.ref) ((A.ambientParts N).ι v)) ≫
      A.eval D J N =
      loopOver D.PW (A.anyEval D J v.val (N.res (GalS.loc S A.ref v.val))) ≫ hook A D J N v :=
  corner_over D.PW _ ((A.ambientParts N).ι v) _ (includeAt A D J N v)
    _ _ _ (A.meroEval_loc D J N)
    (via_eval (A.ι_placesEval D J N v) (A.laurentEval_toAny D J N v.val))

def center : (Wide.stageSky S A.ref D.PW).center ⟶ (backWide A D J).center where
  app x := A.eval D J x
  naturality _ _ f := (A.eval_naturality D J f).symm

def zone (v : SPlace K S) :
    (Wide.stageSky S A.ref D.PW).zone v ⟶ (backWide A D J).zone v where
  app x := loopOver D.PW (A.anyEval D J v.val x)
  naturality x y f := loopOver_natural D.PW _ _
    (A.anyEval D J v.val x) (A.anyEval D J v.val y)
    (A.anyEval_naturality D J v.val f).symm

def wideEval : Route (Wide.stageSky S A.ref D.PW) (backWide A D J) where
  center := center A D J
  zone := zone A D J
  hook v := NatTrans.ext (funext fun x ↦ hook_eval A D J x v)

def back := Wide.scopes (backWide A D J)

def eval : Route (art S A.ref D.PW) (back A D J) :=
  Wide.shrink D.PW (Broad.ambient S A.ref ℤ) (backWide A D J) (wideEval A D J)

lemma short_center (x : FRep (GalS K S)) (i : ℤ) (hi : i < 0) :
    IsZero (((backWide A D J).center.obj x).X i) :=
  compact_low (A.loc D J x) (A.placesParts D J x) i
    (faceCochain.isZero_low (-1) J _ (by omega))
    (fun _ ↦ faceCochain.isZero_low (-1) J _ (by omega))

lemma short_zone (v : SPlace K S) (x : localCat v) (i : ℤ) (hi : i < 1) :
    IsZero ((((backWide A D J).zone v).obj x).X i) :=
  loop_zero_term (Y := A.any D J v.val x) i
    (faceCochain.isZero_low (-1) J _ (by omega))

lemma polished : Polished (back A D J) :=
  Wide.polished (backWide A D J) (by dsimp [backWide]; infer_instance)
    (by intro v; dsimp [backWide]; infer_instance)
    (short_center A D J) (short_zone A D J)
    (fun _ _ h ↦ A.compact_isSES D J h)
    (fun v {_ _ _} _ _ h ↦ (A.any_isSES D J v.val h).map (loops _))

/-- Hence (at d = 2 or d = 3, with 2 ∈ S) gives the comparison stage. -/
lemma focus (h : A.Comparison D J) (d : ℤ) (hd : d ≤ 3) (hle : d ≤ J.card) :
    Focus (eval A D J) d where
  toLow := Wide.compare J D.PW (Broad.ambient S A.ref ℤ) (backWide A D J)
    (wideEval A D J) d hle h.compact_eval
    (fun v x ↦ loop_low J hd hle (h.any_eval v.val x))
  polished := polished A D J

end Real

/-! ### Formal rectangle -/
namespace Formal

def includeAt (N : FRep (GalS K S)) (v : SPlace K S) :=
  (A.toAnyC .f D J N v.val).inv ≫ (A.placesPartsC .f D J N).ι v

def hook (N : FRep (GalS K S)) (v : SPlace K S) :=
  corner (A.locC .f D J N) (includeAt A D J N v)

lemma hook_natural {N N' : FRep (GalS K S)} (f : N ⟶ N') (v : SPlace K S) :
    loopMap ((A.anyFunctorC .f D J v.val).map
        ((FRep.resFunctor (GalS.loc S A.ref v.val)).map f)) ≫ hook A D J N' v =
      hook A D J N v ≫ (A.compactFunctorC .f D J).map f :=
  corner_natural _ (includeAt A D J N v) _ (includeAt A D J N' v)
    _ _ _ (A.loc_naturalityC .f D J f)
    (via (A.toAny_naturalityC .f D J v.val f) (A.ι_placesMapC .f D J f v))

def backWide : Side (Wide.leg S A.ref) (BSD.P3.Formal.PIP C) where
  center := A.compactFunctorC .f D J
  zone v := A.anyFunctorC .f D J v.val ⋙ loops _
  hook v := {
    app := fun x ↦ hook A D J x v
    naturality := fun _ _ f ↦ hook_natural A D J f v }

lemma hook_eval (N : FRep (GalS K S)) (v : SPlace K S) :
    (D.CWC .f).map (corner (N.obj.ambientLocMap A.ref) ((A.ambientParts N).ι v)) ≫
      A.evalC .f D J N =
      loopOver (D.PWC .f) (A.anyEvalC .f D J v.val (N.res (GalS.loc S A.ref v.val))) ≫
        hook A D J N v :=
  corner_over (D.PWC .f) _ ((A.ambientParts N).ι v) _ (includeAt A D J N v)
    _ _ _ (A.meroEval_locC .f D J N)
    (via_eval (A.ι_placesEvalC .f D J N v) (A.laurentEval_toAnyC .f D J N v.val))

def center : (Wide.stageSky S A.ref (D.PWC .f)).center ⟶ (backWide A D J).center where
  app x := A.evalC .f D J x
  naturality _ _ f := (A.eval_naturalityC .f D J f).symm

def zone (v : SPlace K S) :
    (Wide.stageSky S A.ref (D.PWC .f)).zone v ⟶ (backWide A D J).zone v where
  app x := loopOver (D.PWC .f) (A.anyEvalC .f D J v.val x)
  naturality x y f := loopOver_natural (D.PWC .f) _ _
    (A.anyEvalC .f D J v.val x) (A.anyEvalC .f D J v.val y)
    (A.anyEval_naturalityC .f D J v.val f).symm

def wideEval : Route (Wide.stageSky S A.ref (D.PWC .f)) (backWide A D J) where
  center := center A D J
  zone := zone A D J
  hook v := NatTrans.ext (funext fun x ↦ hook_eval A D J x v)

def back := Wide.scopes (backWide A D J)

def eval : Route (art S A.ref (D.PWC .f)) (back A D J) :=
  Wide.shrink (D.PWC .f) (Broad.ambient S A.ref ℤ) (backWide A D J) (wideEval A D J)

lemma short_center (x : FRep (GalS K S)) (i : ℤ) (hi : i < 0) :
    IsZero (((backWide A D J).center.obj x).X i) :=
  compact_low (A.locC .f D J x) (A.placesPartsC .f D J x) i
    (faceCochain.isZero_low (-1) J _ (by omega))
    (fun _ ↦ faceCochain.isZero_low (-1) J _ (by omega))

lemma short_zone (v : SPlace K S) (x : localCat v) (i : ℤ) (hi : i < 1) :
    IsZero ((((backWide A D J).zone v).obj x).X i) :=
  loop_zero_term (Y := A.anyC .f D J v.val x) i
    (faceCochain.isZero_low (-1) J _ (by omega))

lemma polished : Polished (back A D J) :=
  Wide.polished (backWide A D J) (by dsimp [backWide]; infer_instance)
    (by intro v; dsimp [backWide]; infer_instance)
    (short_center A D J) (short_zone A D J)
    (fun _ _ h ↦ A.compact_isSESC .f D J h)
    (fun v {_ _ _} _ _ h ↦ (A.any_isSESC .f D J v.val h).map (loops _))

/-- Hence (at d = 2 or d = 3, with 2 ∈ S) gives the comparison stage. -/
lemma focus (h : A.FComparison D J) (d : ℤ) (hd : d ≤ 3) (hle : d ≤ J.card) :
    Focus (eval A D J) d where
  toLow := Wide.compare J (D.PWC .f) (Broad.ambient S A.ref ℤ) (backWide A D J)
    (wideEval A D J) d hle h.compact_eval
    (fun v x ↦ loop_low J hd hle (h.any_eval v.val x))
  polished := polished A D J

end Formal

end Pages
end BSD.P3.Layers

end OAI.NumberTheory.BirchSwinnertonDyer
