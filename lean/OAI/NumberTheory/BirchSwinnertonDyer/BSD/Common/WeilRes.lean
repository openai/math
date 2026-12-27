module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Tensor

/-!
# Weil restriction of schemes and groups

`X.res K` denotes the Weil restriction of X along K → L, as a scheme or group scheme.
Representability of this functor on K-algebras is the class `HasRes K X`.

The key formula on points: `resPt`, defined by applying the counit `resEval` after
extending a point across a K-algebra map, is bijective for any pushout square of rings.
In particular, on rational points we have the equivalence `resPts`.

The adjunction is `resAdj`; its forward direction, transposition of a morphism into X,
is `resLift`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common

open Weil

variable (K : Type) [CommRing K] {L : Type} [CommRing L] [Algebra K L]
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]

local notation "η" => algebraMap K L

namespace Sch

class HasRes (X : Sch L) : Prop where
  rep : Nonempty (SchemeModel (R := K) (fun f => X.pt (BC.left L f))
    (fun i h => X.map (BC.map L i h) (BC.map_left L)))

variable (X : Sch L) [hX : HasRes K X]

@[instance_reducible]
def res : Sch K where
  pt f := X.pt (BC.left L f)
  map i h := X.map (BC.map L i h) (BC.map_left L)
  representable := hX.rep

/-- Counit of Weil restriction. -/
@[instance_reducible]
def resEval : (X.res K).bc η ⟶ X where
  app i := X.map ((BC.push L (i.comp η)).desc i (.id _) rfl) (BC.push ..).desc_left
  naturality {S T} _ _ {i j} k h x := by
    change X.map _ _ (X.map _ _ x) = X.map _ _ (X.map _ _ x)
    rw [map_map, map_map]
    refine X.map_congr ((BC.push _ _).ext ?_ ?_) _
    · simp [RingHom.comp_assoc, h]
    · rw [RingHom.comp_assoc, BC.map_right, ← RingHom.comp_assoc, RingPushout.desc_right,
        RingHom.comp_assoc, RingPushout.desc_right]
      rfl

variable {K} {f : K →+* S} {i : L →+* T}

@[instance_reducible]
def resPt (j : S →+* T) (h : i.comp η = j.comp f) (x : (X.res K).pt f) : X.pt i :=
  (X.resEval K).app i ((X.res K).map j h.symm x)

lemma resPt_eq_map (j : S →+* T) (h : i.comp η = j.comp f) (x : (X.res K).pt f) :
    X.resPt j h x = X.map ((BC.push L f).desc i j h) (BC.push ..).desc_left x := by
  change X.map _ _ (X.map _ _ x) = _
  refine X.map_map_eq ((BC.push L f).ext ?_ ?_) _
  · simp [RingHom.comp_assoc]
  · rw [RingHom.comp_assoc, BC.map_right, ← RingHom.comp_assoc, RingPushout.desc_right,
      RingPushout.desc_right]; rfl

lemma bijective_resPt {j : S →+* T} (h : RingPushout η f i j) :
    Bijective (X.resPt j h.comm) := by
  let hp := BC.push L f
  let r : X.pt i → (X.res K).pt f :=
    X.map (h.desc _ _ hp.comm) h.desc_left
  have hr : LeftInverse r (X.resPt j h.comm) := by
    intro x
    rw [resPt_eq_map]
    refine Eq.trans ?_ (X.map_id (f := BC.left L f) x)
    refine X.map_map_eq (hp.ext ?_ ?_) _ <;> simp [RingHom.comp_assoc]
  refine ⟨hr.injective, fun x => ⟨r x, ?_⟩⟩
  rw [resPt_eq_map]
  refine Eq.trans ?_ (X.map_id x)
  refine X.map_map_eq (h.ext ?_ ?_) _ <;> simp [RingHom.comp_assoc]

@[instance_reducible]
def resPts (K : Type) [CommRing K] [Algebra K L] (X : Sch L) [HasRes K X] :
    (X.res K).pts K ≃ X.pts L :=
  Equiv.ofBijective _ (X.bijective_resPt (.id (algebraMap K L)))

variable {X} {Y : Sch K}

@[instance_reducible]
def resLift (u : Y.bc η ⟶ X) : Y ⟶ X.res K where
  app f y := u.app _ (Y.map (BC.right L f) (BC.push L f).comm.symm y)
  naturality {S T} _ _ {f g} i h y := by
    change _ = X.map (BC.map L i h) _ _
    rw [← u.naturality]
    congr 1
    change _ = Y.map _ _ _
    rw [map_map, map_map]
    exact Y.map_congr (BC.map_right L).symm _

lemma resPt_resLift (u : Y.bc η ⟶ X) (j : S →+* T) (h : i.comp η = j.comp f) (y : Y.pt f) :
    X.resPt j h ((resLift u).app f y) = u.app i (Y.map j h.symm y) := by
  rw [resPt_eq_map]
  change X.map _ _ (u.app _ _) = _
  rw [← u.naturality]
  congr 1
  exact Y.map_map_eq (RingPushout.desc_right _) _

@[instance_reducible]
def resAdj (Y : Sch K) (X : Sch L) [HasRes K X] :
    (Y.bc η ⟶ X) ≃ (Y ⟶ X.res K) where
  toFun := resLift
  invFun v := v.bc η ≫ X.resEval K
  left_inv u := by
    ext T _ i y
    have h := resPt_resLift u (f := i.comp η) (i := i) (.id _) rfl y
    rw [resPt, map_id, map_id] at h
    exact h
  right_inv v := by
    ext S _ f y
    apply (X.bijective_resPt (BC.push L f)).injective
    rw [resPt_resLift]
    exact congrArg ((X.resEval K).app _) (v.naturality _ _ _)

end Sch

namespace GS

abbrev HasRes (X : GS L) : Prop := Sch.HasRes K X.space

variable (X : GS L) [hX : HasRes K X]

@[instance_reducible]
def res : GS K where
  pt f := X.pt (BC.left L f)
  group _ := X.group _
  map i h := X.map (BC.map L i h) (BC.map_left L)
  representable := hX.rep

@[instance_reducible]
def resEval : (X.res K).bc η ⟶ X where
  app i := X.map ((BC.push L (i.comp η)).desc i (.id _) rfl) (BC.push ..).desc_left
  naturality _ h x := (X.space.resEval K).naturality _ h x

variable {K} {f : K →+* S} {i : L →+* T}

@[instance_reducible]
def resPt (j : S →+* T) (h : i.comp η = j.comp f) : (X.res K).pt f →+ X.pt i :=
  ((X.resEval K).app i).comp ((X.res K).map j h.symm)

lemma resPt_def (j : S →+* T) (h : i.comp η = j.comp f) (x : (X.res K).pt f) :
    X.resPt j h x = (X.resEval K).app i ((X.res K).map j h.symm x) := rfl

lemma resPt_eq_map (j : S →+* T) (h : i.comp η = j.comp f) (x : (X.res K).pt f) :
    X.resPt j h x = X.map ((BC.push L f).desc i j h) (BC.push ..).desc_left x :=
  X.space.resPt_eq_map j h x

lemma bijective_resPt {j : S →+* T} (h : RingPushout η f i j) :
    Bijective (X.resPt j h.comm) :=
  X.space.bijective_resPt h

lemma resPt_map {f' : K →+* U} (j : S →+* T) (h : i.comp η = j.comp f)
    (k : U →+* S) (hk : k.comp f' = f) (x : (X.res K).pt f') :
    X.resPt j h ((X.res K).map k hk x) =
      X.resPt (i := i) (j.comp k) (by rw [RingHom.comp_assoc, hk, h]) x := by
  rw [resPt_def, map_map]
  rfl

lemma map_resPt {i' : L →+* U} (k : T →+* U) (hk : k.comp i = i')
    (j : S →+* T) (h : i.comp η = j.comp f) (x : (X.res K).pt f) :
    X.map k hk (X.resPt j h x) =
      X.resPt (i := i') (k.comp j) (by rw [← hk, RingHom.comp_assoc, h]; rfl) x := by
  rw [resPt_def, ← (X.resEval K).naturality]
  exact congrArg ((X.resEval K).app _) ((X.res K).map_map _ _ _ (right_whisker η hk) x)

lemma resPt_congr {j j' : S →+* T} {h : i.comp η = j.comp f} {h' : i.comp η = j'.comp f}
    (e : j = j') (x : (X.res K).pt f) :
    X.resPt j h x = X.resPt j' h' x := by subst e; rfl

variable (K)

@[instance_reducible]
def resPts : (X.res K).pts K ≃+ X.pts L :=
  AddEquiv.ofBijective _ (X.bijective_resPt (.id η))

lemma resPts_def (x : (X.res K).pts K) :
    X.resPts K x = (X.resEval K).onPts L ((X.res K).extend K L x) := rfl

variable {K X} {Y : GS K}

@[instance_reducible]
def resLift (u : Y.bc η ⟶ X) : Y ⟶ X.res K where
  app f := (u.app _).comp (Y.map (BC.right L f) (BC.push L f).comm.symm)
  naturality _ h y := (Sch.resLift (Y := Y.space) u.space).naturality _ h y

lemma resPt_resLift (u : Y.bc η ⟶ X) (j : S →+* T) (h : i.comp η = j.comp f) (y : Y.pt f) :
    X.resPt j h ((resLift u).app f y) = u.app i (Y.map j h.symm y) :=
  Sch.resPt_resLift (Y := Y.space) u.space j h y

@[instance_reducible]
def resAdj (Y : GS K) (X : GS L) [HasRes K X] :
    (Y.bc η ⟶ X) ≃+ (Y ⟶ X.res K) where
  toFun := resLift
  invFun v := v.bc η ≫ X.resEval K
  left_inv u := (forgetSpace L).map_injective ((Sch.resAdj Y.space X.space).left_inv u.space)
  right_inv v := (forgetSpace K).map_injective ((Sch.resAdj Y.space X.space).right_inv v.space)
  map_add' _ _ := rfl

@[simp] lemma resLift_resEval (u : Y.bc η ⟶ X) :
    (resLift u).bc η ≫ X.resEval K = u :=
  (resAdj Y X).symm_apply_apply u

lemma res_hom_ext {u v : Y ⟶ X.res K}
    (h : u.bc η ≫ X.resEval K = v.bc η ≫ X.resEval K) : u = v :=
  (resAdj Y X).symm.injective h

variable (K) {X' X'' : GS L} [HasRes K X'] [HasRes K X'']

@[instance_reducible]
def resMap : (X ⟶ X') →+ (X.res K ⟶ X'.res K) where
  toFun u := {
    app := fun f => u.app (BC.left L f)
    naturality := fun _ _ _ => u.naturality _ _ _ }
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma resMap_id : resMap K (𝟙 X) = 𝟙 (X.res K) := rfl

lemma resMap_comp (u : X ⟶ X') (v : X' ⟶ X'') :
    resMap K (u ≫ v) = resMap K u ≫ resMap K v := rfl

@[instance_reducible]
def resMapIso (e : X ≅ X') : X.res K ≅ X'.res K where
  hom := resMap K e.hom
  inv := resMap K e.inv
  hom_inv_id := by rw [← resMap_comp, e.hom_inv_id, resMap_id]
  inv_hom_id := by rw [← resMap_comp, e.inv_hom_id, resMap_id]

lemma resMap_resEval (u : X ⟶ X') :
    (resMap K u).bc η ≫ X'.resEval K = X.resEval K ≫ u := by
  ext S _ i x
  exact (u.naturality _ _ _).symm

variable {K}

lemma resPt_resMap (u : X ⟶ X') (j : S →+* T) (h : i.comp η = j.comp f)
    (x : (X.res K).pt f) :
    X'.resPt j h ((resMap K u).app f x) = u.app i (X.resPt j h x) := by
  rw [resPt_eq_map, resPt_eq_map, u.naturality]
  rfl

lemma resPts_resMap (u : X ⟶ X') (x : (X.res K).pts K) :
    X'.resPts K ((resMap K u).onPts K x) = u.onPts L (X.resPts K x) :=
  resPt_resMap u η rfl x

/-- Unit of Weil restriction. -/
@[instance_reducible]
def resUnit (L : Type) [CommRing L] [Algebra K L] (Y : GS K)
    [HasRes K (Y.bc (algebraMap K L))] :
    Y ⟶ (Y.bc (algebraMap K L)).res K :=
  resLift (𝟙 _)

variable [HasRes K (Y.bc (algebraMap K L))]

@[simp] lemma resUnit_resEval :
    (Y.resUnit L).bc η ≫ (Y.bc η).resEval K = 𝟙 (Y.bc η) :=
  resLift_resEval _

lemma resPt_resUnit (j : S →+* T) (h : i.comp η = j.comp f) (y : Y.pt f) :
    (Y.bc η).resPt j h ((Y.resUnit L).app f y) = Y.map j h.symm y :=
  resPt_resLift (𝟙 _) j h y

lemma resPts_resUnit (y : Y.pts K) :
    (Y.bc η).resPts K ((Y.resUnit L).onPts K y) = Y.extend K L y :=
  resPt_resUnit (i := .id L) η rfl y

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
