module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BaseChange

/-!
# Label action on a restriction of scalars

For Y over K, write W = Res(Y_L). Each K-automorphism g of L induces an automorphism
`resLabel` of W. On W(K) = Y(L) it is the usual action of g. After splitting, the
formula is the coordinate permutation `(g • x) i = x (i ∘ g)`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Function

namespace BSD.Common.GS

variable {K L S T : Type} [CommRing K] [CommRing L] [Algebra K L]
variable [CommRing S] [CommRing T]
variable (Y : GS K) [HasRes K (Y.bc (algebraMap K L))]

local notation "η" => algebraMap K L
local notation "X" => GS.bc Y (algebraMap K L)
local notation "W" => GS.res K (GS.bc Y (algebraMap K L))

@[instance_reducible]
def resBCoord (f : K →+* S) (i : L →+* S) (h : i.comp η = f) :
    (W).bc f ⟶ Y.bc f :=
  (X).resCoord f i h ≫ (Y.bcEq h).hom

variable {f : K →+* S} {i : L →+* S}

lemma resBCoord_eq (i : L →+* S) :
    Y.resBCoord (i.comp η) i rfl = ((X).resEval K).bc i :=
  (X).resCoord_eq (K := K) i

lemma resBCoord_bc (h : i.comp η = f) (a : S →+* T) :
    (Y.resBCoord f i h).bc a =
      Y.resBCoord (a.comp f) (a.comp i) (by rw [RingHom.comp_assoc, h]) := by
  subst f
  rfl

lemma resBCoord_congr {f' : K →+* S} {i' : L →+* S} {h : i.comp η = f} {h' : i'.comp η = f'}
    (ef : f = f') (ei : i = i') :
    ((W).bcEq ef).hom ≫ Y.resBCoord f' i' h' =
      Y.resBCoord f i h ≫ (Y.bcEq ef).hom := by
  subst ef ei
  rfl

lemma resBCoord_eval_map (h : i.comp η = f) (x : (W).pts K) :
    (Y.resBCoord f i h).onPts S ((W).map (g := f) f rfl x) =
      Y.map i h ((X).resPts K x) := by
  subst f
  exact (resCoord_app_map X (f := i.comp η) (g := .id K) i rfl (.id S) (i.comp η) rfl x).trans
    ((X).map_resPt i (i := .id L) (i' := i) rfl η rfl x).symm

lemma resUnit_resBCoord (h : i.comp η = f) :
    (Y.resUnit L).bc f ≫ Y.resBCoord f i h = 𝟙 (Y.bc f) := by
  subst f
  exact resUnit_resCoord Y i rfl

lemma resMap_resBCoord {Y' : GS K} [HasRes K (Y'.bc η)] (u : Y ⟶ Y') (h : i.comp η = f) :
    (resMap K (u.bc η)).bc f ≫ Y'.resBCoord f i h =
      Y.resBCoord f i h ≫ u.bc f := by
  subst f
  exact resMap_resCoord (u.bc η) i rfl

section Action

lemma label_comp {g : L ≃ₐ[K] L} (h : i.comp η = f) :
    (i.comp g.toAlgHom.toRingHom).comp η = f := by
  exact (congrArg i.comp g.toAlgHom.comp_algebraMap).trans h

@[instance_reducible]
def labelMap (g : L ≃ₐ[K] L) : W ⟶ W :=
  resLift (Y.resBCoord η g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap)

lemma labelMap_eval (g : L ≃ₐ[K] L) :
    (Y.labelMap g).bc η ≫ (X).resEval K =
      Y.resBCoord η g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap :=
  resLift_resEval _

lemma labelMap_coord (g : L ≃ₐ[K] L) (h : i.comp η = f) :
    (Y.labelMap g).bc f ≫ Y.resBCoord f i h =
      Y.resBCoord f (i.comp g.toAlgHom.toRingHom) (label_comp h) := by
  subst f
  rw [resBCoord_eq]
  change ((Y.labelMap g).bc η ≫ (X).resEval K).bc i = _
  rw [labelMap_eval, resBCoord_bc]

variable (L)

@[instance_reducible]
def resLabel : (L ≃ₐ[K] L) →* End W where
  toFun := Y.labelMap
  map_one' := by
    change Y.labelMap (L := L) 1 = 𝟙 W
    apply res_hom_ext
    rw [labelMap_eval]
    exact Y.resBCoord_eq (.id L)
  map_mul' g h := by
    change Y.labelMap (g * h) = Y.labelMap h ≫ Y.labelMap g
    apply res_hom_ext
    change _ = ((Y.labelMap h).bc η ≫ (Y.labelMap g).bc η) ≫ _
    rw [labelMap_eval, Category.assoc, labelMap_eval, labelMap_coord]
    rfl

variable {L}

lemma resLabel_resBCoord (g : L ≃ₐ[K] L) (h : i.comp η = f) :
    (Y.resLabel L g).bc f ≫ Y.resBCoord f i h =
      Y.resBCoord f (i.comp g.toAlgHom.toRingHom) (label_comp h) :=
  Y.labelMap_coord g h

lemma resLabel_resEval (g : L ≃ₐ[K] L) :
    (Y.resLabel L g).bc η ≫ (X).resEval K =
      Y.resBCoord η g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap :=
  Y.labelMap_eval g

lemma resPts_resLabel (g : L ≃ₐ[K] L) (x : (W).pts K) :
    (X).resPts K ((Y.resLabel L g).onPts K x) = g • ((X).resPts K x : Y.pts L) := by
  exact (resPt_resLift (Y.resBCoord η _ g.toAlgHom.comp_algebraMap)
    (i := .id L) η rfl x).trans (Y.resBCoord_eval_map g.toAlgHom.comp_algebraMap x)

lemma resUnit_resLabel (g : L ≃ₐ[K] L) :
    Y.resUnit L ≫ Y.resLabel L g = Y.resUnit L := by
  apply res_hom_ext
  change ((Y.resUnit L).bc η ≫ (Y.resLabel L g).bc η) ≫ _ = _
  rw [Category.assoc, resLabel_resEval, resUnit_resBCoord, resUnit_resEval]

lemma resMap_resLabel {Y' : GS K} [HasRes K (Y'.bc η)] (u : Y ⟶ Y') (g : L ≃ₐ[K] L) :
    resMap K (u.bc η) ≫ Y'.resLabel L g = Y.resLabel L g ≫ resMap K (u.bc η) := by
  apply res_hom_ext
  change ((resMap K (u.bc η)).bc η ≫ (Y'.resLabel L g).bc η) ≫ _ =
    ((Y.resLabel L g).bc η ≫ (resMap K (u.bc η)).bc η) ≫ _
  rw [Category.assoc, resLabel_resEval, Category.assoc, resMap_resEval, ← Category.assoc,
    resLabel_resEval, resMap_resBCoord]

end Action

section Split

variable {ι : Type} [Finite ι] {i : ι → L →+* S}

@[instance_reducible]
def resBSplit (h : RingPushout η f (.pi i) (.pi fun _ => .id S)) :
    (W).bc f ≅ pi (fun _ : ι => Y.bc f) :=
  isoOfBijective (piLift fun k => Y.resBCoord f (i k) (h.pi_comm k)) (fun a =>
    (Function.Bijective.piMap (fun k => (isoPt (Y.bcEq (h.pi_comm k)) a).bijective))
      |>.comp (isoPt ((X).resSplit h) a).bijective)

lemma resBSplit_π (h : RingPushout η f (.pi i) (.pi fun _ => .id S)) (k : ι) :
    (Y.resBSplit h).hom ≫ piπ _ k = Y.resBCoord f (i k) (h.pi_comm k) := rfl

end Split

lemma map_resBCoord {g : K →+* T} {j : L →+* T} (a : S →+* T) (ha : a.comp f = g)
    {h : i.comp η = f} {h' : j.comp η = g} (hj : a.comp i = j) (x : (W).pt f) :
    Y.map a ha ((Y.resBCoord f i h).onPts S x) =
      (Y.resBCoord g j h').onPts T ((W).map a ha x) := by
  subst g j
  rw [← Y.resBCoord_bc h a]
  exact ((Y.resBCoord f i h).naturality (f := .id S) (g := a) a rfl x).symm

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
