module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PiRing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RingPushout.TensorMore

/-!
# Base change for Weil restriction

We also define the individual projections after base change (`GS.resCoord`) and
a recognition criterion useful over rings (`GS.IsResEval`).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

noncomputable section

open CategoryTheory Function

namespace BSD.Common.GS

open Weil

variable {K L : Type} [CommRing K] [CommRing L] [Algebra K L]
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]

local notation "η" => algebraMap K L

section Recognition

variable {X : GS L} {Y : GS K}

/-- An evaluation morphism exhibiting `Y` as the Weil restriction of `X`. -/
structure IsResEval (u : Y.bc η ⟶ X) : Prop where
  bijective_bc {S : Type} [CommRing S] (f : K →+* S) :
    Bijective fun y : Y.pt f => u.app (BC.left L f) (Y.map _ (BC.push L f).comm.symm y)

lemma isResEval_resEval (X : GS L) [HasRes K X] : IsResEval (X.resEval K) :=
  ⟨fun f => X.bijective_resPt (BC.push L f)⟩

namespace IsResEval

variable {u : Y.bc (algebraMap K L) ⟶ X} (h : IsResEval u)

include h

lemma hasRes : HasRes K X := by
  let e {S : Type} [CommRing S] (f : K →+* S) : Y.pt f ≃ X.pt (BC.left L f) :=
    Equiv.ofBijective _ (h.bijective_bc f)
  refine ⟨⟨⟨Y.scheme, fun f => (e f).symm.trans (Y.model.equiv f), ?_⟩⟩⟩
  intro S T _ _ f g i hi x
  obtain ⟨y, rfl⟩ := (e f).surjective x
  simp only [Equiv.trans_apply]
  erw [(e f).symm_apply_apply y, ← Y.model.naturality i hi y]
  congr 1
  apply (e g).injective
  refine ((e g).apply_symm_apply _).trans ?_
  change X.map _ _ (u.app _ _) = u.app _ _
  erw [← u.naturality]
  congr 1
  change Y.map _ _ _ = Y.map _ _ (Y.map i hi y)
  rw [map_map, map_map]
  exact Y.map_congr (BC.map_right L) _

@[instance_reducible]
def iso [HasRes K X] : Y ≅ X.res K := isoOfBijective (resLift u) h.bijective_bc

lemma bijective {f : K →+* S} {i : L →+* T} {j : S →+* T} (hp : RingPushout η f i j) :
    Bijective fun y : Y.pt f => u.app i (Y.map j hp.comm.symm y) := by
  let := h.hasRes
  convert (X.bijective_resPt hp).comp (isoPt h.iso f).bijective using 1
  funext y
  exact (resPt_resLift u j hp.comm y).symm

end IsResEval

end Recognition

variable (X : GS L) [HasRes K X]

section Coordinate

variable {f : K →+* S}

lemma resCoord_w {i : L →+* S} (h : i.comp η = f) (a : S →+* T) :
    (a.comp i).comp η = (RingHom.id T).comp (a.comp f) := by subst f; rfl

/-- The coordinate corresponding to a ring map `i` extending `f`. -/
@[instance_reducible]
def resCoord (f : K →+* S) (i : L →+* S) (h : i.comp η = f) :
    (X.res K).bc f ⟶ X.bc i where
  app a := X.resPt (f := a.comp f) (i := a.comp i) (.id _) (resCoord_w h a)
  naturality {T U} _ _ {a b} k hk x := by
    change X.resPt _ _ ((X.res K).map _ _ _) = X.map _ _ (X.resPt _ _ _)
    rw [resPt_map, map_resPt]
    rfl

lemma resCoord_app_map {g : K →+* T} (i : L →+* S) (h : i.comp η = f) (a : S →+* U)
    (j : T →+* U) (hj : j.comp g = a.comp f) (x : (X.res K).pt g) :
    (X.resCoord f i h).app a ((X.res K).map j hj x) =
      X.resPt (i := a.comp i) j (by rw [RingHom.comp_assoc, h, hj]) x :=
  X.resPt_map _ (resCoord_w h a) j hj x

lemma resCoord_bc (i : L →+* S) (h : i.comp η = f) (a : S →+* T) :
    (X.resCoord f i h).bc a =
      X.resCoord (a.comp f) (a.comp i) (by rw [RingHom.comp_assoc, h]) := rfl

lemma resCoord_id :
    X.resCoord η (.id L) rfl = X.resEval K := by
  ext T _ f x
  change X.resPt (i := f) (f := f.comp η) (.id _) rfl x = _
  rw [resPt_def, map_id]
  rfl

lemma resCoord_eq (i : L →+* S) :
    X.resCoord (i.comp η) i rfl = (X.resEval K).bc i :=
  (congrArg (fun u => NatHom.bc u i) (X.resCoord_id (K := K)))

lemma resCoord_congr {f' : K →+* S} {i i' : L →+* S} {h : i.comp η = f} {h' : i'.comp η = f'}
    (ef : f = f') (ei : i = i') :
    ((X.res K).bcEq ef).hom ≫ X.resCoord f' i' h' =
      X.resCoord f i h ≫ (X.bcEq ei).hom := by
  subst ef ei
  rfl

variable {X}

lemma resMap_resCoord {X' : GS L} [HasRes K X'] (u : X ⟶ X') (i : L →+* S)
    (h : i.comp η = f) :
    (resMap K u).bc f ≫ X'.resCoord f i h = X.resCoord f i h ≫ u.bc i := by
  ext T _ a x
  exact resPt_resMap u _ (resCoord_w h a) x

lemma resLift_resCoord {Y : GS K} (u : Y.bc η ⟶ X) (i : L →+* S) (h : i.comp η = f) :
    (resLift u).bc f ≫ X.resCoord f i h =
      (Y.bcEq h.symm).hom ≫ u.bc i := by
  subst f
  rw [resCoord_eq]
  change ((resLift u).bc η ≫ X.resEval K).bc i = _
  rw [resLift_resEval]
  rfl

lemma resUnit_resCoord (Y : GS K) [HasRes K (Y.bc η)] (i : L →+* S) (h : i.comp η = f) :
    (Y.resUnit L).bc f ≫ (Y.bc η).resCoord f i h = (Y.bcEq h.symm).hom :=
  resLift_resCoord (𝟙 _) i h

end Coordinate

section Square

variable [Algebra S T] (f : K →+* S) (i : L →+* T)
local notation "j" => algebraMap S T

@[instance_reducible]
def resBCMap (h : i.comp η = (j).comp f) [HasRes S (X.bc i)] :
    (X.res K).bc f ⟶ (X.bc i).res S :=
  resLift (Y := (X.res K).bc f) (X.resCoord ((j).comp f) i h)

lemma resBCMap_resEval (h : i.comp η = (j).comp f) [HasRes S (X.bc i)] :
    (X.resBCMap f i h).bc j ≫ (X.bc i).resEval S = X.resCoord ((j).comp f) i h :=
  resLift_resEval _

variable {V : Type} [CommRing V]

lemma resCoord_comp_map (h : i.comp η = (j).comp f)
    {a : S →+* U} (b : T →+* V) (k : U →+* V) (hk : b.comp j = k.comp a)
    (x : ((X.res K).bc f).pt a) :
    (X.resCoord _ i h).app b (((X.res K).bc f).map k hk.symm x) =
      X.resPt (i := b.comp i) (f := a.comp f) k
        (by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, hk]; rfl) x :=
  X.resCoord_app_map i h b k (right_whisker f hk.symm) x

lemma resPt_resBCMap (h : i.comp η = (j).comp f) [HasRes S (X.bc i)]
    {a : S →+* U} {b : T →+* V} (k : U →+* V) (hk : b.comp j = k.comp a)
    (x : ((X.res K).bc f).pt a) :
    (X.bc i).resPt k hk ((X.resBCMap f i h).app a x) =
      X.resPt (i := b.comp i) (f := a.comp f) k
        (by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, hk]; rfl) x := by
  rw [resBCMap, resPt_resLift]
  exact X.resCoord_comp_map f i h b k hk x

variable {f i}

lemma isResEval_resCoord (hp : RingPushout η f i j) :
    IsResEval (Y := (X.res K).bc f) (X.resCoord ((j).comp f) i hp.comm) := by
  constructor
  intro U _ a
  convert! X.bijective_resPt (hp.flip.paste (BC.push T a).flip).flip using 1
  funext x
  exact X.resCoord_comp_map f i hp.comm _ _ (BC.push T a).comm _

lemma hasRes_bc (hp : RingPushout η f i j) : HasRes S (X.bc i) :=
  (X.isResEval_resCoord hp).hasRes

@[instance_reducible]
def resBC (hp : RingPushout η f i j) [HasRes S (X.bc i)] :
    (X.res K).bc f ≅ (X.bc i).res S :=
  (X.isResEval_resCoord hp).iso

lemma resBC_hom (hp : RingPushout η f i j) [HasRes S (X.bc i)] :
    (X.resBC hp).hom = X.resBCMap f i hp.comm := rfl

end Square

end BSD.Common.GS

end

/-!
# Decomposition of Weil restrictions over a product decomposition of rings
-/

noncomputable section

open CategoryTheory Function

namespace BSD.Common

variable {K L S : Type} [CommRing K] [CommRing L] [CommRing S] [Algebra K L]
variable {ι : Type} [Finite ι] {T : ι → Type} [∀ k, CommRing (T k)]
variable {f : K →+* S} {i : ∀ k, L →+* T k} {j : ∀ k, S →+* T k}

local notation "η" => algebraMap K L

omit [Finite ι] in
lemma RingPushout.pi_comm (h : RingPushout η f (.pi i) (.pi j)) (k : ι) :
    (i k).comp η = (j k).comp f :=
  congrArg (Pi.evalRingHom T k).comp h.comm

namespace GS

variable (X : GS L) [HasRes K X]

/-- If `L ⊗ S = ∏ Tᵢ`, evaluation identifies `Res(X)(S)` and `∏ X(Tᵢ)`. -/
lemma bijective_pi_resPt (h : RingPushout η f (.pi i) (.pi j)) :
    Bijective (fun (x : (X.res K).pt f) k => X.resPt (j k) (h.pi_comm k) x) := by
  convert! (X.ptPi i).bijective.comp (X.bijective_resPt h) using 1
  funext x k
  rw [comp_apply, ptPi_apply, map_resPt]
  rfl

@[instance_reducible]
def resPtPi (h : RingPushout η f (.pi i) (.pi j)) :
    (X.res K).pt f ≃+ (∀ k, X.pt (i k)) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun k => X.resPt (j k) (h.pi_comm k))
    (X.bijective_pi_resPt h)

lemma resPtPi_apply (h : RingPushout η f (.pi i) (.pi j)) (x : (X.res K).pt f) (k : ι) :
    X.resPtPi h x k = X.resPt (j k) (h.pi_comm k) x := rfl

section BaseChange

open Weil

lemma resBCMap_app {T U : Type} [CommRing T] [CommRing U] [Algebra S T]
    (i : L →+* T) (h : i.comp η = (algebraMap S T).comp f) [HasRes S (X.bc i)]
    (a : S →+* U) (y : ((X.res K).bc f).pt a) :
    (X.resBCMap f i h).app a y = X.resPt (i := (BC.left T a).comp i) (f := a.comp f)
      (BC.right T a) (by
        rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc, (BC.push T a).comm]; rfl) y :=
  X.resCoord_comp_map f i h _ _ (BC.push T a).comm y

variable [∀ k, Algebra S (T k)] [∀ k, HasRes S (X.bc (i k))]

@[instance_reducible]
def resPiBC (h : RingPushout η f (.pi i) (.pi fun k => algebraMap S (T k))) :
    (X.res K).bc f ≅ pi (fun k => (X.bc (i k)).res S) :=
  isoOfBijective (piLift fun k => X.resBCMap f _ (h.pi_comm k)) (fun a => by
    refine (congrArg Bijective ?_).mpr (X.bijective_pi_resPt (h.pi_bc fun k => BC.push (T k) a))
    funext y k
    exact X.resBCMap_app (i k) (h.pi_comm k) a y)

lemma resPiBC_π (h : RingPushout η f (.pi i) (.pi fun k => algebraMap S (T k))) (k : ι) :
    (X.resPiBC h).hom ≫ piπ _ k = X.resBCMap f _ (h.pi_comm k) := rfl

end BaseChange

section Split

/-- Splitting isomorphism for the Weil restriction after any splitting base change.
The factors correspond to a family of ring maps giving `L ⊗ S = ∏ S`. -/
@[instance_reducible]
def resSplit {i : ι → L →+* S} (h : RingPushout η f (.pi i) (.pi fun _ => .id S)) :
    (X.res K).bc f ≅ pi (fun k => X.bc (i k)) :=
  isoOfBijective (piLift fun k => X.resCoord f _ (h.pi_comm k)) (fun a => by
    exact X.bijective_pi_resPt (h.pi_bc (fun _ => (.flip (.id a)))))

lemma resSplit_π {i : ι → L →+* S} (h : RingPushout η f (.pi i) (.pi fun _ => .id S))
    (k : ι) :
    (X.resSplit h).hom ≫ piπ _ k = X.resCoord f _ (h.pi_comm k) := rfl

/-- Extensionality on split coordinates. -/
lemma resCoord_ext {i : ι → L →+* S} (h : RingPushout η f (.pi i) (.pi fun _ => .id S))
    {Y : GS S} {u v : Y ⟶ (X.res K).bc f}
    (huv : ∀ k, u ≫ X.resCoord f _ (h.pi_comm k) = v ≫ X.resCoord f _ (h.pi_comm k)) : u = v := by
  rw [← cancel_mono (X.resSplit h).hom]
  apply pi_ext
  intro k
  rw [Category.assoc, Category.assoc, resSplit_π]
  exact huv k

end Split

end GS

end BSD.Common

end
end OAI.NumberTheory.BirchSwinnertonDyer
