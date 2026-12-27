module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact

/-!
# Disc excision square of cochain complexes

Maps (including right-homogeneous) and strict commutativity. Homotopy
cartesianness for the rational field and adjoining one prime is treated
separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
open CategoryTheory

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S T : Finset Nat.Primes}
    {R : Type} [CommRing R]

section Inflation

/-- Inflation from the disc, for coefficients over the disc itself. -/
abbrev discInflate (X : CRep R (Multiplicative ZHat)) (v : FPlace K) :
    X.cochains ⟶ (X.res (localDegreeMap v.Completion)).cochains :=
  X.rest _

/-- Ambient inflation from the disc. -/
abbrev ambientDiscMap (X : CRep R (Multiplicative ZHat)) (r : Ref K) (v : FPlace K)
    {Y : CRep R (GalAbs v.Completion)}
    (f : X.res (localDegreeMap v.Completion) ⟶ Y) :
    X.ambient (discEmb r v) ⟶ Y.ambient (r.loc (.finite v)) :=
  ambientMap _ f ⟨GalRam.proj K _, (GalRam.proj K _).continuous⟩
    (by intro x h; rw [discEmb_degree]; exact (GalRam.proj K _).map_mul x (r.loc (.finite v) h))

abbrev ambientDiscInflate (X : CRep R (Multiplicative ZHat)) (r : Ref K) (v : FPlace K) :
    X.ambient (discEmb r v) ⟶
      (X.res (localDegreeMap v.Completion)).ambient (r.loc (.finite v)) :=
  X.ambientDiscMap r v (𝟙 _)

lemma ambientDiscMap_ambientRes (X : CRep R (Multiplicative ZHat))
    (r : Ref K) (v : FPlace K) {Y : CRep R (GalAbs v.Completion)}
    (f : X.res (localDegreeMap v.Completion) ⟶ Y) :
    X.ambientDiscMap r v f ≫ Y.ambientRes _ =
      X.ambientRes _ ≫ map (localDegreeMap v.Completion) f :=
  ambientMap_ambientRes _ _ _ _ (fun x => (discEmb_degree r v x).symm)

end Inflation

variable (M : CRep R (GalS K S)) (r : Ref K) (v : FPlace K)

/-- Global enlargement. -/
abbrev enlargeMap (h : S ⊆ T) :
    M.cochains ⟶ (M.enlargeS h).cochains :=
  M.rest (GalS.transition K h)

abbrev ambientEnlargeMap (h : S ⊆ T) :
    M.homogeneous ⟶ (M.enlargeS h).homogeneous :=
  homogeneousMap (GalS.transition K h) (𝟙 _)

/-- Disc localization. -/
abbrev unramAt :
    M.cochains ⟶ (M.unram r v).cochains :=
  M.rest _

/-- Disc-to-local inflation. -/
abbrev unramInflate (hv : v.p ∉ S) :
    (M.unram r v).cochains ⟶ (M.loc r (.finite v)).cochains :=
  map _ (M.unramHom r v hv)

abbrev ambientUnramAt (hv : v.p ∉ S) :
    M.homogeneous ⟶ (M.unram r v).ambient (discEmb r v) :=
  let t := GalRam.transition K (subset_discSet (s := ↑S) hv)
  ambientMap (GalRam.unramLoc S r v) (𝟙 _) ⟨t,t.continuous⟩
    (fun x h => t.map_mul x (discEmb r v h))

abbrev ambientUnramInflate (hv : v.p ∉ S) :
    (M.unram r v).ambient (discEmb r v) ⟶
      (M.loc r (.finite v)).ambient (r.loc (.finite v)) :=
  (M.unram r v).ambientDiscMap r v (M.unramHom r v hv)

lemma enlargeMap_locAt (h : S ⊆ T) (w : Place K) :
    M.enlargeMap h ≫ (M.enlargeS h).locAt r w = M.locAt r w := by
  apply Nonneg.hom_ext cochains_isZero_neg
  intro; rfl

lemma unramAt_inflate (hv : v.p ∉ S) :
    M.unramAt r v ≫ M.unramInflate r v hv = M.locAt r (.finite v) := by
  apply Nonneg.hom_ext cochains_isZero_neg
  intro n; ext f x
  exact congrArg (f : M.Cochain n)
    (funext (fun i => GalRam.unramLoc_degree (s := ↑S) r v hv (x i)))

lemma ambientEnlargeMap_locAt (h : S ⊆ T) (w : Place K) :
    M.ambientEnlargeMap h ≫ (M.enlargeS h).ambientLocAt r w = M.ambientLocAt r w := by
  apply Nonneg.hom_ext ambient_isZero_neg
  intro; rfl

lemma ambientUnramAt_inflate (hv : v.p ∉ S) :
    M.ambientUnramAt r v hv ≫ M.ambientUnramInflate r v hv =
      M.ambientLocAt r (.finite v) := by
  apply Nonneg.hom_ext ambient_isZero_neg
  intro; rfl

lemma discSquare (hv : v.p ∉ S) (h : S ⊆ T) :
    M.enlargeMap h ≫ (M.enlargeS h).locAt r (.finite v) =
      M.unramAt r v ≫ M.unramInflate r v hv :=
  (M.enlargeMap_locAt ..).trans (M.unramAt_inflate ..).symm

lemma ambientDiscSquare (hv : v.p ∉ S) (h : S ⊆ T) :
    M.ambientEnlargeMap h ≫ (M.enlargeS h).ambientLocAt r (.finite v) =
      M.ambientUnramAt r v hv ≫ M.ambientUnramInflate r v hv :=
  (M.ambientEnlargeMap_locAt ..).trans (M.ambientUnramAt_inflate ..).symm

lemma ambientRes_enlargeMap (h : S ⊆ T) :
    M.ambientRes _ ≫ M.enlargeMap h =
      M.ambientEnlargeMap h ≫ (M.enlargeS h).ambientRes _ :=
  (ambientMap_ambientRes _ _ _ _ (fun _ => rfl)).symm

lemma ambientRes_unramAt (hv : v.p ∉ S) :
    M.ambientRes _ ≫ M.unramAt r v =
      M.ambientUnramAt r v hv ≫ (M.unram r v).ambientRes _ :=
  (ambientMap_ambientRes _ _ _ _ (fun _ => rfl)).symm

lemma ambientRes_unramInflate (hv : v.p ∉ S) :
    (M.unram r v).ambientRes _ ≫ M.unramInflate r v hv =
      M.ambientUnramInflate r v hv ≫ (M.loc r (.finite v)).ambientRes _ :=
  (ambientDiscMap_ambientRes ..).symm

section Naturality

variable {M} {N : CRep R (GalS K S)}

lemma enlargeMap_naturality (h : S ⊆ T) (f : M ⟶ N) :
    f.cochains ≫ N.enlargeMap h = M.enlargeMap h ≫ (f.enlargeS h).cochains :=
  (rest_naturality ..).symm

lemma unramAt_naturality (f : M ⟶ N) :
    f.cochains ≫ N.unramAt r v = M.unramAt r v ≫ (f.unram r v).cochains :=
  (rest_naturality ..).symm

lemma unramInflate_naturality (hv : v.p ∉ S) (f : M ⟶ N) :
    (f.unram r v).cochains ≫ N.unramInflate r v hv =
      M.unramInflate r v hv ≫ (f.loc r (.finite v)).cochains := by
  apply Nonneg.hom_ext cochains_isZero_neg; intro; rfl

lemma ambientEnlargeMap_naturality (h : S ⊆ T) (f : M ⟶ N) :
    f.homogeneous ≫ N.ambientEnlargeMap h =
      M.ambientEnlargeMap h ≫ (f.enlargeS h).homogeneous := by
  apply Nonneg.hom_ext ambient_isZero_neg; intro; rfl

lemma ambientUnramAt_naturality (hv : v.p ∉ S) (f : M ⟶ N) :
    f.homogeneous ≫ N.ambientUnramAt r v hv =
      M.ambientUnramAt r v hv ≫ (f.unram r v).ambient _ := by
  apply Nonneg.hom_ext ambient_isZero_neg; intro; rfl

lemma ambientUnramInflate_naturality (hv : v.p ∉ S) (f : M ⟶ N) :
    (f.unram r v).ambient _ ≫ N.ambientUnramInflate r v hv =
      M.ambientUnramInflate r v hv ≫ (f.loc r (.finite v)).ambient _ := by
  apply Nonneg.hom_ext ambient_isZero_neg; intro; rfl

end Naturality

/-- Section on cochains back to the disc. -/
abbrev unramRetract :
    (M.loc r (.finite v)).cochains ⟶ (M.unram r v).cochains :=
  (M.loc r (.finite v)).rest (localFrobSection v.Completion)

lemma unramInflate_retract (hv : v.p ∉ S) :
    M.unramInflate r v hv ≫ M.unramRetract r v = 𝟙 _ := by
  apply Nonneg.hom_ext cochains_isZero_neg
  intro n
  ext f x
  exact congrArg (f : (M.unram r v).Cochain n)
    (funext (fun i => degree_frobSection v.Completion (x i)))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep
