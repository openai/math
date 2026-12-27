module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalRes
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Completion

/-!
# Semilinear functoriality of Galois points, H¹ and Sha

Strict composition: `(G.bc i).bc k` and `G.bc (k.comp i)` are definally
equal; similarly restriction of CRep.
Use for explicit field homomorphisms rather than algebra instances.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory

variable {K L M : Type} [Field K] [Field L] [Field M]

/-- Lift to algebraic closures, packaged with restriction for strict
composition. -/
structure GalLift (i : K →+* L) where
  hom : AlgebraicClosure K →+* AlgebraicClosure L
  comm : hom.comp (algebraMap _ _) = (algebraMap _ _).comp i
  restrict : GalAbs L →ₜ* GalAbs K
  restrict_apply (σ : GalAbs L) (x) : hom (restrict σ x) = σ (hom x)

namespace GalLift

variable {i : K →+* L} {k : L →+* M}

def id (K : Type) [Field K] : GalLift (.id K) :=
  ⟨.id _, rfl, .id _, fun _ _ => rfl⟩

def comp (j : GalLift k) (h : GalLift i) : GalLift (k.comp i) :=
  ⟨j.hom.comp h.hom, by
    rw [RingHom.comp_assoc, h.comm, ← RingHom.comp_assoc, j.comm, RingHom.comp_assoc],
    h.restrict.comp j.restrict, fun σ x =>
      (congrArg j.hom (h.restrict_apply (j.restrict σ) x)).trans (j.restrict_apply σ _)⟩

lemma hom_injective (j : GalLift i) : Function.Injective j.hom :=
  j.hom.injective

@[ext] lemma ext {j j' : GalLift i} (h : j.hom = j'.hom) : j = j' := by
  have : j.restrict = j'.restrict := by
    refine DFunLike.ext _ _ fun σ => AlgEquiv.ext fun x => j.hom.injective ?_
    rw [j.restrict_apply, h, j'.restrict_apply]
  cases j; cases j'; cases h; cases this; rfl

section
variable [Algebra K L]

def ofAlgHom (a : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    GalLift (algebraMap K L) :=
  ⟨a.toRingHom, a.comp_algebraMap.trans (IsScalarTower.algebraMap_eq K L _),
    GalAbs.restrict a, GalAbs.restrict_apply a⟩

def toAlgHom (j : GalLift (algebraMap K L)) :
    AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
  ⟨j.hom, DFunLike.congr_fun (j.comm.trans (IsScalarTower.algebraMap_eq K L _).symm)⟩

lemma ofAlgHom_toAlgHom (j : GalLift (algebraMap K L)) :
    ofAlgHom j.toAlgHom = j := ext rfl

lemma ofAlgHom_surjective :
    Function.Surjective (ofAlgHom (K := K) (L := L)) :=
  fun j => ⟨_, j.ofAlgHom_toAlgHom⟩

end

def ofHom (h : AlgebraicClosure K →+* AlgebraicClosure L)
    (hh : h.comp (algebraMap _ _) = (algebraMap _ _).comp i) :
    GalLift i :=
  letI := i.toAlgebra
  ofAlgHom (K := K) (L := L)
    ⟨h, DFunLike.congr_fun (hh.trans (IsScalarTower.algebraMap_eq K L _).symm)⟩

lemma ofHom_hom (h : AlgebraicClosure K →+* AlgebraicClosure L)
    (hh : h.comp (algebraMap _ _) = (algebraMap _ _).comp i) :
    (ofHom h hh).hom = h := rfl

def lift (i : K →+* L) : GalLift i :=
  letI := i.toAlgebra
  ofAlgHom (GalAbs.lift K L)

instance : Nonempty (GalLift i) := ⟨lift i⟩

lemma exists_conj (j j' : GalLift i) :
    ∃ g : GalAbs K, ∀ x, j'.hom (g x) = j.hom x :=
  letI := i.toAlgebra
  exists_gal_precomp
    (toAlgHom (K := K) (L := L) j') (toAlgHom (K := K) (L := L) j)

lemma restrict_conj (j j' : GalLift i)
    (g : GalAbs K) (h : ∀ x, j'.hom (g x) = j.hom x) (σ) :
    g * j.restrict σ = j'.restrict σ * g := by
  refine AlgEquiv.ext fun x => j'.hom.injective ?_
  rw [AlgEquiv.mul_apply, h, j.restrict_apply, AlgEquiv.mul_apply, j'.restrict_apply, h]

end GalLift

@[elab_as_elim] lemma GalLift.inductionOn
    {motive : (i : K →+* L) → GalLift i → Prop}
    {i : K →+* L} (j : GalLift i)
    (alg : ∀ [Algebra K L] (a : AlgebraicClosure K →ₐ[K] AlgebraicClosure L),
      motive (algebraMap K L) (ofAlgHom a)) :
    motive i j := by
  let := i.toAlgebra
  obtain ⟨a,ha⟩ := ofAlgHom_surjective (K := K) (L := L) j
  subst j
  exact alg a

namespace Common.GS
open CRep

variable (G : GS K) [G.LocallyFiniteType] {i : K →+* L} {k : L →+* M}

lemma galLift_comm (j : GalLift i) (σ : GalAbs L) (x : G.galPts) :
    G.map j.hom j.comm (G.galPts.ρ (j.restrict σ) x) =
      (G.bc i).galPts.ρ σ (G.map j.hom j.comm x) := by
  cases j using GalLift.inductionOn with
  | alg a => exact mapPts_galRestrict a G σ x

def galLift (j : GalLift i) : G.galPts.res j.restrict ⟶ (G.bc i).galPts :=
  Hom.ofAdd (G.map j.hom j.comm) (G.galLift_comm j)
    continuous_of_discreteTopology

lemma galPtsEquiv_galLift (j : GalLift i) (x : G.galPts) :
    (G.bc i).galPtsEquiv (G.galLift j x) =
      G.map j.hom j.comm (G.galPtsEquiv x) := rfl

lemma galLift_ofAlgHom [Algebra K L]
    (a : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    G.galLift (.ofAlgHom a) = G.galPtsRes a := rfl

lemma galLift_injective (j : GalLift i) :
    Function.Injective (G.galLift j) := by
  cases j using GalLift.inductionOn with
  | alg a => exact G.galPtsRes_injective a

lemma galLift_surjective (j : GalLift i) (hj : Function.Surjective j.hom) :
    Function.Surjective (G.galLift j) := by
  cases j using GalLift.inductionOn with
  | alg a => exact G.galPtsRes_surjective a hj

lemma galLift_galPoint (j : GalLift i) (x : G.pts K) :
    G.galLift j (G.galPoint x) =
      (G.bc i).galPoint (G.map i (g := i) rfl x) := by
  cases j using GalLift.inductionOn with
  | alg a => exact G.galPtsRes_galPoint a x

lemma galLift_id : G.galLift (.id K) = 𝟙 G.galPts :=
  CRep.hom_ext fun x => G.map_id x

lemma galLift_comp (j : GalLift i) (h : GalLift k) :
    G.galLift (h.comp j) =
      (G.galLift j).res h.restrict ≫ (G.bc i).galLift h :=
  CRep.hom_ext fun x =>
    (G.map_map j.hom j.comm h.hom (right_whisker i h.comm) x).symm

lemma galLift_natural (j : GalLift i) {H : GS K} [H.LocallyFiniteType]
    (u : G ⟶ H) :
    u.onGalPts.res j.restrict ≫ H.galLift j =
      G.galLift j ≫ (u.bc i).onGalPts :=
  CRep.hom_ext fun x => (u.naturality j.hom j.comm x).symm

lemma galLift_conj (j j' : GalLift i)
    (g : GalAbs K) (h : ∀ x, j'.hom (g x) = j.hom x)
    (x : G.galPts) :
    G.galLift j' (G.galPts.ρ g x) = G.galLift j x := by
  cases j using GalLift.inductionOn with
  | alg a =>
    obtain ⟨b,rfl⟩ := GalLift.ofAlgHom_surjective j'
    exact G.galPtsRes_conjugate a b g h x

lemma mapH1_galLift_indep (j j' : GalLift i) :
    mapH1 j.restrict (G.galLift j) = mapH1 j'.restrict (G.galLift j') := by
  obtain ⟨g,h⟩ := j.exists_conj j'
  exact mapH1_conjugate _ _ g (j.restrict_conj j' g h)
    _ _ (G.galLift_conj j j' g h)

def galBcH1 (i : K →+* L) :
    G.galPts.H1 →+ (G.bc i).galPts.H1 :=
  (mapH1 _ (G.galLift (.lift i))).toAddMonoidHom

lemma galBcH1_apply (j : GalLift i) (x : G.galPts.H1) :
    G.galBcH1 i x = mapH1 j.restrict (G.galLift j) x :=
  DFunLike.congr_fun (G.mapH1_galLift_indep (.lift i) j) x

lemma galBcH1_algebraMap [Algebra K L]
    (a : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) :
    G.galBcH1 (algebraMap K L) = G.galResH1 a :=
  DFunLike.ext _ _ (G.galBcH1_apply (.ofAlgHom a))

lemma galBcH1_id : G.galBcH1 (.id K) = .id _ := by
  apply DFunLike.ext
  intro x
  rw [G.galBcH1_apply (.id K), galLift_id]
  exact congr($(Hom.H1_id (M := G.galPts)) x)

lemma galBcH1_comp (i : K →+* L) (k : L →+* M) (x : G.galPts.H1) :
    G.galBcH1 (k.comp i) x = (G.bc i).galBcH1 k (G.galBcH1 i x) := by
  let j := GalLift.lift i
  let h := GalLift.lift k
  rw [G.galBcH1_apply (h.comp j), (G.bc i).galBcH1_apply h,
    G.galBcH1_apply j, galLift_comp]
  exact congr($(mapH1_comp _ (G.galLift j) _ ((G.bc i).galLift h)) x)

lemma galBcH1_natural (i : K →+* L) {H : GS K} [H.LocallyFiniteType]
    (u : G ⟶ H) (x : G.galPts.H1) :
    H.galBcH1 i (u.onGalPts.H1 x) = (u.bc i).onGalPts.H1 (G.galBcH1 i x) :=
  DFunLike.congr_fun (mapH1_square _ _ _ _ _ (G.galLift_natural (.lift i) u)) x

lemma galBcH1_eq_zero_of_factor (i : K →+* L) (i' : K →+* M)
    (k : L →+* M) (h : k.comp i = i') {x : G.galPts.H1}
    (hx : G.galBcH1 i x = 0) : G.galBcH1 i' x = 0 := by
  subst i'
  rw [galBcH1_comp, hx, map_zero]

lemma galBcH1_eq_zero_iff [Algebra K L] [Algebra K M]
    (e : L ≃ₐ[K] M) (x : G.galPts.H1) :
    G.galBcH1 (algebraMap K L) x = 0 ↔ G.galBcH1 (algebraMap K M) x = 0 :=
  ⟨G.galBcH1_eq_zero_of_factor _ _ e.toAlgHom.toRingHom e.toAlgHom.comp_algebraMap,
   G.galBcH1_eq_zero_of_factor _ _ e.symm.toAlgHom.toRingHom e.symm.toAlgHom.comp_algebraMap⟩

variable [NumberField K] [Places K] [NumberField L] [Places L]

lemma mem_sha_iff_galBcH1 (x : G.galPts.H1) :
    x ∈ G.sha ↔ ∀ v : Place K, G.galBcH1 (algebraMap K v.Completion) x = 0 := by
  rw [mem_sha_iff]
  refine forall_congr' fun v => ?_
  rw [G.galBcH1_algebraMap v.prolong]

lemma galBcH1_mem_sha (i : K →+* L) {x : G.galPts.H1}
    (hx : x ∈ G.sha) : G.galBcH1 i x ∈ (G.bc i).sha := by
  rw [mem_sha_iff_galBcH1] at hx ⊢
  intro w
  rw [← galBcH1_comp]
  let := i.toAlgebra
  exact G.galBcH1_eq_zero_of_factor _ _
    (w.completionMap (K := K) rfl) (RingHom.ext (w.completionMap_algebraMap _))
    (hx (w.below K))

def shaBc (i : K →+* L) : G.Sha →+ (G.bc i).Sha where
  toFun x := ⟨G.galBcH1 i x.val, G.galBcH1_mem_sha i x.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_zero' := Subtype.ext (map_zero _)

lemma val_shaBc (i : K →+* L) (x : G.Sha) :
    (G.shaBc i x).val = G.galBcH1 i x.val := rfl

lemma shaBc_id : G.shaBc (.id K) = .id _ :=
  DFunLike.ext _ _ fun x => Subtype.ext (DFunLike.congr_fun G.galBcH1_id x.val)

lemma shaBc_comp [NumberField M] [Places M]
    (i : K →+* L) (k : L →+* M) (x : G.Sha) :
    G.shaBc (k.comp i) x = (G.bc i).shaBc k (G.shaBc i x) :=
  Subtype.ext (G.galBcH1_comp i k x.val)

lemma shaBc_natural (i : K →+* L) {H : GS K} [H.LocallyFiniteType]
    (u : G ⟶ H) (x : G.Sha) :
    H.shaBc i (u.onSha x) = (u.bc i).onSha (G.shaBc i x) :=
  Subtype.ext (G.galBcH1_natural i u x.val)

end Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
