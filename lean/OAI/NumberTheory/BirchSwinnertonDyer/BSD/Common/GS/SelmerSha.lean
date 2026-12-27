module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GalPts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1

/-!
# Tate–Shafarevich group

We define this group as the kernel on H¹ of localization at all places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open CategoryTheory

namespace GS

variable {K : Type} [Field K]
  (G : GS K) {H J : GS K} [G.LocallyFiniteType] [H.LocallyFiniteType] [J.LocallyFiniteType]

section Restrict

variable {L : Type} [Field L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)

/-- Restriction on H¹. -/
def galResH1 : G.galPts.H1 →+ (G.bc (algebraMap K L)).galPts.H1 :=
  (CRep.mapH1 (GalAbs.restrict i) (G.galPtsRes i)).toAddMonoidHom

lemma galResH1_mk (z : G.galPts.Z1) :
    G.galResH1 i (CRep.H1.mk z) =
      CRep.H1.mk (CRep.mapZ1 (GalAbs.restrict i) (G.galPtsRes i) z) := rfl

lemma galResH1_natural (u : G ⟶ H) (c : G.galPts.H1) :
    H.galResH1 i (u.onGalPts.H1 c) =
      (u.bc (algebraMap K L)).onGalPts.H1 (G.galResH1 i c) :=
  DFunLike.congr_fun (CRep.mapH1_square _ _ _ _ _ (G.galPtsRes_natural i u)) c

end Restrict

variable [NumberField K] [Places K]

/-- Localization on H¹. -/
abbrev galLocH1 (v : Place K) :
    G.galPts.H1 →+ (G.bc (algebraMap K v.Completion)).galPts.H1 :=
  G.galResH1 v.prolong

/-- Subgroup of H¹ consisting of locally trivial classes. -/
def sha : AddSubgroup G.galPts.H1 :=
  (AddMonoidHom.pi G.galLocH1).ker

/-- Tate–Shafarevich group. -/
abbrev Sha : Type := G.sha

lemma mem_sha_iff (c : G.galPts.H1) :
    c ∈ G.sha ↔ ∀ v, G.galLocH1 v c = 0 :=
  AddMonoidHom.mem_ker.trans funext_iff

@[simp]
lemma galLocH1_sha (v : Place K) (c : G.Sha) : G.galLocH1 v c.val = 0 :=
  (G.mem_sha_iff _).mp c.property v

variable {G}

lemma NatHom.maps_sha (u : G ⟶ H) {c : G.galPts.H1} (hc : c ∈ G.sha) :
    u.onGalPts.H1 c ∈ H.sha := by
  refine (H.mem_sha_iff _).mpr fun v => ?_
  exact (G.galResH1_natural v.prolong u c).trans (by
    rw [show G.galResH1 v.prolong c = 0 from (G.mem_sha_iff _).mp hc v, map_zero])

/-- Functoriality of Sha in the group scheme. -/
def NatHom.onSha (u : G ⟶ H) : G.Sha →+ H.Sha where
  toFun c := ⟨u.onGalPts.H1 c.val, u.maps_sha c.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[simp] lemma NatHom.val_onSha (u : G ⟶ H) (c : G.Sha) :
    (u.onSha c).val = u.onGalPts.H1 c.val := rfl

@[simp] lemma onSha_id : (𝟙 G : G ⟶ G).onSha = .id _ := by
  ext c
  simp

lemma onSha_comp (u : G ⟶ H) (v : H ⟶ J) :
    (u ≫ v).onSha = v.onSha.comp u.onSha := by
  ext c
  simp [onGalPts_comp, CRep.Hom.H1_comp]

@[simp] lemma onSha_zero : (0 : G ⟶ H).onSha = 0 := by
  ext c
  simp

lemma onSha_add (u v : G ⟶ H) : (u + v).onSha = u.onSha + v.onSha := by
  ext c
  simp [onGalPts_add, CRep.Hom.H1_add]

/-- Isomorphism on Sha. -/
def shaCongr (e : G ≅ H) : G.Sha ≃+ H.Sha where
  __ := e.hom.onSha
  invFun := e.inv.onSha
  left_inv c := show (e.inv.onSha.comp e.hom.onSha) c = _ from by rw [← onSha_comp]; simp
  right_inv c := show (e.hom.onSha.comp e.inv.onSha) c = _ from by rw [← onSha_comp]; simp

lemma shaCongr_apply (e : G ≅ H) (c : G.Sha) : shaCongr e c = e.hom.onSha c := rfl

lemma shaCongr_symm (e : G ≅ H) : (shaCongr e).symm = shaCongr e.symm := rfl

end GS

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
