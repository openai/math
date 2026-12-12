module

public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Project
public import OAI.AlgebraicGeometry.ZilberPink.Transfer.Correspondence

/-!
# Cutting out bridge coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink
open AG Set

open OAI.NumberTheory.Transcendence.Groups (FI)
open OAI.NumberTheory.Transcendence.Analytic _root_.AlgebraicGeometry.PSpace

variable {S : Type} [Var S] {special : Set S → Prop}
variable {n : ℕ}

namespace Bridge
variable (b : Bridge special) (j : S → CP (Fin n)) (i : Fin n)

/-- Upstairs patch of product. -/
abbrev Up := (j ⁻¹' patch i) × b.T.Pow 1

variable {j i}

def src (u : b.Up j i) : S × b.T.Pow 1 := (u.1, u.2)
def tgt (u : b.Up j i) : b.T.Room n := b.T.pair u.2 (patchMap j i u.1)

lemma tgt_snd (u : b.Up j i) : normVec i (j u.1) = b.T.snd (b.tgt u) := rfl

lemma proj_tgt (u : b.Up j i) : b.T.toCP i (b.tgt u) = j u.1 :=
  Tile.ofVec_eq u.1.property (b.tgt_snd u)

variable (j i)

def Qaff : Set (b.T.Room n) := b.tgt '' ((b.src (j := j) (i := i)) ⁻¹' b.Q)

variable {j} (hj : Imm j)

section
variable [Fact (ZLC (j ⁻¹' patch i))]

lemma imm_src : Imm (b.src (j := j) (i := i)) :=
  imm_val.prodMap Imm.id

lemma imm_tgt (hj : Imm j) : Imm (b.tgt (j := j) (i := i)) :=
  Imm.of_comp (g := fun x => (b.T.snd x, b.T.fst x)) (by fun_prop)
    (b.T.morph_pair (by fun_prop) (hj.patchMap.morph.comp (by fun_prop)))
    (hj.patchMap.prodMap Imm.id)

end

include hj
lemma lc_Qaff : ZLC (b.Qaff j i) := by
  have : Fact _ := ⟨(hj.morph.zo_patch i).zlc⟩
  exact (b.lc.preimage (b.imm_src i).morph).image (b.imm_tgt i hj)

omit hj in
lemma defined_Qaff [QForm S] (qj : QMorph j) (hd : Defined b.Q) :
    Defined (b.Qaff j i) := by
  have lc : Fact _ := ⟨(qj.morph.zo_patch i).zlc⟩
  have : Fact _ := ⟨qj.defined_patch i⟩
  have s : QMorph (b.src (j := j) (i := i)) := by
    unfold src
    fun_prop
  have t : QMorph (b.tgt (j := j) (i := i)) :=
    b.T.qmorph_pair (by fun_prop) (qj.patchMap.comp (by fun_prop))
  exact (hd.preimage s).image t

variable [Nonempty S]

omit hj in
def toS (j : S → CP (Fin n)) (i : Fin n) (x : b.T.Room n) : S :=
  Function.invFun j (b.T.toCP i x)

lemma toS_tgt (u : b.Up j i) : b.toS j i (b.tgt u) = u.1.val := by
  rw [toS, b.proj_tgt]
  exact Function.leftInverse_invFun hj.injective _

lemma toS_image (V : Set (b.Up j i)) :
    b.toS j i '' (b.tgt '' V) = Prod.fst '' (b.src '' V) := by
  rw [image_image,image_image]
  exact image_congr fun u _ => b.toS_tgt i hj u

omit [Nonempty S] in
lemma tgt_defectZ (V : Set (b.Up j i)) :
    b.T.defectZ (b.tgt '' V) =
      b.T.a (Prod.snd '' (b.src '' V)) - (dimZ (b.src '' V) : ℤ) := by
  have : Fact _ := ⟨(hj.morph.zo_patch i).zlc⟩
  rw [Tile.defectZ, (b.imm_tgt i hj).dimZ_image, (b.imm_src i).dimZ_image, Tile.amp,
    image_image,image_image]
  rfl

attribute [local instance high] zar in
/-- A bridge in affine coordinates on the ith chart. -/
def affine (i : Fin n) (hj : Imm j) : AffineCorrespondence special j where
  T := b.T
  spec := b.spec
  Q := b.Qaff j i
  lc := b.lc_Qaff i hj
  sub := by
    rintro _ ⟨u,hu,rfl⟩
    exact b.sub hu
  f := b.toS j i
  cont := by
    apply hj.zIsEmbedding.isInducing.continuousOn_iff.mpr
    apply (b.T.qmorph_toCP i).morph.zcontinuous.continuousOn.congr
    rintro _ ⟨u,_,rfl⟩
    rw [Function.comp_apply,b.toS_tgt i hj,b.proj_tgt]
  le := by
    intro W hW hs
    have : Fact _ := ⟨(hj.morph.zo_patch i).zlc⟩
    obtain ⟨V,hV,rfl⟩ := subset_image_iff.mp hs
    rw [b.toS_image i hj,b.tgt_defectZ i hj]
    apply b.le _ (image_subset_iff.mpr hV)
    exact (b.imm_src i).zi_image_iff.mpr ((b.imm_tgt i hj).zi_image_iff.mp hW)
  i := i
  chart := by
    rintro _ ⟨u,_,rfl⟩
    rw [b.toS_tgt i hj]
    exact u.1.property
  norm := by
    rintro _ ⟨u,_,rfl⟩
    rw [b.toS_tgt i hj,b.tgt_snd]
