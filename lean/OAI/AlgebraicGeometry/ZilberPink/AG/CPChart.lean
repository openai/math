module

public import OAI.AlgebraicGeometry.ZilberPink.AG.CPBase
public import OAI.AlgebraicGeometry.ZilberPink.AG.LocalOps

/-!
# Projective charts as open immersions
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

open PSpace

variable {I : Type} [Finite I]
variable {X : Type} [Var X]

/-- Standard patch as a subset. -/
def patch (i : I) : Set (CP I) := {p | InChart p i}

instance (i : I) : Fact (ZLC (patch i)) := ⟨(zo_inChart i).zlc⟩

instance (i : I) : Fact (Defined (patch i)) := ⟨defined_inChart i⟩

@[fun_prop] lemma qmorph_ofChart (i : I) : QMorph (ofChart i : _ → CP I) := by
  refine qmorph_iff.mpr ⟨(morph_chart_iff (inChart_ofChart i)).mpr ?_, ?_⟩
  · intro j
    simp_rw [normVec_ofChart_coe]
    exact morph_apply j
  · intro σ v
    rw [qconj_cp, map_ofChart]
    refine congrArg _ (funext fun j => ?_)
    rw [qconj_pi_apply,qconj_complex]
    rfl

@[fun_prop] lemma morph_ofChart (i : I) : Morph (ofChart i : _ → CP I) :=
  (qmorph_ofChart i).morph

def patchNorm (i : I) : patch i → I → ℂ := fun p => normVec i p.val

lemma qmorph_patchNorm (i : I) : QMorph (patchNorm i) := by
  have h (p : patch i) : InChart p.val i := p.property
  refine qmorph_iff.mpr ⟨Morph.pi (fun j => ?_), fun σ p => funext fun j => ?_⟩
  · by_cases e : j = i
    · subst j
      exact (Morph.const 1).congr (fun p => (h p).normVec_self.symm)
    · exact (morph_chart_iff h).mp morph_val ⟨j,e⟩
  · rw [qconj_pi_apply,qconj_complex,patchNorm,patchNorm,qconj_val,qconj_cp,(h p).normVec_map]
    rfl

@[fun_prop] lemma qmorphAt_normVec {p : CP I} {i : I} (h : InChart p i) :
    QMorphAt (normVec i) p :=
  QMorphAt.mk (s := patch i) (zo_inChart i) h (qmorph_patchNorm i)

@[fun_prop] lemma morphAt_normVec {p : CP I} {i : I} (h : InChart p i) :
    MorphAt (normVec i) p := (qmorphAt_normVec h).morphAt

/-- Coordinates on a patch. -/
def patchEquiv (i : I) : patch i ≃ ({j // j ≠ i} → ℂ) where
  toFun p j := patchNorm i p j
  invFun v := ⟨ofChart i v,inChart_ofChart ..⟩
  left_inv p := Subtype.ext (InChart.ofChart_normVec p.property)
  right_inv _ := funext (normVec_ofChart_coe _)

lemma qmorph_patchEquiv (i : I) : QMorph (patchEquiv i) :=
  QMorph.pi (fun j => (qmorph_patchNorm i).apply j)

lemma qmorph_patchEquiv_symm (i : I) : QMorph (patchEquiv i).symm :=
  (qmorph_ofChart i).subtype_mk _

lemma isoMorph_patchEquiv (i : I) : IsoMorph (patchEquiv i) :=
  IsoMorph.mk (qmorph_patchEquiv i).morph (qmorph_patchEquiv_symm i).morph
    (patchEquiv i).symm_apply_apply (patchEquiv i).apply_symm_apply

lemma openImm_patch_val (i : I) : OpenImm (Subtype.val : patch i → CP I) :=
  ZO.openImm_val (s := patch i) (zo_inChart i)

lemma openImm_ofChart (i : I) : OpenImm (ofChart i : _ → CP I) :=
  (openImm_patch_val i).comp (isoMorph_patchEquiv i).symm.openImm

lemma closedImm_patchNorm (i : I) : ClosedImm (patchNorm i) :=
  ClosedImm.of_comp (g := fun v (j : {j // j ≠ i}) => v j) (by fun_prop)
    (qmorph_patchNorm i).morph (isoMorph_patchEquiv i).closedImm

omit [Finite I] in
lemma patch_inChart {i : I} (p : patch i) : InChart p.val i := p.property

omit [Finite I] in
lemma rep_patchNorm {i : I} (p : patch i) : Rep p.val (patchNorm i p) :=
  (patch_inChart p).rep

omit [Finite I] in
lemma patchNorm_self {i : I} (p : patch i) : patchNorm i p i = 1 :=
  (patch_inChart p).normVec_self

variable {i : I} {p : CP I} {v : I → ℂ}

omit [Finite I] in
lemma rep_inChart (h : Rep p v) : InChart p i ↔ v i ≠ 0 :=
  h.inChart_iff.trans isUnit_iff_ne_zero

omit [Finite I] in
lemma rep_normVec (h : Rep p v) (hi : InChart p i) (j : I) :
    normVec i p j = v j / v i :=
  (eq_div_iff ((rep_inChart h).mp hi)).mpr ((mul_comm ..).trans (h.mul_normVec hi j))

omit [Finite I] in
lemma normVec_eq (h : Rep p v) (hi : v i = 1) :
    InChart p i ∧ normVec i p = v :=
  have hm := (rep_inChart h).mpr (hi ▸ one_ne_zero)
  ⟨hm, funext fun j => by rw [rep_normVec h hm, hi, div_one]⟩

/-- Normalized representatives with i-th coordinate 1. -/
def slice (i : I) (s : Set (CP I)) : Set (I → ℂ) :=
  {v | v ∈ repSet s ∧ v i = 1}

omit [Finite I] in
lemma slice_image (i : I) (s : Set (CP I)) :
    slice i s = patchNorm i '' (Subtype.val ⁻¹' s) := by
  ext v
  constructor
  · rintro ⟨⟨p,hp,h⟩,hi⟩
    exact ⟨⟨p,(normVec_eq h hi).1⟩,hp,(normVec_eq h hi).2⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp,rep_patchNorm p⟩,patchNorm_self p⟩

omit [Finite I] in
lemma range_patchNorm (i : I) :
    range (patchNorm i) = {v | v i = 1} := by
  ext v
  constructor
  · rintro ⟨p,rfl⟩; exact patchNorm_self p
  · intro (hi : v i = 1)
    have : Nonempty I := ⟨i⟩
    have hv : v ≠ 0 := by rintro rfl; exact zero_ne_one hi
    obtain ⟨hp,e⟩ := normVec_eq (CP.rep_proj hv) hi
    exact ⟨⟨_,hp⟩,e⟩

end OAI.AlgebraicGeometry.ZilberPink.AG
