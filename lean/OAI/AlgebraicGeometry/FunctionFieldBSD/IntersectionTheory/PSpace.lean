module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Section
public import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
public import OAI.NumberTheory.Transcendence.Geo.QC.PSpace
import OAI.NumberTheory.Transcendence.Geo.QC.PSpaceProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.Homogeneous
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Degree on projective line
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.PSpace

variable (k : Type) [Field k] (ι : Type) [Finite ι] [Nonempty ι]

lemma euler_pow (n : ℕ) :
    (relO1 (Sp k) ι ^ n).euler prod.fst = Nat.multichoose (Nat.card ι) n := by
  have h := QC.Plane.twist_cohom k ι
  rw [← zpow_natCast]
  let M := QC.twistModule k ι n
  change M.euler prod.fst = _
  have ac : M.Acyclic := fun i hi => h.vanish _ _ (by omega) (by omega)
  let := QC.twistSectionsScalar k ι n
  rw [ModSh.euler_of_acyclic _ ac, ← ModSh.finrank_sections]
  exact congrArg (Nat.cast : ℕ → ℤ)
    ((LinearEquiv.ofBijective _ (h.poly Nat.card_pos n)).symm.finrank_eq.trans
      (OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.rank_homogeneous ..))

lemma euler_one : (1 : (Sp k ⨯ PSpace ι).Line).euler prod.fst = 1 := by
  simpa using euler_pow k ι 0

variable (hι : Nat.card ι = 2)
include hι

lemma dim_one : Order.krullDim ↥(Sp k ⨯ PSpace ι) = 1 := by
  rw [← Scheme.topologicalKrullDim_eq, dim, hι]
  norm_num

lemma degree_relO1 : (relO1 (Sp k) ι).degree prod.fst = 1 := by
  have := euler_pow k ι 1
  rw [pow_one, hι] at this
  rw [LineBundle.degree, this, euler_one]
  norm_num [Nat.multichoose]

lemma iso_iff (L K : (Sp k ⨯ PSpace ι).Line) :
    L.Isomorphic K ↔ L.degree prod.fst = K.degree prod.fst := by
  refine ⟨fun h => h.degree_eq _, fun e => ?_⟩
  have hd := (dim_one k ι hι).le
  have := Scheme.Hom.isIntegral_of_smooth (prod.fst : Sp k ⨯ PSpace ι ⟶ Sp k)
  have h : (L / K).degree prod.fst = 0 := by rw [LineBundle.degree_div _ hd, e, sub_self]
  obtain ⟨s,hs,nz⟩ := LineBundle.exists_section_of_degree hd (L := L / K) (f := prod.fst)
    (by rw [h, euler_one]; decide)
  rw [← Scheme.pic_eq, ← sub_eq_zero, ← Scheme.pic_div, Scheme.pic_eq_zero]
  exact hs.isomorphic_of_degree_nonpos _ hd (hs.isRegular nz) h.le

lemma iso_twist (L : (Sp k ⨯ PSpace ι).Line) :
    L.Isomorphic (relO1 (Sp k) ι ^ L.degree prod.fst) := by
  rw [iso_iff k ι hι, LineBundle.degree_zpow _ (dim_one k ι hι).le, degree_relO1 k ι hι, mul_one]

/-- Degree identifies the Picard group of the projective line with ℤ. -/
def picEquiv : (Sp k ⨯ PSpace ι).Pic ≃+ ℤ where
  toFun c := c.degree prod.fst
  map_add' := Scheme.Pic.degree_add _ (dim_one k ι hι).le
  invFun n := (Sp k ⨯ PSpace ι).pic (relO1 (Sp k) ι ^ n)
  left_inv c := by
    obtain ⟨L,rfl⟩ := Scheme.pic_surjective _ c
    dsimp only
    rw [Scheme.Pic.degree_pic, Scheme.pic_eq]
    exact (iso_twist k ι hι L).symm
  right_inv n := by
    dsimp only
    rw [Scheme.Pic.degree_pic,
      LineBundle.degree_zpow _ (dim_one k ι hι).le, degree_relO1 k ι hι, mul_one]

lemma picEquiv_apply (c : (Sp k ⨯ PSpace ι).Pic) :
    picEquiv k ι hι c = c.degree prod.fst := rfl

end AlgebraicGeometry.PSpace
