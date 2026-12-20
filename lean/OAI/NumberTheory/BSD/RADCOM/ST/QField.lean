module
public import OAI.NumberTheory.BSD.RADCOM.ST.QScalar
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Quaternionic coefficient fields
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

structure QField extends Subfield ℍ where
  star_mem' : ∀ {q}, q ∈ carrier → star q ∈ carrier

namespace QField

instance : SetLike QField ℍ where
  coe K := K.carrier
  coe_injective := by
    rintro ⟨F, h⟩ ⟨G, k⟩ he
    have : F = G := SetLike.ext' he
    cases this; rfl

instance : PartialOrder QField := .ofSetLike QField ℍ

instance : SubfieldClass QField ℍ where
  one_mem S := S.one_mem'
  zero_mem S := S.zero_mem'
  add_mem {S} := S.add_mem'
  neg_mem {S} := S.neg_mem'
  mul_mem {S} := S.mul_mem'
  inv_mem {S} := S.inv_mem' _

instance : StarMemClass QField ℍ where
  star_mem := @star_mem'

@[ext] lemma ext {F G : QField} (h : ∀ q, q ∈ F ↔ q ∈ G) : F = G := SetLike.ext h

instance : OrderTop QField where
  top := ⟨⊤, fun _ => trivial⟩
  le_top _ := fun _ _ => trivial

@[simp] lemma mem_top (x : ℍ) : x ∈ (⊤ : QField) := trivial

instance : SemilatticeInf QField where
  inf F G := ⟨F.toSubfield ⊓ G.toSubfield, fun h => ⟨F.star_mem' h.1, G.star_mem' h.2⟩⟩
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ h k := fun _ he => ⟨h he, k he⟩

end QField

def qReal : QField where
  toSubfield := (algebraMap ℝ ℍ).fieldRange
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (Quaternion.star_coe _).symm⟩

def qComplex : QField where
  toSubfield := Quaternion.ofComplex.toRingHom.fieldRange
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨_, coeComplex_star x⟩

def qRat : QField where
  toSubfield := (Rat.castHom ℍ).fieldRange
  star_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x, (star_ratCast _).symm⟩

lemma mem_qReal {x : ℍ} : x ∈ qReal ↔ ∃ y : ℝ, ↑y = x := Iff.rfl
lemma mem_qComplex {x : ℍ} : x ∈ qComplex ↔ ∃ y : ℂ, ↑y = x := Iff.rfl
lemma mem_qRat {x : ℍ} : x ∈ qRat ↔ ∃ y : ℚ, ↑y = x := Iff.rfl

lemma qReal_le_qComplex : qReal ≤ qComplex := by
  rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩

lemma qRat_le (F : QField) : qRat ≤ F := by
  rintro _ ⟨x, rfl⟩; exact SubfieldClass.ratCast_mem _ _

@[simp] lemma coe_mem_qReal (x : ℝ) : (x : ℍ) ∈ qReal := ⟨_, rfl⟩
@[simp] lemma coe_mem_qComplex (x : ℝ) : (x : ℍ) ∈ qComplex := qReal_le_qComplex (coe_mem_qReal _)
@[simp] lemma coeComplex_mem_qComplex (x : ℂ) : (x : ℍ) ∈ qComplex := ⟨_, rfl⟩

lemma mem_qReal_iff {x : ℍ} :
    x ∈ qReal ↔ x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  rw [mem_qReal]
  refine ⟨?_, fun h => ⟨x.re, ?_⟩⟩
  · rintro ⟨_, rfl⟩; simp
  · ext <;> simp [h]

lemma mem_qReal_iff_star {x : ℍ} : x ∈ qReal ↔ star x = x :=
  Quaternion.eq_re_iff_mem_range_coe.symm.trans Quaternion.star_eq_self.symm

lemma mem_qComplex_iff {x : ℍ} : x ∈ qComplex ↔ x.imJ = 0 ∧ x.imK = 0 := by
  rw [mem_qComplex]
  refine ⟨?_, fun h => ⟨⟨x.re, x.imI⟩, ?_⟩⟩
  · rintro ⟨_, rfl⟩; simp
  · ext <;> simp [h]

lemma mem_qComplex_iff_comm {x : ℍ} : x ∈ qComplex ↔ qi * x = x * qi := by
  rw [mem_qComplex_iff, qi_mul_comm_iff]

@[simp] lemma qi_mem_qComplex : qi ∈ qComplex := mem_qComplex_iff_comm.mpr rfl

lemma commute_of_mem_qReal {x : ℍ} (hx : x ∈ qReal) (y : ℍ) : Commute x y := by
  obtain ⟨_, rfl⟩ := mem_qReal.mp hx
  exact Quaternion.coe_commute _ _

lemma commute_of_mem_qComplex {x y : ℍ} (hx : x ∈ qComplex) (hy : y ∈ qComplex) :
    Commute x y := by
  obtain ⟨_, rfl⟩ := mem_qComplex.mp hx
  obtain ⟨_, rfl⟩ := mem_qComplex.mp hy
  exact (Commute.all _ _).map Quaternion.ofComplex

namespace QField

/-- Field of quaternions with coefficients in `s`. -/
def over (s : Subfield ℝ) : QField where
  carrier := {x | x.re ∈ s ∧ x.imI ∈ s ∧ x.imJ ∈ s ∧ x.imK ∈ s}
  one_mem' := by simp
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨xr, xi, xj, xk⟩ ⟨yr, yi, yj, yk⟩
    exact ⟨add_mem xr yr, add_mem xi yi, add_mem xj yj, add_mem xk yk⟩
  neg_mem' := by
    rintro x ⟨xr, xi, xj, xk⟩
    exact ⟨neg_mem xr, neg_mem xi, neg_mem xj, neg_mem xk⟩
  mul_mem' := by
    rintro x y ⟨xr, xi, xj, xk⟩ ⟨yr, yi, yj, yk⟩
    simp only [Set.mem_ofPred_eq, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals repeat' first | apply sub_mem | apply add_mem | apply mul_mem | assumption
  star_mem' := by rintro x ⟨xr, xi, xj, xk⟩; simp [xr, xi, xj, xk]
  inv_mem' := by
    rintro x ⟨xr, xi, xj, xk⟩
    have h : Quaternion.normSq x ∈ s := by
      rw [Quaternion.normSq_def']
      repeat' first | apply add_mem | apply pow_mem | assumption
    simp [Quaternion.inv_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals exact mul_mem (inv_mem h) ‹_›

end QField

def qRatH : QField := QField.over (Rat.castHom ℝ).fieldRange

lemma mem_qRatH {x : ℍ} : x ∈ qRatH ↔
    (∃ a : ℚ, (a : ℝ) = x.re) ∧ (∃ a : ℚ, (a : ℝ) = x.imI) ∧
    (∃ a : ℚ, (a : ℝ) = x.imJ) ∧ (∃ a : ℚ, (a : ℝ) = x.imK) := Iff.rfl

lemma coe_mem_qRatH {x : ℝ} : (x : ℍ) ∈ qRatH ↔ ∃ a : ℚ, (a : ℝ) = x := by
  simp [mem_qRatH]

lemma eq_qRatH_inf : qRat = qRatH ⊓ qReal := by
  refine le_antisymm (qRat_le _) ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨_, rfl⟩ := mem_qReal.mp hx'
  obtain ⟨a, rfl⟩ := coe_mem_qRatH.mp hx
  exact mem_qRat.mpr ⟨a, (qcoe_ratCast a).symm⟩

def qRatI : QField := qRatH ⊓ qComplex

lemma qRatI_le_qComplex : qRatI ≤ qComplex := inf_le_right
lemma qRatI_le_qRatH : qRatI ≤ qRatH := inf_le_left

lemma mem_qRatI_iff {x : ℍ} : x ∈ qRatI ↔
    (∃ a : ℚ, (a : ℝ) = x.re) ∧ (∃ a : ℚ, (a : ℝ) = x.imI) ∧ x.imJ = 0 ∧ x.imK = 0 := by
  change x ∈ qRatH ∧ x ∈ qComplex ↔ _
  rw [mem_qRatH, mem_qComplex_iff]
  constructor
  · exact fun ⟨⟨ha, hb, _⟩, hc⟩ => ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hj, hk⟩
    exact ⟨⟨ha, hb, ⟨0, by simp [hj]⟩, ⟨0, by simp [hk]⟩⟩, hj, hk⟩

lemma mem_qRatI {x : ℍ} : x ∈ qRatI ↔ ∃ a b : ℚ, ↑a + ↑b * qi = x := by
  rw [mem_qRatI_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hj, hk⟩
    refine ⟨a, b, ?_⟩
    ext <;> simp [ha, hb, hj, hk]
  · rintro ⟨a, b, rfl⟩
    exact ⟨⟨a, by simp⟩, ⟨b, by simp⟩, by simp, by simp⟩

@[simp] lemma qi_mem_qRatI : qi ∈ qRatI := mem_qRatI.mpr ⟨0, 1, by simp⟩
@[simp] lemma qi_mem_qRatH : qi ∈ qRatH := qRatI_le_qRatH qi_mem_qRatI

@[simp] lemma qj_mem_qRatH : qj ∈ qRatH :=
  mem_qRatH.mpr ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, ⟨0, by simp⟩⟩

@[simp] lemma qk_mem_qRatH : qk ∈ qRatH := qi_mul_qj ▸ mul_mem qi_mem_qRatH qj_mem_qRatH

end OAI.NumberTheory.BSD.RADCOM
