module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Ensemble.MultiBasic
import OAI.ArithmeticGeometry.Langlands.DirectedLengthGap

/-!
# Colength bound and integrability
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Classical Filter MeasureTheory Reading Tensor
open scoped ENNReal RealInnerProductSpace

namespace Ensemble

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {ι X : Type} [Finite ι] [ProfileAPI]
variable {b : Pack p ι X} {s : Finset Plane} {P Q : Pattern p ι} {t : ℝ}

omit [ProfileAPI] in
lemma out_bound {I : Type} [Fintype I] {r : I → Reading p ι} (hr : ∀ i, (r i).Valid)
    {x : ℝ} (hx : 0 ≤ x) (y : I → ℝ) :
    boxOut p (balls r (fun _ => x)) (balls r y) ≤
      ENNReal.ofReal (∑ i, (r i).weight * (y i - x)⁺) := by
  refine (boxOut_iInf_le ..).trans ?_
  rw [finsum_eq_sum_of_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg (hr i).weight_nonneg (posPart_nonneg _))]
  refine Finset.sum_le_sum fun i _ => ((hr i).bound ..).trans ?_
  rw [ENNReal.ofReal_mul (hr i).weight_nonneg, ← ENNReal.ofReal_sub _ hx]
  gcongr
  exact le_posPart _

lemma basic_bound (b : Pack p ι X) {y : ℝ} (hy : 0 ≤ y) :
    boxOut p ⊤ (balls b.basic (fun _ => y)) ≤ ENNReal.ofReal (b.dm * y) := by
  let _ := Fintype.ofFinite ι
  have h := out_bound b.valid_basic le_rfl (fun _ => y)
  have e (i) : (b.basic i).weight = b.m := rfl
  simpa [balls,(b.valid_basic _).ball_top le_rfl,posPart_of_nonneg hy,e,
    Pack.dm,Nat.card_eq_fintype_card,mul_assoc] using h

namespace Pattern

def over (P : Pattern p ι) (t : ℝ) (q : Plane) :=
  ∑ l : P.rows, l.1.read.weight * (l.1.d t q - g P.sites t q)⁺

namespace Valid

variable (h : P.Valid b t)
include h

omit [ProfileAPI] in
lemma over_nonneg (q) : 0 ≤ P.over t q :=
  Finset.sum_nonneg fun l _ => mul_nonneg (h.rows _ l.2).allowed.1.weight_nonneg
    (posPart_nonneg _)

lemma out_le (q) :
    boxOut p ⊤ (P.joint b t q) ≤ ENNReal.ofReal (b.dm * g P.sites t q + P.over t q) := by
  have hg := g_nonneg h.center q
  rw [ENNReal.ofReal_add (mul_nonneg b.dm_nonneg hg) (h.over_nonneg q)]
  refine (boxOut_triangle _ _ _).trans (add_le_add (basic_bound b hg) ?_)
  let _ := Fintype.ofFinite ι
  refine (boxOut_mono ?_ le_rfl).trans ((out_bound h.read hg (P.levels t q)).trans ?_)
  · refine le_iInf ?_
    rintro (i | l)
    · exact iInf_le _ i
    · exact (h.rows _ l.2).allowed.2 _
  · simp [Index,Fintype.sum_sum_type,Pattern.read,levels,over]

lemma ofReal_L (q) : ENNReal.ofReal (P.L b t q) = boxOut p ⊤ (P.joint b t q) :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.out_le q))

lemma L_le (q) : P.L b t q ≤ b.dm * g P.sites t q + P.over t q := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg b.dm_nonneg (g_nonneg h.center q)) (h.over_nonneg q)),
    h.ofReal_L]
  exact h.out_le q

lemma measurable_L : Measurable (P.L b t) := by
  have hc := (Capacity.gen (fun _ : Unit => ⊤)).continuous_balls h.read
  simp [Capacity.gen_apply] at hc
  exact (hc.measurable.comp h.measurable_levels).ennreal_toReal

omit [ProfileAPI] in
lemma integrable_over : Integrable (P.over t) b.μ :=
  integrable_finsetSum _ fun l _ => (((h.rows _ l.2).integrable_d t).sub
    (b.integrable_g P.sites t)).pos_part.const_mul _

lemma integrable_L : Integrable (P.L b t) b.μ :=
  (((b.integrable_g _ _).const_mul b.dm).add h.integrable_over).mono'
    h.measurable_L.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (show 0 ≤ P.L b t q from ENNReal.toReal_nonneg)]
      exact h.L_le _)

lemma L_mono (hQ : Q.Valid b t) (hle : P ≤ Q) (q) : P.L b t q ≤ Q.L b t q := by
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ Q.L b t q from ENNReal.toReal_nonneg),
    h.ofReal_L, hQ.ofReal_L]
  exact boxOut_mono le_rfl (h.joint_anti hle q)

lemma out_joint (hQ : Q.Valid b t) (hle : P ≤ Q) (q) :
    boxOut p (P.joint b t q) (Q.joint b t q) =
      ENNReal.ofReal (Q.L b t q - P.L b t q) := by
  apply (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_add (show 0 ≤ P.L b t q from ENNReal.toReal_nonneg)
      (sub_nonneg.mpr (h.L_mono hQ hle q)),
    add_sub_cancel, h.ofReal_L,hQ.ofReal_L]
  exact boxOut_add le_top (h.joint_anti hle q)

end Valid

end Pattern

def base (b : Pack p ι X) (s) (t) := ∫ q, b.η * g s t q ∂b.μ

omit [ProfileAPI] in
lemma base_mono (b : Pack p ι X) (hs : s.Nonempty) {s'} (hs' : s ⊆ s') (t) :
    base b s t ≤ base b s' t :=
  integral_mono ((b.integrable_g ..).const_mul _) ((b.integrable_g ..).const_mul _)
    (fun _ => mul_le_mul_of_nonneg_left (g_mono hs hs' _ _) b.η_nonneg)

namespace Pattern

def credit (b : Pack p ι X) (P : Pattern p ι) (t) := ∫ q, P.L b t q ∂b.μ

lemma Valid.credit_mono (h : P.Valid b t) (hQ : Q.Valid b t) (hle : P ≤ Q) :
    P.credit b t ≤ Q.credit b t :=
  integral_mono h.integrable_L hQ.integrable_L (h.L_mono hQ hle)

lemma Valid.bill_split (h : P.Valid b t) :
    P.bill b t = base b P.sites t + P.credit b t :=
  integral_add ((b.integrable_g ..).const_mul _) h.integrable_L

lemma Valid.bill_mono (h : P.Valid b t) (hQ : Q.Valid b t) (hle : P ≤ Q) :
    P.bill b t ≤ Q.bill b t := by
  rw [h.bill_split,hQ.bill_split]
  exact add_le_add (base_mono b h.nonempty hle.1 t) (h.credit_mono hQ hle)

end Pattern

end Ensemble

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
