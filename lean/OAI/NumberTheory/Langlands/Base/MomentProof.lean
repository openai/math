module

public import OAI.NumberTheory.Langlands.Base.Moment.Ante.PrelimProof
public import OAI.NumberTheory.Langlands.Moment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealDistance

/-!
# Moment and exhaustion
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Base

open _root_.MeasureTheory TimeGroup GField Filter Set ArithmeticIntersections Arith
open scoped ENNReal

lemma ConjLaw.lintegral_archLambda {B : Base} (k : B.ConjLaw) (F : GField)
    (f : TimeGroup F.G → ℝ≥0∞) :
    (∫⁻ e, ∫⁻ z, f z ∂archLambda (B.conj F e) ∂B.infinity.law) =
    ∫⁻ z, f z ∂archMean F := by
  let s (e) : conjugations F := ⟨B.conj F e, k.mem F e⟩
  refine lintegral_eq_measureAvg_of_uniform s ?_ ?_ (fun c => archLambda c.val) f
  · intro i
    simp only [s,Subtype.ext_iff]
    exact (isClosed_eq (k.continuous F) continuous_const).measurableSet
  · intro i
    simp only [s,Subtype.ext_iff]
    exact k.uniform F i.prop

namespace Moment

attribute [local instance] galLie

structure Finale (B : Base) : Prop extends Ante B, B.Prelim, B.ConjLaw where
  anchored : B.Anchored B.infinity

namespace Finale
variable {B : Base} (h : Finale B) {F : GField}
  {a b : TimeGroup F.G → ℝ}
include h

lemma integrable (i) (e : (B.compact i).Eval) (ha : Integrable a (B.artin F).intensity) :
    Integrable a (B.kernelMeasure F i e) := by
  cases i with
  | some _ => exact (h.input F).integrable_prime ha _
  | none =>
    rw [h.intensity] at ha
    have : Nonempty (conjugations F) := (conjugations_nonempty F).to_subtype
    have p := ha.mono_measure (archMean_le_artinLambda F)
    rw [archMean, integrable_measureAvg] at p
    exact p ⟨_, h.mem F e⟩

variable [B.R.TotalOnKit]

lemma depth (i) (e : (B.compact i).Eval) (ha : InCone (B.artin F).intensity a) :
    (B.artin F).contactDepth e a = coneInt (B.kernelMeasure F i e) a := by
  cases i with
  | some p => exact h.prime_depth F p e ha
  | none =>
    let ν e := archLambda (B.conj F e)
    have l := (h.input F).law
    have w := h.anchored.1
    have c (b) : Continuous (fun e => coneInt (ν e) b) :=
      (show Continuous (fun g : F.G => coneInt (archLambda g) b)
        from continuous_of_discreteTopology).comp (h.continuous F)
    have m (b) (hb : InCone (B.artin F).intensity b) :
        (∫⁻ e, coneInt (ν e) b ∂B.infinity.law) =
        (B.artin F).depthMean B.infinity b :=
      (h.toConjLaw.lintegral_archLambda F _).trans (h.arch_depth F hb).symm
    refine l.depth_eq_of_mean_le w ha (c a) ?_ (m a ha).ge e
    exact l.le_depth_of_test w (fun b _ => c b)
      (fun b hb => (m b hb).trans_le (l.mean_le w hb))
      (fun a t e => (h.sees F e a t).ge) ha
variable [SlopeTensor B.R] [PrefixKit B.R]

lemma distance (ha : InCone (B.artin F).intensity a) (hb : InCone (B.artin F).intensity b) :
    edist ((B.artin F).contactIdeal a) ((B.artin F).contactIdeal b) =
      ∑' i, ∫⁻ e, ENNReal.ofReal
        |∫ z, a z - b z ∂B.kernelMeasure F i e| ∂(B.compact i).law := by
  rw [Ideal.dist_eq h.coprime h.weight (h.exhausts F ha) (h.exhausts F hb)]
  refine tsum_congr fun i => lintegral_congr fun e => ?_
  have g (f) (hf : InCone (B.artin F).intensity f) :
      InCone (B.kernelMeasure F i e) f := ⟨hf.nonneg,h.integrable i e hf.integrable⟩
  let m := B.artin F
  change m.contactDepth e a - m.contactDepth e b +
      (m.contactDepth e b - m.contactDepth e a) = _
  rw [h.depth i e ha, h.depth i e hb, ← (g a ha).integral_eq, ← (g b hb).integral_eq,
    integral_sub (g a ha).integrable (g b hb).integrable,
    ← ENNReal.ofReal_sub _ (integral_nonneg ha.nonneg),
    ← ENNReal.ofReal_sub _ (integral_nonneg hb.nonneg)]
  generalize (∫ z, a z ∂B.kernelMeasure F i e) = x
  generalize (∫ z, b z ∂B.kernelMeasure F i e) = y
  rcases le_total x y with l|l
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr l), zero_add, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr l)]
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr l), add_zero, abs_of_nonneg (sub_nonneg.mpr l)]
omit [B.R.TotalOnKit] [SlopeTensor B.R] [PrefixKit B.R] in
lemma qi_integral (i) (e : (B.compact i).Eval) (f : TimeGroup qi.G → ℝ)
    (z : ∀ x ∉ archSet _, f x = 0) :
    (∫ x, f x ∂B.kernelMeasure qi i e) =
      if i = none then (∫ x, f x ∂(B.artin qi).intensity) else 0 := by
  cases i with
  | some p =>
    rw [ite_eq_right (by simp)]
    have s : (archSet _)ᶜ ∈ ae (B.kernelMeasure qi (some p) e) := by
      rw [mem_ae_iff, compl_compl]
      exact archSet_null_primeLambda _
    refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero ..)
    filter_upwards [s] with x hx using z x hx
  | none =>
    rw [ite_eq_left rfl]
    change (∫ x, f x ∂archLambda (B.conj qi e)) = _
    have c := h.mem qi e
    rw [conjugations_qi, mem_singleton_iff] at c
    rw [c, ← archMean_singleton qi conjugations_qi, ← h.toAnte.restrict,
      ← integral_indicator (measurable_archSet _)]
    have g : (archSet _).indicator f = f :=
      funext fun x => by by_cases l : x ∈ archSet _ <;> simp [l,z x]
    rw [g]

lemma path {f} (hf : InCone (B.artin qi).intensity f)
    (z : ∀ x, x.1.toAdd ∈ primeTimes → f x = 0) :
    ((B.artin qi).contactIdeal f).form =
      B.infinity.path (-(∫ x, f x ∂(B.artin qi).intensity)) := by
  obtain ⟨_,b,_,n,_,i,m,k⟩ := h.anchored
  let s := ∫ x, f x ∂(B.artin qi).intensity
  have hs : 0 ≤ s := integral_nonneg hf.nonneg
  let c := s • (archSet _).indicator b
  have hc : InCone (B.artin qi).intensity c :=
    InCone.smul ⟨indicator_nonneg (fun _ _ => n _),i⟩ hs
  rw [k s hs]
  refine congrArg Ideal.form (edist_eq_zero.mp ?_)
  rw [h.distance hf hc]
  refine (tsum_congr (g := fun _ => 0) fun j => ?_).trans tsum_zero
  refine (lintegral_congr (g := fun _ => 0) fun e => ?_).trans lintegral_zero
  have a : (∫ x, f x - c x ∂(B.artin qi).intensity) = 0 := by
    rw [integral_sub hf.integrable hc.integrable]
    simp only [c, Pi.smul_apply, integral_const_mul, m, smul_eq_mul, mul_one, s, sub_self]
  rw [h.qi_integral j e (fun x => f x - c x),a]
  · simp
  · intro x hx
    have p : x.1.toAdd ∈ primeTimes := not_not.mp hx
    simp [c,z x p,hx]

lemma momentLaw : B.MomentLaw where
  toPrelim := h.toPrelim
  toConjLaw := h.toConjLaw
  depth _ i e _ := h.depth i e
  integrable _ i e _ := h.integrable i e
  distance _ _ _ := h.distance
  anchored := h.anchored
  qi := h.path

end Finale

lemma Ante.finale {B : Base} (h : Ante B) (p : B.Prelim) (r : B.Rigidity)
    [LinesInvertible B.R] : Finale B := by
  have k : Input B := {
    toPrelim := p
    toRigidity := r
    level := h.level
    contact := fun F => (h.input F).law
    transition := h.transition }
  exact ⟨h,p,k.law,(h.input qi).anchored⟩

end Moment
end OAI.NumberTheory.Langlands.Base
