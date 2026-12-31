module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace.ArchArc
public import OAI.NumberTheory.Langlands.Prolong.Fiber

/-!
# Haar volumes in complex-to-real passage
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.AtPlace

open Langlands

open _root_.NumberField _root_.MeasureTheory Set Function _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : InfinitePlace F} {P : Prolong K ι v}
  {E : Type} [Field E] [NumberField E] {ι' : ClosureHom ℚ E}
  {w : InfinitePlace E} {Q : Prolong K ι' w}
  (b : LocalArc P Q)

open Langlands.TimeGroup
open scoped ENNReal

variable (P) in
lemma span_one : span P.D = 1 :=
  HasPeriod.span_zero P.stabilizer_period

private lemma tau_map (x) : tau P.D (b.map x) = tau Q.D x :=
  congrArg Multiplicative.toAdd (show P.time (b.map x) = Q.time x by
    simp [Prolong.time_apply])

variable [StabProjection K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]

lemma beta_via (rv : absDegree v.Comp = 1) (cw : absDegree w.Comp = 2) (s : Set Q.D) :
    beta Q.D s = 2 * beta P.D (b.map '' s) := by
  let μ := (2 : ℝ≥0∞) • (beta P.D).comap b.map
  have me := b.map_isOpenEmbedding.measurableEmbedding
  suffices h : μ = beta Q.D by rw [← h,Measure.smul_apply,me.comap_apply]; rfl
  have : ((beta P.D).comap b.map).IsHaarMeasure :=
    Measure.IsHaarMeasure.comap _ (mH := inferInstance) (f := b.map.toMonoidHom) b.map_isOpenEmbedding
  have : μ.IsHaarMeasure := Measure.IsHaarMeasure.smul _ (by norm_num) (by simp)
  apply eq_beta
  let c := (TimeGroup.center P.D : Set P.D)
  obtain ⟨k,hk,tk⟩ := P.exists_toGal_time_inf (AbsGal.archConj v.Comp) 1
  have kc (x) : k * x ∈ c ↔ x ∈ c := by
    change tau P.D (k*x) ∈ Icc (-(span P.D)/2) (span P.D/2) ↔ _
    rw [tau_mul,show tau P.D k = 0 from congrArg Multiplicative.toAdd tk,zero_add]
    rfl
  let t := b.map '' (TimeGroup.center Q.D : Set Q.D)

  have ht (x) : x ∈ t ↔ x ∈ c ∧ P.toGal x = 1 := by
    have mc (y) : b.map y ∈ c ↔ y ∈ (TimeGroup.center Q.D : Set Q.D) := by
      change tau _ _ ∈ Icc (-(span P.D)/2) (span P.D/2) ↔
             tau _ _ ∈ Icc (-(span Q.D)/2) (span Q.D/2)
      rw [tau_map,span_one,span_one]
    rw [← plus_range b cw]
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨(mc y).mpr hy,_,rfl⟩,
      by rintro ⟨hx,y,rfl⟩; exact ⟨_,(mc y).mp hx,rfl⟩⟩
  have kt : (k * ·) ⁻¹' t = c \ t := by
    ext x
    rw [mem_preimage,ht,kc, map_mul,mul_eq_one_iff_eq_inv, mem_sdiff,ht,hk]
    by_cases hx : P.toGal x = 1
    · simp [hx,AbsGal.archConj_ne_one rv]
    simp [hx, AbsGal.eq_archConj_of_ne (inv_ne_one.mpr hx)]
  have mt : MeasurableSet t :=
     me.measurableSet_image' (TimeGroup.center Q.D).isCompact.measurableSet
  have he : beta P.D c = 2 * beta P.D t := by
    have htc : t ⊆ c := fun x hx => ((ht x).mp hx).1
    rw [← measure_sdiff_add_inter _ mt, inter_eq_self_of_subset_right htc,
       ← kt, measure_preimage_mul,two_mul]
  unfold μ
  rw [Measure.smul_apply,me.comap_apply,smul_eq_mul, ← he,beta_center,span_one,span_one]


end OAI.NumberTheory.Langlands.FundamentalCurve.AtPlace
