module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.ContactLaw.SupportLaw
public import OAI.NumberTheory.Langlands.Prelim
public import OAI.NumberTheory.Langlands.Base.Rigidity.BraidRigidity
public import OAI.NumberTheory.Langlands.Conj
import OAI.NumberTheory.Langlands.ArtinMean
import OAI.NumberTheory.Langlands.TimeGroup.ArchLemmas
public import OAI.NumberTheory.Langlands.LFieldConjugations

/-!
# Identifying the conjugations

Paper II O10; conditional on the rigidity criterion.

* On Q(i), no-cross and normalization give equality with the mean.
* Higher up, support is closed under multiplication, hence has only one
  conjugation sheet. Thus the pushforward determines all values on
  compact tests. Then project down.
* Distinct conjugations admit distinguishing compact tests. Hence
  continuity and uniformity of the choice.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Base

open _root_.MeasureTheory ArithmeticIntersections Arith Profile TimeGroup GField Filter _root_.Topology Set
open scoped ENNReal NNReal

namespace Moment
local instance galLie (K : Type) [Field K] [NumberField K] : IsCompactLie Gal(K/ℚ) :=
  IsLie.isCompactLie _

@[expose] def resC {F E : GField} (h : F ≤ E) : E.G →ₜ* F.G :=
  ⟨res h, continuous_of_discreteTopology⟩

structure Input (B : Base) : Prop extends B.Prelim, B.Rigidity where
  level (F : GField) : (B.artin F).IsLevel
  contact (F : GField) : (B.artin F).ContactLaw
  transition {F E : GField} (h : F ≤ E) :
    (B.artin E).Transition (B.artin F) (TimeGroup.map (resC h))

namespace Input

variable {B : Base} (h : Input B)
include h

section Basic
variable {F E : GField} {a b : Profile F.G}

lemma support_res (e : B.infinity.Eval) (g : F ≤ E) :
    TimeGroup.map (resC g) '' (B.artin E).depthSupport e =
      (B.artin F).depthSupport e :=
  (h.contact E).image_depthSupport e (h.contact F) (h.level F)
    (surjective_res g) (h.transition g)

lemma depth_pull (e : B.infinity.Eval) (g : F ≤ E) (ha : a.ContactTest) :
    (B.artin E).contactDepth e (a.pull (resC g)) =
      (B.artin F).contactDepth e a :=
  (h.contact E).depth_pull e (h.contact F) (h.level F)
    (surjective_res g) (h.transition g) ha

lemma sees_res (e : B.infinity.Eval) (g : F ≤ E) {c}
    (hc : B.SeesConj E e c) : B.SeesConj F e (res g c) := by
  intro a ha
  rw [← h.depth_pull e g ha, hc _ (ha.pull _)]
  change _ = ∫⁻ z, ENNReal.ofReal (a z) ∂archLambda (resC g c)
  rw [← map_archLambda, lintegral_map a.measurable.ennreal_ofReal
      (map_continuous (TimeGroup.map (resC g))).measurable]
  rfl

lemma depth_mean (ha : a.ContactTest) :
    (∫⁻ e, (B.artin F).contactDepth e a ∂B.infinity.law) =
      ENNReal.ofReal (∫ z, a z ∂archMean F) := by
  have hi := (finiteOffOne_archMean F).integrable ha.continuous a.hasCompactSupport ha.off
  rw [h.arch_depth F ((h.contact F).cone ha),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ a.nonneg)]

lemma arch_zero (ha : a.ContactTest) (hz : ∫ z, a z ∂archMean F = 0)
    (e : B.infinity.Eval) : (B.artin F).contactDepth e a = 0 := by
  have t := (h.contact F).continuous_depth B.infinity a
  have ae := (lintegral_eq_zero_iff t.measurable
    (μ := B.infinity.law)).mp (by rw [h.depth_mean ha, hz, ENNReal.ofReal_zero])
  exact congrFun (Measure.eq_of_ae_eq ae t continuous_const) e

/-- No support on other sheets, by mean. -/
lemma color_mem {e : B.infinity.Eval} {z}
    (hz : z ∈ (B.artin F).depthSupport e) :
    z.2 = 1 ∨ z.2 ∈ conjugations F := by
  by_contra hs
  have hne : z ≠ 1 := by rintro rfl; exact hs (.inl rfl)
  let U := {x : TimeGroup F.G | ¬(x.2 = 1 ∨ x.2 ∈ conjugations F)}
  have ho : IsOpen U := (isOpen_discrete {g | ¬(g = 1 ∨ g ∈ conjugations F)}).preimage continuous_snd
  obtain ⟨a,ha,ht,haz⟩ := ContactTest.exists_pos ho hs hne
  exact (hz _ ha haz).ne' (h.arch_zero ha (by
    refine Eq.trans (integral_congr_ae ?_) (integral_zero ..)
    exact (archMean_ae F).mono fun _ hx => image_eq_zero_of_notMem_tsupport fun hx' => ht hx' hx) e)

end Basic

section Gaussian

/-- No-cross and normalization force an upper bound by the mean. -/
lemma qi_le {a : Profile qi.G} (ha : a.ContactTest) (e : B.infinity.Eval) :
    (B.artin qi).contactDepth e a ≤ ENNReal.ofReal (∫ z, a z ∂archMean qi) := by
  by_contra! hgt
  obtain ⟨r,hr1,hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hgt
  have hmr : (∫ z, a z ∂archMean qi) < r := by
    have t := ENNReal.toReal_strict_mono ENNReal.coe_ne_top hr1
    rwa [ENNReal.toReal_ofReal (integral_nonneg a.nonneg), ENNReal.coe_toReal] at t
  have hr : (0 : ℝ) < r := lt_of_le_of_lt (integral_nonneg a.nonneg) hmr
  obtain ⟨b,hb,hbx,hbd⟩ := h.normalized _ ((div_lt_one hr).mpr hmr)
  have hc := hb.smul r
  have hae := h.noCross hc ha e
  have hdepth : (B.artin qi).contactDepth e (r • b : Profile qi.G) < (B.artin qi).contactDepth e a :=
    lt_of_le_of_lt (by rw [(h.contact qi).depth_smul_test e hb]; exact mul_le_of_le_one_right' (hbd e)) hr2
  have hle := lintegral_mono (μ := B.infinity.law) (fun d => hae d hdepth)
  rw [h.depth_mean hc, h.depth_mean ha] at hle
  apply not_lt.mpr ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg a.nonneg)).mp hle)
  simp only [Profile.smul_apply, integral_const_mul]
  exact (div_lt_iff₀' hr).mp hbx

lemma sees_qi (e : B.infinity.Eval) : B.SeesConj qi e qiConj := by
  intro a ha
  have heq := ae_eq_of_ae_le_of_lintegral_le (ae_of_all B.infinity.law (h.qi_le ha))
    (by rw [h.depth_mean ha]; exact ENNReal.ofReal_ne_top)
    aemeasurable_const (by rw [h.depth_mean ha, lintegral_const, measure_univ, mul_one])
  have hp := Measure.eq_of_ae_eq heq ((h.contact qi).continuous_depth _ _) continuous_const
  refine (congrFun hp e).trans ?_
  rw [← h.depth_mean ha, h.arch_depth qi ((h.contact qi).cone ha), archMean_singleton qi conjugations_qi]

end Gaussian

section Higher
variable {F : GField}

/-- At least one point in support over the minus sheet. -/
lemma exists_minus (e : B.infinity.Eval) (g : qi ≤ F) :
    ∃ z ∈ (B.artin F).depthSupport e, res g z.2 = qiConj := by
  have ht : ((1, qiConj) : TimeGroup qi.G) ∈ (B.artin qi).depthSupport e := by
    rw [PrimeMotion.depthSupport_eq (h.sees_qi e)]
    refine mem_insert_of_mem _ ?_
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V,hV,hVo,hVz⟩ := mem_nhds_iff.mp hU
    exact (archLambda_pos _ hVo hVz (.inr rfl)).trans_le (measure_mono hV)
  rw [← h.support_res e g] at ht
  obtain ⟨z,hz,hz'⟩ := ht
  exact ⟨z,hz,congrArg Prod.snd hz'⟩

lemma exists_color (e : B.infinity.Eval) (g : qi ≤ F) :
    ∃ c ∈ conjugations F, ∀ z ∈ (B.artin F).depthSupport e, z.2 = 1 ∨ z.2 = c := by
  obtain ⟨x,hx,hxr⟩ := h.exists_minus e g
  have cx := (h.color_mem hx).resolve_left (by
    intro h1
    rw [h1, map_one] at hxr
    exact qiConj_ne_one hxr.symm)
  refine ⟨x.2,cx,fun z hz => ?_⟩
  rcases h.color_mem hz with ht|cz
  · exact Or.inl ht
  right
  by_contra hne
  have hm := mul_conjugations g cz cx hne
  exact (h.color_mem (h.mul F e hz hx)).elim hm.1 hm.2

omit h in
lemma qi_splits {c} (hc : c ∈ conjugations F) :
    ∃ f : qi.G →ₜ* F.G, f qiConj = c := by
  classical
  let k (d : qi.G) := if d = 1 then 1 else c
  have k1 : k 1 = 1 := ite_eq_left rfl
  have kq : k qiConj = c := ite_eq_right qiConj_ne_one
  have q2 : qiConj * qiConj = 1 :=
    mul_eq_one_iff_eq_inv.mpr (inv_of_mem_conjugations qiConj_mem).symm
  have km : ∀ x y, k (x*y) = k x * k y := by
    intro x y
    rcases qi_cases x with rfl|rfl
    · rw [one_mul, k1, one_mul]
    rcases qi_cases y with rfl|rfl
    · rw [mul_one, k1, mul_one]
    rw [q2,k1,kq]
    exact (mul_eq_one_iff_eq_inv.mpr (inv_of_mem_conjugations hc).symm).symm
  exact ⟨⟨⟨⟨k,k1⟩,km⟩,continuous_of_discreteTopology⟩,kq⟩

lemma exists_conj_of_qi (e : B.infinity.Eval) (g : qi ≤ F) :
    ∃ c ∈ conjugations F, B.SeesConj F e c := by
  obtain ⟨c,hc,hs⟩ := h.exists_color e g
  obtain ⟨f,hf⟩ := qi_splits hc
  refine ⟨c,hc,fun a ha => ?_⟩
  have ha' := (ha.pull f).pull (resC g)
  have he : (B.artin F).contactDepth e a =
      (B.artin F).contactDepth e ((a.pull f).pull (resC g)) := by
    apply (h.contact F).depth_eq_on_support e (h.finite F none) ha ha'
    rintro ⟨t,d⟩ hz
    change a (t,d) = a (t,f (res g d))
    rcases hs _ hz with rfl|rfl
    · rw [map_one, map_one]
    · rw [res_qi g hc, hf]
  rw [he, h.depth_pull e g (ha.pull f), h.sees_qi e _ (ha.pull f)]
  calc
    _ = ∫⁻ z, ENNReal.ofReal (a z) ∂((archLambda qiConj).map (TimeGroup.map f)) :=
        (lintegral_map a.measurable.ennreal_ofReal
          (map_continuous (TimeGroup.map f)).measurable).symm
    _ = _ := by rw [map_archLambda, hf]

lemma conj_spec (F : GField) (e : B.infinity.Eval) :
    B.conj F e ∈ conjugations F ∧ B.SeesConj F e (B.conj F e) := by
  refine Classical.epsilon_spec (p := fun c => c ∈ conjugations F ∧ B.SeesConj F e c) ?_
  obtain ⟨c,hc,hs⟩ := h.exists_conj_of_qi e (F := qi ⊔ F) le_sup_left
  exact ⟨_, res_mem_conjugations le_sup_right hc, h.sees_res e le_sup_right hs⟩

end Higher

section Detector

variable {F : GField} {c : F.G}

open Classical in
omit h in
lemma detector (hc : c ∈ conjugations F) :
    ∃ (a : Profile F.G), a.ContactTest ∧ ∃ r, 0 < r ∧ r < ∞ ∧
      ∀ d ∈ conjugations F,
        (∫⁻ z, ENNReal.ofReal (a z) ∂archLambda d) = if d = c then r else 0 := by
  let x : TimeGroup F.G := (Multiplicative.ofAdd 1,c)
  have hne : x ≠ 1 :=
    fun h => (one_ne_zero : (1:ℝ) ≠ 0) (congrArg (fun z => z.1.toAdd) h)
  obtain ⟨a,ha,hs,hax⟩ := ContactTest.exists_pos
    ((isOpen_discrete ({c} : Set F.G)).preimage continuous_snd) (by exact rfl) hne
  let r := ∫⁻ z, ENNReal.ofReal (a z) ∂archLambda c
  refine ⟨a,ha,r,?_,?_,?_⟩
  · refine (lintegral_pos_iff_support a.measurable.ennreal_ofReal).mpr ?_
    have hp := archLambda_pos c (isOpen_lt continuous_const ha.continuous)
      (show x ∈ {z | 0 < a z} from hax) (.inr rfl)
    exact hp.trans_le (measure_mono fun z hz => (ENNReal.ofReal_pos.mpr hz).ne')
  · exact ((finiteOffOne_archLambda c).integrable ha.continuous
      a.hasCompactSupport ha.off).lintegral_lt_top
  · intro d hd
    split
    · next e => rw [e]
    next hne =>
    have hc1 : c ≠ 1 := by
      rintro rfl
      rw [conjugations_one hc, mem_singleton_iff] at hd
      exact hne hd
    refine (lintegral_eq_zero_iff a.measurable.ennreal_ofReal).mpr ?_
    filter_upwards [archLambda_ae d] with z hz
    have hzt : z ∉ tsupport a := by
      intro ht
      have hzc : z.2 = c := hs ht
      rw [hzc] at hz
      exact hz.elim hc1 (Ne.symm hne)
    rw [image_eq_zero_of_notMem_tsupport hzt, ENNReal.ofReal_zero, Pi.zero_apply]

omit h in
lemma sees_uniq (e : B.infinity.Eval) (hc : c ∈ conjugations F) (hsc : B.SeesConj F e c)
    {d} (hd : d ∈ conjugations F) (hsd : B.SeesConj F e d) : c = d := by
  obtain ⟨a,ha,r,hr,_,h⟩ := detector hc
  by_contra hne
  have ht := h c hc
  rw [ite_eq_left rfl, ← hsc _ ha, hsd _ ha, h d hd, ite_eq_right (Ne.symm hne)] at ht
  exact hr.ne ht

lemma uniform (hc : c ∈ conjugations F) :
    IsOpen {e | B.conj F e = c} ∧
      B.infinity.law {e | B.conj F e = c} = (Nat.card (conjugations F) : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨a,ha,r,hr,hf,hd⟩ := detector hc
  let s := {e | B.conj F e = c}
  have he (e : B.infinity.Eval) :
      (B.artin F).contactDepth e a = s.indicator (fun _ => r) e := by
    rw [(h.conj_spec F e).2 _ ha, hd _ (h.conj_spec F e).1]
    rw [indicator]
    exact if_congr Iff.rfl rfl rfl
  have ho : IsOpen s := by
    have : s = {e | 0 < (B.artin F).contactDepth e a} := by
      ext e
      change e ∈ s ↔ 0 < (B.artin F).contactDepth e a
      rw [he, indicator]
      split
      · exact iff_of_true ‹_› hr
      · exact iff_of_false ‹_› (lt_irrefl _)
    rw [this]
    exact isOpen_lt continuous_const ((h.contact F).continuous_depth _ _)
  refine ⟨ho, ?_⟩
  have hm := h.arch_depth F ((h.contact F).cone ha)
  rw [funext he, lintegral_indicator ho.measurableSet, setLIntegral_const,
    archMean, lintegral_measureAvg, tsum_eq_single (⟨c,hc⟩ : conjugations F)] at hm
  · rw [hd c hc, ite_eq_left rfl, mul_comm r, ENNReal.mul_left_inj hr.ne' hf.ne] at hm
    exact hm
  · exact fun d hn => (hd d d.property).trans (ite_eq_right (fun he => hn (Subtype.ext he)))

end Detector

theorem law : B.ConjLaw where
  mem F e := (h.conj_spec F e).1
  sees F e := (h.conj_spec F e).2
  uniform _ := fun hc => (h.uniform hc).2
  res {F E} g e :=
    sees_uniq e (res_mem_conjugations g (h.conj_spec E e).1)
      (h.sees_res e g (h.conj_spec E e).2) (h.conj_spec F e).1 (h.conj_spec F e).2
  continuous F := continuous_def.mpr fun U _ => isOpen_iff_mem_nhds.mpr fun e he =>
    mem_of_superset ((h.uniform (h.conj_spec F e).1).1.mem_nhds (by exact rfl)) fun d h =>
      show B.conj F d ∈ U from h.symm ▸ (show B.conj F e ∈ U from he)

end Input
end Moment
end OAI.NumberTheory.Langlands.Base
