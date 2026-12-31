module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Kite
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import OAI.ArithmeticGeometry.Langlands.IntegerMap
import Mathlib.Algebra.CharZero.Infinite

/-!
# Density condition and its use

To harvest several disjoint tags at once we probe up at a much higher
frequency scale. The probes charge split primes moving any of the
bands to cover a given probe band.

Here we do the numerical side of the
analysis (enough prime weight).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open ArithmeticGeometry.Langlands

open Filter MeasureTheory NumberField Thin
open scoped Topology ENNReal RealInnerProductSpace
open Real (log exp)

set_option autoImplicit false

structure Clear (F : GField) (p : Nat.Primes) : Prop where
  uniform (σ : F →+* Cp p) : ∃ π, AinfOrder.Uniform σ π 1
  residue (σ : F →+* Cp p) (x : 𝓞 F) :
    ∃ n : ℤ, n ∈ Set.Ico 0 (p.val : ℤ) ∧ ‖σ x - n‖ < 1

def Rain (F : GField) : Prop :=
  ∀ ⦃a b k : ℝ⦄, 0 < a → a < b → k < (b-a)/F.d →
    ∀ᶠ t in atTop, ∃ S : Finset Nat.Primes,
      (∀ p ∈ S, Clear F p ∧ (p.val : ℝ) ∈ Set.Ioo (a*t) (b*t)) ∧
      k*t ≤ ∑ p ∈ S, log p.val

lemma degree_pos (F : GField) : 0 < (F.d : ℝ) := by exact_mod_cast F.d_pos


lemma Rain.large {F} (h : Rain F) (n : ℝ) :
    ∃ p, Clear F p ∧ n < p.val := by
  obtain ⟨k,hk,hk'⟩ := exists_between
    (div_pos (sub_pos.mpr (by norm_num : (1:ℝ)<2)) (degree_pos F))
  obtain ⟨t,⟨S,hs,hw⟩,ht⟩ := ((h one_pos (by norm_num) hk').and
    (eventually_gt_atTop (max 0 n))).exists
  obtain ⟨ht,ht'⟩ := max_lt_iff.mp ht
  obtain ⟨p,hp⟩ : S.Nonempty := by
    by_contra! bad
    simp [bad] at hw
    exact (mul_pos hk ht).not_ge hw
  exact ⟨p,(hs p hp).1,ht'.trans (by simpa using (hs p hp).2.1)⟩

/-- Translating the old band by the prime covers a target band. -/
def Band.hits (B : Band) (p : Nat.Primes) (u v : ℝ) :=
  p.val * B.a ≤ u ∧ v ≤ p.val * B.b

variable {F : GField}

lemma Rain.fund (h : Rain F) (B : Band) {k} (hk : k < B.breadth / F.d) :
    ∀ᶠ r in 𝓝 (1:ℝ), ∀ᶠ t in atTop, ∃ S : Finset Nat.Primes,
      (∀ p ∈ S, Clear F p ∧ B.hits p (r*t) t) ∧ k*t ≤ ∑ p ∈ S, log p.val := by
  let a := 1/B.b
  have ha : 0 < a := one_div_pos.mpr B.hb
  have ha' : a < 1/B.a := one_div_lt_one_div_of_lt B.ha B.lt
  have hr : Tendsto (fun r => r/B.a) (𝓝 (1:ℝ)) (𝓝 (1/B.a)) :=
    tendsto_id.div_const _
  filter_upwards [hr.eventually (lt_mem_nhds ha'),
    ((hr.sub_const a).div_const F.d).eventually (lt_mem_nhds hk)] with r hr hk
  filter_upwards [h ha hr hk] with t ht
  obtain ⟨S,g,k⟩ := ht
  refine ⟨S, fun p hp => ⟨(g p hp).1,?_,?_⟩,k⟩
  · rw [← le_div_iff₀ B.ha,mul_div_right_comm]
    exact (g p hp).2.2.le
  · rw [← div_le_iff₀ B.hb, ← one_div_mul_eq_div]
    exact (g p hp).2.1.le

structure FieldList (I : Type) where
  band : I → Band
  m : I → ℕ
  disjoint (i j : I) : i ≠ j → (band i).b ≤ (band j).a ∨ (band j).b ≤ (band i).a

namespace FieldList

variable {I : Type} (r : FieldList I)

lemma unique {p : Nat.Primes} {u v} (hu : u < v) {i j}
    (hi : (r.band i).hits p u v) (hj : (r.band j).hits p u v) :
    i = j := by
  have hp : 0 ≤ (p.val : ℝ) := by positivity
  by_contra ne
  rcases r.disjoint _ _ ne with l | l
  · exact hu.not_ge (hi.2.trans ((mul_le_mul_of_nonneg_left l hp).trans hj.1))
  · exact hu.not_ge (hj.2.trans ((mul_le_mul_of_nonneg_left l hp).trans hi.1))


open scoped Classical in
def flush (p : Nat.Primes) (u v : ℝ) : ℝ :=
  if h : ∃ i, (r.band i).hits p u v then r.m h.choose * log p.val else 0

lemma flush_hit {p} {u v} (hu : u < v) {i} (hi : (r.band i).hits p u v) :
    r.flush p u v = r.m i * log p.val := by
  have h : ∃ i, (r.band i).hits p u v := ⟨_,hi⟩
  rw [flush,dite_eq_left h,r.unique hu h.choose_spec hi]

lemma flush_nonneg (p u v) : 0 ≤ r.flush p u v := by
  unfold flush
  split
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le))
  · exact le_rfl

/-- The target band is funded at rate c by its hitting primes. -/
def Wet (F : GField) (u v c : ℝ) :=
  ∃ S : Finset Nat.Primes,
    (∀ p ∈ S, Clear F p ∧ ∃ i, (r.band i).hits p u v) ∧
    c*v ≤ ∑ p ∈ S, r.flush p u v

variable [Fintype I]

def rate (F : GField) :=
  ∑ i, r.m i * ((r.band i).breadth / F.d)


lemma wet (h : Rain F) {c : ℝ} (hc : c < r.rate F) :
    ∃ s : ℝ, 1 < s ∧ ∀ᶠ t in atTop, r.Wet F t (s*t) c := by
  classical
  have sel : ∀ᶠ u in 𝓝[<] (1:ℝ), u < 1 := self_mem_nhdsWithin
  obtain ⟨z,hz,hzc⟩ : ∃ z, z < (1:ℝ) ∧ c < r.rate F * z := by
    have hz : Tendsto (fun z => r.rate F * z) (𝓝[<] (1:ℝ)) (𝓝 (r.rate F)) := by
      simpa using tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Iio (1:ℝ)) (a := (1:ℝ)) (tendsto_id.const_mul (r.rate F))
    exact (sel.and (hz.eventually (lt_mem_nhds hc))).exists
  let k i := (r.band i).breadth / F.d * z
  have get i := h.fund (r.band i) (k := k i)
    (mul_lt_of_lt_one_right (div_pos (r.band i).breadth_pos (degree_pos F)) hz)
  obtain ⟨u,hu,hu',g⟩ := (sel.and
    (((eventually_gt_nhds zero_lt_one).and (eventually_all.mpr get)).filter_mono
      nhdsWithin_le_nhds) :
      ∀ᶠ u in 𝓝[<] (1:ℝ), _).exists
  have hs := (one_lt_inv₀ hu').mpr hu
  refine ⟨u⁻¹,hs,?_⟩
  have ten : Tendsto (fun t => u⁻¹ * t) atTop atTop :=
    tendsto_id.const_mul_atTop (zero_lt_one.trans hs)
  filter_upwards [ten.eventually (eventually_all.mpr g), eventually_gt_atTop 0] with t g ht
  have lt := lt_mul_of_one_lt_left ht hs
  simp_rw [mul_inv_cancel_left₀ hu'.ne'] at g
  choose S g w using g
  refine ⟨Finset.univ.biUnion S,fun p hp => ?_,?_⟩
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact ⟨(g i p hi).1, i,(g i p hi).2⟩
  refine (mul_le_mul_of_nonneg_right hzc.le (ht.trans lt).le).trans ?_
  rw [Finset.sum_biUnion, rate, Finset.sum_mul, Finset.sum_mul]
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_assoc _ _ z, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (w i) (Nat.cast_nonneg _)).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p hp => (r.flush_hit lt (g i p hp).2).symm)
  · exact fun i _ j _ ne => Finset.disjoint_left.mpr fun p hi hj =>
      ne (r.unique lt (g i p hi).2 (g j p hj).2)


end FieldList

private lemma norm_unit (x : 𝓞 F) :
    ∀ᶠ t : ℝ in atTop, ∀ p : Nat.Primes, t < p.val → ∀ σ : F →+* Cp p,
      ‖σ x‖ < 1 → x = 0 := by
  let n := Ideal.absNorm (Ideal.span {x})
  filter_upwards [eventually_ge_atTop (n : ℝ)] with t ht p hp σ h
  by_contra hx
  have hn : 0 < n :=
    Nat.pos_of_ne_zero (mt (Ideal.absNorm_eq_zero_iff.trans
      Ideal.span_singleton_eq_bot).mp hx)
  obtain ⟨y,hxy⟩ : x ∣ n := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem _)
  have eq : (n : Cp p) = σ x * σ y := by
    simpa using congrArg (σ.comp (algebraMap (𝓞 F) F)) hxy
  have cop : p.val.Coprime n := p.prop.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hn (by exact_mod_cast ht.trans_lt hp))
  have norm := norm_algebraMap (Cp p) (n : Padic p)
  rw [map_natCast,norm_one,mul_one,Padic.norm_natCast_eq_one_iff.mpr cop,eq,norm_mul] at norm
  exact h.not_ge (norm.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_integer_le_one σ y)))

def ReadsOff {L : Type} (p : Nat.Primes) (y : L → 𝓞 F) : Prop :=
  ∀ σ : F →+* Cp p, ∃ z : L → ℤ,
    info y = info z ∧ (∀ l, z l ∈ Set.Ico 0 (p.val : ℤ)) ∧
      ∃ d > 0, ∀ l, Grade (σ (y l) - z l) d

lemma Rain.read {L : Type} [Finite L] (h : Rain F) (y : L → 𝓞 F) :
    ∃ p, ReadsOff p y := by
  obtain ⟨t,ht⟩ := (eventually_all.mpr fun l =>
    eventually_all.mpr fun j => norm_unit (y l - y j)).exists
  obtain ⟨p,c,hp⟩ := h.large t
  refine ⟨p,fun σ => ?_⟩
  choose z zi zg using c.residue σ
  refine ⟨z ∘ y, le_antisymm ((info_le ..).mpr (fun l j e => ?_)) (info_map_le ..),
    fun l => zi _, ?_⟩
  · apply sub_eq_zero.mp (ht l j p hp σ ?_)
    dsimp at e
    change ‖σ ((y l : F) - (y j : F))‖ < _
    rw [map_sub, ← sub_add_sub_cancel _ (z (y l) : Cp p)]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (zg _) ?_)
    rw [norm_sub_rev,e]; exact zg _
  have get (l : L) : ∀ᶠ d in 𝓝[>] (0:ℝ), Grade (σ (y l) - (z ∘ y) l) d := by
    have g := zg (y l)
    have ten : Tendsto (fun d => exp (-d)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa using! (Real.continuous_exp.tendsto _).comp (tendsto_id.mono_left
        (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).neg
    exact ten.eventually (eventually_ge_nhds g)
  exact ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (eventually_all.mpr get)).exists


end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
