module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Tracks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Phase.Fold
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingBasic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.ProfileApprox

/-!
# Smooth packet approximation by compact cores

If a bounded nonnegative phase duration has a bounded measurable lift to the axis
with compact support, choose a compact core of its nonzero set. One can approximate
to the given tolerance by packets supported in any neighborhood of this core.
We control the strength (`x.R` times height), as needed for the triangle rule.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BSD.P3
open P2 WeilGroup

variable {p : Nat.Primes}
open Phase

namespace Implant

structure Density : Prop where
  approx (g : TimeAxis → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hn : ∀ x, 0 ≤ g x) (U : Set TimeAxis) (ho : IsOpen U) (h : tsupport g ⊆ U)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ s : Seam, 0 ≤ s ∧ s.Compact ∧ tsupport s ⊆ U ∧ ∀ x, |s x - g x| ≤ δ
  bump (K U : Set TimeAxis) (hk : IsCompact K) (hu : IsOpen U) (h : K ⊆ U) :
    ∃ s : Seam, 0 ≤ s ∧ s.Compact ∧ tsupport s ⊆ U ∧ ∀ x ∈ K, 1 ≤ s x

theorem density : Density := by
  constructor
  · intro g hg hc hn U ho h δ hd
    obtain ⟨s,hs,hsm,hc',ht,ha⟩ := Profile.exists_approx (f := g) hn hg hc hd ho h
    exact ⟨⟨s,hsm⟩,hs,hc',ht,fun x => (abs_sub_comm _ _).trans_le (ha x)⟩
  · intro K U hk hu h
    obtain ⟨s,hs,hsm,hc,ht,ha⟩ := Profile.exists_bump hk hu h
    exact ⟨⟨s,hsm⟩,hs,hc,ht,ha⟩

def Strength (g : TimeAxis → ℝ) (b : ℝ) : Prop :=
  ∀ x, x.R * g x ≤ b

variable {b c : ℝ} {g : TimeAxis → ℝ}

lemma Strength.mono (h : Strength g b) (k : b ≤ c) : Strength g c :=
  fun _ => (h _).trans k

lemma Strength.nonneg (h : Strength g b) (hn : ∀ x, 0 ≤ g x) : 0 ≤ b :=
  le_trans (mul_nonneg (TimeType.R_pos _).le (hn 1)) (h _)

lemma Strength.div (h : Strength g b) (x) : g x ≤ b / x.R :=
  (le_div_iff₀' x.R_pos).mpr (h x)

lemma ratio_continuous (b : ℝ) : Continuous (fun x : TimeAxis => b / x.R) :=
  continuous_const.div TimeType.continuous_R TimeType.R_ne_zero

lemma Strength.bounded (h : Strength g b) (hc : HasCompactSupport g) :
    ∃ M, 0 < M ∧ ∀ x, g x ≤ M := by
  obtain ⟨B,hB⟩ := (hc.image (ratio_continuous b)).bddAbove
  refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, fun x => ?_⟩
  by_cases hx : g x = 0
  · rw [hx]; exact le_max_of_le_right zero_le_one
  · exact (h.div x).trans (le_max_of_le_left (hB ⟨x, subset_tsupport g hx, rfl⟩))

structure Lift (f : Duration p) (g : TimeAxis → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ g x
  measurable : Measurable g
  compact : HasCompactSupport g
  strength : Strength g b
  eq : fold g =ᵐ[volume] f

variable {f : Duration p} {ε δ : ℝ}

lemma Lift.dominant (h : Lift f g b) :
    ∃ G : TimeAxis → ℝ, Continuous G ∧ HasCompactSupport G ∧ ∀ x, |g x| ≤ G x := by
  obtain ⟨M,hM,hm⟩ := h.strength.bounded h.compact
  obtain ⟨F,hF,-,hc,hn⟩ := exists_continuous_one_zero_of_isCompact h.compact
    isClosed_empty (disjoint_empty _)
  refine ⟨fun x => M * F x, continuous_const.mul F.continuous,
    hc.mul_left (f := fun _ => M), fun x => ?_⟩
  rw [abs_of_nonneg (h.nonneg x)]
  by_cases hx : g x = 0
  · rw [hx]; exact mul_nonneg hM.le (hn x).1
  · beta_reduce; rw [hF (subset_tsupport g hx), Pi.one_apply, mul_one]; exact hm x

lemma Lift.deckInt (h : Lift f g b) : DeckInt p g :=
  let ⟨_,G,hc,k⟩ := h.dominant
  (DeckInt.continuous G hc).mono h.measurable k

lemma Lift.integrable (h : Lift f g b) : Integrable g :=
  let ⟨_,G,hc,k⟩ := h.dominant
  (G.integrable_of_hasCompactSupport hc).mono' h.measurable.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using k x)

lemma Lift.duration_nonneg (h : Lift f g b) : 0 ≤ f := by
  rw [Duration.nonneg_iff]
  filter_upwards [h.eq] with q e
  rw [← e]; exact fold_nonneg h.nonneg _

private lemma l1_triangle {X : Type*} [MeasureSpace X] {a b c : X → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) :
    (∫ x, |a x - c x|) ≤ (∫ x, |a x - b x|) + ∫ x, |b x - c x| := by
  refine le_trans ?_ (integral_add ((ha.sub hb).abs) ((hb.sub hc).abs)).le
  exact integral_mono (ha.sub hc).abs ((ha.sub hb).abs.add (hb.sub hc).abs)
    fun _ => abs_sub_le ..

private lemma Lift.core (h : Lift f g b) (hε : 0 < ε) :
    ∃ K ⊆ Function.support g, IsCompact K ∧
      (∫ x, |K.indicator g x - g x|) < ε := by
  obtain ⟨M,hM,hm⟩ := h.strength.bounded h.compact
  have hs : volume (Function.support g) < ⊤ :=
    (measure_mono (subset_tsupport g)).trans_lt h.compact.measure_lt_top
  obtain ⟨K,hK,hc,hv⟩ := (measurableSet_support h.measurable).exists_isCompact_sdiff_lt hs.ne
    (ENNReal.ofReal_pos.mpr (div_pos hε hM)).ne'
  refine ⟨K,hK,hc,?_⟩
  let k := Function.support g \ K
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := k)]
  · refine (Real.le_norm_self _).trans_lt ((norm_setIntegral_le_of_norm_le_const
      (C := M) ((measure_mono sdiff_subset).trans_lt hs) ?_).trans_lt
      ((lt_div_iff₀' hM).mp (ENNReal.toReal_lt_of_lt_ofReal hv)))
    intro x hx
    simpa [hx.2, abs_of_nonneg (h.nonneg x)] using hm x
  · intro x hx
    by_cases h : x ∈ K
    · simp [h]
    · have : g x = 0 := by_contra fun k => hx ⟨k,h⟩
      simp [h,this]

private lemma clamp_error (a y z : ℝ) (ha : 0 ≤ a) (hz : a ≤ z) :
    |min z (max y 0) - a| ≤ |a - y| := by
  simp only [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_min_iff, le_max_iff, min_le_iff]
  have u := le_abs_self (a - y); have l := neg_le_abs (a - y)
  have := abs_nonneg (a - y)
  constructor
  · exact ⟨by linarith, .inl (by linarith)⟩
  · exact .inr (max_le (by linarith) (by linarith))

private lemma Lift.clamp (h : Lift f g b) {K V : Set TimeAxis}
    (hk : IsCompact K) (hv : IsCompact V) (hkv : K ⊆ interior V) (hε : 0 < ε) :
    ∃ a : TimeAxis → ℝ, Continuous a ∧ tsupport a ⊆ V ∧ (∀ x, 0 ≤ a x) ∧
      Strength a b ∧ (∫ x, |a x - K.indicator g x|) ≤ ε := by
  obtain ⟨χ,e₁,e₀,-,hr⟩ := exists_continuous_one_zero_of_isCompact hk
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hkv)
  have hi := h.integrable.indicator hk.measurableSet
  obtain ⟨y,-,hy,yc,yi⟩ := hi.exists_hasCompactSupport_integral_sub_le hε
  let a (x : TimeAxis) := min (χ x * (b/x.R)) (max (y x) 0)
  have hb (x : TimeAxis) := (h.nonneg x).trans (h.strength.div x)
  have hz (x : TimeAxis) := mul_nonneg (hr x).1 (hb x)
  have ha : Continuous a := (χ.continuous.mul (ratio_continuous _)).min (yc.max continuous_const)
  have asup : tsupport a ⊆ V := by
    apply closure_minimal _ hv.isClosed
    intro x hx
    by_contra hnot
    apply hx
    have hzero : χ x = 0 := e₀ (mt (@interior_subset _ _ _ x) hnot)
    simp [a,hzero]
  refine ⟨a, ha, asup, fun x => le_min (hz _) (le_max_right ..), ?_, ?_⟩
  · intro x
    rw [← le_div_iff₀' x.R_pos]
    exact le_trans (min_le_left ..) (mul_le_of_le_one_left (hb _) (hr _).2)
  · have hc : HasCompactSupport a := hv.of_isClosed_subset (isClosed_tsupport _) asup
    apply le_trans _ hy
    apply integral_mono ((ha.integrable_of_hasCompactSupport hc).sub hi).abs (hi.sub yi).norm
    intro x
    change |a x - K.indicator g x| ≤ ‖K.indicator g x - y x‖
    rw [Real.norm_eq_abs]
    refine clamp_error _ _ _ (indicator_nonneg (fun z _ => h.nonneg z) _) ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, e₁ hx, Pi.one_apply, one_mul]
      exact h.strength.div x
    · rw [indicator_of_notMem hx]; exact hz x

private lemma smooth (D : Density) {V : Set TimeAxis} (hv : IsCompact V)
    {a : TimeAxis → ℝ} (ha : Continuous a) (hn : ∀ x, 0 ≤ a x)
    (hs : tsupport a ⊆ interior V) (hb : Strength a b) (hε : 0 < ε) :
    ∃ s : Seam, 0 ≤ s ∧ s.Compact ∧ tsupport s ⊆ V ∧ Strength s (b+ε) ∧
      ∫ x, |s x - a x| ≤ ε := by
  have hV := hs.trans interior_subset
  have hc : HasCompactSupport a := hv.of_isClosed_subset (isClosed_tsupport _) hV
  obtain ⟨B,hB⟩ := (hv.image TimeType.continuous_R).bddAbove
  let M := max 1 (max B (volume.real V))
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  let δ := ε/M
  have hd := div_pos hε hM
  have eq : δ * M = ε := div_mul_cancel₀ _ hM.ne'
  obtain ⟨s,nn,c,k,e⟩ := D.approx a ha hc hn _ isOpen_interior hs _ hd
  have sz (x : TimeAxis) (hx : x ∉ V) : s x = 0 :=
    by_contra fun h => hx (interior_subset (k (subset_tsupport _ h)))
  refine ⟨s,nn,c,k.trans interior_subset,?_,?_⟩
  · intro x
    rw [← sub_add_cancel (s x) (a x), mul_add, add_comm b]
    apply add_le_add _ (hb x)
    by_cases hx : x ∈ V
    · rw [← eq,mul_comm δ]
      apply mul_le_mul_of_nonneg _ _ x.R_pos.le hd.le
      · exact le_max_of_le_right (le_max_of_le_left (hB ⟨x,hx,rfl⟩))
      · exact (le_abs_self _).trans (e x)
    · exact (mul_nonpos_of_nonneg_of_nonpos x.R_pos.le
        (sub_nonpos.mpr (by rw [sz x hx]; exact hn x))).trans hε.le
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)]
    · refine (Real.le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const
        (C := δ) hv.measure_lt_top (fun x _ => by simpa using e x)).trans ?_)
      exact (mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right ..)) hd.le).trans eq.le
    · intro x hx
      have az : a x = 0 := by_contra fun h => hx (hV (subset_tsupport _ h))
      simp [sz x hx, az]

private lemma Lift.mass (h : Lift f g b) : ∫ x, g x = mass f := by
  rw [← integral_fold p h.integrable, integral_congr_ae h.eq, Duration.mass_eq]

private lemma Lift.packet (h : Lift f g b) {s : Seam} (hc : s.Compact) (hn : 0 ≤ s)
    (hm : s.mu = P2.mass f) (he : (∫ x, |s x - g x|) < ε) :
    Packet f s ε := by
  refine ⟨hc, hn, hm, ?_⟩
  have hd := DeckInt.continuous (p := p) s.smooth.continuous hc.hasCompactSupport
  refine lt_of_eq_of_lt ?_ ((fold_L1 (hd.sub h.deckInt)
    (s.integrable.sub h.integrable)).trans_lt he)
  apply integral_congr_ae
  filter_upwards [h.eq] with q hq
  rw [fold_sub hd h.deckInt, hq]

private lemma Lift.normalize (h : Lift f g b) (hm : 0 < P2.mass f) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : Seam, s.Compact → 0 ≤ s → Strength s (b+δ) →
      (∫ x, |s x - g x|) < δ →
      ∃ t : Seam, Packet f t ε ∧ tsupport t ⊆ tsupport s ∧ Strength t (b+ε) := by
  let m := P2.mass f
  have hb := h.strength.nonneg h.nonneg
  let δ := min (ε/2) (m * ε / (b + ε + m))
  have hm' : 0 < m := hm
  have hden : 0 < b + ε + m := by positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have k : m * (b + δ) ≤ (b + ε) * (m - δ) := by
    have : δ * (b + ε + m) ≤ m * ε := (le_div_iff₀ hden).mp (min_le_right ..)
    linarith only [this]
  refine ⟨δ,hδ,fun s hc hn hs he => ?_⟩
  have he' : |s.mu - m| < δ := by
    rw [show m = ∫ x, g x from h.mass.symm, Profile.mu, ← integral_sub s.integrable h.integrable]
    exact lt_of_le_of_lt (norm_integral_le_integral_norm (μ := volume) (fun x => s x - g x)) he
  have hms : m - δ < s.mu := by linarith only [(abs_lt.mp he').1]
  have k' : m * (b + δ) < (b + ε) * s.mu :=
    k.trans_lt (mul_lt_mul_of_pos_left hms (by positivity))
  have hpos : 0 < s.mu :=
    pos_of_mul_pos_right ((mul_pos hm' (by positivity)).trans k') (by positivity)
  let r := m / s.mu
  have hr : 0 < r := div_pos hm' hpos
  have eq : r * s.mu = m := div_mul_cancel₀ _ hpos.ne'
  let t := r • s
  have tx (x) : t x = r * s x := rfl
  refine ⟨t,h.packet (hc.smul _) (smul_nonneg hr.le hn)
    (by rw [show t = _ from rfl, Seam.toProfile_smul, Profile.mu_smul, eq]) ?_, ?_, ?_⟩
  · have dt (x) : |t x - s x| = |r-1| * s x := by
      rw [tx, ← sub_one_mul, abs_mul, abs_of_nonneg (show 0 ≤ s x from hn x)]
    have de : (∫ x, |t x - s x|) < δ := by
      simp_rw [dt]
      rw [integral_const_mul, ← Profile.mu, ← abs_of_pos hpos, ← abs_mul, sub_one_mul, eq,
        abs_sub_comm]
      exact he'
    exact (l1_triangle t.integrable s.integrable h.integrable).trans_lt
      ((add_lt_add de he).trans_le (by have : δ ≤ ε/2 := min_le_left ..; linarith))
  · exact closure_mono fun x hx => fun hx' => hx (by rw [tx,hx',mul_zero])
  · intro x; rw [tx,mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (hs x) hr.le).trans ?_
    rw [show r = _ from rfl, div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact k'.le

theorem Lift.packet_core (D : Density) (h : Lift f g b) (hε : 0 < ε) :
    ∃ K ⊆ Function.support g, IsCompact K ∧ ∀ U, IsOpen U → K ⊆ U →
      ∃ s : Seam, Packet f s ε ∧ tsupport s ⊆ U ∧ Strength s (b+ε) := by
  have hm : 0 ≤ P2.mass f := by simpa using map_rel P2.mass h.duration_nonneg
  obtain hm|hm := hm.eq_or_lt
  · obtain rfl := (Duration.mass_eq_zero h.duration_nonneg).mp hm.symm
    refine ⟨∅,empty_subset _, isCompact_empty, fun _ _ _ => ⟨0,?_,?_,?_⟩⟩
    · exact ⟨.zero, le_rfl, by simp, by simpa [fold]⟩
    · change tsupport (0 : TimeAxis → ℝ) ⊆ _; simp
    · intro x
      simpa using add_nonneg (h.strength.nonneg h.nonneg) hε.le
  obtain ⟨δ,hd,norm⟩ := h.normalize hm hε
  have h' : 0 < δ / 3 := by positivity
  obtain ⟨K,hK,hc,herr⟩ := h.core h'
  refine ⟨K,hK,hc, fun U hu hku => ?_⟩
  obtain ⟨V,hv,-,hkv,hvu⟩ := exists_compact_closed_between hc hu hku
  obtain ⟨W,hw,-,hkw,hwv⟩ := exists_compact_closed_between hc isOpen_interior hkv
  obtain ⟨a,ha,has,hn,hb,he⟩ := h.clamp hc hw hkw h'
  obtain ⟨s,sn,sc,ss,sb,se⟩ := smooth D hv ha hn (has.trans hwv) hb h'
  have ac : HasCompactSupport a := hw.of_isClosed_subset (isClosed_tsupport _) has
  have ai : Integrable a := ha.integrable_of_hasCompactSupport ac
  have hsg : (∫ x, |s x - g x|) < δ := by
    apply lt_of_le_of_lt (l1_triangle s.integrable ai h.integrable)
    have he' := l1_triangle ai (h.integrable.indicator hc.measurableSet) h.integrable
    linarith only [se,he,herr,he']
  obtain ⟨t,tp,ts,tb⟩ := norm s sc sn (sb.mono (by linarith)) hsg
  exact ⟨t,tp,(ts.trans ss).trans hvu,tb⟩

theorem Lift.packet_in (D : Density) (h : Lift f g b) (hε : 0 < ε) {U : Set TimeAxis}
    (hu : IsOpen U) (k : Function.support g ⊆ U) :
    ∃ s : Seam, Packet f s ε ∧ tsupport s ⊆ U ∧ Strength s (b+ε) :=
  let ⟨_,hK,_,h⟩ := h.packet_core D hε; h U hu (hK.trans k)

end Implant
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
