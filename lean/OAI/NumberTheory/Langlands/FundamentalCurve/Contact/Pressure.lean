module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Overlap
public import OAI.NumberTheory.Langlands.FiberBand
public import OAI.NumberTheory.Langlands.Profile.Trim
public import OAI.NumberTheory.Langlands.Profile.Thin

/-!
# Sampling pressures

We build two kinds of arguments for lower erosion.
* A thin packet into a continuous target.
* A whole packet into a target with prescribed fiber mass (mixed erosion,
  both spots same). In this case parameters only depend on period, time
  span, and slack. This addresses (20.14-15), also by sector.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open _root_.MeasureTheory TimeGroup Filter Set _root_.Topology
open scoped ENNReal

variable {p L q C : ℝ}

def tileSpan (p : ℝ) := if p = 0 then 1 else p
def bandLength (p C : ℝ) := ∃ n : ℕ, C = n * tileSpan p

/-- Safe for time span L, with efficiency q, cost coefficient C. -/
structure SpanSafe (p L q C : ℝ) : Prop where
  eff : 0 < q
  pos : 0 < C
  band : bandLength p C
  safe : ∃ l, bandLength p l ∧ C * q ≤ l ∧
    ∀ t ∈ grid p, t ∈ Ico 0 l → L + t < C

lemma spanSafe_discrete (hp : 0 < p) (hL : L < p) : SpanSafe p L 1 p := by
  have hb : bandLength p p := ⟨1,by simp [tileSpan,hp.ne']⟩
  refine ⟨one_pos,hp,hb,p,hb,(mul_one _).le,fun t ht hl => ?_⟩
  by_cases he : t = 0
  · simpa [he]
  exact (hl.2.not_ge (by simpa [abs_of_nonneg hl.1] using grid_dist hp ht he)).elim

lemma exists_spanSafe (hp : 0 ≤ p) (L : ℝ) (hq : 0 < q) (hq' : q < 1) :
    ∃ C, SpanSafe p L q C := by
  have h : 0 < tileSpan p := by unfold tileSpan; split <;> grind
  have ex (b : ℝ) : ∃ c, bandLength p c ∧ 0 < c ∧ b ≤ c := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max 0 b / tileSpan p)
    rw [div_lt_iff₀ h, max_lt_iff] at hn
    exact ⟨_,⟨n,rfl⟩,hn.1,hn.2.le⟩
  obtain ⟨c,hc,hc0,hL⟩ := ex L
  obtain ⟨l,hl,hl0,hle⟩ := ex (c*q / (1-q))
  rw [div_le_iff₀ (by linarith)] at hle
  refine ⟨c+l,hq,by positivity,?_,l,hl,by linarith,
    fun t _ ht => add_lt_add_of_le_of_lt hL ht.2⟩
  obtain ⟨n,rfl⟩ := hc
  obtain ⟨m,rfl⟩ := hl
  exact ⟨n+m,by rw [Nat.cast_add,add_mul]⟩

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma bandLength.unitBand {D : ClosedSubgroup (TimeGroup G)} (hp : HasPeriod D p)
    (h : bandLength p C) : UnitBand D C := by
  obtain ⟨n,rfl⟩ := h
  use n
  obtain rfl|h := hp.nonneg.eq_or_lt
  · simp [tileSpan,hp.span_zero]
  · simp [tileSpan,h.ne',hp.span_pos h]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

omit [BorelSpace G] in
lemma eventually_erodes_trim {E : Profile G} (h : Continuous E) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ A in Profile.thin G, Erodes A (E.trim r) E := by
  let S : Set (TimeGroup G × TimeGroup G) := {p | r/2 + (E p.2 - r) / scale p.1 < E (p.1 * p.2)}
  have hs : IsOpen S := isOpen_lt
    (continuous_const.add (((h.comp continuous_snd).sub continuous_const).div
      (continuous_scale.comp continuous_fst) (fun _ => (scale_pos _).ne')))
    (h.comp continuous_mul)
  obtain ⟨U,V,hU,_,h1,hV,hle⟩ := generalized_tube_lemma
    (isCompact_singleton (x := 1)) E.hasCompactSupport hs (by
      rintro ⟨_,z⟩ ⟨rfl : _ = 1,_⟩
      change _ < E (1*z)
      simp
      linarith)
  filter_upwards [Profile.eventually_thin_mem (hU.mem_nhds (singleton_subset_iff.mp h1))
    (half_pos hr)] with A hA a z ha hz
  have := @hle (a,z)
    ⟨(Profile.thin_one.mp hA).1 ha.ne',hV (subset_tsupport _ (hz.trans_le (E.trim_le _ _)).ne')⟩
  exact (add_le_add (hA.2 a) (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr (E.trim_pos hz))
    (scale_pos _).le)).trans (le_of_lt this)

variable [CompactSpace G] [SecondCountableTopology G]
  {X : Type*} [TopologicalSpace X] [T2Space X] [MulAction (TimeGroup G) X] [ContinuousSMul (TimeGroup G) X]
  {x y : X}

lemma exists_trim_fiber {E : Profile G} {t : ℝ} (ht : 0 ≤ t) (h : t < E.fiber x y) :
    ∃ r > 0, t < (E.trim r).fiber x y := by
  by_cases hy : y ∈ MulAction.orbit (TimeGroup G) x
  · obtain ⟨z,rfl⟩ := hy
    let μ := (beta (stab G x)).map (fun d => z * (d.1))
    have he (F : Profile G) : F.fee μ = ENNReal.ofReal (F.fiber x (z • x)) := by
      rw [F.ofReal_fiber, Profile.fee, lintegral_map F.measurable.ennreal_ofReal (by fun_prop)]
    obtain ⟨r,hr,h⟩ := E.exists_fee_trim (show ENNReal.ofReal t < E.fee μ by
      rw [he]; exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt h)).mpr h)
    rw [he] at h
    exact ⟨r,hr,lt_of_not_ge (fun he => h.not_ge (ENNReal.ofReal_le_ofReal he))⟩
  · rw [E.fiber_off _ _ hy] at h
    exact (ht.not_gt h).elim

variable [MeasurableSpace X] [BorelSpace X]

lemma SpanSafe.pressure (hs : SpanSafe p L q C) (hp : HasPeriod (stab G x) p)
    {A : Profile G} {t u : ℝ} (ht : 0 ≤ t) {s : X → ℝ} (hm : Measurable s) (hn : 0 ≤ s)
    {b : ℝ} (hb : ∀ y, s y ≤ b)
    (hA : ∀ a, 0 < A a → a.1.toAdd ∈ Icc u (u+L) ∧ C * A a + t/(q * scale a) ≤ s (a • x)) :
    ∃ E U : Profile G, A ≤ E ∧ E.fiber x = (MulAction.orbit (TimeGroup G) x).indicator s ∧
      U.fiber x x = t ∧ Erodes A U E := by
  have hC := hs.pos
  have hq := hs.eff
  obtain ⟨E,hE⟩ := Profile.exists_onBand (G := G) x u C (hm.div_const C)
    (fun _ => div_nonneg (hn _) hC.le)
    (fun _ => div_le_div_of_nonneg_right (hb _) hC.le)
  obtain ⟨l,hl,hle,hsafe⟩ := hs.safe
  have hl0 : 0 < l := (mul_pos hC hq).trans_le hle
  obtain ⟨U,hU⟩ := Profile.exists_onBand (G := G) x 0 l
    (show Measurable (fun _ : X => t/l) from measurable_const)
    (fun _ => div_nonneg ht hl0.le) (fun _ => le_rfl)
  let U' := U.restrict ((measurableSet_singleton x).preimage
    (show Measurable (fun z : TimeGroup G => z • x) by fun_prop))
  have aux (a z) (ha : 0 < A a) (hz : z ∈ stab G x) (hlz : z.1.toAdd ∈ Ico 0 l) :
      A a + (t/l) / scale a ≤ E (a * z) := by
    obtain ⟨⟨ha1,ha2⟩,ha⟩ := hA a ha
    have hmem : a.1.toAdd + z.1.toAdd ∈ Ico u (u+C) := by
      have := hsafe z.1.toAdd (hp.mem_grid ⟨z,hz⟩ : z.1.toAdd ∈ _) hlz
      constructor
      · exact ha1.trans (le_add_of_nonneg_right hlz.1)
      · linarith
    have he : E (a*z) = s (a • x)/C := by
      rw [hE, indicator_of_mem (show (a*z).1.toAdd ∈ Ico u (u+C) from hmem)]
      simp [mul_smul, (show z • x = x from hz)]
    rw [he, le_div_iff₀' hC, mul_add]
    refine (add_le_add le_rfl ?_).trans ha
    rw [← div_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (scale_pos _).le
    rw [← mul_div_assoc, div_le_div_iff₀ hl0 hq]
    simpa [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left hle ht
  refine ⟨E,U',?_,?_,?_,?_⟩
  · intro a
    rcases (A.nonneg_apply a).eq_or_lt with ha|ha
    · rw [← ha]; exact E.nonneg _
    · have := aux a 1 ha (one_smul _ _) ⟨le_rfl,hl0⟩
      rw [mul_one] at this
      exact (le_add_of_nonneg_right (div_nonneg (div_nonneg ht hl0.le) (scale_pos _).le)).trans this
  · rw [Profile.fiber_onBand hp u (hs.band.unitBand hp) (fun y => s y/C) hE]
    simp [mul_div_cancel₀ _ hC.ne']
  · have he := Profile.fiber_onBand hp 0 (hl.unitBand hp) (fun _ => t/l) hU
    rw [show U' = _ from rfl, Profile.fiber_restrict _ x (measurableSet_singleton _),
      indicator_of_mem (mem_singleton x), he, indicator_of_mem (MulAction.mem_orbit_self x)]
    exact mul_div_cancel₀ _ hl0.ne'
  · intro a z ha
    by_cases hz : z • x = x
    · by_cases hm : z.1.toAdd ∈ Ico 0 l
      · simpa [U', hz, hU z, hm] using (fun _ : 0 < t/l => aux a z ha hz hm)
      · simp [U', hz, hU z, hm]
    · simp [U',hz]

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact
