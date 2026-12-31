module

public import OAI.NumberTheory.Langlands.BLine.Sample
import OAI.NumberTheory.Langlands.BLine.PSHBasic

/-!
# One-pole tests and rigidity

We use a shorter barrier proof for the case we need of P5 Lemma axes:rigidity
(samples at branch depth/depth bounded). Instead of summing slope deficits,
depress the global slope bound by a single capped-potential barrier. This
strictly improves it through any bounded depth. Sending the pole to infinity
gives a global improvement.
-/

public section
namespace OAI.NumberTheory.Langlands.BLine

open Filter Topology

variable {K : Type*} [NontriviallyNormedField K]
  [IsUltrametricDist K]
  {s : Scale} {z a : K}

namespace Potential

variable {d L : ℝ} (p : Potential K s L d)

theorem pos (hd : 0 < d) {x : BLine K} (hx : x ∈ s.band 0) : 0 < p.u x :=
  (lt_min hx.2 hd).trans_le (p.ge _ hx)

theorem v_eq {x : BLine K} (hx : x ∈ s.band 0) (h : d < p.u x) : s.v x = d := by
  by_contra he
  rw [p.off x hx he] at h
  exact h.not_ge (min_le_right ..)

theorem low {x : BLine K} (hx : x ∈ s.band 0) (h : s.v x < d) : p.u x = s.v x :=
  (p.off x hx h.ne).trans (min_eq_left h.le)

variable [IsAlgClosed K]

private theorem cap {M : ℝ} (hM : 0 < M) (hd : 0 < d) (g : K → ℝ)
    (hbound : ∀ z, pt z ∈ s.band 0 → g z ≤ M * p.u (pt z))
    (hgood : ∀ x ∈ s.band 0, p.u x = L → ∀ᶠ y in x.cn, g y ≤ 0)
    (hpsh : ∀ x ∈ s.band 0, p.u x < L → WPSHAt x g)
    (hz : pt z ∈ s.band 0) : g z ≤ 0 := by
  refine s.chamber z hz le_rfl {x | p.u x < L} ?_ ?_ ?_ ?_
  · intro x hx
    rcases (p.le x hx).eq_or_lt with h|h
    · exact .inr (hgood x hx h)
    · exact .inl (p.cont x hx (gt_mem_nhds h))
  · intro B hzB hB hU h hh hb
    have hOn : WPSHOn B.set g := fun x hx => hpsh x (hB hx) (hU hx)
    rw [zero_add]
    exact hOn.boundPSH.compare B (fun _ h => h) h hh hb z hzB
  · exact ⟨M * L, fun y hy => (hbound y hy).trans
      (mul_le_mul_of_nonneg_left (p.le _ hy) hM.le)⟩
  · intro ε hε
    refine ⟨min d (ε/M), lt_min hd (div_pos hε hM), ?_⟩
    intro y hy hv
    obtain ⟨hv, hv'⟩ := lt_min_iff.mp hv
    exact (hbound y hy).trans (by rw [p.low hy hv]; exact (le_div_iff₀' hM).mp hv'.le)

/-- If a nonpositive WPSH function is ≤ `-c*L` on a collar of the cap locus,
it is ≤ `-c*u` everywhere on the punctured disk. -/
theorem depression [CompleteSpace K] (hd : 0 < d) {c : ℝ} (hc : 0 < c) {f : K → ℝ}
    (hf : WPSHOn (s.band 0) f) (hle : ∀ z, pt z ∈ s.band 0 → f z ≤ 0)
    (hcap : ∀ x ∈ s.band 0, p.u x = L → ∀ᶠ y in x.cn, f y ≤ -(c*L))
    (hz : pt z ∈ s.band 0) : f z ≤ -(c * p.u (pt z)) := by
  rw [← zero_sub, le_sub_iff_add_le]
  refine p.cap hc hd (fun z => f z + c * p.u (pt z))
    (fun z hz => add_le_of_nonpos_left (hle z hz)) ?_ ?_ hz
  · intro x hx he
    filter_upwards [hcap x hx he, tendsto_pt_cn x ((s.isOpen_band _).mem_nhds hx)] with y hy hy'
    rw [← zero_sub, le_sub_iff_add_le] at hy
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (p.le _ hy') hc.le)).trans hy
  · intro x hx hl
    exact (hf x hx).add ((p.harm x hx hl).const_mul c).wpshAt

end Potential

namespace Scale

private theorem deep_pole (ha : pt a ∈ s.band 0) {V : Set K} (hV : V ∈ 𝓝 a) :
    ∃ L > 0, ∃ p : Potential K s L (s.v (pt a)),
      ∀ x ∈ s.band 0, p.u x = L → ∀ᶠ y in x.cn, y ∈ V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hV
  let q := s.dep r + 1
  obtain ⟨L, hL⟩ := exists_gt (max q (s.v (pt a)))
  obtain ⟨hq, hd⟩ := max_lt_iff.mp hL
  have hn : 0 < ‖a‖ := by simpa using ha.1
  have he : ‖a‖ = s.rad (s.v (pt a)) := by
    rw [v_pt, dep, rad, mul_neg, neg_neg, mul_div_cancel_left₀ _ s.pos.ne', Real.exp_log hn]
  refine ⟨L, ha.2.trans hd, s.poles (fun _ : Unit => a) (fun _ => he) hd.le, ?_⟩
  intro x _ hx
  have h := (s.le_poles_iff _ _ _ x le_rfl).mp hx.ge
  simp only [Fintype.prod_unique, Fintype.card_unique, pow_one] at h
  have hlt : s.rad L < r :=
    lt_of_not_ge fun h => hq.not_ge ((s.dep_rad _).symm.trans_le
      ((s.dep_le hr h).trans (le_add_of_nonneg_right zero_le_one)))
  filter_upwards [tendsto_pt_cn x ((continuous_eval a).continuousAt
    (gt_mem_nhds (h.trans_lt hlt)))] with y hy using hball hy

variable [IsAlgClosed K]

/-- A homogeneous test of at most linear upper growth is nonpositive
if so on any classical open patch. -/
theorem patch {f : K → ℝ → ℝ}
    (hf : ∀ x ∈ s.band 0, ∀ w, HarmAt x w → 0 < extend w x →
      WPSHAt x (fun y => f y (w y)))
    (hbound : ∃ M : ℝ, ∀ z, pt z ∈ s.band 0 → ∀ t > 0, f z t ≤ M*t)
    (ha : pt a ∈ s.band 0)
    (hne : ∀ᶠ y in 𝓝 a, ∀ t > 0, f y t ≤ 0)
    (hz : pt z ∈ s.band 0) {t : ℝ} (ht : 0 < t) : f z t ≤ 0 := by
  obtain ⟨L, _, p, hp⟩ := deep_pole ha hne
  obtain ⟨M, hM⟩ := hbound
  let c := t / p.u (pt z)
  have hpz := p.pos ha.2 hz
  have hc : 0 < c := div_pos ht hpz
  have hw {x} (hx : x ∈ s.band 0) : 0 < c * p.u x := mul_pos hc (p.pos ha.2 hx)
  rw [← div_mul_cancel₀ t hpz.ne']
  apply p.cap (mul_pos ((abs_nonneg M).trans_lt (lt_add_one _)) hc) ha.2
    (fun y => f y (c*p.u (pt y))) _ _ _ hz
  · intro y hy
    rw [mul_assoc]
    exact (hM y hy _ (hw hy)).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self M).trans (lt_add_one _).le) (hw hy).le)
  · intro x hx he
    filter_upwards [hp x hx he, tendsto_pt_cn x ((s.isOpen_band _).mem_nhds hx)]
      with y hy hy' using hy _ (hw hy')
  · intro x hx hlt
    apply hf x hx (fun y => c*p.u (pt y)) ((p.harm x hx hlt).const_mul c)
    exact (hw hx).trans_eq (extend_eq_of_tendsto
      (((p.cont x hx).tendsto.comp (tendsto_pt_cn x)).const_mul c)).symm

variable [CompleteSpace K]

/-- Touching zero at one classical point implies equality. -/
theorem touch {f : K → ℝ} (hf : WPSHOn (s.band 0) f)
    (hle : ∀ z, pt z ∈ s.band 0 → f z ≤ 0)
    (ha : pt a ∈ s.band 0) (he : f a = 0)
    (hz : pt z ∈ s.band 0) : f z = 0 := by
  apply (hle z hz).eq_or_lt.resolve_right
  intro hn
  obtain ⟨b, hb, hb'⟩ := exists_between hn
  obtain ⟨L, hL, p, hp⟩ := deep_pole hz ((hf _ hz).upper_pt _ hb)
  have hc : 0 < -b/L := div_pos (neg_pos.mpr hb') hL
  have hfa := p.depression hz.2 hc hf hle
    (fun x hx he => by
      rw [div_mul_cancel₀ _ hL.ne', neg_neg]
      exact (hp x hx he).mono fun y hy => le_of_lt hy) ha
  rw [he, Left.nonneg_neg_iff] at hfa
  exact (mul_pos hc (p.pos hz.2 ha)).not_ge hfa

/-- Uniform-depth rigidity principle. To bound the slope by c answer each
challenge `b > c` with potential poles at arbitrarily high depths d,
with cap L at most a constant times d, witnessing `f ≤ b*d` above
some threshold strictly below the cap. -/
theorem rigidity {f : K → ℝ} (hf : WPSHOn (s.band 0) f)
    (hbound : ∃ M : ℝ, ∀ z, pt z ∈ s.band 0 → f z ≤ M * s.v (pt z))
    (c : ℝ)
    (hpoles : ∀ b > c, ∃ C > (0 : ℝ), ∀ D > 0,
      ∃ d > D, ∃ L ≤ C*d, ∃ p : Potential K s L d,
        d < L ∧ ∃ r < L, ∀ y, pt y ∈ s.band 0 → r < p.u (pt y) → f y ≤ b*d)
    (hz : pt z ∈ s.band 0) : f z ≤ c * s.v (pt z) := by
  obtain ⟨M₀, hbound⟩ := hbound
  let S := {u : ℝ | ∃ y, pt y ∈ s.band 0 ∧ u * s.v (pt y) ≤ f y}
  let M := sSup S
  have hbdd : BddAbove S := by
    use M₀
    rintro u ⟨y, hy, h⟩
    exact le_of_mul_le_mul_right (h.trans (hbound y hy)) hy.2
  have hM y (hy : pt y ∈ s.band 0) : f y ≤ M * s.v (pt y) :=
    (div_le_iff₀ hy.2).mp (le_csSup hbdd ⟨y, hy, (div_mul_cancel₀ _ hy.2.ne').le⟩)
  suffices M ≤ c from (hM z hz).trans (mul_le_mul_of_nonneg_right this hz.2.le)
  by_contra! hmc
  obtain ⟨b, hb, hb'⟩ := exists_between hmc
  obtain ⟨C, hC, hp⟩ := hpoles b hb
  have hc : 0 < (M-b)/C := div_pos (sub_pos.mpr hb') hC
  suffices M ≤ M - (M-b)/C from (sub_lt_self _ hc).not_ge this
  refine csSup_le (show S.Nonempty from ⟨_, z, hz, (div_mul_cancel₀ _ hz.2.ne').le⟩) ?_
  rintro u ⟨y, hy, h⟩
  obtain ⟨d, hd, L, hL, p, hL', r, hr, hcap⟩ := hp _ hy.2
  have hdep : f y - M * s.v (pt y) ≤ -((M-b)/C * p.u (pt y)) := by
    refine p.depression (f := fun x => f x - M*s.v (pt x)) (hy.2.trans hd) hc
      (fun x hx => ?_) (fun x hx => sub_nonpos.mpr (hM x hx)) ?_ hy
    · exact (hf x hx).add ((s.harm hx.1).const_mul M).neg.wpshAt
    · intro x hx he
      have ht : max d r < p.u x := he.symm ▸ max_lt hL' hr
      filter_upwards [tendsto_pt_cn x ((s.isOpen_band _).mem_nhds hx),
        tendsto_pt_cn x ((p.cont x hx) (lt_mem_nhds ht))] with t ht₁ ht₂
      obtain ⟨ht₂, ht₃⟩ := max_lt_iff.mp (show max d r < p.u (pt t) from ht₂)
      refine le_trans ?_ (neg_le_neg (mul_le_mul_of_nonneg_left hL hc.le))
      rw [p.v_eq ht₁ ht₂, ← mul_assoc, div_mul_cancel₀ _ hC.ne', sub_mul, neg_sub]
      exact sub_le_sub_right (hcap t ht₁ ht₃) _
  refine le_of_mul_le_mul_right (h.trans ?_) hy.2
  rw [sub_mul]
  rwa [p.low hy hd, sub_le_iff_le_add', ← sub_eq_add_neg] at hdep

end Scale
end OAI.NumberTheory.Langlands.BLine
