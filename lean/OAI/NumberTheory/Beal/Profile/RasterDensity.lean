module
public import OAI.NumberTheory.Beal.Profile.RasterInverse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "ν" => L.μShape I S 1

section
variable (μ : Measure ℝ) [Spectrum μ] {ε : ℝ}

/-- If countably many witnesses cover a target profile from below in
the pointwise-sup sense (overshooting is allowed), some finite supremum
approximates it from below in defect. -/
lemma approx_of_countable (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    {α : Type*} [Countable α] [Nonempty α] (g : α → ℝ → ℝ)
    (hg : ∀ i, Radial a (g i) ∧ p (g i))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r → ∃ i, t ≤ g i r)
    (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let j := Nat.rec (motive := fun _ => ℝ → ℝ) (g (e 0)) (fun n j => j ⊔ g (e (n + 1)))
  have hj (n : ℕ) : Radial a (j n) ∧ p (j n) := by
    induction n with
    | zero => exact hg _
    | succ n ih =>
      obtain ⟨g₁, g₂⟩ := hg (e (n + 1))
      exact ⟨ih.1.sup g₁, hsup ih.1 g₁ ih.2 g₂⟩
  have hm : Monotone j := monotone_nat_of_le_succ fun _ => le_sup_left
  have he' (n) : g (e n) ≤ j n := by cases n; exact le_rfl; exact le_sup_right
  have ht : Tendsto (fun n => cost μ f (j n)) atTop (𝓝 0) := by
    rw [← cost_self μ f]
    refine tendsto_cost μ hf
      (Eventually.of_forall fun n => ⟨(hj n).1.measurable, fun _ hr => (hj n).1.le hr⟩)
      (fun r hr => ?_)
    rw [sub_self, max_self, tendsto_order]
    refine ⟨fun _ ht => Eventually.of_forall fun _ => ht.trans_le (le_max_right ..),
      fun δ hδ => ?_⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (sub_lt_self (f r) hδ)
    have hx : ∀ᶠ n in atTop, t ≤ j n r := by
      rcases le_or_gt t a with h | ha
      · exact Eventually.of_forall fun n => h.trans ((hj n).1.le hr)
      · obtain ⟨i, hi⟩ := h r hr t ha ht'
        obtain ⟨m, rfl⟩ := he i
        exact (eventually_ge_atTop m).mono fun n hn => hi.trans (((he' m).trans (hm hn)) r)
    exact hx.mono fun _ hn => max_lt (sub_lt_comm.mpr (ht.trans_le hn)) hδ
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨_, (hj n).1, (hj n).2, hn⟩

/-- If one can cover a target from below locally by profiles satisfying
some property closed under sup, a single such profile approximates
from below in defect. -/
lemma approx_of_local (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hc : p (fun _ => a))
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r →
      ∃ g, Radial a g ∧ p g ∧ ∀ᶠ x in 𝓝 r, t ≤ g x)
    (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  let s := {x : ℝ × ℝ | 0 < x.1 ∧ a < x.2 ∧ x.2 < f x.1}
  let V (g : {g // Radial a g ∧ p g}) :=
    interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
  have : Nonempty {g // Radial a g ∧ p g} := ⟨_, .const _, hc⟩
  have hcov : s ⊆ ⋃ g, V g := by
    rintro x ⟨hr, ha, hf⟩
    obtain ⟨t, ht, ht'⟩ := exists_between hf
    obtain ⟨g, hg, hp, ht'⟩ := h _ hr t (ha.trans ht) ht'
    refine mem_iUnion.mpr ⟨⟨g, hg, hp⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [continuousAt_fst.tendsto.eventually ht',
      continuousAt_snd.tendsto.eventually (ge_mem_nhds ht)] with y h k
    exact k.trans h
  obtain ⟨g, hg⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    V (fun _ => isOpen_interior) hcov
  refine approx_of_countable μ hf p hsup (fun n => (g n).val) (fun n => (g n).property) ?_ hε
  intro r hr t ha ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hg (show (r, t) ∈ s from ⟨hr, ha, ht⟩))
  have hx := interior_subset hn
  exact ⟨n, hx⟩

/-- A lower semicontinuous majorant arbitrarily close in defect. -/
lemma exists_lsc (hf : Radial a f) (hε : 0 < ε) :
    ∃ g, Radial a g ∧ LowerSemicontinuous g ∧
      (∀ r, 0 < r → f r ≤ g r) ∧ cost μ g f ≤ ε := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨d, hd, he⟩ := hf.lower
  obtain ⟨l, hl, hl'⟩ := exists_between hd
  let ρ := μ.restrict (Ioi l)
  have : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ioi_subset_Ici_self).trans_lt (Spectrum.tail _ hl)).ne
  have int (j) (hj : Radial a j) : Integrable j ρ := by
    simpa only [Pi.add_def, sub_add_cancel] using
      ((integrable_base μ hj).mono_measure (show ρ ≤ μ from Measure.restrict_le_self)).add
        (integrable_const a)
  obtain ⟨F, hF, hFl, hFi, hFt, hFε⟩ :=
    exists_lt_lowerSemicontinuous_integral_lt f (int _ hf) hε
  let g (r : ℝ) := if l < r then (min (F r) (M : EReal)).toReal else a
  have hbot (r) : ⊥ < F r := (EReal.bot_lt_coe _).trans (hF r)
  have ge {r} (hr : l < r) : (g r : EReal) = min (F r) M := by
    rw [show g r = _ from ite_eq_left hr]
    exact EReal.coe_toReal
      ((min_le_right ..).trans_lt (EReal.coe_lt_top _)).ne
      (lt_min (hbot _) (EReal.bot_lt_coe _)).ne'
  have hgf (r : ℝ) (hr : 0 < r) : f r ≤ g r := by
    by_cases h : l < r
    · rw [← EReal.coe_le_coe_iff, ge h]
      exact le_min (hF r).le (EReal.coe_le_coe_iff.mpr (hM r hr))
    · exact le_of_eq ((he r hr ((not_lt.mp h).trans_lt hl')).trans (ite_eq_right h).symm)
  have ga (r) : a ≤ g r := by
    by_cases h : l < r
    · exact (hf.le (hl.trans h)).trans (hgf _ (hl.trans h))
    · exact (show g r = a from ite_eq_right h).ge
  have hgl : LowerSemicontinuous g := by
    intro r t ht
    change t < g r at ht
    by_cases h : l < r
    · rw [← EReal.coe_lt_coe_iff, ge h, lt_min_iff] at ht
      filter_upwards [hFl r _ ht.1, lt_mem_nhds h] with x hx kx
      change t < g x
      rw [← EReal.coe_lt_coe_iff, ge kx]
      exact lt_min hx ht.2
    · rw [show g r = a from ite_eq_right h] at ht
      exact Eventually.of_forall fun x => ht.trans_le (ga x)
  have hg : Radial a g := by
    refine ⟨hgl.measurable, fun r _ => ga r, ⟨M, ?_⟩, ?_⟩
    · intro r hr
      by_cases h : l < r
      · rw [← EReal.coe_le_coe_iff, ge h]
        exact min_le_right ..
      · rw [show g r = a from ite_eq_right h]
        exact (hf.le hr).trans (hM _ hr)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hl)]
      exact fun r hr => ite_eq_right (not_lt.mpr hr)
  refine ⟨g, hg, hgl, hgf, ?_⟩
  rw [cost_of_ge μ hgf, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioi l)]
  · rw [integral_sub (int _ hg) (int _ hf), sub_le_iff_le_add']
    apply le_trans _ hFε.le
    apply integral_mono_ae (int _ hg) hFi
    filter_upwards [hFt, ae_restrict_mem measurableSet_Ioi] with r hr h
    change g r ≤ (F r).toReal
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hr.ne (hbot r).ne', ge h]
    exact min_le_left ..
  · refine Spectrum.positive.mono fun r hr hlo => ?_
    rw [show g r = a from ite_eq_right hlo, he r hr ((not_lt.mp hlo).trans_lt hl'), sub_self]

end

lemma radial_tent (hs : 0 < s) : Radial a (line a b s ⊓ line a h (-s)) := by
  apply (radial_line hs).of_le
  · simp only [Pi.inf_def, line, bend]
    fun_prop
  · exact fun _ _ => le_min (le_max_left ..) (le_max_left ..)
  · exact fun _ _ => min_le_left ..

variable [Bose]

/-- Tent functions in inverse-frequency coordinates. -/
lemma cert_tent (hs : 0 < s) :
    ∃ P : L.Screen I S, Cert a (line a b s ⊓ line a h (-s)) P := by
  obtain ⟨k, hk⟩ := exists_gt s
  have hk' := hs.trans hk
  refine exists_cert ?_ hk' ?_
  · exact radial_tent hs
  · intro d
    have be : ∀ f g, bend d k (f ⊓ g) = bend d k f ⊓ bend d k g := by
      intro f g; funext r
      simp only [bend, Pi.inf_apply]
      rw [← min_sub_sub_right, sup_inf_left]
    rw [be, bend_line, bend_line]
    exact ⟨_, ((Rep.atom hk').sup (.atom (add_pos hs hk'))).inf
      ((Rep.atom hk').sup (.atom (show 0 < -s + k by linarith)))⟩

omit [Bose] in
lemma local_tent (hf : Radial a f) (hf' : LowerSemicontinuous f)
    {r : ℝ} (hr : 0 < r) (ha : a < t) (ht : t < f r) :
    ∃ j, (∃ b h s, 0 < s ∧ j = line a b s ⊓ line a h (-s)) ∧
      (∀ x, 0 < x → j x ≤ f x) ∧
      ∀ᶠ x in 𝓝 r, t ≤ j x := by
  obtain ⟨h, hh, hh'⟩ := exists_between ht
  have hi := tendsto_inv₀ (inv_ne_zero hr.ne')
  rw [inv_inv] at hi
  obtain ⟨δ, hd, hf'⟩ := Metric.eventually_nhds_iff.mp (hi.eventually (hf' r _ hh'))
  let s := (h - a) / δ
  have hs : 0 < s := div_pos (sub_pos.mpr (ha.trans hh)) hd
  let j (x : ℝ) := max a (h - s * |x⁻¹ - r⁻¹|)
  refine ⟨j, ?_, ?_, ?_⟩
  · have he : j = line a (h + s * r⁻¹) s ⊓ line a (h - s * r⁻¹) (-s) := by
      funext x
      simp only [j, line, bend, Pi.inf_apply]
      rw [← sup_inf_left, abs_eq_max_neg, mul_max_of_nonneg _ _ hs.le,
        ← min_sub_sub_left, div_eq_mul_inv, div_eq_mul_inv]
      ring_nf
    exact ⟨_, _, _, hs, he⟩
  · intro x hx
    refine max_le (hf.le hx) ?_
    rcases lt_or_ge |x⁻¹ - r⁻¹| δ with hd' | hd'
    · have hhx : h < f x := by
        simpa using hf' (y := x⁻¹) (by rwa [Real.dist_eq])
      exact (sub_le_self _ (mul_nonneg hs.le (abs_nonneg _))).trans hhx.le
    · have he : s * δ = h - a := div_mul_cancel₀ _ hd.ne'
      exact (sub_le_comm.mpr (he.ge.trans (mul_le_mul_of_nonneg_left hd' hs.le))).trans (hf.le hx)
  · have hj : ContinuousAt j r := by unfold j; fun_prop (disch := exact hr.ne')
    have ht : t < j r := by simp [j, hh]
    exact hj.tendsto.eventually (le_mem_nhds ht)

lemma cert_dense (hf : Radial a f) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, (∃ P : L.Screen I S, Cert a j P) ∧
      cost ν f j ≤ ε ∧ cost ν j f ≤ ε := by
  obtain ⟨g, hg, hg', hgf, hgε⟩ := exists_lsc ν hf hε
  let p j := (∃ P : L.Screen I S, Cert a j P) ∧ ∀ r, 0 < r → j r ≤ g r
  have hp : ∃ j, Radial a j ∧ p j ∧ cost ν f j ≤ ε := by
    refine approx_of_local _ hf p ⟨⟨_, .const⟩, fun _ hr => hg.le hr⟩ ?_ ?_ hε
    · rintro _ _ _ _ ⟨⟨_, c⟩, h⟩ ⟨⟨_, d⟩, k⟩
      exact ⟨⟨_, c.sup d⟩, fun _ hr => max_le (h _ hr) (k _ hr)⟩
    · intro r hr t ha ht
      obtain ⟨_, ⟨_, _, _, hs, rfl⟩, h, k⟩ :=
        local_tent hg hg' hr ha (ht.trans_le (hgf _ hr))
      exact ⟨_, radial_tent hs, ⟨cert_tent hs, h⟩, k⟩
  obtain ⟨j, hj, ⟨c, h⟩, k⟩ := hp
  refine ⟨_, c, k, (cost_triangle ν hj hg hf).trans ?_⟩
  rwa [cost_of_le _ h, zero_add]

end OAI.NumberTheory.Beal.LocalModel.G
