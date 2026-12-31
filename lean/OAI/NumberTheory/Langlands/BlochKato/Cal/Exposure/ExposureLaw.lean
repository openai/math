module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure
import OAI.NumberTheory.Langlands.BlochKato.Eye.Readings
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.Probability.Langlands.Cov.Invariance
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Snapshot theorem

The reward (normalized by word rate r) exists and is concave on the
chart. Use the solar midpoint certificate against dilated rays, averaging
at any time, then growing that time.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure

open EN Lab Probability.Langlands.Cov _root_.Filter
open scoped Topology

variable {I m : Type} [Fintype m] [DecidableEq m]
  {L : I → Lab finiteKit} {X : I → Geo finiteKit} {Ω : I → Type}
  {U : UFrame I} {r : ℝ}
  {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}
  {x : ∀ i, Point m → State (X i) (L i)}
  (h : Exposure U r e w x)
  {t u : Probes L}

include h

theorem tendsto (ht : Moderate U.f X t) (P) :
    Tendsto (fun i => (e i).J (x i P) (t i) (w i) - (e i).J (x i 1) (t i) (w i)) U.f
      (𝓝 (r * snapshot U r e w x t P)) := by
  obtain ⟨c,hc⟩ := ht.bdd
  let f i := (e i).J (x i P) (t i) (w i) - (e i).J (x i 1) (t i) (w i)
  let b := √r * dist P 1 + 1
  have H : ∀ᶠ i in U.f, |f i| ≤ b * c := by
    filter_upwards [h.resolves, hc, (h.metric P 1).eventually (gt_mem_nhds (show _ < b by
      exact lt_add_one _))] with i he ht hd
    have := he.cone
    obtain ⟨_,_,he⟩ := he.law
    exact (he.J_lip ..).trans (mul_le_mul hd.le ht dist_nonneg (dist_nonneg.trans hd.le))
  obtain ⟨a,-,ha⟩ := isCompact_Icc.ultrafilter_le_nhds (U.ultra.map f)
    (le_principal_iff.mpr (show ∀ᶠ i in U.f, f i ∈ Set.Icc _ _ from
      H.mono (fun _ hi => abs_le.mp hi)))
  change Tendsto f U.f (𝓝 a) at ha
  change Tendsto f U.f (𝓝 (r * (limUnder U.f f / r)))
  rw [ha.limUnder_eq, mul_div_cancel₀ _ h.pos.ne']
  exact ha

theorem tendsto_sub (ht : Moderate U.f X t) (P Q) :
    Tendsto (fun i => (e i).J (x i Q) (t i) (w i) - (e i).J (x i P) (t i) (w i)) U.f
      (𝓝 (r * (snapshot U r e w x t Q - snapshot U r e w x t P))) := by
  rw [mul_sub]
  simpa only [sub_sub_sub_cancel_right] using (h.tendsto ht Q).sub (h.tendsto ht P)

theorem origin (ht : Moderate U.f X t) : snapshot U r e w x t 1 = 0 := by
  apply (mul_eq_zero.mp _).resolve_left h.pos.ne'
  refine tendsto_nhds_unique (h.tendsto ht 1) ?_
  simp only [sub_self]
  exact tendsto_const_nhds

theorem lip (ht : Moderate U.f X t) (hu : Moderate U.f X u) {c : ℝ}
    (hc : ∀ᶠ i in U.f, dist (Tone.state (X i) (t i)) (Tone.state (X i) (u i)) ≤ √r * c) :
    Lip c (snapshot U r e w x t - snapshot U r e w x u) := by
  intro P Q
  rw [P.dist_comm Q, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
  apply (mul_le_mul_iff_right₀ h.pos).mp
  rw [← abs_of_pos h.pos, ← abs_mul, mul_sub, abs_of_pos h.pos,
    show r * (c * dist Q P) = √r * dist Q P * (√r * c) by
      rw [← mul_assoc _ (√r), mul_right_comm _ _ (√r), Real.mul_self_sqrt h.pos.le]; ring]
  refine le_of_tendsto_of_tendsto (((h.tendsto_sub ht P Q).sub (h.tendsto_sub hu P Q)).abs)
    ((h.metric Q P).mul_const _) ?_
  filter_upwards [h.resolves, hc] with i he hi
  rw [sub_sub_sub_comm]
  have := he.cone
  obtain ⟨_,_,he⟩ := he.law
  exact (he.J_mixed ..).trans (mul_le_mul_of_nonneg_left hi dist_nonneg)

omit h in
private theorem zero_mod : Moderate U.f X (0 : Probes L) where
  good := .of_forall fun _ => Tone.good_zero
  temp := ⟨0, .of_forall fun _ _ _ => le_of_eq (abs_zero)⟩
  bdd := ⟨0, .of_forall fun _ => by simp⟩

theorem zero : snapshot U r e w x 0 = 0 := by
  ext P
  apply (mul_eq_zero.mp _).resolve_left h.pos.ne'
  refine tendsto_nhds_unique (h.tendsto zero_mod P) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.resolves] with i he
  have := he.cone
  obtain ⟨_,_,he⟩ := he.law
  simp [he.J_zero_right]

theorem exists_lip (ht : Moderate U.f X t) : ∃ c, Lip c (snapshot U r e w x t) := by
  obtain ⟨c, hc⟩ := ht.bdd
  refine ⟨c / √r, ?_⟩
  simpa only [h.zero, sub_zero] using h.lip ht zero_mod (c := c / √r) (by
    simpa only [Pi.zero_apply, Tone.state_zero, mul_div_cancel₀ _ (Real.sqrt_pos.2 h.pos).ne'] using hc)

theorem mid (ht : Moderate U.f X t) (P Q) :
    let J := snapshot U r e w x t
    J P + J Q ≤ 2 * J (line P Q (1/2)) := by
  set M := line P Q (1/2)
  intro J
  obtain ⟨c,hc⟩ := ht.bdd
  let d := √r * dist P Q
  suffices r * (J P - J M) + r * (J Q - J M) ≤ 0 by
    apply (mul_le_mul_iff_right₀ h.pos).mp
    linarith
  refine le_of_forall_pos_le_add fun ε he => ?_
  let s := (2*c^2+1)/ε
  have hs : 0 < s := by unfold s; positivity
  rw [zero_add]
  apply (mul_le_mul_iff_right₀ hs).mp
  have ed (z : Point m) (hz : z = P ∨ z = Q) : √r * dist z M = d / 2 := by
    have ed (a : ℝ) (ha : |a - 1/2| = 1/2) : √r * dist (line P Q a) M = d / 2 := by
      rw [dist_line, ha]; unfold d; ring
    rcases hz with rfl | rfl
    · simpa using ed 0 (by norm_num)
    · simpa using ed 1 (by norm_num)
  let b t P Q := (t * (√r * dist (P : Point m) Q)) ^ 2
  apply le_trans (b := 2*c^2 + ((b s P M + b s Q M)/2 - b s P Q/4) +
      (b (2*s) P Q / 4 - b s P Q))

  · have A := (h.solar P Q hs).pow 2
    have B := ((((h.solar P M hs).pow 2).add ((h.solar Q M hs).pow 2)).div_const 2).sub
      (A.div_const 4)
    have C := (((h.solar P Q (s := 2*s) (by positivity)).pow 2).div_const 4).sub A
    refine le_of_tendsto_of_tendsto (((h.tendsto_sub ht M P).add (h.tendsto_sub ht M Q)).const_mul s)
      ((tendsto_const_nhds.add B).add C) ?_
    filter_upwards [h.resolves,hc] with i he hi
    rw [show ∀ x y z : ℝ, x-z+(y-z) = x+y-2*z by intros; ring]
    have := he.cone
    obtain ⟨_,_,he⟩ := he.law
    refine le_trans (he.solarMid _ _ _ _ hs _) ?_
    gcongr
  · unfold b
    rw [ed P (.inl rfl), ed Q (.inr rfl),
      show s * ε = 2*c^2+1 from div_mul_cancel₀ _ he.ne']
    unfold d
    ring_nf
    linarith

omit h in
private theorem concave_of_mid {f : Point m → ℝ} {c : ℝ}
    (hl : Lip c f)
    (hm : ∀ P Q, f P + f Q ≤ 2 * f (line P Q (1/2)))
    (P Q) (s) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1-s) * f P + s * f Q ≤ f (line P Q s) := by
  let e r := (1-r) * f P + r * f Q - f (line P Q r)
  have hcont : Continuous (fun r => f (line P Q r)) := by
    apply LipschitzWith.continuous (K := (c * dist P Q).toNNReal)
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    rw [Real.dist_eq]
    apply (hl _ _).trans
    rw [Point.dist_comm, dist_line, Real.dist_eq, ← mul_assoc, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ 0) (abs_nonneg _)
  have ce : Continuous e := Continuous.sub (by fun_prop) hcont
  obtain ⟨r, hr, hr'⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ ce.continuousOn
  apply sub_nonpos.mp
  change e s ≤ 0
  apply (hr' hs).trans
  obtain ⟨hr0,hr1⟩ := hr
  obtain ⟨a,b,ha,hb,he⟩ : ∃ a b : ℝ, e a = 0 ∧ b ∈ Set.Icc (0:ℝ) 1 ∧ r = a+(b-a)*(1/2) := by
    rcases le_total r (1/2) with h|h
    · exact ⟨0,2*r, by simp [e], ⟨by linarith, by linarith⟩, by ring⟩
    · exact ⟨1,2*r-1, by simp [e], ⟨by linarith, by linarith⟩, by ring⟩
  have H := hm (line P Q a) (line P Q b)
  rw [line_line] at H
  have HB : e b ≤ e r := hr' hb
  subst r
  unfold e at ha HB ⊢
  linarith

/-- The normalized solar snapshot obeys the analytic reward laws. -/
theorem jLaw : JLaw U.f X r (snapshot U r e w x) where
  zero := h.zero
  origin := h.origin
  lip ht hu hC := h.lip ht hu hC
  concave ht := by
    obtain ⟨_, hl⟩ := h.exists_lip ht
    exact concave_of_mid hl (h.mid ht)

end OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure

/-!
# Transport of solar metric isometry
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure

open EN Lab Probability.Langlands.Cov _root_.Filter

variable {I m : Type} [Fintype m] [DecidableEq m]
  {A L : I → Lab finiteKit} {X : I → Geo finiteKit} {Ω : I → Type}
  {U : UFrame I} {r : ℝ}
  {e : ∀ i, Eye (X i) (Ω i)} {w : ∀ i, Ω i}
  {x : ∀ i, Point m → State (X i) (L i)}
  (h : Exposure U r e w x)

include h

theorem gate (g : ∀ i, Gate (L i) (A i)) :
    Exposure U r e w (fun i Q => push (g i) (x i Q)) where
  resolves := h.resolves
  pos := h.pos
  metric P Q := by simpa using h.metric P Q
  solar P Q _ hs := by
    apply (h.solar P Q hs).congr'
    filter_upwards [h.resolves] with i hi
    have := hi.cone
    obtain ⟨_,_,he⟩ := hi.law
    exact (he.δ_gate ..).symm

theorem right (y : ∀ i, State (X i) (A i)) :
    Exposure U r e w (fun i Q => y i ⊗ₑ x i Q) where
  resolves := h.resolves
  pos := h.pos
  metric P Q := by simpa using h.metric P Q
  solar P Q _ hs := by
    apply (h.solar P Q hs).congr'
    filter_upwards [h.resolves] with i hi
    have := hi.cone
    obtain ⟨_,_,he⟩ := hi.law
    exact (he.δ_prism' hi.prism ..).symm

theorem left (y : ∀ i, State (X i) (A i)) :
    Exposure U r e w (fun i Q => x i Q ⊗ₑ y i) where
  resolves := h.resolves
  pos := h.pos
  metric P Q := by simpa using h.metric P Q
  solar P Q _ hs := by
    apply (h.solar P Q hs).congr'
    filter_upwards [h.resolves] with i hi
    have := hi.cone
    obtain ⟨_,_,he⟩ := hi.law
    exact (he.δ_prism hi.prism ..).symm

end OAI.NumberTheory.Langlands.BlochKato.Cal.Exposure
