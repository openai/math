module
public import OAI.NumberTheory.BSD.RADCOM.ST.Low
public import OAI.NumberTheory.BSD.RADCOM.ST.ExcessDefs

open Filter Set MeasureTheory
open scoped Topology

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST
open Profile

variable {E : EvalBase} {G : QGroup}

/-- Quantitative crossing estimate at width w.
`P` is the source profile, `Q` a profile on a target box (usually a separator).
`k` allows the log of a fixed radix prime.
Rank and costs normalized by multiplier. -/
@[expose] def CrossingBound (R : Rotation E G) (w k : ℝ) (i : Intensity G)
    (reg : Profile G → Prop) (charge : Box → Profile G → EReal)
    (cost : Profile G → EReal) (r : Profile G → ℝ) : Prop :=
  ∀ (P : Profile G) (a : ℝ), reg P → cost P ≤ ↑a →
    ∀ (B : Box), B.mass ≤ w →
    ∀ U : Set G, MeasurableSet U →
    ∀ (Q : Profile G) (b : ℝ), reg Q → Q ≤ B.sector U → charge B Q ≤ ↑b →
    ∀ (f : Profile G) (n : ℝ),
    (∀ y : Z G, 0 < f y → ∀ z ∈ B.strip, z.g ∈ U →
      f y + B.h ≤ P (z * (Z.tau n)⁻¹ / y)) →
      (r P - r (P ⊔ Q)) *
        (B.nuLo * (∫ y, f y ∂(R.window n)) - B.nuHi * (w + B.h * k))
        ≤ a + b + B.mass * i.M Q

variable {R : Rotation E G} {w k : ℝ} {i : Intensity G} {reg : Profile G → Prop}
  {charge : Box → Profile G → EReal} {cost : Profile G → EReal}
  {r : Profile G → ℝ} {u : Ultrafilter ℝ}

private def CheapOn (u : Ultrafilter ℝ) (r : Profile G → ℝ) (P : Profile G)
    (S : Set (Z G)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in u.toFilter,
    ∃ Q : Profile G, (∀ z ∈ S, h ≤ Q (z * Z.tau n)) ∧ r P - r (P ⊔ Q) ≤ ε*h

private lemma cheap_compact
    (anti : Antitone r)
    (subadd : ∀ P Q S, P ≤ Q → P ≤ S → r P - r (Q ⊔ S) ≤ (r P - r Q) + (r P - r S))
    (hloc : ∀ (P : Profile G), Continuous P → ∀ z ∈ R.Excess u w P,
      ∃ S ∈ 𝓝 z, CheapOn u r P S) :
    R.Cheap u w r := by
  intro P hP b hb hsub
  have hc : CheapOn u r P (closure b.support) := by
    refine b.isCompact_closure_support.induction_on ?_ ?_ ?_ ?_
    · intro ε he
      filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      exact .of_forall fun n =>
        ⟨P, by simp, by simpa using (mul_pos he hh).le⟩
    · intro S T hst ht ε he
      filter_upwards [ht ε he] with h hh
      filter_upwards [hh] with n hn
      obtain ⟨Q, hQ, hl⟩ := hn
      exact ⟨Q, fun z hz => hQ z (hst hz), hl⟩
    · intro S T hs ht ε he
      filter_upwards [hs _ (half_pos he), ht _ (half_pos he)] with h hs ht
      filter_upwards [hs, ht] with n hs ht
      obtain ⟨Q, hQ, hl⟩ := hs
      obtain ⟨Q', hQ', hl'⟩ := ht
      refine ⟨Q ⊔ Q', fun z hz => ?_, ?_⟩
      · rw [sup_apply]
        rcases hz with hz|hz
        · exact (hQ z hz).trans le_sup_left
        · exact (hQ' z hz).trans le_sup_right
      · rw [← sup_idem P, ← sup_sup_sup_comm P Q P Q', sup_idem]
        exact (subadd _ _ _ le_sup_left le_sup_left).trans (by linarith)
    · intro z hz
      obtain ⟨S, hs, hc⟩ := hloc P hP z (hsub hz)
      exact ⟨S, mem_nhdsWithin_of_mem_nhds hs, hc⟩
  intro ε he
  filter_upwards [hc ε he, self_mem_nhdsWithin] with h hh hpos
  change 0 < h at hpos
  filter_upwards [hh] with n hn
  obtain ⟨Q, hQ, hl⟩ := hn
  refine le_trans (sub_le_sub le_rfl (anti (sup_le_sup le_rfl ?_))) hl
  intro z
  rw [scale_apply_of_nonneg _ hpos.le, rt_apply]
  by_cases hz : b (z * (Z.tau n)⁻¹) = 0
  · rw [hz, mul_zero]; exact Q.nonneg _
  · refine (mul_le_of_le_one_right hpos.le (hb _)).trans ?_
    simpa using hQ (z * (Z.tau n)⁻¹) (subset_closure hz)

private lemma source
    (T : SepTheory w i reg charge cost)
    {P : Profile G} (hP : Continuous P) {z₀ : Z G} (hx : z₀ ∈ R.Excess u w P) :
    ∃ (f P' : Profile G) (a d : ℝ), 0 < d ∧
      Continuous f ∧ w < (∫ y, f y ∂(R.σ u)) ∧
      P' ≤ P ∧ reg P' ∧ cost P' ≤ ↑a ∧
      ∀ᶠ z in 𝓝 z₀, ∀ y, 0 < f y → f y + d ≤ P' (z / y) := by
  let f₀ := P.pull (Homeomorph.divLeft z₀)
  have hf₀ : Continuous f₀ := hP.comp (Homeomorph.divLeft z₀).continuous
  change w < ∫ y, f₀ y ∂(R.σ u) at hx
  obtain ⟨δ, hδ, hf⟩ : ∃ δ : ℝ, 0 < δ ∧ w < ∫ y, shave f₀ δ y ∂(R.σ u) :=
    (eventually_mem_nhdsWithin.and ((tendsto_shave_integral f₀ _).eventually
      (lt_mem_nhds hx))).exists
  have hd : 0 < δ/3 := by positivity
  obtain ⟨P', hle, happrox, hr, a, hc⟩ := T.approxBelow hP hd
  refine ⟨_, _, _, _, hd, continuous_shave hf₀ _, hf, hle, hr, hc, ?_⟩

  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuous_iff.mp
    (P.hasCompactSupport.uniformContinuous_of_continuous hP) _ hd
  filter_upwards [Metric.ball_mem_nhds z₀ hη] with z hz
  intro y hy
  have hlt := hunif (a := z₀ / y) (b := z / y) (by rw [dist_div_right, dist_comm]; exact hz)
  rw [Real.dist_eq, abs_lt] at hlt
  rw [shave_apply _ hδ.le] at hy ⊢
  rw [lt_max_iff] at hy
  rw [max_eq_left (hy.resolve_right (lt_irrefl _)).le]
  change P (z₀ / y) - δ + _ ≤ _
  linarith [happrox (z / y)]

/-- Explicit margin beats both constant source cost and quadratic separator cost. -/
private lemma budget_eventually
    (hu : u.toFilter ≤ atTop)
    (I : Band) (a C : ℝ)
    {m : ℝ} (hm : Real.exp I.ell * w < m)
    {ε : ℝ} (he : 0 < ε) (k : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in u.toFilter,
      ∀ B : Box, B.band = I.translate n → B.h = h →
      ∀ r : ℝ,
      r * (B.nuLo * m - B.nuHi * (w + B.h * k)) ≤
        a + C * B.nuLo * B.h^2 + B.mass * (B.nuHi * B.mass) →
      r ≤ ε*h := by
  let D := C + Real.exp I.ell * I.ell^2
  let g (h : ℝ) := m - Real.exp I.ell * (w + h * k)
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : 0 < g 0 := by simpa [g] using sub_pos.mpr hm
  have hgap : ∀ᶠ h in 𝓝 (0 : ℝ), D * h < ε * g h :=
    (isOpen_lt (continuous_const.mul continuous_id') (continuous_const.mul hg)).mem_nhds
      (show D * 0 < ε * g 0 from by simpa using mul_pos he hg0)
  filter_upwards [hgap.filter_mono nhdsWithin_le_nhds,
    ((hg.tendsto 0).eventually (lt_mem_nhds hg0)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with h hgap hgh hh
  have hlim : Tendsto (fun n => (ε * g h - D * h) * h * (I.translate n).nuLo)
      u.toFilter atTop := by
    simp only [freq_translate]
    exact Tendsto.const_mul_atTop (mul_pos (sub_pos.mpr hgap) hh)
      (Tendsto.const_mul_atTop I.nuLo_pos (Real.tendsto_exp_atTop.mono_left hu))
  filter_upwards [hlim.eventually (eventually_ge_atTop a)] with n hn
  intro B hI hb r hr
  have he' : B.ell = I.ell := by rw [hI, I.ell_translate]
  have heq : B.nuLo * m - B.nuHi * (w + B.h * k) = B.nuLo * g h := by
    rw [hb, freq_eq, he']; unfold g; ring
  have ha : a ≤ (ε * g h - D * h) * h * B.nuLo := by rw [hI]; exact hn
  rw [heq] at hr
  apply le_of_mul_le_mul_right _ (mul_pos B.nuLo_pos hgh)
  refine hr.trans ((add_le_add (add_le_add ha le_rfl) le_rfl).trans ?_)
  rw [Box.mass, hb, freq_eq, he']
  unfold D
  exact le_of_eq (by ring)

/-- Cheap enlargement in a separated system obeying the crossing bound. -/
theorem cheap
    (T : SepTheory w i reg charge cost)
    (anti : Antitone r)
    (subadd : ∀ P Q S, P ≤ Q → P ≤ S → r P - r (Q ⊔ S) ≤ (r P - r Q) + (r P - r S))
    (cross : CrossingBound R w k i reg charge cost r)
    (hu : u.toFilter ≤ atTop)
    (vague : VagueTendsto R.window u (R.σ u)) :
    R.Cheap u w r := by
  apply cheap_compact anti subadd
  intro P hP z₀ hx
  obtain ⟨f, P', a, d, hd, hf, hfw, hQP, hreg, hcost, hpull⟩ := source T hP hx
  obtain ⟨m, hm, hm'⟩ := exists_between hfw

  have hℓ : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), Real.exp ℓ * w < m := by
    apply mem_nhdsWithin_of_mem_nhds
    exact ((Real.continuous_exp.mul continuous_const).tendsto 0).eventually
      (gt_mem_nhds (by simpa using hm))
  obtain ⟨p, hp, ha, hpm, C, _, hw⟩ := small_patch T.separates hpull hℓ
  refine ⟨p.core, p.isOpen_core.mem_nhds hp, ?_⟩

  intro ε he
  filter_upwards [budget_eventually hu p.I a C hpm he k, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos T.w_pos p.I.ell_pos))]
    with h hbud hh hd' hmss
  change 0 < h at hh
  filter_upwards [hbud, (vague _ hf f.hasCompactSupport).eventually (lt_mem_nhds hm')]
    with n hbud hn

  let B : Box := ⟨p.I.translate n, h, hh.le⟩
  have hb : B.ell = p.I.ell := p.I.ell_translate n
  have hmB : B.mass ≤ w := by
    rw [Box.mass, hb]
    exact (le_div_iff₀ p.I.ell_pos).mp hmss
  obtain ⟨Q, _, hF, hU, hC⟩ := hw B hb
  have hQ := hU.trans (B.sector_le_profile _)
  have hr := T.reg_of_charge_lt hQ (hC.trans_lt (EReal.coe_lt_top _))
  have strip (z : Z G) : z ∈ B.strip ↔ z * (Z.tau n)⁻¹ ∈ p.I.strip :=
    p.I.mem_strip_translate (Z.tau n)
  refine ⟨Q, fun z hz => le_trans ?_ (hF _), ?_⟩
  · have : z * Z.tau n ∈ B.strip ∩ Z.g ⁻¹' p.F :=
      ⟨(strip _).mpr (by simpa using hz.1), show (z * Z.tau n).g ∈ p.F from
        by simpa using interior_subset (show z.g ∈ interior p.F from hz.2)⟩
    rw [B.sector_apply p.compact.measurableSet, indicator_of_mem this]

  have hsub := subadd P' P (P' ⊔ Q) hQP le_sup_left
  rw [← sup_assoc, sup_eq_left.mpr hQP] at hsub
  have hdrop : r P - r (P ⊔ Q) ≤ r P' - r (P' ⊔ Q) := by linarith only [hsub]
  refine hdrop.trans (hbud B rfl rfl _ ?_)
  have hpull' : ∀ y, 0 < f y → ∀ z ∈ B.strip, z.g ∈ p.U →
      f y + B.h ≤ P' (z * (Z.tau n)⁻¹ / y) := by
    intro y hy z hz hu
    have hz' : z * (Z.tau n)⁻¹ ∈ p.area :=
      ⟨(strip z).mp hz, show (z * (Z.tau n)⁻¹).g ∈ p.U from by simpa using hu⟩
    exact (add_le_add le_rfl hd').trans (ha hz' y hy)
  have hcr := cross P' a hreg hcost B hmB p.U p.isOpen.measurableSet Q _ hr hU hC f n hpull'
  refine le_trans ?_ (hcr.trans ?_)
  · refine mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left hn.le B.nuLo_pos.le) le_rfl)
      (sub_nonneg.mpr (anti le_sup_left))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (M_bound i hQ) B.mass_nonneg)

end OAI.NumberTheory.BSD.RADCOM.ST
