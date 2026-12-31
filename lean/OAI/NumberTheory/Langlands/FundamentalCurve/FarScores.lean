module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BinaryResults
public import OAI.NumberTheory.Langlands.FundamentalCurve.Covariant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Far.Slice

/-!
# Easy directions of horizon criterion

Tests give the far order; in turn this implies the weaker image-length
bound. For a continuous test profile the latter extends from a dense set.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Ground Filter Topology TimeGroup

variable {G : Ground} [G.Places] {A : Arena G} {F : Pattern G.Z}
  {M : Type} [AddCommGroup M] {s : Scores A M} [s.Laws] {γ : Ultrafilter G.Far}
  {t : G.Z → G.Z → M}

theorem Ground.Far.le_normalized (i : G.Far) (a) {b : ℝ} {r : EReal} :
    ↑b ≤ r / (i.duration a : EReal) ↔ (↑(i.duration a * b) : EReal) ≤ r := by
  rw [EReal.le_div_iff_mul_le (by exact_mod_cast i.duration_pos a) (by simp),
    mul_comm, EReal.coe_mul]

theorem Ground.eventually_D_lower [G.CalibrationRules] (h : Continuous F.height)
    {a : G.Z} {b} (hb : b < F a) :
    ∀ᶠ i in Far.escape G,
      (↑(i.duration a * b) : EReal) ≤ G.D F (a / i.jump) 1 i.pt := by
  rcases le_or_gt b 0 with hb'|hp
  · exact .of_forall fun i => le_trans (b := 0)
      (by exact_mod_cast mul_nonpos_of_nonneg_of_nonpos (i.duration_pos a).le hb')
      (EReal.coe_ennreal_nonneg _)
  filter_upwards [(CalibrationRules.far h a).eventually_const_le
      (ENNReal.ofReal_lt_ofReal_iff (hp.trans hb) |>.mpr hb)] with i hi
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (i.duration_pos a)).ne')
      (Or.inl (by simp)), mul_comm,
      ← ENNReal.ofReal_mul (i.duration_pos a).le] at hi
  simpa only [EReal.coe_ennreal_ofReal, max_eq_left (mul_pos (i.duration_pos a) hp).le]
    using EReal.coe_ennreal_le_coe_ennreal_iff.mpr hi

omit [s.Laws] in
theorem Ground.Tests.far [G.CalibrationRules] (esc : ↑γ ≤ Far.escape G)
    (h : G.Tests s.nu F t) (hc : Continuous F.height)
    (a : G.Z) : ↑(F a) ≤ farOrder γ s.nu t a := by
  by_contra! lt
  obtain ⟨b, hb, hb'⟩ := EReal.exists_between_coe_real lt
  apply hb.not_ge
  refine ge_of_tendsto (tendsto_farOrder γ s.nu t a) (esc ?_)
  filter_upwards [eventually_D_lower hc (a:=a) (b:=b) (by exact_mod_cast hb')] with i hi
  exact (i.le_normalized a).mpr (hi.trans ((h _ _).depth _))

namespace Scores.Eligible

theorem weak (h : s.Eligible t)
    (a) (ha : ↑(F a) ≤ farOrder γ s.nu t a) : s.FarImage γ t F a := by
  intro b hb hb'
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_farOrder γ s.nu t a).eventually_const_le
      ((EReal.coe_lt_coe_iff.mpr hb').trans_le ha)] with i hi
  exact ((s.q_zero_iff ((h.strict _ _).strictAt _) (mul_pos (i.duration_pos _) hb)).mpr
    ((i.le_normalized a).mp hi)).symm


omit [G.Places] [s.Laws] in
theorem near (h : s.Eligible t) (a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in 𝓝 a, ∀ z, s.rank (t (x / z) 1 - t (a / z) 1) < ε := by
  have tc : Tendsto (fun x => (x / a, (1 : G.Z))) (𝓝 a) (𝓝 (1, 1)) := by
    simpa using (((continuous_id.div_const a).prodMk (continuous_const (y := (1 : G.Z)))).tendsto a)
  filter_upwards [tc.eventually (h.uc ε he)] with x hx z
  simpa [Function.uncurry, div_eq_mul_inv, mul_assoc] using hx (a / z, 1)

theorem extend_far (h : s.Eligible t) (hc : Continuous F.height)
    {a} (ha : a ∈ closure {x | s.FarImage γ t F x}) :
    s.FarImage γ t F a := by
  intro b hb hb'
  obtain ⟨c, hc₁, hc₂⟩ := exists_between hb'
  have nb : ∀ᶠ x in 𝓝 a, scale a * b ≤ scale x * c :=
    ((continuous_scale.mul continuous_const).tendsto a).eventually_const_le
      (mul_lt_mul_of_pos_left hc₁ (scale_pos _))
  refine tendsto_order.mpr
    ⟨fun _ hn => .of_forall fun _ => hn.trans_le (s.q_nonneg _ ((h.strict _ _).strictAt _)),
      fun ε he => ?_⟩
  obtain ⟨x, ⟨hx₁, hx₂, hx₃⟩, hx⟩ := mem_closure_iff_nhds.mp ha _
    (nb.and (((hc.tendsto a).eventually (lt_mem_nhds hc₂)).and (h.near a (half_pos he))))

  filter_upwards [(hx _ (hb.trans hc₁) hx₂).eventually (gt_mem_nhds (half_pos he))] with i hi
  have hA := (h.strict (a / i.jump) 1).strictAt (A.inc i.pt)
  have hX := (h.strict (x / i.jump) 1).strictAt (A.inc i.pt)
  have hd : i.duration a * b ≤ i.duration x * c := by
    simpa [Far.duration, mul_assoc] using
      mul_le_mul_of_nonneg_left hx₁ (farWeight_pos i.prime).le
  apply lt_of_le_of_lt (s.q_mono hA hd)
  have hh := s.q_add (i.duration x * c) (hA.sub hX) hX
  rw [sub_add_cancel] at hh
  refine hh.trans_lt ((add_lt_add ((s.q_le _ (hA.sub hX)).trans_lt ?_) hi).trans_le
    (add_halves ε).le)
  rw [s.rk_symm]
  exact hx₃ _

end Scores.Eligible
end OAI.NumberTheory.Langlands.FundamentalCurve
