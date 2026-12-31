module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower

/-! A weighted lower Darboux sum. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open TimeGroup

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]

namespace StripPack

open Analysis.Langlands

variable {k : Profile G} {E : TimeGroup G → ℝ≥0∞}

private theorem truncate (hE : Measurable E) {R : ℝ≥0∞}
    (hR : R < ∫⁻ x, E x * ENNReal.ofReal (k x) ∂kappa G) :
    ∃ f : Profile G, R < ENNReal.ofReal f.mass ∧
      ∃ n : ℕ, ∀ x, f x = k x * (E x ⊓ n).toReal := by
  let g (n : ℕ) (x) := ENNReal.ofReal (k x) * (E x ⊓ n)
  have h (x) : E x * ENNReal.ofReal (k x) = ⨆ n, g n x := by
    unfold g
    rw [← ENNReal.mul_iSup, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq, mul_comm]
  simp_rw [h] at hR
  rw [lintegral_iSup (f := g) (fun n ↦ k.measurable.ennreal_ofReal.mul (hE.inf_const _))
    (by intro n m h x; dsimp [g]; gcongr), lt_iSup_iff] at hR
  obtain ⟨n, hn⟩ := hR
  let r (x) := k x * (E x ⊓ n).toReal
  have hr : 0 ≤ r := fun x ↦ mul_nonneg (k.nonneg _) ENNReal.toReal_nonneg
  have hs : IsSignal r := by
    apply ((n : ℝ≥0) • k).isSignal.of_norm_le_norm
    · exact k.measurable.mul (hE.inf_const _).ennreal_toReal
    · intro x
      rw [Real.norm_of_nonneg (hr x), Profile.norm_apply, Profile.smul_apply,
        NNReal.coe_natCast, mul_comm (n : ℝ), ← ENNReal.toReal_natCast n]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (by simp) inf_le_right) (k.nonneg_apply _)
  let f : Profile G := ⟨r, hs, hr⟩
  refine ⟨f, ?_, n, fun _ ↦ rfl⟩
  rw [Profile.mass, ofReal_integral_eq_lintegral_ofReal f.integrable
    (Eventually.of_forall f.nonneg)]
  apply hn.trans_eq
  refine lintegral_congr fun x ↦ ?_
  change _ = ENNReal.ofReal (k x * (E x ⊓ n).toReal)
  rw [ENNReal.ofReal_mul (k.nonneg_apply _),
    ENNReal.ofReal_toReal (ne_of_lt ((inf_le_right).trans_lt (by simp)))]

theorem exists_lower_weighted [T2Space G] [SecondCountableTopology G]
    (hk : ∀ᵐ x ∂kappa G, LowerSemicontinuousAt k x) (hE : Measurable E)
    (P : Cell G → ℝ → ℝ → Prop)
    (h : ∀ᵐ x ∂kappa G, ∀ a, 0 < a → a < k x → ∀ b, 0 < b → ENNReal.ofReal b < E x →
      ∃ U ∈ 𝓝 x, ∀ c : Cell G, closure c.set ⊆ U → P c a b)
    {R : ℝ≥0∞} (hR : R < ∫⁻ x, E x * ENNReal.ofReal (k x) ∂kappa G) :
    ∃ B : StripPack G, ∃ b : B.ι → ℝ,
      (∀ i, 0 < b i ∧ P (B.strip i).cell (B.strip i).age (b i) ∧
        ∀ x ∈ closure (B.strip i).cell.set, (B.strip i).age < k x) ∧
      R < ENNReal.ofReal (∑ i, (B.strip i).cell.area * (B.strip i).age * b i) := by
  have hr : R ≠ ∞ := (hR.trans_le le_top).ne
  obtain ⟨f, hmass, n, hf⟩ := truncate hE hR
  let Q (c : Cell G) (d : ℝ) := ∃ a b, 0 < a ∧ 0 < b ∧ d < a * b ∧ P c a b ∧
    ∀ x ∈ closure c.set, a < k x
  have hQ : ∀ᵐ x ∂kappa G, ∀ d, 0 < d → d < f x →
      ∃ U ∈ 𝓝 x, ∀ c : Cell G, closure c.set ⊆ U → Q c d := by
    filter_upwards [h, hk] with x hx hk d hd hd'
    rw [hf] at hd'
    have hp := pos_of_mul_pos_right (hd.trans hd') (k.nonneg_apply x)
    obtain ⟨a, ha, ha'⟩ := exists_between ((div_lt_iff₀ hp).mpr hd')
    have ha0 := (div_pos hd hp).trans ha
    obtain ⟨b, hb, hb'⟩ := exists_between ((div_lt_iff₀ ha0).mpr
      (show d < (E x ⊓ n).toReal * a from by rw [mul_comm]; exact (div_lt_iff₀ hp).mp ha))
    have hb0 := (div_pos hd ha0).trans hb
    have hfin : E x ⊓ n ≠ ∞ := ((inf_le_right).trans_lt (by simp)).ne
    obtain ⟨U, hU, hu⟩ := hx a ha0 ha' b hb0
      (((ENNReal.ofReal_lt_iff_lt_toReal hb0.le hfin).mpr hb').trans_le inf_le_left)
    exact ⟨U ∩ {y | a < k y}, inter_mem hU (lowerSemicontinuousAt_iff.mp hk a ha'),
      fun c hc ↦ ⟨a, b, ha0, hb0, by rw [mul_comm]; exact (div_lt_iff₀ ha0).mp hb,
        hu c (hc.trans inter_subset_left), fun _ hy ↦ (hc hy).2⟩⟩
  rw [ENNReal.lt_ofReal_iff_toReal_lt hr] at hmass
  obtain ⟨B, hB, hm⟩ := exists_lower_sum f Q hQ (sub_pos.mpr hmass)
  rw [sub_sub_cancel, mass_profile] at hm
  choose a b ha hb he hP hk using hB
  let A : StripPack G := {
    ι := B.ι
    strip i := ⟨(B.strip i).cell, a i, ha i⟩
    disjoint := B.disjoint
  }
  refine ⟨A, b, fun i ↦ ⟨hb i, hP i, hk i⟩, ?_⟩
  rw [ENNReal.lt_ofReal_iff_toReal_lt hr]
  change R.toReal < ∑ i, (B.strip i).cell.area * a i * b i
  apply hm.trans_le
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_assoc, Strip.mass_eq]
  exact mul_le_mul_of_nonneg_left (he i).le (Cell.area_pos _).le

end StripPack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
