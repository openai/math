module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Strong fee estimates pull back along a price comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

private theorem strip_eq (c : Cell G) (a : ℝ) :
    c.strip a = a.toNNReal • c.strip 1 := by
  ext x
  by_cases h : x ∈ c.set <;> simp [Cell.strip_apply, h]

variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {S R : Space}

theorem Forum.strong_of_pull_fee (T : Forum G ι S) (F : Forum G κ R)
    (good : T.good = F.good)
    (pull : ∀ j : ι, ∃ i : κ,
      ∀ (p : Pack) {f : Profile G}, f.Jordan →
        ∀ {Y}, F.slot p (.single i f) ≤ Y →
          ∀ {d : ℝ}, 0 ≤ d →
            ∃ W, T.slot p (.single j f) ≤ W ∧
              T.gauge j W + ENNReal.ofReal (d * gap W (T.slot p (.single j f))) ≤
                F.gauge i Y + ENNReal.ofReal (d * gap Y (F.slot p (.single i f))))
    (h : F.Strong) : T.Strong := by
  intro p c hc ε hε
  let r := ((c.strip 1).moment + ε) / ε
  have hr : 0 < r := div_pos (add_pos_of_nonneg_of_pos (Profile.moment_nonneg _) hε) hε
  have rr : r * ε = (c.strip 1).moment + ε := div_mul_cancel₀ _ hε.ne'
  -- Ask for fee estimates with precision δ.
  let δ := ε / (1 + r)
  have hd : 0 < δ := div_pos hε (by positivity)
  have dd : δ * (1 + r) = ε := div_mul_cancel₀ _ (by positivity)
  have small : ∀ᶠ a : ℝ in 𝓝[>] 0, (c.strip a).mass ≤ p.size := by
    have : Tendsto (fun a : ℝ => (c.strip a).mass) (𝓝[>] 0) (𝓝 0) := by
      simpa [Cell.mass_strip] using
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
          Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0)).max
          (tendsto_const_nhds (x := (0 : ℝ)))).const_mul c.area
    exact this.eventually (ge_mem_nhds p.size_pos)
  rw [good] at hc
  filter_upwards [h p c hc δ hd, small, self_mem_nhdsWithin] with a ha hsmall ha0
  change 0 < a at ha0
  intro j
  let X := T.slot p (.single j (c.strip a))
  have hx : p.size * S.len X = (c.strip a).mass := by
    rw [T.len, MP.mass_single, min_eq_right hsmall]
  obtain ⟨i, fee⟩ := pull j
  obtain ⟨Y, hy, hym, hyh⟩ := ha i
  have yg : p.size * gap Y (F.slot p (.single i (c.strip a))) ≤ a * δ := by
    rw [gap_eq, sup_eq_left.mpr hy, R.rk_eq, R.rk_eq, mul_sub,
      F.len, MP.mass_single, min_eq_right hsmall]
    exact sub_le_iff_le_add'.mpr hym
  -- Descend a weighted optimization, absorbing errors.
  obtain ⟨W, hw, hcost⟩ := fee p (c.jordan_strip a) hy (mul_pos hr p.size_pos).le
  have hm := (c.strip a).moment_nonneg
  have hcost' : _ ≤ ENNReal.ofReal ((c.strip a).moment + a * ε) :=
    hcost.trans <| calc
      _ ≤ ENNReal.ofReal ((c.strip a).moment + a * δ) + ENNReal.ofReal (r * (a * δ)) := by
        rw [mul_assoc]
        exact add_le_add hyh (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left yg hr.le))
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← dd]
        ring_nf
  refine ⟨W, hw, ?_, le_self_add.trans hcost'⟩
  rw [← hx, ← sub_le_iff_le_add', ← mul_sub]
  apply le_of_mul_le_mul_left _ hr
  calc
    r * (p.size * (S.len W - S.len X)) = r * p.size * gap W X := by
      rw [gap_eq, sup_eq_left.mpr hw, S.rk_eq, S.rk_eq, mul_assoc]
    _ ≤ (c.strip a).moment + a * ε :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (le_add_self.trans hcost')
    _ = r * (a * ε) := by
      rw [strip_eq, Profile.moment_smul, Real.coe_toNNReal _ ha0.le, ← mul_add, ← rr]
      ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
