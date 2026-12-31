module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Calculus
public import OAI.NumberTheory.Langlands.Degree.LovaszDefs
import OAI.NumberTheory.Langlands.FlagReadout
import OAI.NumberTheory.Langlands.FlagChain.FuelReadout
import OAI.NumberTheory.Langlands.FlagChain.FuelReward
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Score interpolation on finite tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  {p : L → Prop} {d : L → ℝ} {X Y : Score2 L}

theorem Test.exists_chain (hx : Test p X) :
    ∃ (n : ℕ) (C : FlagChain L n) (s : Fin n → ℝ),
      (∀ k, p (C.cut k)) ∧ StrictAnti s ∧ C.point s = X := by
  obtain ⟨n, C, s, _, hs, eq, ran⟩ := hx.step.exists_point
  refine ⟨n,C,s,fun k => ?_,hs,Score2.ext (congrArg _ eq)⟩
  obtain ⟨t,ht⟩ := (ran ▸ mem_range_self k : C.cut k ∈ range X.ge)
  exact ht ▸ hx.cuts t

variable {n : ℕ} (C : FlagChain L n)

theorem test_point (hc : ∀ k, p (C.cut k)) (s : Fin n → ℝ) :
    Test p (C.point s) :=
  ⟨C.finiteStep_point _,fun _ => hc _⟩

theorem wage_point (d : L → ℝ) {s} (hs : Antitone s) :
    wage d (C.point s) = C.readout d s := by
  -- As in FlagReadout.
  let f i := fuelPulse (s i) (d (C.hi i) - d (C.lo i)) 0
  have hf (i) : Integrable (f i) := integrable_fuelPulse ..
  have hp (t) :
      d ((C.point s).ge t) - (if t ≤ 0 then d ⊤ else d ⊥) = ∑ i, f i t := by
    obtain ⟨k, hk⟩ := FlagChain.exists_cross hs t
    rw [C.ge_point,FlagChain.index_eq hk]
    simp only [f, fuelPulse, mul_zero, sub_zero, Finset.sum_sub_distrib, C.sum_cross d hk]
    split
    · rw [C.sum_sub, sub_sub_sub_cancel_right]
    · simp
  rw [wage, funext hp, integral_finsetSum _ (fun i _ => hf i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  linarith [integral_fuelPulse (s i) (d (C.hi i) - d (C.lo i)) 0]

theorem scale_point (s : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (C.point s).scale a = C.point (fun i => a * s i) := by
  apply Score2.ext ∘ congrArg Score.ge
  erw [Score2.toScore_scale, Score.scale, C.map_point]
  simp [Function.comp_def, ha]

theorem Test.scale_wage (hx : Test p X) (d : L → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Test p (X.scale a) ∧ wage d (X.scale a) = a * wage d X := by
  obtain ⟨n,C,s,hc,hs,rfl⟩ := hx.exists_chain
  have m : Antitone (fun i => a * s i) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (hs.antitone h) ha
  rw [scale_point _ _ ha, wage_point _ _ m, wage_point _ _ hs.antitone, C.readout_mul]
  exact ⟨test_point C hc _,rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem Test.lovasz (hx : Test p X) (D : Degree L)
    (he : ∀ x, p x → D x = ↑(d x)) :
    D.lovasz X = ↑(wage d X) := by
  obtain ⟨n,C,s,hc,hs,rfl⟩ := hx.exists_chain
  have hf (k) : D.rawP (C.cut k) := by simp [Degree.rawP, he _ (hc k)]
  rw [wage_point _ _ hs.antitone, D.lovasz_point C hf hs.antitone]
  simp [FlagChain.readout, FlagChain.lo, FlagChain.hi, Degree.rawD, he _ (hc _)]

theorem Test.add_wages (hx : Test p X) (d e : L → ℝ) :
    wage (d+e) X = wage d X + wage e X := by
  obtain ⟨n,C,s,_,hs,rfl⟩ := hx.exists_chain
  simp only [wage_point _ _ hs.antitone]
  exact C.add_readout ..

theorem normSq_eq {s} (hs : Antitone s) :
    C.normSq s = dist (C.point s) 0 ^ 2 := by
  rw [← C.pair_point_self hs, ← Score.d2_zero_sq]
  rfl

theorem reward_le (h : IsRaw p d) (hx : Test p X) :
    ↑(2 * wage d X - dist X 0 ^ 2 : ℝ) ≤ (fuel p d : EReal) := by
  obtain ⟨n,C,s,hc,hs,rfl⟩ := hx.exists_chain
  rw [wage_point _ _ hs.antitone, ← normSq_eq _ hs.antitone]
  exact C.reward_le_fuel h hc hs.antitone

theorem Test.wage_le (hx : Test p X) (D : Degree L)
    (hb : D ⊥ = d ⊥) (ht : D ⊤ = d ⊤)
    (le : ∀ x, p x → ↑(d x) ≤ D x) :
    ↑(wage d X) ≤ D.lovasz X := by
  obtain ⟨n,C,s,hc,hs,rfl⟩ := hx.exists_chain
  have fv (k) : D.rawP (C.cut k) :=
    ((EReal.bot_lt_coe _).trans_le (le _ (hc k))).ne'
  rw [D.lovasz_point C fv hs.antitone, wage_point _ _ hs.antitone, EReal.coe_le_coe_iff]
  refine C.readout_mono hs.antitone ?_ ?_ ?_
  · rw [Degree.rawD,hb,EReal.toReal_coe]
  · rw [Degree.rawD,ht,EReal.toReal_coe]
  · intro k
    rw [← EReal.coe_le_coe_iff,D.coe_rawD (fv k)]
    exact le _ (hc k)

omit [CutOK L] in
theorem mul_wage (X : Score2 L) (d : L → ℝ) (a : ℝ) :
    wage (fun x => a * d x) X = a * wage d X := by
  rw [wage,wage,← integral_const_mul]
  congr 1
  ext t
  rw [mul_sub, apply_ite (fun u => a * u)]

end OAI.NumberTheory.Langlands.BlochKato.S7
