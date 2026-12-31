module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Frame.Valid.MeasuredFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool.SpoolGate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Normal
import OAI.NumberTheory.Langlands.ChainSubgaussian
import OAI.NumberTheory.Langlands.GaussianPair
import OAI.NumberTheory.Langlands.Score2.Gaussian
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Repeated gates have Gaussian motion laws
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool

open _root_.MeasureTheory ProbabilityTheory _root_.Filter
open scoped Ac

variable {I : Type} {c : Clock I} {b : I → ℕ} {α : Type} {X : PureWire c}

/-- The repetition count is highly divisible along the clock. -/
@[expose] public def Divisible (c : Clock I) (b : I → ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ᶠ i in c.U.f, k ∣ b i

public theorem divisible_sq (c : Clock I) : Divisible c (fun i => c.n i ^ 2) :=
  fun k hk => (c.dvd k hk).mono fun _ h => h.pow (by decide)

private theorem halves (hb : Divisible c b) :
    ∃ d, Divisible c d ∧ ∃ p : Pattern b d, ∀ᶠ i in c.U.f, Function.Bijective (p i) := by
  let d (i) := (b i + 1) / 2
  have hd : Divisible c d := by
    intro k hk
    filter_upwards [hb (2*k) (by omega)] with i hi
    obtain ⟨m, hm⟩ := hi
    rw [mul_assoc] at hm
    exact ⟨m, by unfold d; omega⟩
  have inst (i) : Nonempty (Fin (b i) → Fin (d i) ⊕ Fin (d i)) :=
    ⟨fun j => .inl ⟨0, by unfold d; have := j.isLt; omega⟩⟩
  refine ⟨d, hd, c.U.eventually_exists.mp ?_⟩
  filter_upwards [hb 2 (by decide)] with i hi
  have eq : Nat.card (Fin (b i)) = Nat.card (Fin (d i) ⊕ Fin (d i)) := by
    rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]
    unfold d
    omega
  obtain ⟨e⟩ := Finite.card_eq.mp eq
  exact ⟨e, e.bijective⟩

variable {K : Ac} [Tensor K] [Abel K] [Measured K] [LengthComplete K] [TensorMeasured K]
variable {F : Frame c K} {e : Layout b α X} {x : F.Flag X}

public theorem gaussian (hs : Spool F b α X e x) :
    ∃ v, x.law = gaussianReal 0 v := by
  induction hs with
  | single e he hx =>
    rw [hx.law, (single e he hx).mass, ENNReal.ofReal_one, one_smul]
    exact ⟨_, rfl⟩
  | tensor _ _ ih jh =>
    obtain ⟨v, ih⟩ := ih
    obtain ⟨w, jh⟩ := jh
    rw [Frame.law_pack, ih, jh, gaussianReal_conv_gaussianReal, add_zero]
    exact ⟨_, rfl⟩
  | recode _ _ ih => exact ih

public theorem mean (h : F.Valid) (hs : Spool F b α X e x) : x.mean = 0 := by
  induction hs with
  | single _ _ hx => exact hx.mean_flag _
  | tensor _ _ ih jh => rw [h.mean_pack, ih, jh]; simp
  | recode _ _ ih => exact ih

private theorem joint (h : F.Valid) (hs : Spool F b α X e x) (hb : Divisible c b)
    (T : Matrix α α ℚ) (g : IsoA (F X) (F X)) (hg : g.hom = F.map X X (power e T)) :
    IsGaussian (x.pairLaw (carry g x)) := by
  let OK (μ : Measure (ℝ × ℝ)) :=
    ∃ b X e x, ∃ (g : IsoA (F X) (F X)),
      Spool F b α X e x ∧ Divisible c b ∧ g.hom = F.map X X (power e T) ∧
      μ = x.pairLaw (carry g x)
  have prob {μ} (good : OK μ) : IsProbabilityMeasure μ := by
    obtain ⟨b', X', _, x', g', hs', _, _, rfl⟩ := good
    constructor
    rw [← ofReal_measureReal, Score.pairLaw_real_univ, Sb.rk_top, h.len_obj, hs'.mass,
      ENNReal.ofReal_one]
  have half {μ} (good : OK μ) : ∃ ν, OK ν ∧ μ = ν ∗ ν := by
    obtain ⟨b', X', _, x', g', hs', hb', hg', rfl⟩ := good
    obtain ⟨d, hd, p, hp⟩ := halves hb'
    obtain ⟨Y, f, y, r, hs'', hr, eq⟩ := hs'.halve_gate h p hp T g' hg'
    exact ⟨_, ⟨_, _, _, _, _, hs'', hd, hr, rfl⟩, eq⟩
  let μ : ℕ → {μ // OK μ} := Nat.rec
    ⟨_, _, _, _, _, _, hs, hb, hg, rfl⟩
    (fun _ t => ⟨_, (half t.property).choose_spec.1⟩)
  have sq : SquareChain (fun n => (μ n).val) :=
    (squareChain_iff_of_prob (fun n ↦ prob (μ n).property)).mpr
      fun n ↦ (half (μ n).property).choose_spec.2
  obtain ⟨v, hv⟩ := hs.gaussian
  have m₁ := (x.realizes_fst (carry g x)).law
  have m₂ := (x.realizes_snd (carry g x)).law
  rw [hv, Score.law_pairGrid] at m₁
  rw [law_carry, hv, Score.law_pairGrid] at m₂
  exact sq.isGaussian_pair (fun n => prob (μ n).property) m₁.symm m₂.symm 0

/-- Law of motion of a spooled flag under a repeated gate. -/
public theorem law (h : F.Valid) (hs : Spool F b α X e x) (hb : Divisible c b)
    (T : Matrix α α ℚ) (g : IsoA (F X) (F X)) (hg : g.hom = F.map X X (power e T)) :
    ((carry g x).pairLaw x).map (fun z => z.1 - z.2) =
      gaussianReal 0 (dist x (carry g x) ^ 2).toNNReal := by
  have gp := Score2.gaussianPair (Score2.isGaussian_pairLaw_symm (hs.joint h hb T g hg))
    ((mean_carry g x).trans (hs.mean h)) (hs.mean h)
  rw [dist_comm x, dist_sq_eq]
  simpa only [one_mul, neg_mul, neg_sq, one_pow, mul_one, mul_neg, sub_eq_add_neg]
    using gp.map_linear 1 (-1)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spool
