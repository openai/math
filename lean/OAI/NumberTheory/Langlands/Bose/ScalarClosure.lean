module

public import OAI.NumberTheory.Langlands.Bose.ScalarAPI
import OAI.NumberTheory.Langlands.Bose.Single.Row
import OAI.NumberTheory.Langlands.Bose.Scalar.Pressure
import OAI.NumberTheory.Langlands.Tensor.Dilate
import OAI.NumberTheory.Langlands.Tensor.SheetClosure
import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-! # Closure: scalar pressure on Euclidean placements -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Tensor Scalar Single

section
variable {X K E : Type} [Field K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ι : Type} [Fintype ι]
  {p : Price X K} {τ} (hp : p.Law τ) (hz : τ.side = 0)
  (φ : E → X) (hg : ∀ x y, p.gap τ (φ x) (φ y) = dist x y)
  {b : ℝ} (hb : 0 < b) (r : AffineEnd E) (a : ι → AffineEnd E)
  (ha : ∀ i, (a i).2 < r.2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem prof : (plus r a).prof = peak r a := by
  ext
  rw [Fan.prof_eq, peak, Finset.sup'_univ_eq_ciSup]
  rfl

include ha in
private theorem int_peak (b) :
    Integrable (fun z => peak r a z - aff r z) (nu E b) := by
  rw [← prof]
  apply (nu_calls b).integrable_pl ((plus r a).pl.sub (.aff r))
  filter_upwards [(peak_plus r a ha).near] with z hz using sub_eq_zero.mpr hz


include hp hz hg hb ha in
private theorem cost :
    p.cost (Pressure.sheet (φ r.1) (fun i => φ (a i).1)
      (fun k => -(r.2 / b * k)) (fun i k => (a i).2 / b * k)) =
      ↑(∫ z, peak r a z - aff r z ∂(nu E b)) := by
  have hi : Function.Injective φ := fun x y h =>
    dist_eq_zero.mp (by rw [← hg, h, hg, dist_self])
  have := sheetAPI
  have law := hp.along φ
  have gap x y : (p.along φ).gap τ x y = dist x y := by rw [Price.along_gap, hg]
  let σ : Stage E K := ⟨_, τ, b, hb, law, law.sheet, Price.flatGap_dist gap, hz⟩
  have hd : σ.dist = fun v => ‖v‖ := funext fun v => (gap 0 v).trans (dist_zero_left v)
  have rho := row_formula 0 r a σ (.zero _) hd ha
  change (p.along φ).cost (row 0 b r a) = _ at rho
  rw [prof, cutNu_zero, hp.along_cost_injective hi] at rho
  refine Eq.trans ?_ rho
  congr 1
  rw [row, Sheet.place_mk, Pressure.sheet]
  congr 1
  · refine SFormat.ext ?_ ?_
    · simp [Pressure.shape, format, forall_and]
      intro x _ _ _ _
      exact ⟨fun h => ⟨by rintro _ he rfl; exact h.1 he.symm,
        by rintro _ he i rfl; exact h.2 i he.symm⟩,
        fun h => ⟨fun he => h.1 _ he.symm rfl, fun i he => h.2 _ he.symm i rfl⟩⟩
    · intro
      simp [Pressure.shape, format, mul_comm]
  · ext; simp [Single.entry, Pressure.entry]

include hp hz hg hb ha in
private theorem law (d) : Scalar.Law p φ b r a d := by
  let a' (i : Option ι) := i.elim d a
  have pk (z) : peak r a' z = max (peak r a z) (aff d z) := by
    apply eq_of_forall_ge_iff
    simp only [peak_le_iff, max_le_iff, Option.forall, a', Option.elim_none, Option.elim_some]
    tauto
  have high (hd : d.2 < r.2) : ∀ i, (a' i).2 < r.2 := Option.forall.mpr ⟨hd, ha⟩
  have := sheetAPI
  constructor
  · rw [← cost_pressure hp, cost hp hz φ hg hb r a ha]
  · intro hd
    simp_rw [← pk]
    rw [← cost_pressure_option hp, ← cost hp hz φ hg hb r a' (high hd)]
    congr 2
    · ext i; cases i <;> rfl
    · ext i; cases i <;> simp [a']
  · exact int_peak r a ha _
  · intro hd
    simp_rw [← pk]
    exact int_peak r a' (high hd) _

end

public theorem scalarAPI : ScalarAPI where
  law hp hz := by
    intro E _ _ _ _ _ φ hg b hb ι _ r a ha
    exact law hp hz φ hg hb r a ha

end OAI.NumberTheory.Langlands.Bose
