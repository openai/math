module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Branch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Walk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RectangleSave
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy.Increment

/-!
# Branch saving theorem and save API
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy

open ArithmeticGeometry.Langlands

open Filter MeasureTheory Reading NumberField
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {X : Type} [Finite X]
variable {I : Type} [Finite I]
local notation "R" => AinfC p

lemma rate_side (p : ℕ) [Fact p.Prime] {B : ℕ} (hb : B ≠ 0) (m : ℕ) :
    rate p (p^m * B) = m + rate p B := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [rate,rate,Nat.cast_mul,Nat.cast_pow,
    Real.log_mul (pow_ne_zero _ hp) (by positivity),Real.log_pow,
    add_div,mul_div_cancel_right₀ _ (log_pos p).ne']

omit [Finite X] in
lemma Plan.fee_box (P : Plan p I X) :
    P.fee = ENNReal.ofReal ((∑ᶠ i, Real.log ↑(p^P.m * P.B i : ℕ)) / Real.log p - P.n) := by
  let _ := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype,Finset.sum_div]
  change _ = ENNReal.ofReal ((∑ i, rate p _) - P.n)
  simp only [rate_side p (P.pos _)]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.card_eq_fintype_card,nsmul_eq_mul,← Nat.cast_mul,← P.split,
    Nat.cast_add,add_right_comm,add_sub_cancel_right,ENNReal.ofReal_add
      (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => rate_nonneg ..)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => rate_nonneg ..),
    ENNReal.ofReal_natCast,Plan.fee,finsum_eq_sum_of_fintype]

variable {N : Type} [Nontrivial N] [VerticalSystem]
variable [TestAPI] [DigitLaws] [BoxBranchAPI]

/-- Copying with branch saving (`W:save`). Side lengths needn't be equal. -/
theorem box {w : Window p N} {L : Type} [Finite L] [Nonempty L]
    {s : w.State L} {t} {x : L → X} (hx : w.Held s (0,t) x)
    (a : Apt N)
    {K : Type} [Field K] [NumberField K] (σ : K →+* Cp p)
    (e : Module.Basis I ℤ (𝓞 K))
    (m : ℕ) {M : I → ℕ} (hM : ∀ i, M i ≠ 0)
    (hp : ∀ i, p^m ∣ M i) (y : X → 𝓞 K)
    (hy : ∀ i, ∃ c : ℤ, ∀ z, e.repr (y z) i ∈ Set.Ico c (c + M i)) :
    let g q := ⨅ i, (w.spectrum s).full a t x (fun z => e.repr (y z) i) q
    let j := (w.spectrum s).profile a t x (arith σ m y)
    g ≤ j ∧ ∀ (v : Plane) {u : Plane} (_ : u ≠ 0) {r : ℝ} (_ : 0 < r)
      {Y : Type} [Finite Y] (z : L → Y) (_ : ∀ b c, y (x b) = y (x c) → z b = z c),
    w.gap s (w.record (a.atTime t v) z) ≤
      ∫⁻ q in slab u r (p*r),
        ENNReal.ofReal ((∑ᶠ i, Real.log (M i)) / Real.log p - m) *
          (ENNReal.ofReal ⟪v,q⟫ - g q) + m * (ENNReal.ofReal ⟪v,q⟫ - j q) ∂Λ Plane := by
  choose B hB using hp
  have hb i : B i ≠ 0 := by
    specialize hM i
    rw [hB] at hM
    exact right_ne_zero_of_mul hM
  have boxed i : Boxed (p^m * B i) (coordinates e y i) := hB i ▸ hy i
  let P := branchPlan σ e m y B hb boxed
  intro g j
  have eg : g = P.floor s a t x := rfl
  have ej : j = P.credit s a t x := by rw [Plan.credit, branchPlan_mark]
  rw [eg,ej]
  refine ⟨P.floor_credit s a t x, ?_⟩
  intro v u hu r hr Y _ z hz
  have f : P.fee = ENNReal.ofReal ((∑ᶠ i, Real.log (M i)) / Real.log p - m) := by
    rw [P.fee_box]
    simp only [hB]
    rfl
  rw [← f]
  exact P.save ⟨u,r,hu,hr⟩ hx a v z
    (fun b c h => hz b c (e.repr.injective (Finsupp.ext h)))

theorem rectangleSave : RectangleSave where
  save_rectangle _ _ _ _ hx a v _ hu _ hr _ _ _ σ _ _ e m _ hM hp y hy _ _ z hz :=
    (box hx a σ e m hM hp y hy).2 v hu hr z hz

theorem saveLaws : Window.SaveLaws where
  save_int _ _ _ _ hx a v u hu r hr _ hM _ hy _ _ z hz := by
    have h := radix_zero ⟨u,r,hu,hr⟩ hx a v hM hy z hz
    rw [mul_loss _ ENNReal.ofReal_ne_top] at h
    exact h
  save_box _ _ _ _ hx a v _ hu _ hr _ _ _ σ ι _ e m M hM hp y hy _ _ z hz := by
    let _ := Fintype.ofFinite ι
    have h := (box hx a σ e m (fun _ => hM) (fun _ => hp) y hy).2 v hu hr z hz
    simpa only [finsum_eq_sum_of_fintype,Finset.sum_const,Finset.card_univ,
      ← Nat.card_eq_fintype_card,nsmul_eq_mul] using h
  copy_mod _ _ _ _ hx _ _ _ hu _ hr _ _ h := copy_mod hx hu hr h

theorem saveAPI : SaveAPI where
  toTestAPI := inferInstance
  toSaveLaws := saveLaws
  toRecordIncrement := recordIncrement

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Copy
