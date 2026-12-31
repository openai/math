module

public import OAI.ArithmeticGeometry.Langlands.Pack.NF.NumberGrowth
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Peak growth consequences and house estimates

The cutoff recurrence yields near-linear bounds with factor
exponential in log-star, and separately, slow enough losses for
the arithmetic cutoffs.
-/

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack.NF

open Analysis.Langlands NumberTheory.Langlands
open Filter Real

variable {E : Type} [Field E] [NumberField E]
variable {t : Seq E}

public theorem soft_roof (rule : Rule (B t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, B t T / T ≤ C * log (slow T) := by
  obtain ⟨r,rp,g⟩ := rule
  let f T := B t T / T
  let s T := log (slow T)
  have high : ∀ᶠ T in atTop, 1 ≤ T ∧ 1 ≤ s T := by
    apply Growth.atTopReal
    intro U _ ht
    exact (show ∀ᶠ T in U.f, 1 ≤ T from by growth [ht]).and (by growth unfold [slow] [ht])
  obtain ⟨T₀,high⟩ := eventually_atTop.mp high
  have claim : ∀ᶠ T in atTop, T₀ ≤ cutoff T ∧ cutoff T + 1 ≤ T ∧
      r * s (cutoff T) ≤ s T ∧ f T ≤ r * f (cutoff T) := by
    apply Growth.atTopReal
    intro U le ht
    apply Eventually.and (by growth unfold [cutoff] [ht])
    apply Eventually.and (by growth unfold [cutoff] [ht])
    apply Eventually.and
    · growth +allPairs unfold [slow,cutoff] [ht]
    · filter_upwards [g.filter_mono le, (eventually_gt_atTop 0).filter_mono le] with T h p
      exact (div_le_iff₀ p).mpr (h.trans (le_of_eq (by unfold f; ring)))
  obtain ⟨T₁,claim⟩ := eventually_atTop.mp claim
  let C := B t T₁
  have cp : 0 < C := one_pos.trans_le (B_one ..)
  refine ⟨C,cp,eventually_atTop.mpr ⟨T₀,?_⟩⟩
  change ∀ T, T₀ ≤ T → f T ≤ C * s T
  apply ascend
  intro T h ih
  rcases le_total T T₁ with small|later
  · obtain ⟨tp,sp⟩ := high T h
    apply le_trans _ (le_mul_of_one_le_right cp.le sp)
    exact (div_le_iff₀ (one_pos.trans_le tp)).mpr
      ((B_mono t small).trans (le_mul_of_one_le_right cp.le tp))
  · obtain ⟨early,less,contract,step⟩ := claim T later
    apply step.trans
    apply (mul_le_mul_of_nonneg_left (ih _ early less) rp.le).trans
    rw [mul_left_comm r C]
    exact mul_le_mul_of_nonneg_left contract cp.le

public theorem soft {I : Type} {U : UFrame I} {T : I → ℝ}
    (rule : Rule (B t)) (ht : Huge (U.cls T)) :
    Subpower (U.cls (fun i ↦ slow (T i))) (U.cls (fun i ↦ B t (T i) / T i)) := by
  obtain ⟨C,_,le⟩ := soft_roof rule
  have big : Huge (U.cls (fun i ↦ slow (T i))) := by growth unfold [slow] [ht]
  growth [ht,big,at_large ht le, Eventually.of_forall (f := U.f) (fun i ↦ B_one t (T i))]

theorem star (rule : Rule (B t)) {A : ℝ} (ap : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ T, 1/2 ≤ T → T ≤ exp^[n] 1 →
      A * B t T / T ≤ C ^ (n+1) := by
  obtain ⟨r,rp,step⟩ := rule
  let f T := A * B t T / T
  have recu : ∀ᶠ T in atTop, f T ≤ r * f (cutoff T) := by
    filter_upwards [step,eventually_gt_atTop 0] with T h p
    apply (div_le_iff₀ p).mpr
    exact (mul_le_mul_of_nonneg_left h ap.le).trans (le_of_eq (by unfold f; ring))
  have two : ∀ᶠ T in atTop, 1 < T ∧
      ∃ S, 1/2 ≤ S ∧ S ≤ log T ∧ f T ≤ (r*r) * f S := by
    apply Growth.atTopReal
    intro U le ht
    have big : Huge (U.cls cutoff) := by growth unfold [cutoff] [ht]
    have lo : ∀ᶠ T in U.f, 1/2 ≤ cutoff (cutoff T) := by growth unfold [cutoff] [big]
    have hi : ∀ᶠ T in U.f, cutoff (cutoff T) ≤ log T := by growth unfold [cutoff] [ht]
    filter_upwards [lo,hi,recu.filter_mono le,at_large big recu,
      (eventually_gt_atTop 1).filter_mono le] with T l h s₁ s₂ p
    refine ⟨p,_,l,h,?_⟩
    rw [mul_assoc]
    exact s₁.trans (mul_le_mul_of_nonneg_left s₂ rp.le)
  obtain ⟨T₀,ok⟩ := eventually_atTop.mp two
  let C := max 1 (max (r*r) (2*(A*B t T₀)))
  have c : 1 ≤ C := le_max_left ..
  have low {T : ℝ} (tp : 1/2 ≤ T) (small : T ≤ T₀) (n : ℕ) :
      f T ≤ C ^ (n+1) := by
    rw [pow_succ]
    apply le_trans _ (le_mul_of_one_le_left (zero_le_one.trans c) (one_le_pow₀ c))
    apply (div_le_iff₀ (by linarith : 0 < T)).mpr
    apply (mul_le_mul_of_nonneg_left (B_mono t small) ap.le).trans
    have : 2*(A*B t T₀) ≤ C := (le_max_right ..).trans (le_max_right ..)
    nlinarith
  refine ⟨C,one_pos.trans_le c,?_⟩
  intro n
  induction n with
  | zero =>
    intro T tp e
    exact low tp ((show T ≤ 1 from e).trans (ok T₀ le_rfl).1.le) _
  | succ n ih =>
    intro T tp e
    rcases le_total T T₀ with h|h
    · exact low tp h _
    obtain ⟨p,S,l,u,g⟩ := ok T h
    rw [Function.iterate_succ_apply'] at e
    have m := ih S l (u.trans ((log_le_iff_le_exp (one_pos.trans p)).mpr e))
    rw [pow_succ' _ (n+1)]
    apply (g.trans (mul_le_mul_of_nonneg_left m (by positivity))).trans
    exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..))
      (pow_nonneg (zero_le_one.trans c) _)

theorem power (rule : Rule (B t)) {A : ℝ} (ap : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 1/2 ≤ T → A * B t T ≤ C * T ^ (1.01:ℝ) := by
  have h : ∀ᶠ T in atTop, A * B t T ≤ T ^ (1.01:ℝ) := by
    obtain ⟨D,_,le⟩ := soft_roof rule
    apply Growth.atTopReal
    intro U top ht
    growth unfold [slow] [ht,ap,le.filter_mono top]
  obtain ⟨T₀,ok⟩ := eventually_atTop.mp h
  let w := (1/2:ℝ) ^ (1.01:ℝ)
  let C := max 1 (A*B t T₀ / w)
  have c : 1 ≤ C := le_max_left ..
  have cp := one_pos.trans_le c
  refine ⟨C,cp,?_⟩
  intro T tp
  rcases le_total T T₀ with h|h
  · apply (mul_le_mul_of_nonneg_left (B_mono t h) ap.le).trans
    have wp : 0 < w := by unfold w; positivity
    apply le_trans ((div_le_iff₀ wp).mp (le_max_right ..) : _ ≤ C * w)
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by norm_num) tp (by norm_num)) cp.le
  · exact (ok T h).trans (le_mul_of_one_le_left (rpow_nonneg (by linarith) _) c)

/-- Roof controlling both conjugates and an integer denominator. -/
theorem roof (E : Type) [Field E] [NumberField E] :
    ∃ A : ℝ, 0 < A ∧ ∀ (t : Seq E) {p j T}, InRange T p j →
      (∀ σ : E →ₐ[ℚ] ℂ, ‖σ (t p j)‖ ≤ exp (A * B t T)) ∧
      ∃ d : ℕ, 0 < d ∧ d ≤ exp (A * B t T) ∧ IsIntegral ℤ (d * t p j) := by
  let w (σ : E →ₐ[ℚ] ℂ) := ∑ i, ‖σ (basis E i)‖
  obtain ⟨D,hD⟩ := (Set.finite_range w).bddAbove
  let A := max 0 D + rank E
  have ar : (rank E : ℝ) ≤ A := le_add_of_nonneg_left (le_max_left ..)
  refine ⟨A,one_pos.trans_le ((rank_one E).trans ar),?_⟩
  intro t p j T h
  constructor
  · intro σ
    have mul (i) :
        ‖σ (coord (t p j) i • basis E i)‖ ≤ exp (B t T) * ‖σ (basis E i)‖ := by
      rw [Rat.smul_def,map_mul,map_ratCast,norm_mul,Complex.norm_ratCast]
      gcongr
      exact (abs_le_wide ..).trans ((wide_htE _).trans (exp_le_exp.mpr (B_ge t h)))
    rw [← coord_sum (t p j),map_sum]
    apply ((norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ ↦ mul i))).trans
    rw [← Finset.mul_sum]
    have wg : w σ ≤ exp (max 0 D) :=
      (hD ⟨_,rfl⟩).trans ((le_max_right ..).trans (by linarith [add_one_le_exp (max 0 D)]))
    apply (mul_le_mul_of_nonneg_left wg (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    unfold A
    nlinarith [rank_one E,B_one t T,show (0:ℝ) ≤ max 0 D from le_max_left ..]
  · obtain ⟨d,dp,small,cleared⟩ := clear (t p j)
    exact ⟨d,dp,small.trans (exp_le_exp.mpr
      (mul_le_mul ar (B_ge t h) (htE_nonneg _) ((Nat.cast_nonneg _).trans ar))),cleared⟩

public theorem sharp_house (rule : Rule (B t)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p j, 0 < j → ∀ σ : E →ₐ[ℚ] ℂ,
      ‖σ (t p j)‖ ≤ exp (C * tau p j ^ (1.01:ℝ)) ∧
      ∀ n : ℕ, tau p j ≤ exp^[n] 1 → ‖σ (t p j)‖ ≤ exp (C^(n+1) * tau p j) := by
  obtain ⟨A,ap,g⟩ := roof E
  obtain ⟨C,cp,c⟩ := power rule ap
  obtain ⟨D,dp,d⟩ := star rule ap
  refine ⟨max C D,cp.trans_le (le_max_left ..),?_⟩
  intro p j jp σ
  have h := (g t (p := p) ⟨jp,le_rfl⟩).1 σ
  have half := (stamp_half p).trans (stamp_tau jp)
  have tp : 0 < tau p j := by linarith
  constructor
  · exact h.trans (exp_le_exp.mpr ((c _ half).trans (by gcongr; exact le_max_left ..)))
  · intro n le
    apply h.trans
    rw [exp_le_exp,← div_le_iff₀ tp]
    exact (d n _ half le).trans (pow_le_pow_left₀ dp.le (le_max_right ..) _)

public theorem poly_house (poly : Poly (B t)) :
    ∃ (C : ℝ) (m : ℕ), 0 < C ∧ ∀ p,
      let H := exp (C * (1+stamp p)^m)
      (∀ σ : E →ₐ[ℚ] ℂ, ‖σ (t p 1)‖ ≤ H) ∧
      ∃ d : ℕ, 0 < d ∧ d ≤ H ∧ IsIntegral ℤ (d * t p 1) := by
  obtain ⟨A,ap,g⟩ := roof E
  obtain ⟨m,h⟩ := poly
  obtain ⟨S,start⟩ := eventually_atTop.mp h
  refine ⟨A * B t S,m,mul_pos ap (one_pos.trans_le (B_one ..)),?_⟩
  intro p H
  obtain ⟨hg,d,dp,le,clear⟩ := g t (show InRange (stamp p) p 1 from ⟨by decide,(tau_one _).le⟩)
  have cmp : exp (A * B t (stamp p)) ≤ H := by
    unfold H
    rw [exp_le_exp,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ap.le
    rcases le_total (stamp p) S with hp|hp
    · exact (B_mono t hp).trans (le_mul_of_one_le_right (zero_le_one.trans (B_one ..))
        (one_le_pow₀ (by linarith [stamp_pos p])))
    · apply (start _ hp).trans
      apply le_trans (pow_le_pow_left₀ (stamp_pos p).le (le_add_of_nonneg_left zero_le_one) _)
      exact le_mul_of_one_le_left (pow_nonneg (by linarith [stamp_pos p]) _) (B_one ..)
  exact ⟨fun σ ↦ (hg σ).trans cmp,d,dp,le.trans cmp,clear⟩

end OAI.ArithmeticGeometry.Langlands.Pack.NF
