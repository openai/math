module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Kiosk
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Soft sums

Finite real arithmetic at width `w`, allowing zero width (the max law).
The lemmas are stated for nonnegative inputs; in particular width-zero
comparisons automatically have the correct empty case.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

open Real

variable {α β : Type} [Fintype α] [Fintype β]
variable {w x y z : ℝ} {f g : α → ℝ}

lemma softs_zero_le {x : ℝ} (hx : 0 ≤ x) :
    softs 0 f ≤ x ↔ ∀ i, f i ≤ x := by
  rw [softs, ite_eq_left rfl]
  cases isEmpty_or_nonempty α
  · simp [hx]
  · rw [dite_eq_left Finset.univ_nonempty]
    simp

lemma le_softs_zero (f : α → ℝ) (i : α) : f i ≤ softs 0 f := by
  have : Nonempty α := ⟨i⟩
  rw [softs, ite_eq_left rfl, dite_eq_left Finset.univ_nonempty]
  exact Finset.le_sup' f (Finset.mem_univ i)

lemma softs_nonneg (w : ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ softs w f := by
  by_cases h : w = 0
  · subst w
    rcases isEmpty_or_nonempty α with _|⟨⟨i⟩⟩
    · simp [softs]
    · exact (hf i).trans (le_softs_zero f i)
  rw [softs, ite_eq_right h]
  exact rpow_nonneg (Finset.sum_nonneg fun i _ => rpow_nonneg (hf i) _) _

lemma softs_rpow (hw : w ≠ 0) (hf : ∀ i, 0 ≤ f i) :
    softs w f ^ w⁻¹ = ∑ i, f i ^ w⁻¹ := by
  rw [softs, ite_eq_right hw]
  exact rpow_rpow_inv (Finset.sum_nonneg fun i _ => rpow_nonneg (hf i) _) hw

lemma softs_mono (hw : 0 ≤ w) (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) :
    softs w f ≤ softs w g := by
  have hg i := (hf i).trans (h i)
  rcases hw.eq_or_lt with rfl|pos
  · exact (softs_zero_le (softs_nonneg _ hg)).2 (fun i => (h i).trans (le_softs_zero g i))
  rw [← rpow_le_rpow_iff (softs_nonneg _ hf) (softs_nonneg _ hg) (inv_pos.mpr pos),
    softs_rpow pos.ne' hf, softs_rpow pos.ne' hg]
  exact Finset.sum_le_sum fun i _ => rpow_le_rpow (hf i) (h i) (by positivity)

lemma le_softs (hw : 0 ≤ w) (hf : ∀ i, 0 ≤ f i) (i : α) : f i ≤ softs w f := by
  rcases hw.eq_or_lt with rfl|pos
  · exact le_softs_zero f i
  rw [← rpow_le_rpow_iff (hf i) (softs_nonneg _ hf) (inv_pos.mpr pos), softs_rpow pos.ne' hf]
  exact Finset.single_le_sum (fun i _ => rpow_nonneg (hf i) _) (Finset.mem_univ i)

lemma softs_equiv (w : ℝ) (e : β ≃ α) (f : α → ℝ) :
    softs w (fun i => f (e i)) = softs w f := by
  by_cases h : w = 0
  · simp only [softs, h, ite_eq_left]
    rcases isEmpty_or_nonempty α with _|⟨⟨i⟩⟩
    · have : IsEmpty β := ⟨fun i => isEmptyElim (e i)⟩
      simp
    have : Nonempty β := ⟨e.symm i⟩
    have : Nonempty α := ⟨i⟩
    apply eq_of_forall_ge_iff
    intro x
    simp [e.surjective.forall]
  simp only [softs,ite_eq_right h]
  exact congrArg (· ^ w) (e.sum_comp (fun i => f i ^ w⁻¹))

lemma softs_sigma (hw : 0 ≤ w) {ι : α → Type} [∀ i, Fintype (ι i)]
    {f : Sigma ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    softs w f = softs w (fun i => softs w (fun j => f ⟨i,j⟩)) := by
  rcases hw.eq_or_lt with rfl|pos
  · have h₁ := softs_nonneg 0 hf
    have h₂ i := softs_nonneg 0 (fun j => hf ⟨i,j⟩)
    apply le_antisymm
    · rw [softs_zero_le (softs_nonneg _ h₂)]
      simp only [Sigma.forall]
      exact fun i j => le_trans (le_softs_zero (fun j => f ⟨i,j⟩) j)
        (le_softs_zero (fun i => softs 0 (fun j => f ⟨i,j⟩)) i)
    simp_rw [softs_zero_le h₁]
    exact fun i j => le_softs_zero _ _
  rw [softs, ite_eq_right pos.ne', Fintype.sum_sigma, softs, ite_eq_right pos.ne']
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (softs_rpow pos.ne' (fun j => hf ⟨i,j⟩)).symm)

lemma softs_sum (hw : 0 ≤ w) {f : α ⊕ β → ℝ} (hf : ∀ i, 0 ≤ f i) :
    softs w f = soft w (softs w (fun i => f (.inl i))) (softs w (fun i => f (.inr i))) := by
  rcases hw.eq_or_lt with rfl|pos
  · have h₁ := softs_nonneg 0 hf
    have h₂ := softs_nonneg 0 (fun i => hf (.inl i))
    rw [soft,ite_eq_left rfl]
    apply le_antisymm
    · rw [softs_zero_le (le_max_of_le_left h₂), Sum.forall]
      exact ⟨fun i => le_max_of_le_left (le_softs_zero (fun i => f (.inl i)) i),
        fun i => le_max_of_le_right (le_softs_zero (fun i => f (.inr i)) i)⟩
    rw [max_le_iff, softs_zero_le h₁, softs_zero_le h₁]
    exact ⟨fun i => le_softs_zero _ _,fun i => le_softs_zero _ _⟩
  rw [softs, ite_eq_right pos.ne', Fintype.sum_sum_type,soft, ite_eq_right pos.ne',
    softs_rpow pos.ne' (fun i => hf (.inl i)), softs_rpow pos.ne' (fun i => hf (.inr i))]

lemma softs_empty [IsEmpty α] (w) (f : α → ℝ) : softs w f = 0 := by
  by_cases h : w = 0
  · simp [softs,h]
  simp [softs,h, zero_rpow]

lemma softs_unique [Unique α] (w) (hf : ∀ i, 0 ≤ f i) :
    softs w f = f default := by
  unfold softs
  split
  · simp
  · simpa using rpow_inv_rpow (hf default) ‹w ≠ 0›

lemma softs_mul_left (hw : 0 ≤ w) (hx : 0 ≤ x) (hf : ∀ i, 0 ≤ f i) :
    softs w (fun i => x * f i) = x * softs w f := by
  rcases hw.eq_or_lt with rfl|pos
  · rw [softs, ite_eq_left rfl,softs,ite_eq_left rfl]
    split
    · rw [Finset.mul₀_sup']; exact hx
    · simp
  rw [softs, ite_eq_right pos.ne',softs,ite_eq_right pos.ne']
  simp_rw [mul_rpow hx (hf _)]
  rw [← Finset.mul_sum, mul_rpow (by positivity) (Finset.sum_nonneg
    fun i _ => rpow_nonneg (hf i) _), rpow_inv_rpow hx pos.ne']

lemma softs_mul_right (hw : 0 ≤ w) (hx : 0 ≤ x) (hf : ∀ i, 0 ≤ f i) :
    softs w (fun i => f i * x) = softs w f * x := by
  simpa only [mul_comm x] using softs_mul_left hw hx hf

lemma softs_prod (hw : 0 ≤ w) {f : α × β → ℝ} (hf : ∀ i, 0 ≤ f i) :
    softs w f = softs w (fun i => softs w (fun j => f (i,j))) := by
  rw [← softs_equiv w (Equiv.sigmaEquivProd α β)]
  exact softs_sigma hw (fun i => hf _)

lemma softs_mul_prod (hw : 0 ≤ w) (hf : ∀ i, 0 ≤ f i)
    {g : β → ℝ} (hg : ∀ i, 0 ≤ g i) :
    softs w (fun i : α × β => f i.1 * g i.2) = softs w f * softs w g := by
  rw [softs_prod hw (fun i => mul_nonneg (hf _) (hg _))]
  simp only [softs_mul_left hw (hf _) hg, softs_mul_right hw (softs_nonneg w hg) hf]

lemma softs_bool (w) (f : Bool → ℝ) :
    softs w f = soft w (f false) (f true) := by
  unfold softs soft
  split
  · apply eq_of_forall_ge_iff
    intro x
    simp [and_comm]
  · rw [Fintype.sum_bool,add_comm]

lemma softs_fin_two (w) (f : Fin 2 → ℝ) :
    softs w f = soft w (f 0) (f 1) := by
  unfold softs soft
  split
  · apply eq_of_forall_ge_iff
    intro x
    simp [Fin.forall_fin_two]
  · rw [Fin.sum_univ_two]

lemma softs_option (hw : 0 ≤ w) {f : Option α → ℝ} (hf : ∀ i, 0 ≤ f i) :
    softs w f = soft w (softs w (fun i => f (some i))) (f none) := by
  rw [← softs_equiv w (Equiv.optionEquivSumPUnit α).symm,
    softs_sum hw (fun _ => hf _), softs_unique w (α := Unit) (fun _ => hf _)]
  rfl

lemma softs_const [Nonempty α] (hw : 0 ≤ w) (hx : 0 ≤ x) :
    softs w (fun _ : α => x) = Fintype.card α ^ w * x := by
  rcases hw.eq_or_lt with rfl|pos
  · simp [softs]
  rw [softs, ite_eq_right pos.ne', Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    mul_rpow (by positivity) (by positivity), rpow_inv_rpow hx pos.ne']

lemma softs_zero_fun (hw : 0 ≤ w) : softs w (fun _ : α => 0) = 0 := by
  cases isEmpty_or_nonempty α
  · exact softs_empty ..
  · rw [softs_const hw le_rfl,mul_zero]

lemma softs_support (hw : 0 ≤ w) (hf : ∀ i, 0 ≤ f i)
    (p : α → Prop) [DecidablePred p] :
    softs w f =
      soft w (softs w (fun i : {i // p i} => f i))
        (softs w (fun i : {i // ¬ p i} => f i)) := by
  rw [← softs_equiv w (Equiv.sumCompl p),
    softs_sum hw (fun _ => hf _)]
  rfl

lemma soft_nonneg (w) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ soft w x y := by
  unfold soft
  split <;> positivity

lemma soft_comm (w x y) : soft w x y = soft w y x := by
  unfold soft
  rw [max_comm,add_comm]

lemma soft_rpow (hw : w ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    soft w x y ^ w⁻¹ = x ^ w⁻¹ + y ^ w⁻¹ := by
  rw [soft,ite_eq_right hw,rpow_rpow_inv (by positivity) hw]

lemma soft_mono {x' y'} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ x') (i : y ≤ y') : soft w x y ≤ soft w x' y' := by
  unfold soft
  split
  · exact max_le_max h i
  exact rpow_le_rpow (by positivity)
    (add_le_add (rpow_le_rpow hx h (by positivity)) (rpow_le_rpow hy i (by positivity))) hw

lemma soft_zero_right (w) (hx : 0 ≤ x) : soft w x 0 = x := by
  unfold soft
  split
  · exact max_eq_left hx
  · rw [zero_rpow (inv_ne_zero ‹w ≠ 0›),add_zero,rpow_inv_rpow hx ‹w ≠ 0›]

lemma soft_zero_left (w) (hx : 0 ≤ x) : soft w 0 x = x := by
  rw [soft_comm,soft_zero_right w hx]

lemma le_soft_left (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ soft w x y :=
  (soft_zero_right w hx).symm.trans_le (soft_mono hw hx le_rfl le_rfl hy)

lemma le_soft_right (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y ≤ soft w x y :=
  (soft_zero_left w hy).symm.trans_le (soft_mono hw le_rfl hy hx le_rfl)

lemma soft_self (hw : 0 ≤ w) (hx : 0 ≤ x) : soft w x x = 2 ^ w * x := by
  simpa [softs_bool] using softs_const (α := Bool) hw hx

lemma soft_le (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    soft w x y ≤ 2 ^ w * max x y := by
  rw [← soft_self hw (by positivity)]
  exact soft_mono hw hx hy (le_max_left ..) (le_max_right ..)

lemma soft_mul_left (hw : 0 ≤ w) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    soft w (z*x) (z*y) = z * soft w x y := by
  simpa [softs_bool] using softs_mul_left hw hz (f := fun b : Bool => if b then y else x)
    (by intro b; split <;> assumption)

lemma soft_mul_right (hw : 0 ≤ w) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    soft w (x*z) (y*z) = soft w x y * z := by
  simpa only [mul_comm z] using soft_mul_left hw hz hx hy

lemma soft_assoc (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    soft w (soft w x y) z = soft w x (soft w y z) := by
  rcases hw.eq_or_lt with rfl|pos
  · simp [soft,max_assoc]
  conv =>
    lhs; rw [soft,ite_eq_right pos.ne',soft_rpow pos.ne' hx hy]
  rw [soft,ite_eq_right pos.ne',soft_rpow pos.ne' hy hz, add_assoc]

lemma softs_fin_cons (hw : 0 ≤ w) {n} {f : Fin (n+1) → ℝ} (hf : ∀ i, 0 ≤ f i) :
    softs w f = soft w (f 0) (softs w (fun i => f (Fin.succ i))) := by
  rw [← softs_equiv w (finSuccEquiv n).symm, softs_option hw (fun _ => hf _), soft_comm]
  simp

open Filter Topology

variable {ι : Type*} {l : Filter ι} {b x₁ y₁ : ι → ℝ}

/-- Joint continuity, through width zero. -/
lemma tendsto_soft
    (wb : Tendsto b l (𝓝 w)) (hx : Tendsto x₁ l (𝓝 x)) (hy : Tendsto y₁ l (𝓝 y))
    (nw : 0 ≤ w)
    (event : ∀ᶠ i in l, 0 ≤ b i ∧ 0 ≤ x₁ i ∧ 0 ≤ y₁ i) :
    Tendsto (fun i => soft (b i) (x₁ i) (y₁ i)) l (𝓝 (soft w x y)) := by
  rcases nw.eq_or_lt with rfl|pos
  · rw [soft,ite_eq_left rfl]
    have upper : Tendsto (fun i => 2 ^ b i * max (x₁ i) (y₁ i)) l (𝓝 (max x y)) := by
      simpa using ((tendsto_const_nhds (x := (2:ℝ))).rpow wb (by simp)).mul (hx.max hy)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hx.max hy) upper
      (event.mono (fun i h => max_le (le_soft_left h.1 h.2.1 h.2.2)
        (le_soft_right h.1 h.2.1 h.2.2)))
      (event.mono (fun i h => soft_le h.1 h.2.1 h.2.2))
  rw [soft,ite_eq_right pos.ne']
  have bi := wb.inv₀ pos.ne'
  refine (((hx.rpow bi (.inr (by positivity))).add (hy.rpow bi (.inr (by positivity)))).rpow
    wb (.inr pos)).congr' ?_
  filter_upwards [wb.eventually (eventually_ne_nhds pos.ne')] with i hi
  rw [soft,ite_eq_right hi]

lemma softs_width_mono {w' : ℝ} (hw : 0 ≤ w) (hf : ∀ i, 0 ≤ f i) (le : w ≤ w') :
    softs w f ≤ softs w' f := by
  rcases hw.eq_or_lt with rfl|pos
  · exact (softs_zero_le (softs_nonneg _ hf)).mpr (le_softs le hf)
  have pos' := pos.trans_le le
  have h₂ := softs_nonneg w' hf
  have bd := le_softs pos'.le hf
  rcases h₂.eq_or_lt with eq|nz
  · have : f = fun _ => 0 := funext fun i => le_antisymm ((bd i).trans eq.ge) (hf i)
    rw [this, softs_zero_fun pos.le, softs_zero_fun pos'.le]
  let c := (softs w' f)⁻¹
  have hc : 0 < c := inv_pos.mpr nz
  have top : softs w' (fun i => c * f i) = 1 :=
    (softs_mul_left pos'.le hc.le hf).trans (inv_mul_cancel₀ nz.ne')
  have hg i := mul_nonneg hc.le (hf i)
  rw [← mul_le_mul_iff_right₀ hc, ← softs_mul_left pos.le hc.le hf,
    ← softs_mul_left pos'.le hc.le hf, top, ← rpow_le_rpow_iff (softs_nonneg w hg)
      zero_le_one (inv_pos.mpr pos), softs_rpow pos.ne' hg, one_rpow]
  calc
    _ ≤ ∑ i, (c * f i) ^ w'⁻¹ := Finset.sum_le_sum fun i _ =>
      rpow_le_rpow_of_exponent_ge' (hg i) ((le_softs pos'.le hg i).trans top.le)
        (by positivity) (by simpa [one_div] using one_div_le_one_div_of_le pos le)
    _ = 1 := by rw [← softs_rpow pos'.ne' hg, top,one_rpow]

lemma soft_width_mono {w' : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) (le : w ≤ w') :
    soft w x y ≤ soft w' x y := by
  simpa [softs_bool] using softs_width_mono hw (f := fun b : Bool => if b then y else x)
    (by intro b; split <;> assumption) le

end OAI.NumberTheory.Langlands.BlochKato.Price
