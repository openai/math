module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Coarse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Criteria

/-!
# Passing to factorial scales; selectors

We also set conventions for paying assay cost in terms of windows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common CategoryTheory

namespace BSD.P4.Interp

local notation "Ω" => AlgebraicClosure ℚ

open BSD.P2 Filter

lemma factorial_top : Tendsto Nat.factorial atTop atTop :=
  tendsto_atTop_mono Nat.self_le_factorial tendsto_id

lemma factorial_real_top : Tendsto (fun l : ℕ => (l.factorial : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp factorial_top

namespace DivTable

variable {T : Tower} (S : DivTable T) (n : ℕ+) {w : ℚ}

/-- Exponent of sections at scale k. -/
abbrev degAt (w : ℚ) (k : ℕ) := (S.pencil n).power (S.width n w) k

theorem eventually_degAt (hw : 0 ≤ w) :
    ∀ᶠ l : ℕ in atTop,
      (S.degAt n w l.factorial : ℝ) = l.factorial * (w : ℝ) := by
  filter_upwards [eventually_ge_atTop w.den] with l hl
  obtain ⟨t,ht⟩ := Nat.dvd_factorial w.den_pos hl
  have e : w*l.factorial = ((w.num.toNat*t : ℕ) : ℚ) := by
    rw [ht,Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, Nat.cast_mul,
      show (w.num.toNat : ℚ) = _ from
        (by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hw) :
          (w.num.toNat : ℚ) = (w.num : ℚ))]
  rw [degAt,power,e,Nat.floor_natCast,mul_comm _ (w:ℝ)]
  exact_mod_cast e.symm

theorem degAt_top (hw : 0 < w) :
    Tendsto (fun l : ℕ => S.degAt n w l.factorial) atTop atTop := by
  apply tendsto_atTop.mpr
  intro d
  have ht := factorial_real_top.atTop_mul_const' (show 0 < (w:ℝ) by exact_mod_cast hw)
  filter_upwards [ht.eventually (eventually_ge_atTop (d:ℝ)),S.eventually_degAt n hw.le]
    with l hl he
  exact Nat.cast_le.mp (hl.trans he.ge)

/-- Dimension bounded discrepancy below linear. -/
def defect : ℝ := ∑ g, ((S.pencil n).start g : ℝ)

lemma card_mon_lower (d : ℕ) :
    d*(T.deg n : ℝ) ≤ Fintype.card (S.Mon n d) + S.defect n := by
  unfold defect
  rw [← Nat.cast_sum, ← S.pencil_deg n]
  exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_succ d)).trans (Pencil.card_hMon_lower ..)

lemma card_mon_upper (d : ℕ) :
    Fintype.card (S.Mon n d) ≤ (d+1)*(T.deg n : ℝ) := by
  rw [← S.pencil_deg n]
  exact_mod_cast (S.pencil n).card_hMon_upper d

/-- Convert a loss allowance expressed in terms of asymptotic dimensions. -/
lemma loss_slack (hw : 0 < w) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop,
      let k := l.factorial
      q * (k * (S.width n w : ℝ)) + C ≤ (q+ε)*Fintype.card (S.Col n w k) := by
  have ht := (factorial_real_top.atTop_mul_const'
    (show 0 < (S.width n w : ℝ) by exact_mod_cast S.width_pos n hw)).const_mul_atTop hε
  filter_upwards [ht.eventually (eventually_ge_atTop (C+(q+ε)*S.defect n)),
    S.eventually_degAt n hw.le] with l hl he
  intro k
  have h := S.card_mon_lower n (S.degAt n w k)
  change (S.degAt n w k : ℝ)*_ ≤ Fintype.card (S.Col n w k) + _ at h
  have hd : (S.degAt n w k : ℝ)*(T.deg n) = k*(S.width n w : ℝ) := by
    change (S.degAt n w k : ℝ) = k*(w:ℝ) at he
    rw [he,width_eq]
    push_cast
    ring
  rw [hd] at h
  change C + (q+ε)*_ ≤ ε*(k * _) at hl
  linarith only [mul_le_mul_of_nonneg_left h (add_nonneg hq hε.le), hl]

lemma slack (hw : 0 < w) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, C ≤ ε*Fintype.card (S.Col n w l.factorial) := by
  simpa using S.loss_slack n hw (le_refl _) hε C

end DivTable

def amp (M : ℕ) : ℝ := M + 1000

lemma amp_nat (M : ℕ) : (M:ℝ) ≤ amp M := le_add_of_nonneg_right (by norm_num)
lemma amp_const (M : ℕ) : 1000 ≤ amp M := le_add_of_nonneg_left (by positivity)
lemma amp_one (M : ℕ) : 1 ≤ amp M := (amp_const M).trans' (by norm_num)
lemma amp_pos (M : ℕ) : 0 < amp M := one_pos.trans_le (amp_one M)

lemma amp_up {c : ℝ} {M i j : ℕ} (hc : c ≤ amp M) (hij : i < j) :
    c * amp M ^ i ≤ amp M ^ j := by
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (amp_pos M).le i)).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ (amp_one M) hij

/-- Assay log cost paid in terms of a (slightly enlarged) window parameter. -/
def fee (M : ℕ) (β : ℝ) := amp M ^ 10 * β

lemma fee_ge (M : ℕ) {β : ℝ} (hβ : 0 ≤ β) : β ≤ fee M β :=
  le_mul_of_one_le_left hβ (one_le_pow₀ (amp_one M))

namespace DivTable

lemma rate_big (M : ℕ) {β c : ℝ} (hβ : 0 ≤ β) (hc : c ≤ amp M) {j : ℕ} (hj : 12 ≤ j) :
    c*rate M (fee M β) ≤ amp M^j * β := by
  have hp := (amp_pos M).le
  unfold rate fee
  rw [← mul_assoc (M:ℝ), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hβ
  calc
    _ ≤ amp M * (amp M * amp M^10) := by gcongr; exact amp_nat _
    _ ≤ _ := by
      rw [← pow_succ', ← pow_succ']
      exact pow_le_pow_right₀ (amp_one M) hj

variable {T : Tower} {K : Type} [NormedField K]

def Almost (U S : DivTable T) (n : ℕ+) (σ : Ω →+* K) (M : ℕ) (β : ℝ) : Prop :=
  0 ≤ β ∧ ∀ β' > β, U.SetUp S n σ M (fee M β')

open Topology in
lemma choose_cost (M : ℕ) {w β ε : ℝ} (hw : 0 ≤ w) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∃ β' > β, 509*rate M (fee M β')*w ≤ constant M*w*β/2 + ε := by
  have h : 509*rate M (fee M β) ≤ constant M*β/2 := by
    calc
      _ ≤ amp M^12 * β := rate_big M hβ ((amp_const M).trans' (by norm_num)) le_rfl
      _ ≤ _ := by
        rw [le_div_iff₀' (by norm_num), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (amp_up ((amp_const M).trans' (by norm_num)) (by decide)) hβ
  have hc : Continuous (fun b => 509*rate M (fee M b)*w) := by unfold rate fee; fun_prop
  have he := (hc.continuousAt (x:=β)).eventually (gt_mem_nhds
    (show 509*rate M (fee M β)*w < constant M*w*β/2 + ε by
      linarith only [mul_le_mul_of_nonneg_right h hw,hε]))
  obtain ⟨b,hb,h⟩ := ((show ∀ᶠ b in 𝓝[>] β, β < b from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨b,hb,h.le⟩

open scoped Classical

variable {U S : DivTable T} {m n : ℕ+} {σ : AlgebraicClosure ℚ →+* K}
  {M : ℕ} {w : ℚ} {β : ℝ}

private lemma selector_core
    (f : U.Index n → U.Index m) (hf : ∀ a, (f a).mult = a.mult)
    {I : Set (U.Index m)} (hI : U.Orients I) (hw : 0 < w) (hβ : 0 ≤ β)
    (gates : ∀ β' > β, ∃ C, ∀ᶠ d in atTop, ∀ r, U.Fits (d+d) r →
      U.Gate S σ d (r ∘ f) C (509*rate M (fee M β')*d) (f ⁻¹' I)) :
    (U.table S n w).SelectorOver σ (f ⁻¹' I) (constant M*w*β/2) := by
  intro t ht ε hε
  obtain ⟨b,hb,hcost⟩ := choose_cost M (w:=w) (by positivity) hβ hε
  obtain ⟨C,hg⟩ := gates b hb
  filter_upwards [(S.degAt_top n hw).eventually hg,S.slack n hw hε C,S.eventually_degAt n hw.le]
    with l hd hC he
  intro k
  let d := S.degAt n w k
  change (d:ℝ) = k*(w:ℝ) at he
  let t' (a : U.Index m) := if a ∈ I then t else -t
  let room a := k * (U.depth w a * (1+t' a))
  let r a := ⌊room a⌋₊
  have hr (a) : (r a:ℝ) ≤ room a := by
    apply Nat.floor_le
    exact mul_nonneg (by positivity) (mul_nonneg (U.depth_pos hw _).le
      (by unfold t'; split <;> linarith only [(abs_lt.mp ht).1,(abs_lt.mp ht).2]))
  have fit : U.Fits (d+d) r := by
    intro a
    have hop : t' a.flip = - t' a := by
      simp only [t',hI a]
      split_ifs <;> ring
    have h : (r a:ℝ) + r a.flip ≤ (a.mult:ℝ) * (d+d : ℕ) := by
      refine (add_le_add (hr _) (hr _)).trans ?_
      unfold room depth
      rw [Nat.cast_add,he,hop,Index.flip_mult]
      exact le_of_eq (by ring)
    exact_mod_cast h
  obtain ⟨P,hp,hq⟩ := hd r fit
  refine ⟨P, (dimGE_loss ..).mpr (by rw [sub_sub_cancel]; exact hp.trans hC), fun z hz hz1 => ?_⟩
  obtain ⟨y,hy,h1,h2⟩ := hq z hz
  refine ⟨y,hy.trans ?_, ?_, ?_⟩
  · apply (mul_le_of_le_one_right (Real.exp_pos _).le hz1).trans
    apply Real.exp_le_exp.mpr
    change _ * (d:ℝ) ≤ _
    rw [he,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hcost (by positivity)
  · intro a ha
    rw [table_pt,table_dep, Index.jetZero_iff, map_sub, sub_eq_zero]
    have : (r ∘ f) a = ⌊k*(U.depth w a*(1+t))⌋₊ := by
      simp [r,room,t',depth,hf,show f a ∈ I from ha]
    rw [← this]
    exact (h1 a ha).symm
  · intro a ha
    rw [table_pt,table_dep, Index.jetZero_iff]
    have : (r ∘ f) a = ⌊k*(U.depth w a*(1-t))⌋₊ := by
      simp [r,room,t',depth,hf,sub_eq_add_neg,show f a ∉ I from ha]
    rw [← this]
    exact h2 a ha

lemma Gate.mono {d : ℕ} {r : U.Index n → ℕ} {C B B' : ℝ} {I : Set (U.Index n)}
    (h : U.Gate S σ d r C B I) (hle : B ≤ B') : U.Gate S σ d r C B' I := by
  obtain ⟨P,hp,hf⟩ := h
  refine ⟨P,hp,fun z hz => ?_⟩
  obtain ⟨y,hy,h⟩ := hf z hz
  exact ⟨y,hy.trans (pay_mono hle (norm_nonneg _)),h⟩

variable [CompleteSpace K] {x : AbsoluteValue (AlgebraicClosure ℚ) ℝ}

private lemma afford_core (f : U.Index n → U.Index m) (hu : U.Paired)
    (hx : ∀ z, ‖σ z‖ = x z)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ I, U.Orients I →
      (U.table S n w).SelectorOver σ (f ⁻¹' I) (c/2)) (a : U.Index m) :
    (U.table S n w).Affordable x (f ⁻¹' {a}) c := by
  obtain ⟨I,J,hI,hJ,he⟩ := U.singleton_orients hu a
  have hc' : 0 ≤ c/2 := by positivity
  rw [← he,Set.preimage_inter, ← add_halves c]
  exact .inter (.selector _ hx hc' (h _ hI)) (.selector _ hx hc' (h _ hJ))

variable [IsAlgClosed K] [RegularField K]

lemma Almost.full (h : U.Almost S m σ M β)
    (hS : S.Branch) (hu : U.Paired) (hw : 0 < w) (hx : ∀ z, ‖σ z‖ = x z) :
    (U.table S m w).FullLocal x (constant M*w*β) := by
  have hβ := h.1
  have hc := mul_nonneg (mul_nonneg (constant_pos M).le
    (show 0 ≤ (w:ℝ) by positivity)) hβ
  refine ⟨hc,fun a => afford_core id hu hx hc (fun I hI => ?_) a⟩
  refine selector_core id (fun _ => rfl) hI hw hβ (fun b hb => ?_)
  have hs := h.2 b hb
  obtain ⟨C,hC⟩ := hs.gate hS hu 0
  refine ⟨C,hC.mono (fun d hd r hr => ?_)⟩
  refine (hd r hr I).mono ?_
  have := hs.ss.rate_pos
  gcongr; norm_num

lemma Almost.coarse (h : U.Almost S m σ M β)
    (hS : S.Branch) (hu : U.Paired) (hw : 0 < w) (hx : ∀ z, ‖σ z‖ = x z)
    (hmn : (m:ℕ) ∣ n) (R : Set (U.Index m)) :
    (U.table S n w).Affordable x (Index.down hmn ⁻¹' R) (constant M*w*β) := by
  have hc := mul_nonneg (mul_nonneg (constant_pos M).le
    (show 0 ≤ (w:ℝ) by positivity)) h.1
  refine .preimage hc _ (afford_core _ hu hx hc (fun I hI => ?_)) R
  refine selector_core (Index.down hmn) (fun _ => rfl) hI hw h.1 (fun b hb => ?_)
  obtain ⟨C,hC⟩ := (h.2 b hb).pull_gate hmn hS hu 0
  exact ⟨C,hC.mono fun d hd r hr => hd r hr I⟩

end DivTable
end BSD.P4.Interp

end OAI.NumberTheory.BirchSwinnertonDyer
