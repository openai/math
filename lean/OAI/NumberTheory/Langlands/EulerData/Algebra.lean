module

public import OAI.NumberTheory.Langlands.LFuncBasic

/-!
# Operations on Euler data
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open _root_.NumberField
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K] (D E : EulerData K)
  (s t : ℂ) (S : Finset (FinPlace K))

@[simp] lemma shifts_one : (1 : EulerData K).shifts = 0 := by simp [shifts]

@[simp] lemma shifts_mul : (D * E).shifts = D.shifts + E.shifts := by
  simp [shifts, Finset.sum_add_distrib]

@[simp] lemma coeff_one (p) : (1 : EulerData K).coeff p = 0 := by simp [coeff]

@[simp] lemma coeff_mul (p) : (D * E).coeff p = D.coeff p + E.coeff p := by simp [coeff]

lemma mem_shifts {μ} : μ ∈ D.shifts ↔ ∃ v, μ ∈ D.arch v := by
  simp [shifts, Multiset.mem_sum]

section
variable {ι : Type*} (u : Finset ι) (d : ι → EulerData K)

lemma roots_prod (v) : (∏ i ∈ u, d i).roots v = ∑ i ∈ u, (d i).roots v := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

lemma arch_prod (v) : (∏ i ∈ u, d i).arch v = ∑ i ∈ u, (d i).arch v := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

lemma shifts_prod : (∏ i ∈ u, d i).shifts = ∑ i ∈ u, (d i).shifts := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

lemma coeff_prod (p) : (∏ i ∈ u, d i).coeff p = ∑ i ∈ u, (d i).coeff p := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

lemma conductor_prod : (∏ i ∈ u, d i).conductor = ∏ i ∈ u, (d i).conductor := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u h ih => simp [h, ih]

end

@[simp] lemma roots_bar (v) : D.bar.roots v = (D.roots v).map conj := rfl
@[simp] lemma arch_bar (v) : D.bar.arch v = (D.arch v).map conj := rfl
@[simp] lemma conductor_bar : D.bar.conductor = D.conductor := rfl

@[simp] lemma bar_bar : D.bar.bar = D := by
  ext <;> simp

lemma bar_mul : (D * E).bar = D.bar * E.bar := by
  ext <;> simp

@[simp] lemma coeff_bar (p) : D.bar.coeff p = conj (D.coeff p) := by
  simp [coeff, map_multiset_sum]

@[simp] lemma shifts_bar : D.bar.shifts = D.shifts.map conj := by
  exact (map_sum (Multiset.mapAddMonoidHom conj) D.arch Finset.univ).symm

@[simp] lemma roots_translate (v) :
    (D.translate s).roots v = (D.roots v).map ((v.q : ℂ) ^ (-s) * ·) := rfl

@[simp] lemma arch_translate (v) :
    (D.translate s).arch v = (D.arch v).map (s + ·) := rfl

@[simp] lemma conductor_translate : (D.translate s).conductor = D.conductor := rfl

@[simp] lemma shifts_translate : (D.translate s).shifts = D.shifts.map (s + ·) :=
  (map_sum (Multiset.mapAddMonoidHom _) D.arch Finset.univ).symm

lemma coeff_translate (p) :
    (D.translate s).coeff p = ((p.1.q : ℂ) ^ (-s)) ^ (p.2 : ℕ) * D.coeff p := by
  simp [coeff, mul_pow, Multiset.sum_map_mul_left]

@[simp] lemma translate_zero : D.translate 0 = D := by ext <;> simp

lemma translate_mul : (D * E).translate s = D.translate s * E.translate s := by
  ext <;> simp

lemma translate_translate : (D.translate s).translate t = D.translate (t + s) := by
  refine EulerData.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_) rfl
  · have h : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
    simp only [roots_translate, Multiset.map_map, Function.comp_def,
      neg_add, Complex.cpow_add _ _ h, mul_assoc]
  · simp [add_assoc]

open Classical

lemma roots_omit (v) :
    (D.omit S).roots v = if v ∈ S then 0 else D.roots v := rfl

lemma roots_omit_of_mem {v} (h : v ∈ S) : (D.omit S).roots v = 0 := by
  simp [roots_omit, h]

lemma roots_omit_of_notMem {v} (h : v ∉ S) : (D.omit S).roots v = D.roots v := by
  simp [roots_omit, h]

@[simp] lemma arch_omit : (D.omit S).arch = D.arch := rfl
@[simp] lemma shifts_omit : (D.omit S).shifts = D.shifts := rfl
@[simp] lemma conductor_omit : (D.omit S).conductor = D.conductor := rfl

lemma coeff_omit (p) :
    (D.omit S).coeff p = if p.1 ∈ S then 0 else D.coeff p := by
  simp only [coeff, roots_omit]
  split <;> simp

@[simp] lemma omit_empty : D.omit ∅ = D := by ext <;> simp [roots_omit]

lemma omit_mul : (D * E).omit S = D.omit S * E.omit S := by
  refine EulerData.ext (funext fun v ↦ ?_) rfl rfl
  by_cases h : v ∈ S <;> simp [roots_omit, h]

lemma omit_translate : (D.translate s).omit S = (D.omit S).translate s := by
  refine EulerData.ext (funext fun v ↦ ?_) rfl rfl
  by_cases h : v ∈ S <;> simp [roots_omit, h]

section Growth
variable {D E} {a b : ℝ}

lemma HasGrowth.mono (h : D.HasGrowth a) (hab : a ≤ b) : D.HasGrowth b :=
  ⟨h.card_bdd, fun v α hα ↦ (h.norm_le v α hα).trans <|
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast v.one_lt_q.le) hab⟩

lemma HasGrowth.norm_lt (h : D.HasGrowth a) (hab : a < b) :
    ∀ v, ∀ α ∈ D.roots v, ‖α‖ < (v.q : ℝ) ^ b :=
  fun v α hα ↦ (h.norm_le v α hα).trans_lt <|
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast v.one_lt_q) hab

lemma hasGrowth_one : (1 : EulerData K).HasGrowth a :=
  ⟨⟨0, by simp⟩, by simp⟩

lemma HasGrowth.mul (h : D.HasGrowth a) (h' : E.HasGrowth a) : (D * E).HasGrowth a := by
  obtain ⟨d, hd⟩ := h.card_bdd
  obtain ⟨e, he⟩ := h'.card_bdd
  constructor
  · exact ⟨d + e, fun v ↦ by simpa using Nat.add_le_add (hd v) (he v)⟩
  · simpa [or_imp, forall_and] using And.intro h.norm_le h'.norm_le

lemma HasGrowth.mul_max (h : D.HasGrowth a) (h' : E.HasGrowth b) :
    (D * E).HasGrowth (max a b) :=
  (h.mono (le_max_left ..)).mul (h'.mono (le_max_right ..))

lemma HasGrowth.bar (h : D.HasGrowth a) : D.bar.HasGrowth a := by
  constructor
  · simpa using h.card_bdd
  · rintro v α hα
    simp only [roots_bar, Multiset.mem_map] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    simpa using h.norm_le v β hβ

lemma HasGrowth.translate (h : D.HasGrowth a) : (D.translate s).HasGrowth (a - s.re) := by
  constructor
  · simpa using h.card_bdd
  · rintro v α hα
    simp only [roots_translate, Multiset.mem_map] at hα
    obtain ⟨β, hβ, rfl⟩ := hα
    have hq : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos v.q_pos, Complex.neg_re,
      sub_eq_neg_add, Real.rpow_add hq]
    exact mul_le_mul_of_nonneg_left (h.norm_le v β hβ) (by positivity)

lemma HasGrowth.omit (h : D.HasGrowth a) : (D.omit S).HasGrowth a := by
  constructor
  · obtain ⟨n, hn⟩ := h.card_bdd
    exact ⟨n, fun v ↦ by rw [roots_omit]; split <;> simp [hn]⟩
  · intro v
    rw [roots_omit]
    split
    · simp
    · exact h.norm_le v

lemma HasGrowth.congr_roots (h : D.HasGrowth a) (r : D.roots = E.roots) :
    E.HasGrowth a :=
  ⟨r ▸ h.card_bdd, r ▸ h.norm_le⟩

lemma HasGrowth.prod {ι} {u : Finset ι} {d : ι → EulerData K}
    (h : ∀ i ∈ u, (d i).HasGrowth a) : (∏ i ∈ u, d i).HasGrowth a :=
  Finset.prod_induction d (HasGrowth · a) (fun _ _ => HasGrowth.mul) hasGrowth_one h

lemma Tempered.norm_le (h : D.Tempered) :
    ∀ v, ∀ α ∈ D.roots v, ‖α‖ ≤ 1 := by simpa using h.growth.norm_le

lemma tempered_one : (1 : EulerData K).Tempered := ⟨hasGrowth_one, by simp⟩

lemma Tempered.mul (h : D.Tempered) (h' : E.Tempered) : (D * E).Tempered :=
  ⟨h.growth.mul h'.growth, by
    simpa [or_imp, forall_and] using And.intro h.shifts_nonneg h'.shifts_nonneg⟩

lemma Tempered.prod {ι} {u : Finset ι} {d : ι → EulerData K}
    (h : ∀ i ∈ u, (d i).Tempered) : (∏ i ∈ u, d i).Tempered :=
  Finset.prod_induction d Tempered (fun _ _ => Tempered.mul) tempered_one h

lemma Tempered.bar (h : D.Tempered) : D.bar.Tempered :=
  ⟨h.growth.bar, by simpa using h.shifts_nonneg⟩

lemma Tempered.translate (h : D.Tempered) {w : ℂ} (hw : 0 ≤ w.re) :
    (D.translate w).Tempered :=
  ⟨(h.growth.translate w).mono (by simpa), by
    simp only [shifts_translate, Multiset.mem_map]
    rintro _ ⟨μ, hμ, rfl⟩
    exact add_nonneg hw (h.shifts_nonneg μ hμ)⟩

lemma Tempered.omit (h : D.Tempered) : (D.omit S).Tempered :=
  ⟨h.growth.omit S, h.shifts_nonneg⟩

lemma HasGrowth.norm_coeff_le (h : D.HasGrowth a) (p : FinPlace K × ℕ+) :
    ‖D.coeff p‖ ≤ (D.roots p.1).card * Real.exp (a * primeTimeK p) := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_map_le_sum_map _ (fun _ ↦ Real.exp (a * primeTimeK p)) ?_).trans ?_
  · intro α hα
    rw [Function.comp_apply, norm_pow, primeTimeK, mul_left_comm, Real.exp_nat_mul,
      mul_comm a, Real.exp_mul, p.1.exp_logNorm]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.norm_le p.1 α hα) _
  · simp

lemma HasGrowth.exists_bound_coeff (h : D.HasGrowth a) :
    ∃ n : ℕ, ∀ p, ‖D.coeff p‖ ≤ n * Real.exp (a * primeTimeK p) := by
  obtain ⟨n, hn⟩ := h.card_bdd
  exact ⟨n, fun p ↦ (h.norm_coeff_le p).trans <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn p.1) (Real.exp_pos _).le⟩

lemma Tempered.norm_coeff_le (h : D.Tempered) (p : FinPlace K × ℕ+) :
    ‖D.coeff p‖ ≤ (D.roots p.1).card := by simpa using h.growth.norm_coeff_le p

end Growth
end OAI.NumberTheory.Langlands.EulerData
