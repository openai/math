module
public import OAI.NumberTheory.BSD.C04.First.Geometry.Balanced
public import OAI.NumberTheory.BSD.C04.Small.UnaryDefs
public import OAI.NumberTheory.BSD.C04.First.Geometry.Ray
public import OAI.NumberTheory.BSD.AG.Jet.MatDefs
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.BSD.C04.First.Geometry.TensorBound
import OAI.NumberTheory.RankCircuits.EC.Extend
import OAI.NumberTheory.ShaFiniteness.Jets.SectionDivisor

@[expose] public section
noncomputable section
set_option autoImplicit false

/-!
## Product expansion, field and height

Words in balanced sections are separately unary sections. Here we
expand any separate section in product basis vectors. We bound the
expansion coefficients uniformly in the world, and descend whenever
the input respects the automorphisms fixing the field.
-/

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC
open ShaFiniteness BSD.AG Function Finset

variable (E : Geo)

/-! ### Uniform norm budgets -/

variable (w : World)

open Classical in
def cap (r : ℝ) : ℝ := if E.StandardAt w then 1 else Real.exp r

lemma cap_pos (r : ℝ) : 0 < cap E w r := by unfold cap; split <;> positivity

lemma cap_one {r : ℝ} (hr : 0 ≤ r) : 1 ≤ cap E w r := by
  unfold cap; split
  · exact le_rfl
  · exact Real.one_le_exp hr

@[simp] lemma cap_zero : cap E w 0 = 1 := by simp [cap]

lemma cap_add (a b : ℝ) : cap E w (a+b) = cap E w a * cap E w b := by
  unfold cap; split <;> simp [Real.exp_add]

lemma cap_mul (n : ℕ) (a : ℝ) : cap E w (n * a) = cap E w a ^ n := by
  unfold cap; split <;> simp [Real.exp_nat_mul]

lemma cap_sum {ι : Type} (s : Finset ι) (r : ι → ℝ) :
    cap E w (∑ i ∈ s, r i) = ∏ i ∈ s, cap E w (r i) := by
  classical
  induction s using Finset.induction_on <;> simp [*, cap_add]

def sigmaCost : ℝ := max 2 (E.Cgeo : ℝ)
lemma sigmaCost_pos : 0 < sigmaCost E := lt_of_lt_of_le (by norm_num) (le_max_left ..)

lemma fee_sigma (x : Z) : fee E w 1 E.T.sigma x ≤ cap E w (sigmaCost E) := by
  rw [fee, E.weight_zero, E.metric, Int.cast_one, one_mul,
    mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]
  refine (E.delta_le ..).trans ?_
  unfold Geo.slack cap
  split
  · exact le_rfl
  · exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (sigmaCost E))

/-! ### Unary basis as sections upstairs -/

section

variable (n : ℕ) [NeZero n]

def leaf (i : Fin n) : Z → ℂ :=
  raiseS E 1 n (unaryBasis E n i)

lemma leaf_sec (i : Fin n) : E.T.Sec n 0 (leaf E n i) := by
  simpa only [leaf, one_pow, one_mul] using mem_Sects.mp (unaryBasis E n i).property

omit [NeZero n] in
lemma raise_fee (f : Pt → ℂ) (x : Z) :
    fee E w n (raiseS E 1 n f) x = feeS E 1 n w f (pr x) := by
  rw [feeS_pr, one_pow, one_mul, fee]

variable [UnaryBasisAPI]

lemma leaf_respects (g : AutC) (i : Fin n) : Respects E.toModel g n (leaf E n i) := by
  intro x
  simp only [leaf, raiseS_apply, one_smul, map_mul, map_pow,
    ← UnaryBasisAPI.cov, E.match_eq, E.lead_ratio, mul_pow, zpow_natCast]
  ring

lemma leaf_fee (i : Fin n) (x : Z) :
    fee E w n (leaf E n i) x ≤ cap E w (unaryErr E n) := by
  rw [leaf, raise_fee]
  refine (feeS_le_supS w (unaryBasis E n i).property _).trans ?_
  cases w with
  | fin e =>
    exact (UnaryBasisAPI.fin E n e i).trans (cap_one E _ (UnaryBasisAPI.err_nonneg E n))
  | inf g =>
    simpa [cap, Geo.StandardAt] using UnaryBasisAPI.arch E n g i

lemma leaf_coord (c : Fin n → ℂ) (B : ℝ)
    (h : ∀ x, fee E w n (fun y => ∑ i, c i * leaf E n i y) x ≤ B)
    (i : Fin n) : w.v (c i) ≤ cap E w (unaryErr E n) * B := by
  let f := ∑ j, c j • unaryBasis E n j
  have hs : supS E n w f ≤ B := by
    apply supS_le
    rintro p
    obtain ⟨x, rfl⟩ := pr_surjective p
    have e : raiseS E 1 n f = fun y => ∑ j, c j * leaf E n j y := by
      ext; simp [f, leaf]
    rw [← raise_fee, e]
    exact h _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (cap_pos ..).le)
  have e : (unaryBasis E n).repr f i = c i := by simp [f, Finsupp.single_apply]
  rw [← e, cap]
  split
  next hw =>
    rw [one_mul]
    cases w with
    | inf => exact hw.elim
    | fin e => exact UnaryBasisAPI.good E n hw e f i
  · exact UnaryBasisAPI.coord ..

end

/-! ### Product basis -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (d : ι → ℕ) [∀ i, NeZero (d i)]

abbrev MI := (i : ι) → Fin (d i)

def expand : (MI d → ℂ) →ₗ[ℂ] Raw ι where
  toFun c x := ∑ j, c j * ∏ i, leaf E (d i) (j i) (x i)
  map_add' _ _ := by ext; simp [add_mul, sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc, mul_sum]

lemma expand_apply (c : MI d → ℂ) (x : ι → Z) :
    expand E d c x = ∑ j, c j * ∏ i, leaf E (d i) (j i) (x i) := rfl

lemma separate_expand (c : MI d → ℂ) :
    Separate E.T (fun i => d i) (expand E d c) := by
  intro i x
  simp_rw [expand_apply]
  refine Theta.Sec.sum (fun j _ => Theta.Sec.const_mul ?_ _)
  refine ((leaf_sec E (d i) (j i)).const_mul
    (∏ h ∈ univ.erase i, leaf E (d h) (j h) (x h))).congr (fun y => ?_)
  rw [← prod_erase_mul _ _ (mem_univ i), update_self]
  congr 1
  exact prod_congr rfl fun h hh => by rw [update_of_ne (mem_erase.mp hh).1]

variable [UnaryBasisAPI]

lemma expand_coord (c : MI d → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x, feeM E w (fun i => d i) (expand E d c) x ≤ B) (j : MI d) :
    w.v (c j) ≤ cap E w (∑ i, unaryErr E (d i)) * B := by
  rw [cap_sum]
  refine tensorBound _ (fun i => leaf E (d i)) (fun i x => (E.weight w (d i) 0 x)⁻¹) _
    (fun _ _ => inv_pos.mpr (E.weight_pos ..)) (fun _ => (cap_pos ..).le) ?_ c B hB ?_ j
  · intro i c' B' _ hc
    exact leaf_coord E w (d i) c' B' (fun x => by rw [fee, div_eq_mul_inv]; exact hc x)
  · intro x
    rw [prod_inv_distrib, ← div_eq_mul_inv]
    exact h x

lemma expand_injective : Injective (expand E d) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  ext j
  have h := expand_coord E (.inf 1) d c 0 le_rfl (by simp [hc, feeM]) j
  simpa using h

lemma expand_fix (g : AutC) (c : MI d → ℂ)
    (h : RespectsM E.toModel g (fun i => d i) (expand E d c)) :
    ∀ j, g (c j) = c j := by
  apply congrFun (f := fun j => g (c j))
  apply expand_injective E d
  ext x
  have lift (z : Z) : ∃ u : E.Match g, E.second u = z := by
    refine ⟨⟨(((E.auto g).symm (pr z)).up, z), ?_⟩, rfl⟩
    change E.auto g (pr _) = _
    rw [pr_up, AddEquiv.apply_symm_apply]
  choose u hu using fun i => lift (x i)
  have hz : ∏ i, E.ratio (u i) ^ (d i : ℤ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (E.ratio_ne _)
  apply mul_left_cancel₀ hz
  rw [← funext hu, ← h, expand_apply, expand_apply, mul_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, map_prod]
  simp_rw [leaf_respects E _ g _ (u _), prod_mul_distrib]
  ring

lemma expand_surj (s : Raw ι) (hs : Separate E.T (fun i => d i) s) :
    ∃ c, expand E d c = s := by
  choose u hu _ using fun i => E.T.exists_sample (d i) 0
    (fun h => (NeZero.ne _ h).elim) (fun _ => True) (by simp)
  let sample : Raw ι →ₗ[ℂ] (MI d → ℂ) :=
    { toFun := fun f j => f (fun i => u i (j i))
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have unique (f g : Raw ι) (hf : Separate E.T (fun i => d i) f)
      (hg : Separate E.T (fun i => d i) g) (h : sample f = sample g) : f = g := by
    have aux (t : Finset ι) (x : ι → Z) (hx : ∀ i ∉ t, ∃ k, u i k = x i) :
        f x = g x := by
      induction t using Finset.induction_on generalizing x with
      | empty =>
        simp only [notMem_empty, not_false_eq_true, forall_const] at hx
        choose j hj using hx
        rw [← funext hj]
        exact congrFun h j
      | insert i t hi ih =>
        have e := (hu i).1 (a₁ := ⟨_, hf i x⟩) (a₂ := ⟨_, hg i x⟩)
        have hslice (k) := ih (update x i (u i k)) (fun l hl => by
          by_cases hli : l = i
          · subst l; exact ⟨k, by rw [update_self]⟩
          rw [update_of_ne hli]
          exact hx l (by simp [hli, hl]))
        simpa using congrFun (congrArg Subtype.val (e (funext hslice))) (x i)
    exact funext fun x => aux univ x (by simp)
  have hinj : Injective (sample ∘ₗ expand E d) :=
    fun _ _ h => expand_injective E d (unique _ _ (separate_expand E d _) (separate_expand E d _) h)
  obtain ⟨c, hc⟩ := LinearMap.surjective_of_injective hinj (sample s)
  exact ⟨c, unique _ _ (separate_expand E d _) hs hc⟩

end OAI.NumberTheory.BSD.C04.First.GeoInj

/-!
## Weighted vanishing and finite jet matrices

Dual leaves for a chosen matrix have distinct analytic orders. Each equals
its slot except possibly a unit gap at the last slot. Hence one can test
weighted vanishing directly by finite matrix inequalities, with error at
most the sum of the weights.
-/

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open RankCircuits RankCircuits.EC
open ShaFiniteness BSD.AG Function Finset

lemma sec_order (E : Geo) (n : ℕ) (f : Z → ℂ)
    (hf : E.T.Sec n 0 f) (hne : f ≠ 0) (P : Pt) :
    ∃ k ≤ n, ∀ x, pr x = P →
      analyticOrderAt (E.T.trace n 0 f x) 0 = (k : ℕ∞) := by
  obtain ⟨D, hD⟩ := ShaFiniteness.Jets.Realizes.of_sec hf hne
  have hl : 0 ≤ D P := hD.effective P
  have hu : D P ≤ n := by
    by_cases h : D P = 0
    · rw [h]; positivity
    rw [← hD.deg]
    exact single_le_sum (f := fun x => D x)
      (fun x _ => hD.effective x) (Finsupp.mem_support_iff.mpr h)
  refine ⟨(D P).toNat, by omega, ?_⟩
  rintro x rfl
  have h := hD.order x
  rw [(hf.hol x).ana.meromorphicOrderAt_eq] at h
  generalize analyticOrderAt (E.T.trace n 0 f x) 0 = a at h ⊢
  cases a with
  | top => simp at h
  | coe a =>
    have h' : (a : ℤ) = D (pr x) := WithTop.coe_eq_coe.mp h
    rw [← h', Int.toNat_natCast]

private lemma dual_exists [JetMatAPI] (E : Geo) (F : Amb) [NumberField F]
    (n : ℕ) [NeZero n] (p : Nat.Primes) (x : Z) (hP : pr x ∈ Defined E F) :
    ∃ (b : Fin n → Z → ℂ) (k : Fin n → ℕ),
      Injective k ∧ (∀ j, j.val ≤ k j ∧ k j ≤ j.val + 1) ∧
      (∀ j, E.T.Sec n 0 (b j)) ∧
      (∀ j, analyticOrderAt (E.T.trace n 0 (b j) x) 0 = (k j : ℕ∞)) ∧
      (∀ i y, leaf E n i y = ∑ j, jetMat E n F (pr x) p j i * b j y) := by
  let J := jetMat E n F (pr x) p
  have spec := jetMat_spec hP n p
  have hJ : IsUnit J.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have bad := spec.det Classical.ofNonempty
    unfold J at h
    simp [h] at bad
  have JJ (i j) : J.mulVec (fun a => J⁻¹ a j) i = if i = j then 1 else 0 := by
    change (J * J⁻¹) i j = _
    rw [Matrix.mul_nonsing_inv _ hJ, Matrix.one_apply]
  let f (j) := ∑ i, J⁻¹ i j • unaryBasis E n i
  let b (j) := raiseS E 1 n (f j)
  have hb (j) : E.T.Sec n 0 (b j) := by
    simpa only [b, one_pow, one_mul] using mem_Sects.mp (f j).property
  have hn (j) : b j ≠ 0 := by
    intro h
    have h' : f j = 0 := Subtype.ext (raiseS_injective E 1 n (h.trans (map_zero _).symm))
    have col : (fun i => J⁻¹ i j) = 0 := by
      ext i
      simpa [f, Finsupp.single_apply] using congrArg (fun z => (unaryBasis E n).repr z i) h'
    simpa [col] using JJ j j
  choose k hu hk using fun j => sec_order E n (b j) (hb j) (hn j) (pr x)
  have test (j : Fin n) (t : ℕ) (ht : t < n) :
      (∀ i : Fin n, i.val < t → (if i = j then (1:ℂ) else 0) = 0) ↔ t ≤ k j := by
    simp_rw [← JJ]
    rw [spec.flag ht]
    rw [← show (f j).val = ∑ i, J⁻¹ i j • (unaryBasis E n i).val by simp [f]]
    change (t : ℕ∞) ≤ analyticOrderAt (E.T.trace n 0 (b j) (pr x).up) 0 ↔ _
    rw [hk j _ (pr_up _)]
    norm_cast
  have hl (j) : (j : Fin n).val ≤ k j :=
    (test j _ j.isLt).mp (fun _ h => ite_eq_right (fun e => h.ne (congrArg Fin.val e)))
  have he (j : Fin n) (hj : j.val + 1 < n) : k j ≤ j.val := by
    by_contra! h
    have := (test j _ hj).mpr h j (by omega)
    simp at this
  refine ⟨b, k, StrictMono.injective ?_, fun j => ⟨hl j, ?_⟩, hb, fun j => hk j x rfl, ?_⟩
  · intro i j hij
    exact lt_of_le_of_lt (he i (by omega)) (lt_of_lt_of_le hij (hl j))
  · specialize hu j
    specialize he j
    omega
  · intro i y
    change _ = ∑ j, J j i * b j y
    have eq (j) : b j y = ∑ a, J⁻¹ a j * leaf E n a y := by simp [b,f,leaf]
    simp_rw [eq, mul_sum, ← mul_assoc, mul_comm (J _ i) (J⁻¹ _ _)]
    rw [sum_comm]
    simp_rw [← sum_mul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hJ]
    simp [Matrix.one_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (E : Geo)
  (d : ι → ℕ) [∀ i, NeZero (d i)]

def jetRow (F : Amb) (p : Nat.Primes) (P : ι → Pt)
    (c : MI d → ℂ) (j : MI d) : ℂ :=
  ∑ k, (∏ i, jetMat E (d i) F (P i) p (j i) (k i)) * c k

def germ (c : MI d → ℂ) (x : ι → Z) : (ι → ℂ) → ℂ :=
  tr E.T (fun i => d i) (expand E d c) x

/-- Weighted order is exactly a finite test. Also detect when the section
itself is zero. -/
lemma exact_test [JetMatAPI] (F : Amb) [NumberField F] (p : Nat.Primes)
    (x : ι → Z) (hx : ∀ i, pr (x i) ∈ Defined E F) (c : MI d → ℂ)
    (β : ι → ℝ) (hβ : ∀ i, 0 < β i) :
    (∃ k : MI d → ι → ℕ, (∀ j i, (j i).val ≤ k j i ∧ k j i ≤ (j i).val + 1) ∧
      ∀ s, Van β (germ E d c x) s ↔
        ∀ j, ∑ i, (k j i : ℝ) * β i < s → jetRow E d F p (pr ∘ x) c j = 0) ∧
    ((∀ s, Van β (germ E d c x) s) → expand E d c = 0) := by
  choose b k hi hk hb ho he using
    fun i => dual_exists E F (d i) p (x i) (hx i)
  let C := jetRow E d F p (pr ∘ x) c
  have eq : expand E d c = fun y => ∑ j, C j * ∏ i, b i (j i) (y i) := by
    ext y
    rw [expand_apply]
    simp_rw [he, Fintype.prod_sum, mul_sum, prod_mul_distrib, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, mul_comm (c _)]
    rfl
  let n (j : MI d) i := k i (j i)
  have hn : Injective n :=
    fun _ _ h => funext fun i => hi i (congrFun h i)
  have test (s) : Van β (germ E d c x) s ↔
      ∀ j, ∑ i, (n j i : ℝ) * β i < s → C j = 0 := by
    have e : germ E d c x =
        fun t => ∑ j, C j * ∏ i, E.T.trace (d i) 0 (b i (j i)) (x i) (t i) := by
      funext t
      rw [germ, eq, tr_sum]
      simp_rw [tr_const_mul, tr_prod]
    rw [e]
    exact van_tensor_iff hβ n hn
      (fun j i => E.T.trace (d i) 0 (b i (j i)) (x i))
      (fun _ _ => ((hb ..).hol _).ana) (fun _ _ => ho ..) C
  refine ⟨⟨n, fun j i => hk .., test⟩, fun hall => ?_⟩
  have hz (j) : C j = 0 := (test _).mp (hall _) j (lt_add_one _)
  rw [eq]
  ext
  simp [hz]

lemma germ_formula (c : MI d → ℂ) (x : ι → Z) (t : ι → ℂ) :
    germ E d c x t =
      ∑ j, c j * ∏ i, E.T.trace (d i) 0 (leaf E (d i) (j i)) (x i) (t i) := by
  rw [germ, funext (expand_apply E d c), tr_sum]
  simp_rw [tr_const_mul, tr_prod]

lemma germ_period (c : MI d → ℂ) {l : ι → Z} (hl : ∀ i, pr (l i) = 0)
    (x : ι → Z) (t : ι → ℂ) :
    germ E d c (l+x) t =
      (∏ i, mult (l i) (x i) ^ d i) * germ E d c x t := by
  rw [germ_formula, germ_formula, mul_sum]
  simp_rw [Pi.add_apply, E.T.trace_period (leaf_sec E _ _).per (hl _),
    prod_mul_distrib, zpow_natCast]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

end OAI.NumberTheory.BSD.C04.First.GeoInj
