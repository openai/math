module
import Mathlib.Algebra.MvPolynomial.CommRing

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.Normed.Field.Ultra


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump

open MvPolynomial

variable {ι K : Type} [NormedField K]

/-- A triangular family of monic polynomials. Terms aside from the leading term have lower
degree in the current variable and involve only that variable and variables of higher index. -/
structure Tri (ι K : Type) [NormedField K] where
  F : ι → MvPolynomial ι K
  d : ι → ℕ
  height : ι → ℕ
  pos (i) : 0 < d i
  integral (i k) : ‖AddMonoidAlgebra.coeff (F i) k‖ ≤ 1
  shape (i k) (hk : k ∈ (F i - X i ^ d i).support) :
    k i < d i ∧ ∀ j, j ≠ i → height j ≤ height i → k j = 0

namespace Tri
variable (t : Tri ι K) [Fintype ι]

/-- Real exponent weight. -/
def weight (w : ι → ℝ) (k : ι → ℕ) : ℝ :=
  ∑ i, w i * k i

def Valid (w : ι → ℝ) : Prop :=
  ∀ i, ∀ k ∈ (t.F i).support, weight w k ≤ w i * t.d i

def mono (k : ι → ℕ) : MvPolynomial ι K :=
  ∏ i, t.F i ^ (k i / t.d i) * X i ^ (k i % t.d i)

theorem weight_add (w : ι → ℝ) (a b : ι → ℕ) :
    weight w (a + b) = weight w a + weight w b := by
  simp [weight, mul_add, Finset.sum_add_distrib]

theorem weight_single (w : ι → ℝ) (i) (n : ℕ) :
    weight w (Finsupp.single i n) = w i * n := by
  classical
  simp [weight, Finsupp.single_apply, apply_ite]

/-- Induction for proving properties of `mono` compatible with multiplication. -/
theorem mono_ind {P : MvPolynomial ι K → (ι →₀ ℕ) → Prop}
    (h1 : P 1 0)
    (hm : ∀ f a g b, P f a → P g b → P (f*g) (a+b))
    (hF : ∀ i, P (t.F i) (Finsupp.single i (t.d i)))
    (hx : ∀ i n, P (X i ^ n) (Finsupp.single i n)) (k) :
    P (t.mono k) (Finsupp.equivFunOnFinite.symm k) := by
  classical
  have pow i (n : ℕ) : P (t.F i ^ n) (Finsupp.single i (t.d i * n)) := by
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rw [Nat.mul_succ, pow_succ, Finsupp.single_add]
      exact hm _ _ _ _ ih (hF i)
  have aux (s : Finset ι) : P (∏ i ∈ s, t.F i ^ (k i / t.d i) * X i ^ (k i % t.d i))
      (∑ i ∈ s, Finsupp.single i (k i)) := by
    induction s using Finset.induction with
    | empty => simpa using h1
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      apply hm _ _ _ _ _ ih
      simpa [← Finsupp.single_add, Nat.div_add_mod] using
        hm _ _ _ _ (pow i (k i / t.d i)) (hx i (k i % t.d i))
  have : Finsupp.equivFunOnFinite.symm k = ∑ i, Finsupp.single i (k i) := by
    ext j
    simp [Finsupp.single_apply]
  rw [this]
  exact aux _

open scoped Classical in
def rank (i : ι) : ℕ :=
  ((t.F i).support.sup fun k =>
    ∑ j, if _h : t.height i < t.height j then rank j * k j else 0) + 1
termination_by Finset.univ.sup t.height - t.height i
decreasing_by
  have : t.height j ≤ Finset.univ.sup t.height := Finset.le_sup (Finset.mem_univ _)
  omega


def rate (k : ι → ℕ) := ∑ i, t.rank i * k i

lemma rate_add (a b : ι → ℕ) :
    t.rate (a+b) = t.rate a + t.rate b := by simp [rate, mul_add, Finset.sum_add_distrib]

lemma rate_single (i) (n : ℕ) : t.rate (Finsupp.single i n) = t.rank i * n := by
  classical
  simp [rate, Finsupp.single_apply]

omit [Fintype ι] in
lemma leader (i) : AddMonoidAlgebra.coeff (t.F i) (Finsupp.single i (t.d i)) = 1 := by
  classical
  by_contra h
  have := (t.shape i (Finsupp.single i (t.d i)) (by simpa [mem_support_iff, coeff_sub, coeff_X_pow, sub_eq_zero] using h)).1
  simp at this

lemma rate_lt {i k} (hk : k ∈ (t.F i).support) (ne : k ≠ Finsupp.single i (t.d i)) :
    t.rate k < t.rank i * t.d i := by
  classical
  obtain ⟨h,hv⟩ := t.shape i k (by simpa [mem_support_iff, coeff_sub, coeff_X_pow, ne.symm] using hk)
  let v j := if t.height i < t.height j then t.rank j * k j else 0
  have eq : t.rate k = (∑ j, v j) + t.rank i * k i := by
    have : ∀ j, t.rank j * k j = v j + if i=j then t.rank i*k i else 0 := by
      intro j
      by_cases e : i=j
      · simp [v,e]
      by_cases c : t.height i < t.height j
      · simp [v,e,c]
      · simp [v,e,c,hv j (Ne.symm e) (not_lt.mp c)]
    unfold rate

    conv_lhs => arg 2; ext j; rw [this]
    simp [Finset.sum_add_distrib]
  have small : (∑ j, v j) < t.rank i := by
    rw [rank]
    apply Nat.lt_succ_of_le
    apply Finset.le_sup_of_le hk
    simp [v]
  rw [eq]
  calc
    _ < t.rank i + t.rank i * k i := by gcongr
    _ = t.rank i * (1 + k i) := by rw [mul_add, mul_one]
    _ ≤ t.rank i * t.d i := Nat.mul_le_mul_left _ (by omega)

theorem exists_valid : ∃ w, t.Valid w ∧ ∀ i, 0 < w i := by
  refine ⟨fun i => t.rank i, ?_, ?_⟩
  · intro i k hk
    by_cases h : k = Finsupp.single i (t.d i)
    · rw [h, weight_single]
    have := t.rate_lt hk h
    unfold rate at this
    unfold weight
    dsimp
    exact_mod_cast this.le
  · intro i; dsimp; rw [rank]; positivity

private structure Lead (f : MvPolynomial ι K) (a : ι →₀ ℕ) : Prop where
  val : AddMonoidAlgebra.coeff f a = 1
  small {k} : k ∈ f.support → k ≠ a → t.rate k < t.rate a


private lemma mul_lead {f a g b} (hf : t.Lead f a) (hg : t.Lead g b) :
    t.Lead (f*g) (a+b) := by
  classical
  have aux c (hc : c ∈ f.support) d (hd : d ∈ g.support) (h : (c,d) ≠ (a,b)) :
      t.rate ((c+d : ι →₀ ℕ)) < t.rate ((a+b : ι →₀ ℕ)) := by
    simp only [Finsupp.coe_add, rate_add]
    by_cases h₁ : c=a
    · subst c
      exact Nat.add_lt_add_left (hg.small hd (by rintro rfl; exact h rfl)) _
    by_cases h₂ : d=b
    · subst d; exact Nat.add_lt_add_right (hf.small hc h₁) _
    exact Nat.add_lt_add (hf.small hc h₁) (hg.small hd h₂)
  constructor
  · rw [coeff_mul, Finset.sum_eq_single_of_mem (a,b) (by simp)]
    · simp [hf.val, hg.val]
    rintro ⟨c,d⟩ h' h
    contrapose! h
    have ne := mul_ne_zero_iff.mp h
    by_contra h
    exact (aux c (mem_support_iff.mpr ne.1) d (mem_support_iff.mpr ne.2) h).ne (by
      rw [show c+d=a+b from Finset.mem_antidiagonal.mp h'])
  · intro k hk h
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hk)
    exact aux _ hc _ hd (fun e => h (congrArg (fun p => p.1 + p.2) e))


private lemma leads (k) : t.Lead (t.mono k) (Finsupp.equivFunOnFinite.symm k) := by
  classical
  apply mono_ind
  · constructor
    · simp
    · rintro a ha h
      simp_all
  · exact fun _ _ _ _ => t.mul_lead
  · intro i
    refine ⟨t.leader i, ?_⟩
    intro a ha h; rw [rate_single]
    exact t.rate_lt ha h
  · intro i n
    constructor
    · simp [coeff_X_pow]
    · intro a ha h
      simp [mem_support_iff, coeff_X_pow, h.symm] at ha

lemma coeff_mono (k : ι →₀ ℕ) : AddMonoidAlgebra.coeff (t.mono k) k = 1 := by
  have eq : Finsupp.equivFunOnFinite.symm ⇑k = k := Finsupp.equivFunOnFinite.symm_apply_apply k
  simpa only [eq] using (t.leads k).val

lemma mono_lt {k : ι →₀ ℕ} {a : ι → ℕ} (h : k ∈ (t.mono a).support) (ne : ⇑k ≠ a) :
    t.rate k < t.rate a :=
  (t.leads a).small h (fun e => ne (by rw [e]; rfl))

theorem indep : LinearIndependent K t.mono := by
  classical
  rw [linearIndependent_iff']
  intro s g eq i hi
  by_contra ne
  let h := s.filter fun j => g j ≠ 0
  obtain ⟨a,ha,max⟩ := Finset.exists_max_image h t.rate ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩⟩
  obtain ⟨has,nga⟩ := Finset.mem_filter.mp ha
  apply nga
  let k := Finsupp.equivFunOnFinite.symm a
  have he := congrArg (AddMonoidAlgebra.coeff · k) eq
  rw [coeff_sum, Finset.sum_eq_single_of_mem a has] at he
  · simpa [coeff_smul, show AddMonoidAlgebra.coeff (t.mono a) k = 1 from (t.leads a).val] using he
  intro b hb hne
  rw [coeff_smul]
  by_cases hgb : g b = 0
  · simp [hgb]
  suffices AddMonoidAlgebra.coeff (t.mono b) k = 0 by rw [this, smul_zero]
  by_contra n
  exact not_le_of_gt (t.mono_lt (mem_support_iff.mpr n) hne.symm)
    (max b (Finset.mem_filter.mpr ⟨hb,hgb⟩))


theorem isBasis : LinearIndependent K t.mono ∧ ⊤ ≤ Submodule.span K (Set.range t.mono) := by
  refine ⟨t.indep, ?_⟩
  let S := Submodule.span K (Set.range t.mono)
  suffices ∀ (a : ι →₀ ℕ) (c : K), monomial a c ∈ S by
    intro f _
    rw [f.as_sum]; exact S.sum_mem (fun _ _ => this _ _)
  classical
  intro a
  induction h : t.rate a using Nat.strong_induction_on generalizing a with
  | h n ih =>
    intro c
    have hx := S.smul_mem c (Submodule.subset_span (show t.mono a ∈ Set.range t.mono from ⟨_,rfl⟩))
    suffices monomial a c - c • t.mono a ∈ S by simpa using S.add_mem this hx
    rw [as_sum (monomial a c - c • t.mono a)]
    apply S.sum_mem
    intro k hk
    rw [mem_support_iff, coeff_sub, coeff_monomial, coeff_smul] at hk
    apply ih (t.rate k) ?_ k rfl
    rw [← h]
    by_cases e : k = a
    · subst k; simp [coeff_mono] at hk
    apply t.mono_lt _ (fun h => e (Finsupp.ext (congrFun h)))
    rw [mem_support_iff]
    intro hk'
    simp [Ne.symm e, hk'] at hk


def basis : Module.Basis (ι → ℕ) K (MvPolynomial ι K) :=
  Module.Basis.mk t.isBasis.1 t.isBasis.2

theorem basis_apply (k : ι → ℕ) : t.basis k = t.mono k := by
  simp [basis]


theorem repr_sum (f : MvPolynomial ι K) :
    ∑ i ∈ (t.basis.repr f).support, t.basis.repr f i • t.mono i = f := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, basis_apply] using t.basis.linearCombination_repr f

theorem flags_iff (P : (ι → ℕ) → AddSubgroup K)
    (h : ∀ (k : ι →₀ ℕ) i c, c ∈ P i → c * AddMonoidAlgebra.coeff (t.mono i) k ∈ P k)
    (f : MvPolynomial ι K) :
    (∀ k, t.basis.repr f k ∈ P k) ↔ (∀ k : ι →₀ ℕ, AddMonoidAlgebra.coeff f k ∈ P k) := by
  classical
  have eq k : ∑ i ∈ (t.basis.repr f).support, t.basis.repr f i * AddMonoidAlgebra.coeff (t.mono i) k = AddMonoidAlgebra.coeff f k := by
    simpa [coeff_sum, coeff_smul] using congrArg (AddMonoidAlgebra.coeff · k) (t.repr_sum f)
  constructor
  · intro hf k; rw [← eq]; exact (P k).sum_mem fun i _ => h k i _ (hf i)
  intro hf a
  by_contra bad
  let s := (t.basis.repr f).support
  let S := s.filter fun j => t.basis.repr f j ∉ P j
  have mem j (hj : t.basis.repr f j ∉ P j) : j ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, hj⟩
    intro e
    exact hj (e.symm ▸ (P j).zero_mem)
  obtain ⟨i,hi,max⟩ := Finset.exists_max_image S t.rate ⟨a,mem _ bad⟩
  obtain ⟨hi,badi⟩ := Finset.mem_filter.mp hi
  let k := Finsupp.equivFunOnFinite.symm i
  have hsum := eq k
  rw [← Finset.add_sum_erase s _ hi, show AddMonoidAlgebra.coeff (t.mono i) k = 1 from (t.leads i).val, mul_one] at hsum
  apply badi
  rw [← eq_sub_iff_add_eq] at hsum
  rw [hsum]
  apply (P i).sub_mem (hf k)
  apply (P i).sum_mem
  intro j hj
  by_cases good : t.basis.repr f j ∈ P j
  · exact h k j _ good
  suffices AddMonoidAlgebra.coeff (t.mono j) k = 0 by rw [this,mul_zero]; exact (P i).zero_mem
  by_contra nz
  have ne : ⇑k ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact not_le_of_gt (t.mono_lt (mem_support_iff.mpr nz) ne) (max j (mem _ good))

theorem mono_valid {w : ι → ℝ} (hw : t.Valid w) (a : ι → ℕ) :
    ∀ k ∈ (t.mono a).support, weight w k ≤ weight w a := by
  classical
  refine t.mono_ind (P:=fun f i => ∀ k ∈ f.support, weight w k ≤ weight w i) ?_ ?_ ?_ ?_ a
  · simp
  · intro f i g j hf hg k hk
    obtain ⟨l,hl,m,hm,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hk)
    simp only [Finsupp.coe_add, weight_add]
    exact add_le_add (hf l hl) (hg m hm)
  · intro i k hk; rw [weight_single]; exact hw i k hk
  · intro i n k hk
    have : Finsupp.single i n = k := by
      by_contra ne
      simp [mem_support_iff, coeff_X_pow, ne] at hk
    rw [this]

theorem mono_norm [IsUltrametricDist K] (a) : ∀ k, ‖AddMonoidAlgebra.coeff (t.mono a) k‖ ≤ 1 := by
  classical
  refine t.mono_ind (P:=fun f _ => ∀ k, ‖AddMonoidAlgebra.coeff f k‖ ≤ 1) ?_ ?_ (t.integral) ?_ a
  · intro k; rw [coeff_one]; split <;> simp
  · intro f i g j hf hg k
    rw [coeff_mul]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by norm_num)
    rintro ⟨l,m⟩ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _)
  · intro i n k; rw [coeff_X_pow]; split <;> simp

theorem weight_le_iff {w : ι → ℝ} (hw : t.Valid w) (f : MvPolynomial ι K) (b : ℝ) :
    (∀ k ∈ (t.basis.repr f).support, weight w k ≤ b) ↔
    (∀ k ∈ f.support, weight w k ≤ b) := by
  let P (i : ι → ℕ) : AddSubgroup K :=
    { carrier := {c | c ≠ 0 → weight w i ≤ b}
      zero_mem' := fun h => False.elim (h rfl)
      add_mem' := by
        intro x y hx hy h
        by_cases e : x=0
        · exact hy (by simpa [e] using h)
        · exact hx e
      neg_mem' := by rintro x hx ne; exact hx (neg_ne_zero.mp ne) }
  simp only [Finsupp.mem_support_iff, mem_support_iff]
  refine t.flags_iff P ?_ f
  intro k i c hc ne
  obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp ne
  exact (t.mono_valid hw i k (mem_support_iff.mpr h2)).trans (hc h1)


theorem norm_le_iff [IsUltrametricDist K] (f : MvPolynomial ι K) (b : ℝ) :
    (∀ k, ‖t.basis.repr f k‖ ≤ b) ↔
    (∀ k, ‖AddMonoidAlgebra.coeff f k‖ ≤ b) := by
  by_cases hb : 0 ≤ b
  · let P : AddSubgroup K :=
      { carrier := {c | ‖c‖ ≤ b}
        zero_mem' := by simpa using hb
        add_mem' := fun {x y} hx hy =>
          (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
        neg_mem' := by intro x hx; simpa using hx }
    refine t.flags_iff (fun _ => P) ?_ f
    intro k i c hc
    show ‖_‖ ≤ b
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (t.mono_norm i k)).trans hc
  exact iff_of_false (fun h => hb ((norm_nonneg _).trans (h 0))) (fun h => hb ((norm_nonneg _).trans (h 0)))

end Tri

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump
