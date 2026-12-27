module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Batch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.HouseAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Mono

/-!
# Estimates and fields of definition for polynomials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed

open MvPolynomial

variable {ι κ : Type}

namespace Based
variable {E : IntermediateField ℚ Qbar} {f g : Poly ι}

lemma fixed (h : Based E f) (σ : E.fixingSubgroup) :
    map σ.val.toRingHom f = f := by
  ext m
  rw [coeff_map]
  exact (IntermediateField.mem_fixingSubgroup_iff ..).mp σ.property _ (h _)

lemma mk (h : ∀ σ : E.fixingSubgroup, map σ.val.toRingHom f = f) :
    Based E f := by
  intro m
  rw [← InfiniteGalois.fixedField_fixingSubgroup E]
  intro σ
  change σ.val.toRingHom (f.coeff m) = _
  rw [← coeff_map, h]

lemma add (hf : Based E f) (hg : Based E g) : Based E (f+g) :=
  mk fun σ => by rw [map_add, hf.fixed, hg.fixed]

lemma mul (hf : Based E f) (hg : Based E g) : Based E (f*g) :=
  mk fun σ => by rw [map_mul, hf.fixed, hg.fixed]

lemma pow (hf : Based E f) (n : ℕ) : Based E (f^n) :=
  mk fun σ => by rw [map_pow, hf.fixed]

lemma smul (hf : Based E f) {a} (ha : a ∈ E) : Based E (a • f) := by
  intro m
  rw [coeff_smul, smul_eq_mul]
  exact E.mul_mem ha (hf m)

lemma mono (hf : Based E f) {F} (h : E ≤ F) : Based F f :=
  fun m => h (hf m)

lemma monomial {a} (ha : a ∈ E) (m : ι →₀ ℕ) : Based E (monomial m a) := by
  classical
  intro n
  rw [coeff_monomial]
  split
  · exact ha
  · exact E.zero_mem

lemma sum {s : Finset κ} {p : κ → Poly ι} (h : ∀ i ∈ s, Based E (p i)) :
    Based E (∑ i ∈ s, p i) := by
  intro m
  rw [coeff_sum]
  exact sum_mem (fun i hi => h i hi m)

lemma bind (hf : Based E f) {p : ι → Poly κ} (h : ∀ i, Based E (p i)) :
    Based E (bind₁ p f) := by
  apply mk
  intro σ
  rw [map_bind₁, hf.fixed, funext (fun i => (h i).fixed σ)]

lemma eval_map (hf : Based E f) (σ : E.fixingSubgroup) (z) :
    f.eval (fun i => σ.val (z i)) = σ.val (f.eval z) := by
  change _ = σ.val.toRingHom _
  rw [map_eval, hf.fixed]
  rfl

lemma eval_mem (hf : Based E f) {z} (hz : ∀ i, z i ∈ E) : f.eval z ∈ E := by
  rw [eval_eq]
  exact sum_mem (fun m _ => mul_mem (hf _) (prod_mem (fun i _ => pow_mem (hz i) _)))

end Based

namespace Small

variable {f : Poly ι} {A B : ℝ}

lemma mono (h : Small A f) (le : A ≤ B) : Small B f := fun m => (h m).mono le

lemma monomial_mul (h : Small A f) (m) : Small A (monomial m 1 * f) := by
  intro n
  rw [coeff_monomial_mul']
  split
  · rw [one_mul]; exact h _
  · exact .zero

lemma act (h : Small A f) (σ : GQ) : Small A (map σ.toRingHom f) := by
  intro m
  rw [coeff_map]
  exact (h _).act _

lemma exists_of_integral (h : ∀ m, IsIntegral ℤ (f.coeff m)) : ∃ A, Small A f := by
  choose H hH using fun m => House.exists_of_integral (h m)
  obtain ⟨A,hA⟩ := (f.support.finite_toSet.image H).bddAbove
  refine ⟨A, fun m => ?_⟩
  by_cases hm : m ∈ f.support
  · exact (hH m).mono (hA ⟨_,hm,rfl⟩)
  rw [notMem_support_iff.mp hm]
  exact .zero

lemma of_coeff {d} (hf : f.IsHomogeneous d) (h : ∀ i : Index ι d, House A (f.coeff i.1)) :
    Small A f := by
  intro m
  by_cases hm : m.degree = d
  · exact h ⟨m,hm⟩
  rw [coeff_hom_eq_zero hf hm]
  exact .zero

end Small

lemma eval_coords_iff {X : Surface} {x : X.Pt} {z w} {f : Poly X.I} {d}
    (hf : f.IsHomogeneous d) (hz : X.Coords x z) (hw : X.Coords x w) :
    f.eval z = 0 ↔ f.eval w = 0 := by
  obtain ⟨a,ha,rfl⟩ := hz.exists_smul hw
  rw [eval_smul hf, mul_eq_zero, or_iff_right (pow_ne_zero _ ha)]

namespace Batch

variable {X : Surface} {x : X.Pt} {d}

lemma mem_roots (b : Batch X d) {z} (hz : X.Coords x z) :
    x ∈ b.roots ↔ ∀ i, (b.f i).eval z = 0 :=
  forall_congr' fun i => eval_coords_iff (b.hom i) (X.coords_spec x) hz

lemma act_mem_roots {b : Batch X d} (hx : x ∈ b.roots)
    {E} (hb : ∀ i, Based E (b.f i)) {σ : Gal X.K} (hσ : σ.val ∈ E.fixingSubgroup) :
    X.act σ x ∈ b.roots := by
  rw [b.mem_roots ((X.coords_spec x).act σ)]
  intro i
  exact ((hb i).eval_map ⟨σ.val, hσ⟩ _).trans (by rw [hx i, map_zero])

end Batch

variable {p : Nat.Primes} {u : Above p}

namespace PairBound

variable {t R S : ℝ} {a b c d : Qbar}

lemma nonneg (h : PairBound u t R a b) : 0 ≤ R := (u.abs.nonneg _).trans h.left

lemma mono (h : PairBound u t R a b) (ht : 0 ≤ t) (hrs : R ≤ S) :
    PairBound u t S a b :=
  ⟨h.left.trans hrs, h.right.trans hrs, h.sub.trans (mul_le_mul_of_nonneg_right hrs ht)⟩

lemma diag (ht : 0 ≤ t) (h : u.abs a ≤ R) : PairBound u t R a a where
  left := h
  right := h
  sub := by simpa using mul_nonneg ((u.abs.nonneg _).trans h) ht

lemma zero (ht : 0 ≤ t) (hr : 0 ≤ R) : PairBound u t R 0 0 := .diag ht (by simpa)
lemma one (ht : 0 ≤ t) : PairBound u t 1 1 1 := .diag ht (by simp)

lemma neg (h : PairBound u t R a b) : PairBound u t R (-a) (-b) where
  left := by simpa using h.left
  right := by simpa using h.right
  sub := by rw [show -a - -b = -(a-b) by ring, AbsoluteValue.map_neg]; exact h.sub

lemma add (h : PairBound u t R a b) (k : PairBound u t R c d) :
    PairBound u t R (a+c) (b+d) where
  left := u.add_le h.left k.left
  right := u.add_le h.right k.right
  sub := by
    rw [show _ - _ = a-b+(c-d) by ring]
    exact u.add_le h.sub k.sub

lemma minus (h : PairBound u t R a b) (k : PairBound u t R c d) :
    PairBound u t R (a-c) (b-d) := by
  simpa [sub_eq_add_neg] using h.add k.neg

lemma mul (h : PairBound u t R a b) (k : PairBound u t S c d) :
    PairBound u t (R*S) (a*c) (b*d) where
  left := by rw [map_mul]; exact mul_le_mul h.left k.left (u.abs.nonneg _) h.nonneg
  right := by rw [map_mul]; exact mul_le_mul h.right k.right (u.abs.nonneg _) h.nonneg
  sub := by
    rw [show _ - _ = (a-b)*c+b*(c-d) by ring]
    apply u.add_le
    · rw [map_mul, mul_right_comm R]
      exact mul_le_mul h.sub k.left (u.abs.nonneg _) ((u.abs.nonneg _).trans h.sub)
    · rw [map_mul, mul_assoc]
      exact mul_le_mul h.right k.sub (u.abs.nonneg _) h.nonneg

lemma pow (h : PairBound u t R a b) (n : ℕ) (ht : 0 ≤ t) :
    PairBound u t (R^n) (a^n) (b^n) := by
  induction n with
  | zero => simpa using (one (u := u) ht)
  | succ _ ih => simpa only [pow_succ] using ih.mul h

lemma sum {s : Finset ι} {f g : ι → Qbar} (ht : 0 ≤ t) (hr : 0 ≤ R)
    (h : ∀ i ∈ s, PairBound u t R (f i) (g i)) :
    PairBound u t R (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (u := u) ht hr)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add (h _ (by simp)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma prod {s : Finset ι} {f g : ι → Qbar} {r : ι → ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, PairBound u t (r i) (f i) (g i)) :
    PairBound u t (∏ i ∈ s, r i) (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (u := u) ht)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul (h _ (by simp)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end PairBound

def CoeffBound (u : Above p) (R : ℝ) (f : Poly ι) : Prop :=
  ∀ m, u.abs (f.coeff m) ≤ R

variable {f g : Poly ι} {R S : ℝ}

lemma Small.coeffBound (h : Small R f) (u : Above p) : CoeffBound u 1 f :=
  fun m => (h m).above u

namespace CoeffBound

lemma nonneg (h : CoeffBound u R f) : 0 ≤ R := (u.abs.nonneg _).trans (h 0)

lemma mono (h : CoeffBound u R f) (le : R ≤ S) : CoeffBound u S f :=
  fun m => (h m).trans le

lemma zero (hr : 0 ≤ R) : CoeffBound u R (0 : Poly ι) := fun m => by simpa

lemma monomial {a} (ha : u.abs a ≤ R) (n : ι →₀ ℕ) : CoeffBound u R (monomial n a) := by
  classical
  intro m
  rw [coeff_monomial]
  split
  · exact ha
  rw [map_zero]
  exact (u.abs.nonneg _).trans ha

lemma C {a} (ha : u.abs a ≤ R) : CoeffBound u R (C a : Poly ι) :=
  monomial ha 0

lemma one : CoeffBound u 1 (1 : Poly ι) := C (a := 1) (by simp)

lemma X (i : ι) : CoeffBound u 1 (X i) :=
  monomial (a := 1) (by simp) _

lemma add (h : CoeffBound u R f) (k : CoeffBound u R g) : CoeffBound u R (f + g) :=
  fun m => u.add_le (h m) (k m)

lemma sub (h : CoeffBound u R f) (k : CoeffBound u R g) : CoeffBound u R (f - g) :=
  fun m => by rw [coeff_sub]; exact u.sub_le (h _) (k _)

lemma mul (h : CoeffBound u R f) (k : CoeffBound u S g) : CoeffBound u (R*S) (f*g) := by
  classical
  intro m
  rw [coeff_mul]
  apply AbsPlace.abs_sum_le_of_not_isArch u.not_isArch (mul_nonneg h.nonneg k.nonneg)
  intro i _
  rw [map_mul]
  exact mul_le_mul (h _) (k _) (u.abs.nonneg _) h.nonneg

lemma pow (h : CoeffBound u R f) (n : ℕ) : CoeffBound u (R^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one
  | succ _ ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma sum {s : Finset κ} {p : κ → Poly ι} (hr : 0 ≤ R)
    (h : ∀ i ∈ s, CoeffBound u R (p i)) : CoeffBound u R (∑ i ∈ s, p i) := by
  intro m
  rw [coeff_sum]
  exact AbsPlace.abs_sum_le_of_not_isArch u.not_isArch hr fun i hi => h i hi _

lemma prod {s : Finset κ} {p : κ → Poly ι} {r : κ → ℝ}
    (h : ∀ i ∈ s, CoeffBound u (r i) (p i)) :
    CoeffBound u (∏ i ∈ s, r i) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul (h _ (by simp)) (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

lemma pair_eval (h : CoeffBound u R f) {z w : ι → Qbar} {t : ℝ} (ht : 0 ≤ t)
    (hz : ∀ i, PairBound u t 1 (z i) (w i)) :
    PairBound u t R (f.eval z) (f.eval w) := by
  rw [eval_eq, eval_eq]
  apply PairBound.sum ht h.nonneg
  intro m _
  simpa using (PairBound.diag ht (h m)).mul (PairBound.prod (s := m.support) ht
    (fun i _ => (hz i).pow (m i) ht))

lemma eval (h : CoeffBound u R f) {z : ι → Qbar} (hz : ∀ i, u.abs (z i) ≤ 1) :
    u.abs (f.eval z) ≤ R :=
  (h.pair_eval le_rfl (fun i => .diag le_rfl (hz i))).left

end CoeffBound

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
