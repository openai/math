module

public import OAI.NumberTheory.ABC.Witt.Weight
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Division at an admissible ratio

The projective-line algebra for specialising an identity obtained over
generic bases (compare `prop:line` in the paper).

Let X,Y be the base variables, L = X − aY where a = x/y is the target ratio.
Suppose a homogeneous space V meets the following conditions:

* division closure: Lf ∈ V ⟹ Yf ∈ V;
* the base module K[X,Y] V contains a nonzero element of K[X,Y].

Then V has an element nonvanishing at the target. Indeed, if not,
every element of the base module vanishes under scaled evaluation
at the target, so a base element vanishes on L = 0. But the base
module has the division closure too (proof by grading) and the
division operation preserves baseness, so we could keep lowering
the X-degree.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Line.Division

open ABC.Witt MvPolynomial
variable {K σ : Type*} [Field K]

/-! ## Expressions in a module extended by two multipliers -/

/-- Expression as a linear combination of elements of V with coefficients
polynomials in L,Y. We encode it as a tree so we can process by layers. -/
inductive Expands (L Y : MvPolynomial σ K) (V : Submodule K (MvPolynomial σ K)) :
    MvPolynomial σ K → Prop
  | zero : Expands L Y V 0
  | node {f g h} (hf : f ∈ V) (hg : Expands L Y V g) (hh : Expands L Y V h) :
      Expands L Y V (f + L * g + Y * h)

variable {L Y f g : MvPolynomial σ K} {V : Submodule K (MvPolynomial σ K)}

lemma Expands.single (hf : f ∈ V) : Expands L Y V f := by
  simpa using node (L := L) (Y := Y) hf zero zero

lemma Expands.mul_L (hf : Expands L Y V f) : Expands L Y V (L * f) := by
  simpa using node V.zero_mem hf zero

lemma Expands.mul_Y (hf : Expands L Y V f) : Expands L Y V (Y * f) := by
  simpa using node V.zero_mem zero hf

lemma Expands.add (hf : Expands L Y V f) (hg : Expands L Y V g) :
    Expands L Y V (f + g) := by
  induction hf generalizing g with
  | zero => simpa
  | node hv h₁ h₂ ih₁ ih₂ =>
    cases hg with
    | zero => simpa using node hv h₁ h₂
    | node hv' h₁' h₂' =>
      convert node (V.add_mem hv hv') (ih₁ h₁') (ih₂ h₂') using 1
      ring

lemma Expands.smul (hf : Expands L Y V f) (a : K) :
    Expands L Y V (a • f) := by
  induction hf with
  | zero => simpa using (zero (L := L) (Y := Y) (V := V))
  | node hv _ _ ih₁ ih₂ =>
    rw [smul_add, smul_add, ← mul_smul_comm, ← mul_smul_comm]
    exact node (V.smul_mem a hv) ih₁ ih₂

/-! ## Division of expressions -/

section
variable {w : σ → ℝ} {B : ℝ}

lemma Expands.low (hf : Expands L Y V f)
    (hv : ∀ f ∈ V, Homog w B f)
    (hw : ∀ i, 0 ≤ w i) : Low w B f := by
  induction hf with
  | zero => exact Low.zero
  | node h _ _ ih₁ ih₂ =>
    exact ((hv _ h).low.add (ih₁.mul_left hw)).add (ih₂.mul_left hw)

/-- Evaluate at L = 0 (substitution s). At a node v + L*e + Y*k, vanishing
after substitution implies vanishing of each summand. Use division
closure on v and recursion on k. -/
lemma Expands.divide (hf : Expands L Y V f)
    (hv : ∀ f ∈ V, Homog w B f) (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ g, L * g ∈ V → Y * g ∈ V)
    (s : σ → MvPolynomial σ K) (hs : ∀ i, Homog w (w i) (s i))
    (hY : aeval s Y ≠ 0) (hYpos : High w 0 (aeval s Y))
    (hL : aeval s L = 0)
    (hker : ∀ g, aeval s g = 0 → L ∣ g)
    (h : aeval s f = 0) :
    ∃ g, L * g = Y * f ∧ Expands L Y V g := by
  induction hf with
  | zero => exact ⟨0, by simp, zero⟩
  | @node v e k hv' he hk _ ih =>
    rw [map_add, map_add, map_mul, map_mul, hL, zero_mul, add_zero] at h
    have hv0 : aeval s v = 0 := by
      have hvdeg := (hv _ hv').deg.aeval (fun i => (hs i).deg)
      have hkhigh := hYpos.mul_low ((hk.low hv hw).aeval (fun i => (hs i).low))
      apply High.eq_zero _ hvdeg
      rw [eq_neg_of_add_eq_zero_left h]
      simpa using hkhigh.neg
    rw [hv0, zero_add] at h
    obtain ⟨v', hv'eq⟩ := hker v hv0
    obtain ⟨k', hk'eq, hk'⟩ := ih ((mul_eq_zero.mp h).resolve_left hY)
    refine ⟨Y * v' + Y * e + Y * k', ?_, ?_⟩
    · rw [hv'eq, mul_add, mul_left_comm L Y k', hk'eq]
      ring
    · rw [hv'eq] at hv'
      exact ((single (hd _ hv')).add he.mul_Y).add hk'.mul_Y

end

/-! ## Descent -/

/-- If a base element can always be divided by L (at cost of multiplying
by Y), descent on the X-degree shows it is zero. Here 'base element'
means fixed by a suitable algebra map. -/
lemma descent {x : σ} (P : MvPolynomial σ K → Prop)
    (r : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hdeg : Y.degreeOf x < L.degreeOf x)
    (hY : Y ≠ 0) (hy : r Y = Y) (hl : r L = L)
    (hdiv : ∀ f, P f → r f = f → ∃ g, L * g = Y * f ∧ P g)
    {f : MvPolynomial σ K} (hf : P f) (h : r f = f) : f = 0 := by
  induction e : f.degreeOf x using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_contra hf0
    obtain ⟨g, hg, hgP⟩ := hdiv _ hf h
    have hne : L * g ≠ 0 := hg.symm ▸ mul_ne_zero hY hf0
    obtain ⟨hL, hg0⟩ := mul_ne_zero_iff.mp hne
    have hlt : g.degreeOf x < n := by
      apply_fun degreeOf x at hg
      rw [degreeOf_mul_eq hL hg0, degreeOf_mul_eq hY hf0, e] at hg
      omega
    have hr := congrArg r hg
    rw [map_mul, map_mul, hy, hl, h, ← hg] at hr
    exact hg0 (ih _ hlt hgP (mul_left_cancel₀ hL hr) rfl)

lemma degree_L {x y : σ} (h : x ≠ y) (a : K) :
    (X y : MvPolynomial σ K).degreeOf x < (X x - C a * X y).degreeOf x := by
  classical
  have hmem : Finsupp.single x 1 ∈ (X x - C a * X y).support := by
    have hne : Finsupp.single x 1 ≠ Finsupp.single y (1 : ℕ) := by
      intro he
      simpa [h.symm] using DFunLike.congr_fun he x
    simp [mem_support_iff, coeff_C_mul, coeff_X, Ne.symm hne]
  rw [degreeOf_X_of_ne h]
  apply Nat.succ_le_iff.mp
  simpa using monomial_le_degreeOf x hmem

/-! ## Scaling evaluation -/

lemma scale {w : σ → ℕ} {B : ℕ} (hf : Homog (fun i => (w i : ℝ)) (B : ℝ) f)
    (t : σ → K) (c : MvPolynomial σ K) :
    aeval (fun i => C (t i) * c ^ w i) f = C (aeval t f) * c ^ B := by
  rw [as_sum f, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have he : Finsupp.weight w m = B := Nat.cast_injective (R := ℝ) <| by
    rw [← ABC.Witt.weight_natCast]; exact hf m hm
  rw [aeval_monomial, aeval_monomial, map_mul, mul_assoc, algebraMap_eq]
  simp only [mul_pow, ← pow_mul, Finsupp.prod, Finset.prod_mul_distrib,
    map_prod, map_pow, mul_comm (w _), Finset.prod_pow_eq_pow_sum]
  rw [← he, Finsupp.weight_apply]
  rfl

lemma Expands.image_zero (hf : Expands L Y V f)
    {A : Type*} [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] A)
    (hv : ∀ f ∈ V, φ f = 0) : φ f = 0 := by
  induction hf with
  | zero => rw [map_zero]
  | node h _ _ ih₁ ih₂ => rw [map_add, map_add, map_mul, map_mul, hv _ h, ih₁, ih₂]; simp

/-! ## Conclusion -/

variable {i : Fin 2 → σ}

lemma Expands.rename_mul {a : K}
    (hf : Expands (X (i 0) - C a * X (i 1)) (X (i 1)) V f)
    (q : MvPolynomial (Fin 2) K) :
    Expands (X (i 0) - C a * X (i 1)) (X (i 1)) V (rename i q * f) := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [rename_C, C_mul' (p := f)]; exact hf.smul _
  | add _ _ ih jh => rw [map_add, add_mul]; exact ih.add jh
  | mul_X _ j ih =>
    rw [mul_comm _ (X j), map_mul, rename_X, mul_assoc]
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j
    · -- X = L + aY
      convert ih.mul_L.add (ih.mul_Y.smul a) using 1
      rw [← C_mul']
      ring
    · exact ih.mul_Y

lemma dvd_diff (s : σ → MvPolynomial σ K) (h : ∀ i, L ∣ X i - s i)
    (g : MvPolynomial σ K) : L ∣ g - aeval s g := by
  induction g using MvPolynomial.induction_on with
  | C => rw [aeval_C, algebraMap_eq, sub_self]; exact dvd_zero _
  | add _ _ ih jh => rw [map_add, add_sub_add_comm]; exact dvd_add ih jh
  | mul_X g j ih =>
    rw [map_mul, aeval_X]
    convert dvd_add (dvd_mul_of_dvd_left ih (X j)) (dvd_mul_of_dvd_right (h j) (aeval s g)) using 1
    ring

/-- Division at an admissible ratio. Here `i` indexes the two base variables.
If `V` is homogeneous and closed under a division operation at the ratio
of `t`, and its span over the base polynomial ring contains a nonzero
base polynomial, then some element of `V` is nonzero at `t`. -/
public theorem specialization
    (hi : i 0 ≠ i 1) (w : σ → ℕ) (hw : ∀ j, w (i j) = 1) (t : σ → K)
    (hy : t (i 1) ≠ 0)
    {B : ℕ} (hv : ∀ f ∈ V, Homog (fun j => (w j : ℝ)) (B : ℝ) f)
    (hd : ∀ g, (X (i 0) - C (t (i 0) / t (i 1)) * X (i 1)) * g ∈ V → X (i 1) * g ∈ V)
    (hne : f ≠ 0) (hf : f ∈ (rename i).range)
    (hspan : f ∈ Submodule.span (rename (R := K) i).range (V : Set _)) :
    ∃ g ∈ V, aeval t g ≠ 0 := by
  classical
  by_contra! hall
  let a := t (i 0) / t (i 1)
  let l : MvPolynomial σ K := X (i 0) - C a * X (i 1)
  let s (j) := if j = i 0 then C a * X (i 1) else X j
  let c : MvPolynomial σ K := X (i 1) * C ((t (i 1))⁻¹)
  let u (j) := C (t j) * c ^ w j
  let r := aeval (R := K) (fun j => if j = i 0 then X j else u j)
  -- s restricts to the hyperplane l = 0; u scales the target.
  -- Factor u as specialization s after r, where r fixes the bases.
  have ux : u (i 0) = C a * X (i 1) := by
    unfold u; rw [hw, pow_one]; unfold a c; rw [div_eq_mul_inv, map_mul]; ring
  have uy : u (i 1) = X (i 1) := by
    unfold u; rw [hw, pow_one]; unfold c
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hy, map_one, mul_one]
  have sx : s (i 0) = C a * X (i 1) := ite_eq_left rfl
  have sy : s (i 1) = X (i 1) := ite_eq_right hi.symm
  have rx : r (X (i 0)) = X (i 0) := by unfold r; rw [aeval_X, ite_eq_left rfl]
  have ry : r (X (i 1)) = X (i 1) := by unfold r; rw [aeval_X, ite_eq_right hi.symm, uy]
  have rl : r l = l := by
    have : r (C a) = C a := r.commutes a
    unfold l; rw [map_sub, rx, map_mul, this, ry]
  have sl : aeval s l = 0 := by
    unfold l; rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, algebraMap_eq, sx, sy, sub_self]
  have comp : (aeval s).comp r = aeval u := by
    ext1 j
    unfold r; rw [AlgHom.comp_apply, aeval_X, aeval_X]
    split
    · subst j; rw [aeval_X, sx, ux]
    · unfold u c; simp only [map_mul, aeval_C, algebraMap_eq, map_pow, aeval_X, sy]
  -- Apply descent to elements of our base module fixed by r. Division
  -- works because s kills such elements: u kills the whole module.
  apply hne
  refine descent (Expands l (X (i 1)) V) r (degree_L hi a) (X_ne_zero _) ry rl ?_ ?_ ?_
  · intro g hg he
    have hs : aeval s g = 0 := by
      rw [← he, ← AlgHom.comp_apply, comp]
      exact hg.image_zero _ fun q hq => by rw [scale (hv q hq), hall q hq, map_zero, zero_mul]
    refine hg.divide hv (fun j => by positivity) hd s ?_ ?_ ?_ sl ?_ hs
    · intro j
      unfold s
      split
      · subst j
        exact (Homog.X (by simp only [hw])).C_mul a
      · exact Homog.X rfl
    · rw [aeval_X, sy]; exact X_ne_zero _
    · rw [aeval_X, sy]
      exact High.X (by simp [hw])
    · intro q hq
      rw [← sub_zero q, ← hq]
      apply dvd_diff
      intro j; unfold s
      split
      · subst j; exact dvd_refl _
      · simp
  · refine Submodule.span_induction (p := fun q _ => Expands l (X (i 1)) V q)
      (fun _ h => Expands.single h) Expands.zero
      (fun _ _ _ _ hf hg => hf.add hg) ?_ hspan
    rintro ⟨_, q, rfl⟩ _ _ h
    exact h.rename_mul q
  · have hr : r.comp (rename i) = rename i := by
      ext1 j
      rw [AlgHom.comp_apply, rename_X]
      exact Fin.cases rx (Fin.cases ry (fun k => Fin.elim0 k)) j
    obtain ⟨q, hq⟩ := hf
    change rename i q = f at hq
    rw [← hq, ← AlgHom.comp_apply, hr]

end OAI.NumberTheory.ABC.Effective.Line.Division
