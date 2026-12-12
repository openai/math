import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination

/-!
Quadratic norms turn separation of monomials at scalar specializations into a unit criterion for
their differences.
-/

/-! ## Units in trace-root extensions -/

namespace OAI.CategoryTheory.Graded.ScalarExtension

noncomputable section

open MvPolynomial

variable {A L K : Type} [CommRing A] [Algebra ℂ A]
set_option genInjectivity false

structure TraceSpecialization (π : L → K) (A : Type) [CommRing A] [Algebra ℂ A] where
  specialize : MvPolynomial L ℂ →ₐ[ℂ] A
  unit {p} : rename π p ≠ 0 → IsUnit (specialize p)
  traceRoot : L → Aˣ
  trace (i) : ↑(traceRoot i) + ↑((traceRoot i)⁻¹) = specialize (X i) - 2

namespace TraceSpecialization

variable {π : L → K} (c : TraceSpecialization π A)
variable (z : K → ℂˣ)

def sign (b : Bool) : ℤ := if b then -1 else 1

def traceEvaluation : MvPolynomial K ℂ →ₐ[ℂ] ℂ :=
  aeval (fun j => ↑(z j) + ↑((z j)⁻¹) + 2)

abbrev sample (z : K → ℂˣ) (π : L → K) (s : L → Bool) (i : L) : ℂˣ :=
  z (π i) ^ sign (s i)

def root (i : L) : (A × ((L → Bool) → ℂ))ˣ where
  val := (c.traceRoot i, fun s => sample z π s i)
  inv := (↑((c.traceRoot i)⁻¹), fun s => ↑((sample z π s i)⁻¹))
  val_inv := Prod.ext (Units.mul_inv _) (funext fun _ => Units.mul_inv _)
  inv_val := Prod.ext (Units.inv_mul _) (funext fun _ => Units.inv_mul _)

def simultaneousEvaluation : MvPolynomial L ℂ →+* A × ((L → Bool) → ℂ) :=
  c.specialize.toRingHom.prod
    ((Pi.constRingHom _ ℂ).comp (((traceEvaluation z).comp (rename π)).toRingHom))

lemma root_sum (i) :
    ↑(c.root z i) + ↑((c.root z i)⁻¹) = c.simultaneousEvaluation z (X i - 2) := by
  apply Prod.ext
  · change ↑(c.traceRoot i) + ↑((c.traceRoot i)⁻¹) = c.specialize _
    rw [c.trace, map_sub, map_ofNat]
  · funext s
    change ↑(sample z π s i) + ↑((sample z π s i)⁻¹) = traceEvaluation z (rename π _)
    rw [map_sub, map_sub, rename_X, map_ofNat, map_ofNat, traceEvaluation, aeval_X,
      add_sub_cancel_right]
    unfold sample sign
    split
    · rw [zpow_neg, zpow_one, inv_inv, add_comm]
    · rw [zpow_one]

inductive EvaluatesAtRoots (t : Finset L) : A × ((L → Bool) → ℂ) → Prop
| base (p) : EvaluatesAtRoots t (c.simultaneousEvaluation z p)
| root (i : L) : i ∈ t → EvaluatesAtRoots t ↑(c.root z i)
| sub {a b} : EvaluatesAtRoots t a → EvaluatesAtRoots t b → EvaluatesAtRoots t (a-b)
| mul {a b} : EvaluatesAtRoots t a → EvaluatesAtRoots t b → EvaluatesAtRoots t (a*b)

namespace EvaluatesAtRoots

variable {c z} {t : Finset L} {a b : A × ((L → Bool) → ℂ)}

lemma zero : c.EvaluatesAtRoots z t 0 := by
  rw [← map_zero (c.simultaneousEvaluation z)]; exact .base _

lemma one : c.EvaluatesAtRoots z t 1 := by
  rw [← map_one (c.simultaneousEvaluation z)]; exact .base _

lemma add (h : c.EvaluatesAtRoots z t a) (g : c.EvaluatesAtRoots z t b) :
    c.EvaluatesAtRoots z t (a+b) := by
  simpa using h.sub (zero.sub g)

lemma pow (h : c.EvaluatesAtRoots z t a) (n : ℕ) : c.EvaluatesAtRoots z t (a ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ _ ih => rw [pow_succ]; exact .mul ih h

lemma root_inv {i} (m : i ∈ t) : c.EvaluatesAtRoots z t ↑((c.root z i)⁻¹) := by
  rw [← add_sub_cancel_left (c.root z i).val ((c.root z i)⁻¹).val, c.root_sum]
  exact .sub (.base _) (.root i m)

lemma root_zpow {i} (m : i ∈ t) (n : ℤ) : c.EvaluatesAtRoots z t ↑((c.root z i) ^ n) := by
  cases n with
  | ofNat n => exact (EvaluatesAtRoots.root _ m).pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact (root_inv m).pow (n+1)

lemma empty (h : c.EvaluatesAtRoots z ∅ a) : ∃ p, c.simultaneousEvaluation z p = a := by
  induction h with
  | base p => exact ⟨p,rfl⟩
  | root i m => simp at m

  | sub _ _ h k =>
    obtain ⟨p, rfl⟩ := h
    obtain ⟨q, rfl⟩ := k
    exact ⟨p-q, map_sub ..⟩
  | mul _ _ h k =>
    obtain ⟨p, rfl⟩ := h
    obtain ⟨q, rfl⟩ := k
    exact ⟨p*q, map_mul ..⟩

lemma split [DecidableEq L] {i} (h : c.EvaluatesAtRoots z (insert i t) a) :
    ∃ r s, c.EvaluatesAtRoots z t r ∧ c.EvaluatesAtRoots z t s ∧ a = r + s * ↑(c.root z i) := by
  induction h with
  | base => exact ⟨_,_,.base _,.zero, by rw [zero_mul,add_zero]⟩
  | root j m =>
    rcases Finset.mem_insert.mp m with e|m
    · subst j
      exact ⟨_, _, .zero, .one, by rw [one_mul, zero_add]⟩
    · exact ⟨_, _, .root _ m, .zero, by rw [zero_mul, add_zero]⟩
  | sub _ _ h k =>
    obtain ⟨r, s, hr, hs, rfl⟩ := h
    obtain ⟨v, w, hv, hw, rfl⟩ := k
    exact ⟨_, _, hr.sub hv, hs.sub hw, by ring⟩

  | mul _ _ h k =>
    obtain ⟨r, s, hr, hs, rfl⟩ := h
    obtain ⟨v, w, hv, hw, rfl⟩ := k
    refine ⟨_, _, (hr.mul hv).sub (hs.mul hw),
      ((hr.mul hw).add (hs.mul hv)).add ((hs.mul hw).mul (.base (X i - 2))), ?_⟩
    rw [← c.root_sum]
    linear_combination -(s*w) * Units.mul_inv (c.root z i)

lemma sync (h : c.EvaluatesAtRoots z t a) {u v} (e : ∀ i ∈ t, u i = v i) :
    a.2 u = a.2 v := by
  induction h with
  | base => rfl
  | root i m =>
    change ↑(sample z π u i) = (↑(sample z π v i) : ℂ)
    rw [sample, sample, e i m]
  | sub _ _ h k => exact congrArg₂ (· - ·) h k
  | mul _ _ h k => exact congrArg₂ (· * ·) h k

/-- If all samples nonzero, a unit. -/
lemma unit (h : c.EvaluatesAtRoots z t a) (samples : ∀ u, a.2 u ≠ 0) :
    IsUnit a.1 := by
  classical
  induction t using Finset.induction_on generalizing a with
  | empty =>
    obtain ⟨p, rfl⟩ := h.empty
    apply c.unit (p := p)
    intro n
    apply samples (fun _ => false)
    change traceEvaluation z (rename π p) = 0
    rw [n, map_zero]
  | @insert i t n ih =>
    obtain ⟨r, s, hr, hs, rfl⟩ := h.split
    let w := r + s * ↑((c.root z i)⁻¹)
    have hw : c.EvaluatesAtRoots z t ((r + s * ↑(c.root z i)) * w) := by
      have e : (r + s * ↑(c.root z i)) * w =
          r*r + r*s*c.simultaneousEvaluation z (X i - 2) + s*s := by
        dsimp only [w]; rw [← c.root_sum]
        linear_combination s*s * Units.mul_inv (c.root z i)
      rw [e]
      exact ((hr.mul hr).add ((hr.mul hs).mul (.base _))).add (hs.mul hs)
    apply isUnit_of_mul_isUnit_left (y := w.1)
    refine ih hw (fun u => mul_ne_zero (samples u) (show w.2 u ≠ 0 from ?_))
    let v := Function.update u i (!(u i))
    have agree (j) (m : j ∈ t) : u j = v j :=
      (Function.update_of_ne (show j ≠ i from fun e => n (e ▸ m)) _ _).symm

    have si : sign (v i) = -sign (u i) := by
      dsimp only [v]
      rw [Function.update_self]
      cases u i <;> simp [sign]
    have e : (sample z π u i)⁻¹ = sample z π v i := by
      unfold sample; rw [si, zpow_neg]
    change r.2 u + s.2 u * ↑((sample z π u i)⁻¹) ≠ 0
    rw [hr.sync agree, hs.sync agree, e]
    exact samples v

end EvaluatesAtRoots

section
variable [Fintype L]

lemma test (n m : L → ℤ) (g : ℂ)
    (sample_ne : ∀ s,
      ↑(∏ i, (sample z π s i) ^ n i) ≠ g * (↑(∏ i, (sample z π s i) ^ m i) : ℂ)) :
    IsUnit ((↑(∏ i, (c.traceRoot i) ^ n i) : A) - g • (↑(∏ i, (c.traceRoot i) ^ m i) : A)) := by
  let N (a : L → ℤ) := ∏ i, c.root z i ^ a i
  have secure (a) : c.EvaluatesAtRoots z Finset.univ ↑(N a) := by
    unfold N
    rw [Units.coe_prod]
    exact Finset.prod_induction _ _ (fun _ _ => EvaluatesAtRoots.mul) EvaluatesAtRoots.one
      (fun i m => EvaluatesAtRoots.root_zpow m (a i))
  let g' := c.simultaneousEvaluation z (algebraMap _ _ g)
  let x := (N n).val - g' * (N m).val
  let f := Units.map (RingHom.fst A ((L → Bool) → ℂ)).toMonoidHom
  have eq (a) : f (N a) = ∏ i, c.traceRoot i ^ a i := by
    unfold N
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ => by rw [map_zpow]; rfl)
  have gp : g'.1 = algebraMap ℂ A g := c.specialize.commutes _
  rw [← eq, ← eq, Algebra.smul_def, ← gp]
  have hs : c.EvaluatesAtRoots z Finset.univ x :=
    (secure n).sub ((EvaluatesAtRoots.base _).mul (secure m))
  change IsUnit x.1

  apply hs.unit
  intro s
  let snd := (Pi.evalRingHom _ s).comp (RingHom.snd A ((L → Bool) → ℂ))
  let sndU := Units.map snd.toMonoidHom
  have eq' (a) : sndU (N a) = ∏ i, sample z π s i ^ a i := by
    unfold N
    rw [map_prod]
    exact Finset.prod_congr rfl (fun i _ => by rw [map_zpow]; rfl)
  have gs : g'.2 s = g := ((traceEvaluation z).comp (rename π)).commutes g
  change ↑(sndU (N n)) - g'.2 s * (↑(sndU (N m)) : ℂ) ≠ 0
  rw [eq', eq', gs]
  exact sub_ne_zero.mpr (sample_ne s)

lemma separate_scalar (n m : L → ℤ) {g : ℂ} (ne : g ≠ 1) :
    IsUnit ((↑(∏ i, (c.traceRoot i) ^ n i) : A) - g • (↑(∏ i, (c.traceRoot i) ^ m i) : A)) := by
  apply c.test (fun _ => 1)
  intro s
  simpa [sample] using Ne.symm ne

lemma separate (n m : L → ℤ) (g : ℂ) (d : K → ℤ)
    (h : ∀ s : L → Bool,
      ∑ i, d (π i) * sign (s i) * n i ≠ ∑ i, d (π i) * sign (s i) * m i) :
    IsUnit ((↑(∏ i, (c.traceRoot i) ^ n i) : A) - g • (↑(∏ i, (c.traceRoot i) ^ m i) : A)) := by
  classical
  by_cases eq : g = 1
  case neg => exact c.separate_scalar n m eq
  subst g
  let u := Units.mk0 (2 : ℂ) (by norm_num)
  let point (k) := u ^ d k
  apply c.test point
  intro s
  have ev (a : L → ℤ) (t : Finset L) : ∏ i ∈ t, sample point π s i ^ a i =
      u ^ (∑ i ∈ t, d (π i) * sign (s i) * a i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t nt ih =>
      rw [Finset.prod_insert nt, Finset.sum_insert nt, zpow_add, zpow_mul, zpow_mul, ih]

  rw [ev, ev, one_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
  have mag : (1 : ℝ) < ‖(u : ℂ)‖ := by change 1 < ‖(2 : ℂ)‖; norm_num
  intro col
  apply_fun (‖·‖) at col
  rw [Complex.norm_zpow, Complex.norm_zpow] at col
  exact h s ((zpow_right_strictMono₀ mag).injective col)

lemma separate_inj (inj : Function.Injective π)
    {n m : L → ℤ} (ne : n ≠ m) (g : ℂ) :
    IsUnit ((↑(∏ i, (c.traceRoot i) ^ n i) : A) - g • (↑(∏ i, (c.traceRoot i) ^ m i) : A)) := by
  classical
  obtain ⟨j, e⟩ : ∃ j, n j ≠ m j := by
    by_contra! r
    exact ne (funext r)
  apply c.separate n m g (fun k => if k = π j then 1 else 0)
  intro s
  simp only [inj.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold sign
  split <;> simpa using e

lemma separate_odd {n m : L → ℤ} (o : Odd ((∑ i, n i) - ∑ i, m i))
    {r : ℤ} (nz : r ≠ 0) (g : ℂ) :
    IsUnit ((↑(∏ i, (c.traceRoot i) ^ (r * n i)) : A) -
      g • (↑(∏ i, (c.traceRoot i) ^ (r * m i)) : A)) := by
  classical
  apply c.separate (fun i => r * n i) (fun i => r * m i) g (fun _ => 1)
  intro s
  have same (a : L → ℤ) (t : Finset L) :
      (∑ i ∈ t, sign (s i) * a i) % 2 = (∑ i ∈ t, a i) % 2 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t nt ih =>
      have si : (sign (s i) * a i) % 2 = a i % 2 := by unfold sign; split <;> omega
      rw [Finset.sum_insert nt, Finset.sum_insert nt]
      omega
  have scale (a : L → ℤ) :
      (∑ i, 1 * sign (s i) * (r * a i)) = r * ∑ i, sign (s i) * a i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [scale, scale]
  intro eq
  have h := mul_left_cancel₀ nz eq
  rw [Int.odd_iff] at o
  have n' := same n Finset.univ
  have m' := same m Finset.univ
  omega

end

lemma separate_pow (c : TraceSpecialization (id : Unit → Unit) A) {p q : ℤ} (ne : p ≠ q) :
    IsUnit ((↑(c.traceRoot () ^ p) : A) - ↑(c.traceRoot () ^ q)) := by
  have h := c.separate_inj Function.injective_id
    (n := fun _ => p) (m := fun _ => q) (fun e => ne (congrFun e ())) 1
  simpa using h

end TraceSpecialization

end

end OAI.CategoryTheory.Graded.ScalarExtension
