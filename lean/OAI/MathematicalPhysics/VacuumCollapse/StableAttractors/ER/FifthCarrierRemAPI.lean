module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierRem
-- Prove identities by unfolding the unexposed definitions of first and second:
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCarrierRem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import Mathlib.Algebra.MvPolynomial.Eval -- internal
import Mathlib.RingTheory.Ideal.Quotient.Operations

-- internal

/-!
# Polynomial remainder identities

Proof organization:

* Factor `cross` as a sum over last-increment slots of slot × coefficient;
  then in each coefficient, factor its difference from setting perturbations
  to zero as a sum over perturbative slots. The `second` coefficients define
  the remainder.
* In both factorizations use a general lemma: we're factoring a polynomial
  which vanishes when the selected slots do. Work in the universal polynomial
  ring and choose expressions for coefficients (`factor`).
* Identify the first-order part of this expansion testing on dual numbers,
  using Einstein polynomial numerator identity on varied inputs.
* State resulting exact algebraic identities and derive the scaling rule.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open Raw

namespace Rem
open scoped PolyRel.Tactic

variable {σ : Type} {R : Type*}

/-! ## Expression algebra -/

public theorem Expr.eval_sum [AddCommMonoid R] (const : ℚ → R) (mul : R → R → R)
    (x : σ → R) {ι : Type} [Fintype ι] (f : ι → Expr σ) :
    (Expr.sum f).eval const mul x = ∑ i, (f i).eval const mul x := /-impl-/ by
  rw [sum, ← Finset.sum_map_toList]
  induction (Finset.univ : Finset ι).toList with
  | nil => simp only [List.foldr_nil, eval, List.map_nil, List.sum_nil]
  | cons i l ih => rw [List.foldr_cons, eval, ih, List.map_cons, List.sum_cons]

/-- Inspecting the syntactic quadratic structure for any evaluation. -/
public theorem eval_expr [AddCommMonoid R] (const : ℚ → R) (mul : R → R → R)
    (x : Slot → R) (i : IdS) :
    (expr i).eval const mul x =
      ∑ a : Last, mul (x (.last a))
        (∑ b : Pert, mul (x (.pert b)) ((second i a b).eval const mul x)) := /-impl-/ by
  simp only [expr, Expr.eval_sum, Expr.eval]

variable [CommRing R] [Algebra ℚ R]
variable {S : Type*} [CommRing S] [Algebra ℚ S]

-- begin internal

namespace Expr

lemma map_val (p : Expr σ) (φ : R →+* S) (x : σ → R) :
    φ (p.val x) = p.val (φ ∘ x) := by
  unfold val
  induction p with
  | zero => exact φ.map_zero
  | const q => exact (PolyRel.graph φ).rat q
  | atom => rfl
  | add _ _ a b => exact (φ.map_add _ _).trans (congrArg₂ _ a b)
  | mul _ _ a b => exact (φ.map_mul _ _).trans (congrArg₂ _ a b)

open MvPolynomial

lemma reflect (p : MvPolynomial σ ℚ) :
    ∃ e : Expr σ, e.val MvPolynomial.X = p := by
  unfold val
  induction p using MvPolynomial.induction_on with
  | C q => exact ⟨.const q, by rw [eval, algebraMap_eq]⟩
  | add p p' h h' =>
    obtain ⟨e, he⟩ := h
    obtain ⟨e', he'⟩ := h'
    exact ⟨.add e e', by rw [eval, he, he']⟩
  | mul_X p i h =>
    obtain ⟨e, he⟩ := h
    exact ⟨.mul e (.atom i), by rw [eval, he, eval]⟩

end Expr

/-- To factor out selected slots, in the universal polynomial ring put
the target in the ideal of those slots by checking it vanishes when
the slots do. Then specialize a sum presentation. -/
lemma factor {ι : Type} [Fintype ι] (sel : ι → σ) (p : MvPolynomial σ ℚ)
    (x : σ → R) (v : R)
    (hv : ∀ φ : MvPolynomial σ ℚ →+* R, φ ∘ MvPolynomial.X = x → φ p = v)
    (hz : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (φ : MvPolynomial σ ℚ →+* S),
      (∀ i, φ (MvPolynomial.X (sel i)) = 0) → φ p = 0) :
    v = ∑ i, x (sel i) * (factors sel p i).val x := by
  let X : σ → MvPolynomial σ ℚ := MvPolynomial.X
  let I := Ideal.span (Set.range (X ∘ sel))
  have hp : p ∈ I :=
    Ideal.Quotient.eq_zero_iff_mem.mp (hz _ (fun i =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)))
  have he : p = ∑ i, X (sel i) * (factors sel p i).val X := by
    apply Classical.epsilon_spec (p := fun e : ι → Expr σ => p = ∑ i, X (sel i) * (e i).val X)
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
    choose e he using fun i => Expr.reflect (c i)
    exact ⟨e, hc.symm.trans (Finset.sum_congr rfl fun i _ => by rw [← he, mul_comm]; rfl)⟩
  let φ := (MvPolynomial.aeval (R := ℚ) x).toRingHom
  have hφ : φ ∘ X = x := funext fun _ => MvPolynomial.aeval_X _ _
  refine (hv φ hφ).symm.trans ((congrArg φ he).trans ?_)
  rw [map_sum, ← hφ]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, Expr.map_val]; rfl

-- end internal

/-! ## Factorization of cross -/

public theorem map_den (φ : R →+* S) (a : Inp R) :
    φ a.den = Inp.den (φ ∘ a) := /-impl-/ by
  polygraph φ

public theorem map_num (φ : R →+* S) (a : Inp R) (i : IdS) :
    φ (a.num i) = Inp.num (φ ∘ a) i := /-impl-/ by
  polygraph φ

-- begin internal

lemma map_full (φ : R →+* S) (i : IdS) (x : Slot → R) :
    φ (full i x) = full i (φ ∘ x) := by
  dsimp only [full, cross]
  polygraph φ

lemma full_zero (i : IdS) (x : Slot → R) (hx : ∀ a, x (.last a) = 0) :
    full i x = 0 := by
  have h : x ∘ Slot.h = 0 := funext fun _ => hx _
  have q : x ∘ Slot.q = 0 := funext fun _ => hx _
  dsimp only [full, cross]
  rw [h, q, add_zero, sub_self, smul_zero, add_zero, smul_zero, Pi.zero_apply]

lemma map_delta (φ : R →+* S) (e : Expr Slot) (x : Slot → R) :
    φ (delta e x) = delta e (φ ∘ x) := by
  have : φ ∘ base x = base (φ ∘ x) := by
    funext i
    cases i <;> first | rfl | exact map_zero _
  rw [delta, map_sub, Expr.map_val, Expr.map_val, this, delta]

lemma delta_zero (e : Expr Slot) (x : Slot → R) (hx : ∀ a, x (.pert a) = 0) :
    delta e x = 0 := by
  have : base x = x := by
    funext i
    cases i <;> first | rfl | exact (hx _).symm
  rw [delta, this, sub_self]

def last (h : Inp R) (q : Ten R) : Last → R
  | .h i => h i
  | .q i => q i

lemma factor_one (j : Inp R) (d : R) (f h : Inp R) (q : Ten R) (i : IdS) :
    cross j d f h q i =
      ∑ a, last h q a * (first i a).val (slots j d f h q) := by
  have hl : last h q = (fun a => slots j d f h q (.last a)) := by
    funext a
    cases a <;> rfl
  rw [hl]
  apply factor Slot.last (full i MvPolynomial.X)
  · intro φ hφ
    rw [map_full, hφ]
    rfl
  · intro S _ _ φ hz
    rw [map_full]
    exact full_zero i _ hz

lemma factor_two (j : Inp R) (d : R) (f h : Inp R) (q : Ten R)
    (i : IdS) (a : Last) :
    (first i a).val (slots j d f h q) - (first i a).val (slots j d 0 0 0) =
      ∑ b, slots j d f h q (.pert b) * (second i a b).val (slots j d f h q) := by
  apply factor Slot.pert (delta (first i a) MvPolynomial.X)
  · intro φ hφ
    have hb : base (slots j d f h q) = slots j d 0 0 0 := by
      funext s
      rcases s with (_ | _ | (_ | (_ | _))) <;> rfl
    rw [map_delta, hφ, delta, hb]
  · intro S _ _ φ hz
    rw [map_delta]
    exact delta_zero _ _ hz

/-! ## Cancellation and extraction of the linear term -/

/-- Recover the difference when numerator = denominator × value. -/
lemma cross_of {j f h : Inp R} {u v : Ten R}
    (hu : Inp.num (j + f) = Inp.den (j + f) • u)
    (hv : Inp.num (j + f + h) = Inp.den (j + f + h) • v)
    (d : R) (q : Ten R) :
    cross j d f h q = (d^2 * Inp.den (j + f) * Inp.den (j + f + h)) • (v - u + q) := by
  unfold cross
  dsimp only
  rw [hu, hv, smul_comm _ _ v, ← smul_sub, ← smul_sub, smul_smul]
  rw [mul_comm (Inp.den (j + f + h)), ← smul_add, smul_smul, ← mul_assoc]

section
open TrivSqZeroExt
open scoped DualNumber

/-- Start with zero f and use a purely infinitesimal last increment.
In the crossed formula we see the first variation. In the factorization,
each first coefficient is multiplied by an infinitesimal, so is effectively
evaluated at zero increments. -/
lemma first_identity {j : Inp R} {u : Ten R} {r : R}
    (hu : IsInv j.g u) (hr : unpack u 0 0 * r = 1)
    (d : R) (h : Inp R) (q : Ten R) (i : IdS) :
    ∑ a, last h q a * (first i a).val (slots j d 0 0 0) =
      (d * j.den)^2 * (j.linF u r h i + q i) := by
  -- Cache the dual-number instances.
  let : CommRing R[ε] := inferInstance
  let : Algebra ℚ R[ε] := inferInstance
  let p := (fstHom ℚ R R).toRingHom
  let l := inlHom R R
  let j' : Inp R[ε] := l ∘ j
  let h' : Inp R[ε] := inr ∘ h
  let q' : Ten R[ε] := inr ∘ q
  calc
    _ = snd (cross j' (l d) 0 h' q' i) := by
      rw [factor_one, snd_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have last_eq : last h' q' a = inr (last h q a) := by cases a <;> rfl
      have ev : fst ((first i a).val (slots j' (l d) 0 h' q')) =
          (first i a).val (slots j d 0 0 0) := by
        change p _ = _
        rw [Expr.map_val]
        refine congrArg (fun x => (first i a).val x) ?_
        funext s
        rcases s with (_ | _ | (_ | (_ | _))) <;> rfl
      rw [last_eq, DualNumber.snd_mul, fst_inr, zero_mul, zero_add, snd_inr, ev]
    _ = _ := by
      -- These two numerator identities relate cross to variation.
      let k : Inp R[ε] := withVar j h
      let F := k.F (withU u h.g) (withR u r h.g)
      have he : j' + 0 + h' = k := by
        rw [add_zero]
        exact funext fun s => inl_fst_add_inr_snd_eq (k s)
      have ha : Inp.num (j' + 0) = Inp.den (j' + 0) • (l ∘ j.F u r) := by
        funext n
        rw [add_zero]
        dsimp only [j']
        rw [← map_num, ← map_den, Inp.num_eq_F hu hr]
        exact map_mul _ _ _
      have hb : Inp.num (j' + 0 + h') = Inp.den (j' + 0 + h') • F := by
        rw [he]
        exact Inp.num_eq_F (j := k) (hu.withVar h.g) (mul_withR u hr h.g)

      -- Take linear term after cancellation of constants.
      have den : fst ((l d)^2 * j'.den * k.den) = (d * j.den)^2 := by
        rw [mul_pow d, sq j.den, ← mul_assoc]
        polyfst
      have val : (F - l ∘ j.F u r + q') i = inr (j.linF u r h i + q i) := by
        change F i - inl _ + inr (q i) = _
        have v : fst (F i) = j.F u r i := by unfold F; polyfst
        rw [← inl_fst_add_inr_snd_eq (F i), v, add_sub_cancel_left, ← inr_add]
        rfl
      rw [cross_of ha hb, he, add_zero, Pi.smul_apply, smul_eq_mul,
        val, DualNumber.snd_mul, den, fst_inr, mul_zero, add_zero, snd_inr]

end

lemma err_apply (j : Inp R) (d : R) (f h : Inp R) (q : Ten R) (i : IdS) :
    err j d f h q i = ∑ a, last h q a *
      ∑ b, slots j d f h q (.pert b) * (second i a b).val (slots j d f h q) := by
  rw [err, Expr.val, eval_expr]
  exact Finset.sum_congr rfl fun a _ => by cases a <;> rfl

omit [Algebra ℚ R] in
lemma scale_add (s : R) (j k : Inp R) :
    j.scale s + k.scale s = Inp.scale s (j + k) :=
  funext fun _ => (mul_add _ _ _).symm

-- end internal

/-! ## Remainder identities -/

variable {j : Inp R} {d : R} {u : Ten R} {r : R}

/-- Exact identity after crossing denominators. -/
public theorem identity (hd : j.den * d = 1)
    (hu : IsInv j.g u) (hr : unpack u 0 0 * r = 1)
    (f h : Inp R) (q : Ten R) :
    j.linF u r h + q + err j d f h q = cross j d f h q := /-impl-/ by
  funext i
  have he := first_identity hu hr d h q i
  rw [mul_comm d, hd, one_pow, one_mul] at he
  rw [Pi.add_apply, Pi.add_apply, ← he, err_apply,
    ← Finset.sum_add_distrib, factor_one]
  exact Finset.sum_congr rfl fun a _ => by rw [← mul_add, ← factor_two, add_sub_cancel]

/-- The differential with denominator cleared has polynomial
coefficients too; they are the h-slot first coefficients. -/
public theorem first_linF (hu : IsInv j.g u) (hr : unpack u 0 0 * r = 1)
    (d : R) (h : Inp R) (i : IdS) :
    ∑ n, h n * (first i (.h n)).val (slots j d 0 0 0) =
      (d * j.den)^2 * j.linF u r h i := /-impl-/ by
  have he := first_identity hu hr d h 0 i
  rw [Pi.zero_apply, add_zero] at he
  rw [← he]
  refine Fintype.sum_of_injective Last.h (fun _ _ => Last.h.inj) _ _ ?_ (fun _ => rfl)
  rintro (n | n) hn
  · exact (hn ⟨_, rfl⟩).elim
  · exact zero_mul _

end Rem

/-! ## Application to acceleration -/

variable {R : Type*} [Field R] [Algebra ℚ R]

namespace Inp

public theorem num_eq_den_acc {j : Inp R} (hj : j.den ≠ 0) :
    j.num = j.den • j.acc := /-impl-/ by
  rw [acc, smul_smul, mul_inv_cancel₀ hj, one_smul]

public theorem acc_eq_F {j : Inp R} (hj : j.den ≠ 0) {u : Ten R} {r : R}
    (hu : IsInv j.g u) (hr : unpack u 0 0 * r = 1) :
    j.acc = j.F u r := /-impl-/ by
  rw [acc, num_eq_F hu hr, smul_smul, inv_mul_cancel₀ hj, one_smul]

public theorem acc_scale (j : Inp R) (s : R) :
    (j.scale s).acc = s^2 • j.acc := /-impl-/ by
  rw [acc, den_scale, num_scale, acc]
  exact smul_comm _ _ _

public theorem map_acc {S : Type*} [Field S] [Algebra ℚ S]
    (φ : R →+* S) (j : Inp R) :
    φ ∘ j.acc = Inp.acc (φ ∘ j) := /-impl-/ by
  funext i
  simp only [Function.comp_apply, acc, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    Rem.map_den, Rem.map_num]

public theorem acc_star (j : Inp ℂ) :
    Inp.acc (star j) = star j.acc := /-impl-/
  (map_acc (starRingEnd ℂ) j).symm

end Inp

namespace Rem

/-- Use s = κ⁻¹; f, h actual unscaled jets; q already scaled. -/
public theorem scaled_identity {j : Inp R} (hj : j.den ≠ 0) {u : Ten R} {r : R}
    (hu : IsInv j.g u) (hr : unpack u 0 0 * r = 1)
    (s : R) (f h : Inp R) (q : Ten R)
    (ha : Inp.den (j + f) ≠ 0) (hb : Inp.den (j + f + h) ≠ 0) :
    s^2 • j.linF u r h + q + err (j.scale s) j.den⁻¹ (f.scale s) (h.scale s) q =
      (j.den⁻¹ ^ 2 * Inp.den (j + f) * Inp.den (j + f + h)) •
        (s^2 • (Inp.acc (j + f + h) - Inp.acc (j + f)) + q) := /-impl-/ by
  have hd : (j.scale s).den * j.den⁻¹ = 1 := by
    rw [Inp.den_scale, mul_inv_cancel₀ hj]
  rw [← Inp.linF_scale, identity hd (by rw [Inp.scale_g]; exact hu) hr]
  rw [cross_of (Inp.num_eq_den_acc _) (Inp.num_eq_den_acc _)]
  all_goals simp only [scale_add, Inp.den_scale]
  · rw [Inp.acc_scale, Inp.acc_scale, smul_sub]
  · exact ha
  · exact hb

end Rem

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
