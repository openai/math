module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZPrice

/-!
# `zprice`: automation for the price calculus

`zprice [h, ...]`: prove using valuation estimates on subexpressions and
the price arithmetic solver (including reflecting-boundary slots).
Worked examples at end of file.

### Language

Builds on the `price` tactic. In addition:

* `Price p x`, `High p x`, `Low p x`, `ExactPrice p x` where `p : ℝ`;
  membership in `disc`, `delta`; (dis)equalities e.g. `x ≠ 0`.
* Comparisons on `EReal`, especially involving `valZ x` (valuation).
  Bottom, top, coerced real expressions (same arithmetic as `price`),
  numerals and coerced naturals, add, subtract, negate, min/max.
  Product with a real (or numeral or coerced natural) on the *left*.
* `zprice +sign [h, ...]` to interact with order comparisons on K (via
  signs only, not an arithmetic solver on K). Some sign facts are
  usable even without this (e.g. a positive number is nonzero).

Can also use propositional combinations, but no quantifiers (and
nothing new under `Ev`). Hints are proof terms; no hypothesis search.
As with `price`, use actual types (`ℝ ℤ ℕ EReal K` etc.), standard
instances, ordinary notation, no metavariables; avoid large closed
arithmetic and expensive definitional equality.

### Rules

Propagates ultrametric price estimates (including detection of
cancellation, i.e. if a sum is smaller in magnitude than either
summand then the summands have equal valuation). E.g., a Price on `a`
and `b` can imply one on `a+b`, or a Price on `a+b` together with one
on `a` can imply one on `b`.

Knows about operations including the following (with usual instances):
* K/KC arithmetic, numerals, decimals, nat/int casts, nat/int powers.
  `mon`, `K.real`, `K.pi`, `KC.ofK`, `KC.I`.
* K absolute value, sqrt valuations, boundedness of sin and cos.
  KC re, im, mk, conj, star, normSq, abs, phase, wave.
* Generic additive group arithmetic including subtraction; (dis)equality
  via valuation of difference.
* Multiplication, identity, powers, scalar multiplication with appropriate
  instances like `PriceMul`. Exact valuations for field scalar multiplication
  (as in `valZ_smul`).
* Products: pairing, projections.
* Components via function application (when the array term is also
  present or it looks like a rule might trigger on it).
* Dot product, matrix multiplication, mulVec, vecMul, transpose,
  Matrix.of, vecCons; Cart.coord and its inverse.

### Limitations / advice

* Heuristic, syntax driven. Automatic unfolding at the head (of
  propositions, valuations' arguments, etc.) for abbreviations or
  definitions tagged `price_def`; as usual, expose them. Unfold let
  variables beforehand as needed.
* Aim for consistent syntax even in arguments. Tries instances-level
  definitional equality to compare atoms, but (to systematically avoid
  some expensive cases) uses a syntactic filter; different spellings
  including different projection expressions could be treated as unrelated.
* Rules are on subexpressions: no algebraic manipulations on K objects
  in general, no congruence closure. E.g. if both `x-y` and `y-x` occur
  the tactic can try symmetry, but it doesn't know about symmetry of
  `x+y` and `y+x` or cancellation in `x + (z - x)`.
* Therefore strategically give hints of well-chosen algebraic identities.
  E.g., `sub_add_sub_cancel x y z` for triangle inequalities.
* Use in conjunction with lemmas of e.g. this file (see
  `price_iff_valZ`, `valZ_le_valZ`, `sum_le_valZ`, etc.).
* For quantifiers (e.g. Price of an array), generally use lemmas,
  `intro`, etc. to turn it into pointwise problems.
* Typical uses are reasonably fast like `price` itself. More complex
  ones can get very expensive; e.g., products of sums might lead
  to exponential branching. Keep calls small, avoid extraneous hints,
  reduce the problem manually as needed.

### Extending

On encountering `valZ (Foo ...)` (or price-like predicate on such),
can have an automatic hint generated from a theorem:

```
@[zprice_rule Foo]
theorem ... : valZ (Foo x y) = ... := ...
```

* Matches against the occurrence in your theorem, so e.g. in this
  example `Foo` with *two* arguments. Other patterns can work (matching
  uses Lean unification). Include a `valZ` of the intended pattern and
  make it unambiguous.
* All parameters of the theorem must be inferable (there's also
  typeclass inference). Any hypotheses intended for the solver should be
  *explicit* and come last.
* As with `price_rule`, activation isn't guaranteed (e.g. one attempt
  per valuation per theorem). Prefer explicit hints when practical.
  Only use safe, non-looping, cheap rules.
  Use local or scoped attributes when appropriate; for non-local
  attributes make sure the theorem is public.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

open Ultra
open scoped ComplexConjugate

public section
open scoped Ultra.Auction

open ZPrice

/-- Valuation arithmetic. -/
scoped elab &"zprice" a:args : tactic => evalWith priceOptions a

variable {A B : Type}
variable {ι : Type}

section Group
variable [Prices A] [AddCommGroup A] [PriceGroup A]

@[zprice_rule OfNat.ofNat]
theorem valZ_zero : valZ (0:A) = ⊤ := valZ_top_iff.mpr rfl

@[zprice_rule Neg.neg]
theorem valZ_neg (x : A) : valZ (-x) = valZ x :=
  valZ_eq_valZ.mpr fun _ => price_neg_iff

@[zprice_rule HAdd.hAdd split 0]
theorem le_valZ_add (x y : A) : min (valZ x) (valZ y) ≤ valZ (x+y) :=
  min_le_valZ.mpr fun _ => Price.add

@[zprice_rule HAdd.hAdd split 2]
theorem ZPrice.addRev (x y : A) :
    min (valZ (x+y)) (valZ y) ≤ valZ x ∧ min (valZ (x+y)) (valZ x) ≤ valZ y :=
  ⟨min_le_valZ.mpr fun _ h g => by simpa only [add_sub_cancel_right] using h.sub g,
   min_le_valZ.mpr fun _ h g => by simpa only [add_sub_cancel_left] using h.sub g⟩

@[zprice_rule HSub.hSub split 0]
theorem le_valZ_sub (x y : A) : min (valZ x) (valZ y) ≤ valZ (x-y) :=
  min_le_valZ.mpr fun _ => Price.sub

@[zprice_rule HSub.hSub split 2]
theorem ZPrice.subRev (x y : A) :
    min (valZ (x-y)) (valZ y) ≤ valZ x ∧ min (valZ (x-y)) (valZ x) ≤ valZ y :=
  ⟨min_le_valZ.mpr fun _ h g => by simpa only [sub_add_cancel] using h.add g,
   min_le_valZ.mpr fun _ h g => by simpa only [sub_sub_cancel] using g.sub h⟩

end Group

section Mul
variable [Prices A] [Prices B]

@[zprice_rule HSMul.hSMul group smul 1]
theorem le_valZ_smul [SMul A B] [PriceSMul A B] (c : A) (x : B) :
    valZ c + valZ x ≤ valZ (c • x) :=
  sum_le_valZ.mpr fun _ _ => Price.smul

@[zprice_rule HMul.hMul group mul 1]
theorem le_valZ_mul [Mul A] [PriceMul A] (x y : A) :
    valZ x + valZ y ≤ valZ (x*y) :=
  sum_le_valZ.mpr fun _ _ => Price.mul

@[zprice_rule OfNat.ofNat group num 1]
theorem valZ_one [Ring A] [Nontrivial A] [PriceOne A] [PriceGroup A] [PriceMul A] :
    valZ (1:A) = 0 := exactPrice_iff_valZ.mp (ExactPrice.one (A:=A))

@[zprice_rule OfNat.ofNat group num 2]
theorem le_valZ_one [One A] [PriceOne A] : 0 ≤ valZ (1:A) :=
  price_iff_valZ.mp (Price.one (A:=A))

variable [Field A] [PriceGroup A] [PriceInv A] [PriceFinite A]

@[zprice_rule HSMul.hSMul group smul 0]
theorem valZ_smul [AddCommGroup B] [Module A B] [PriceSMul A B] [PriceGroup B] [PriceFinite B]
    (c : A) (x : B) : valZ (c • x) = valZ c + valZ x := by
  by_cases h : c = 0
  · rw [h, zero_smul, valZ_zero, valZ_zero, EReal.top_add_of_ne_bot (bot_lt_valZ x).ne']
  by_cases g : x = 0
  · rw [g, smul_zero, valZ_zero, EReal.add_top_of_ne_bot (bot_lt_valZ c).ne']
  obtain ⟨p,hp⟩ := exists_exact h
  obtain ⟨q,hq⟩ := exists_exact g
  rw [exactPrice_iff_valZ.mp hp, exactPrice_iff_valZ.mp hq]
  exact exactPrice_iff_valZ.mp (hp.smul hq)

variable [PriceMul A]

@[zprice_rule HMul.hMul group mul 0]
theorem valZ_mul (x y : A) : valZ (x*y) = valZ x + valZ y :=
  valZ_smul x y

variable [PriceOne A]

theorem valZ_inv {x : A} (h : x ≠ 0) : valZ x⁻¹ = -valZ x := by
  obtain ⟨p,hp⟩ := exists_exact h
  rw [exactPrice_iff_valZ.mp hp]
  exact exactPrice_iff_valZ.mp hp.inv

@[zprice_rule Inv.inv]
theorem ZPrice.invFacts (x : A) :
    (H (valZ x) → valZ x⁻¹ = -valZ x) ∧ (H (valZ x⁻¹) → H (valZ x)) := by
  simp only [H, lt_top_iff_ne_top, ne_eq, valZ_top_iff, inv_eq_zero]
  exact ⟨valZ_inv,id⟩

-- General quotient as alias. Bypasses field-Finite requirement to reduce
-- to the multiplication/inversion case in other types as well.

end Mul

@[zprice_rule HDiv.hDiv]
theorem ZPrice.divFacts [Prices A] [DivInvMonoid A] (x y : A) :
    valZ (x/y) = valZ (x * y⁻¹) :=
  by rw [div_eq_mul_inv]

section Pow
variable [Prices A]

@[zprice_rule HPow.hPow group pow 1]
theorem le_valZ_pow [Monoid A] [PriceMul A] [PriceOne A] (x : A) (n : ℕ) :
    n * valZ x ≤ valZ (x^n) := by
  rw [← EReal.nsmul_eq_mul]
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact le_valZ_one
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact (add_le_add_left ih _).trans (le_valZ_mul _ _)

@[zprice_rule HPow.hPow group pow 0]
theorem valZ_pow [Field A] [PriceMul A] [PriceGroup A] [PriceOne A] [PriceInv A] [PriceFinite A]
    (x : A) (n : ℕ) : valZ (x^n) = n * valZ x := by
  rw [← EReal.nsmul_eq_mul]
  induction n with
  | zero => rw [zero_smul, pow_zero, valZ_one]
  | succ n ih => rw [succ_nsmul, pow_succ, valZ_mul, ih]

-- Express zpow via either variable natPow or inverse thereof.

@[zprice_rule HPow.hPow]
theorem ZPrice.zpowFacts [DivisionMonoid A] (x : A) (n : ℤ) :
    (0 ≤ n ∧ valZ (x^n) = valZ (x^n.toNat)) ∨
    (n < 0 ∧ valZ (x^n) = valZ ((x^(-n).toNat)⁻¹)) := by
  rcases le_or_gt 0 n with h|h
  · exact .inl ⟨h,by rw [← zpow_natCast, Int.toNat_of_nonneg h]⟩
  · exact .inr ⟨h,by rw [← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr h.le),
                       zpow_neg, inv_inv]⟩

end Pow

section Prod
variable [Prices A] [Prices B]

@[zprice_rule Prod.fst]
theorem le_valZ_fst (x : A×B) : valZ x ≤ valZ x.1 :=
  valZ_le_valZ.mpr fun _ h => h.1

@[zprice_rule Prod.snd]
theorem le_valZ_snd (x : A×B) : valZ x ≤ valZ x.2 :=
  valZ_le_valZ.mpr fun _ h => h.2

@[zprice_rule Prod.mk]
theorem valZ_pair (x : A) (y : B) : valZ (x,y) = min (valZ x) (valZ y) :=
  le_antisymm (le_min (le_valZ_fst (x,y)) (le_valZ_snd (x,y)))
    (min_le_valZ.mpr fun _ h g => ⟨h,g⟩)

@[zprice_rule Prod.fst split 3]
theorem le_valZ_components (x : A×B) :
    min (valZ x.1) (valZ x.2) ≤ valZ x :=
  min_le_valZ.mpr fun _ h g => ⟨h,g⟩

end Prod

section Mat
variable {m n : Type} [Prices A]

@[zprice_rule Matrix.vecEmpty]
theorem valZ_vecEmpty : valZ (Matrix.vecEmpty (α := A)) = ⊤ :=
  top_le_iff.mp (le_valZ.mpr fun _ _ i => Fin.elim0 i)

@[zprice_rule Matrix.vecCons]
theorem valZ_vecCons {k : ℕ} (x : A) (xs : Fin k → A) :
    valZ (Matrix.vecCons x xs) = min (valZ x) (valZ xs) := by
  refine le_antisymm (le_min (valZ_le_valZ.mpr fun _ h => ?_)
    (valZ_le_valZ.mpr fun _ h i => ?_)) (min_le_valZ.mpr fun _ h g i => ?_)
  · simpa using h 0
  · simpa using h i.succ
  · cases i using Fin.cases with
    | zero => simpa using h
    | succ i => simpa using g i

@[zprice_rule Matrix.transpose]
theorem valZ_transpose (x : Matrix m n A) : valZ x.transpose = valZ x :=
  valZ_eq_valZ.mpr fun _ => ⟨fun h i j => h j i, fun h i j => h j i⟩

-- Unwrap Matrix.of and entry extraction. The former matters e.g. to
-- pass prices from hints; extraction already via projection.

@[zprice_rule DFunLike.coe]
theorem valZ_matrixOf (x : m → n → A) : valZ (Matrix.of x) = valZ x :=
  valZ_eq_valZ.mpr fun _ => Iff.rfl

variable [Ring A] [PriceGroup A] [PriceMul A] [Fintype ι]

@[zprice_rule dotProduct]
theorem le_valZ_dotProduct (x y : ι → A) : valZ x + valZ y ≤ valZ (x ⬝ᵥ y) :=
  sum_le_valZ.mpr fun _ _ h g => Price.sum fun i _ => (h i).mul (g i)

@[zprice_rule Matrix.mulVec]
theorem le_valZ_mulVec (x : Matrix m ι A) (y : ι → A) :
    valZ x + valZ y ≤ valZ (x.mulVec y) :=
  sum_le_valZ.mpr fun _ _ h g => Price.mulVec h g

@[zprice_rule Matrix.vecMul]
theorem le_valZ_vecMul (x : ι → A) (y : Matrix ι m A) :
    valZ x + valZ y ≤ valZ (Matrix.vecMul x y) :=
  sum_le_valZ.mpr fun _ _ h g j => Price.sum fun i _ => (h i).mul (g i j)

@[zprice_rule HMul.hMul group mul 2]
theorem le_valZ_matMul (x : Matrix m ι A) (y : Matrix ι n A) :
    valZ x + valZ y ≤ valZ (x * y) :=
  sum_le_valZ.mpr fun _ _ h g => Price.matMul h g

end Mat

section Cart
variable [Zoom] [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

@[zprice_rule DFunLike.coe]
theorem valZ_coord (x : A) : valZ (Cart.coord x) = valZ x :=
  valZ_eq_valZ.mpr fun _ => Cart.price_coord

@[zprice_rule DFunLike.coe]
theorem valZ_coord_symm (x : Cart.Index A → K) :
    valZ (Cart.coord.symm x : A) = valZ x := by
  rw [← valZ_coord, LinearEquiv.apply_symm_apply]

end Cart

section Scalar
variable [Zoom]

@[zprice_rule mon]
theorem valZ_mon (p : ℝ) : valZ (mon p) = p :=
  exactPrice_iff_valZ.mp (.mon p)

@[zprice_rule K.pi]
theorem valZ_pi : valZ K.pi = 0 :=
  exactPrice_iff_valZ.mp ExactPrice.pi_const

@[zprice_rule _root_.abs]
theorem valZ_abs (x : K) : valZ |x| = valZ x :=
  valZ_eq_valZ.mpr fun _ => price_abs_iff

@[zprice_rule Max.max]
theorem valZ_max_cases (x y : K) :
    min (valZ x) (valZ y) ≤ valZ (max x y) ∧
    (Up x → Up (max x y) ∧ valZ (max x y) ≤ valZ x) ∧
    (Up y → Up (max x y) ∧ valZ (max x y) ≤ valZ y) :=
  ⟨min_le_iff.mpr (by rcases le_total x y with h|h
                      · right; rw [max_eq_right h]
                      · left; rw [max_eq_left h]),
   fun h => ⟨le_max_of_le_left h,valZ_le_valZ.mpr fun _ g => g.of_le h (le_max_left ..)⟩,
   fun h => ⟨le_max_of_le_right h,valZ_le_valZ.mpr fun _ g => g.of_le h (le_max_right ..)⟩⟩

@[zprice_rule Min.min]
theorem le_valZ_min (x y : K) :
    min (valZ x) (valZ y) ≤ valZ (min x y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]; exact min_le_left ..
  · rw [min_eq_right h]; exact min_le_right ..

@[zprice_rule K.sqrt]
theorem ZPrice.sqrtFacts (x : K) :
    Up (K.sqrt x) ∧ valZ x ≤ valZ (K.sqrt x) + valZ (K.sqrt x) ∧
    (Up x → valZ (K.sqrt x) + valZ (K.sqrt x) = valZ x) := by
  rw [← valZ_mul, ← pow_two, K.sq_sqrt']
  refine ⟨K.sqrt_nonneg _, ?_, fun h => congrArg _ (max_eq_left h)⟩
  rcases le_total x 0 with h|h
  · rw [max_eq_right h, valZ_zero]; exact le_top
  · rw [max_eq_left h]

@[zprice_rule K.sin]
theorem le_valZ_sin (x : K) : 0 ≤ valZ x.sin := price_iff_valZ.mp (.sin x)

@[zprice_rule K.cos]
theorem le_valZ_cos (x : K) : 0 ≤ valZ x.cos := price_iff_valZ.mp (.cos x)

@[zprice_rule KC.ofK]
theorem valZ_ofK (x : K) : valZ (KC.ofK x) = valZ x :=
  valZ_eq_valZ.mpr fun _ => price_ofK_iff

@[zprice_rule KC.re]
theorem le_valZ_re (z : KC) : valZ z ≤ valZ z.re :=
  valZ_le_valZ.mpr fun _ => Price.re

@[zprice_rule KC.im]
theorem le_valZ_im (z : KC) : valZ z ≤ valZ z.im :=
  valZ_le_valZ.mpr fun _ => Price.im

@[zprice_rule KC.mk]
theorem valZ_mk (x y : K) : valZ (KC.mk x y) = min (valZ x) (valZ y) := by
  refine le_antisymm ?_ (min_le_valZ.mpr fun _ => Price.mk)
  simpa using le_min (le_valZ_re (KC.mk x y)) (le_valZ_im (KC.mk x y))

@[zprice_rule KC.re split 3]
theorem le_valZ_parts (z : KC) :
    min (valZ z.re) (valZ z.im) ≤ valZ z := by
  simpa using (valZ_mk z.re z.im).ge

@[zprice_rule KC.abs]
theorem valZ_absKC (z : KC) : valZ z.abs = valZ z :=
  valZ_eq_valZ.mpr fun _ => price_norm_iff

@[zprice_rule DFunLike.coe]
theorem valZ_conj (z : KC) : valZ (conj z) = valZ z :=
  valZ_eq_valZ.mpr fun _ => price_conj_iff

@[zprice_rule Star.star]
theorem valZ_star (z : KC) : valZ (star z) = valZ z :=
  valZ_conj z

@[zprice_rule KC.normSq]
theorem valZ_normSq (z : KC) : valZ z.normSq = valZ z + valZ z := by
  rw [← KC.sq_abs, pow_two, valZ_mul, valZ_absKC]

@[zprice_rule KC.I]
theorem valZ_I : valZ KC.I = 0 :=
  exactPrice_iff_valZ.mp ExactPrice.I

@[zprice_rule KC.phase]
theorem valZ_phase (x : K) : valZ (KC.phase x) = 0 :=
  exactPrice_iff_valZ.mp (.phase x)

@[zprice_rule KC.wave]
theorem valZ_wave (x : K) : valZ (KC.wave x) = 0 :=
  exactPrice_iff_valZ.mp (.wave x)

@[zprice_rule DFunLike.coe]
theorem le_valZ_complex (z : ℂ) : 0 ≤ valZ (KC.complex z) :=
  price_iff_valZ.mp (.complex z)

@[zprice_rule HSMul.hSMul]
theorem valZ_real_smul (x : ℝ) (y : K) :
    valZ (x • y) = valZ (K.real x) + valZ y := by rw [K.real_smul, valZ_mul]

namespace ZPrice

/-- Joint price/real/sign rule for including the reals. -/
@[expose, price_def]
def stamp (x : K) (r : ℝ) : Prop :=
  0 ≤ valZ x ∧ (H (valZ x) → valZ x = 0 ∧ r ≠ 0) ∧
  (r = 0 ∨ valZ x = 0) ∧
  (Up x → 0 ≤ r) ∧ (Dn x → r ≤ 0) ∧
  (0 ≤ r → Up x) ∧ (r ≤ 0 → Dn x)

@[zprice_rule DFunLike.coe split 4]
theorem stampOf (r : ℝ) : stamp (K.real r) r := by
  have p : 0 ≤ K.real r ↔ 0 ≤ r := by rw [← map_zero K.real, K.real_strictMono.le_iff_le]
  have q : K.real r ≤ 0 ↔ r ≤ 0 := by rw [← map_zero K.real, K.real_strictMono.le_iff_le]
  have f (h : r ≠ 0) : valZ (K.real r) = 0 := exactPrice_iff_valZ.mp (.real h)
  refine ⟨price_iff_valZ.mp (.real r), fun h => ?_, or_iff_not_imp_left.mpr f,
    p.mp,q.mp,p.mpr,q.mpr⟩
  have g : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, valZ_zero, H, lt_self_iff_false] at h
  exact ⟨f g,g⟩

@[zprice_rule Nat.cast group num 0 split 4]
theorem stampNat (n : ℕ) : stamp n n := map_natCast K.real n ▸ stampOf n

@[zprice_rule Int.cast group num 0 split 4]
theorem stampInt (n : ℤ) : stamp n n := map_intCast K.real n ▸ stampOf n

@[zprice_rule OfScientific.ofScientific split 4]
theorem stampScientific (n : ℕ) (b : Bool) (d : ℕ) :
    stamp (OfScientific.ofScientific n b d) (OfScientific.ofScientific n b d) := by
  have h : K.real (OfScientific.ofScientific n b d) = OfScientific.ofScientific n b d := by
    erw [NNRatCast.toOfScientific_def, map_nnratCast]
    rfl
  exact h ▸ stampOf _

@[zprice_rule OfNat.ofNat group num 0]
theorem numeral (n : ℕ) [n.AtLeastTwo] :
    valZ (ofNat(n) : K) = 0 ∧ Up ofNat(n) := by
  refine ⟨?_, Nat.ofNat_pos.le⟩
  rw [← map_ofNat K.real]
  exact exactPrice_iff_valZ.mp (.real Nat.ofNat_pos.ne')

@[zprice_rule Nat.cast group num 0]
theorem toNat (n : ℕ) : valZ (n : KC) = valZ (n : K) :=
  KC.ofK_natCast n ▸ valZ_ofK n

@[zprice_rule Int.cast group num 0]
theorem toInt (n : ℤ) : valZ (n : KC) = valZ (n : K) :=
  KC.ofK_intCast n ▸ valZ_ofK n

@[zprice_rule OfNat.ofNat group num 0]
theorem numeralKC (n : ℕ) [n.AtLeastTwo] : valZ (ofNat(n) : KC) = 0 := by
  rw [← KC.ofK_ofNat, valZ_ofK]
  exact (numeral n).1

@[zprice_rule OfScientific.ofScientific]
theorem scientificKC (n : ℕ) (b : Bool) (d : ℕ) :
    valZ (OfScientific.ofScientific n b d : KC) = valZ (OfScientific.ofScientific n b d : K) := by
  rw [← valZ_ofK]
  congr 1
  symm
  change algebraMap K KC _ = _
  erw [NNRatCast.toOfScientific_def, map_nnratCast]
  rfl

end ZPrice
end Scalar

section
variable [Prices A] [Ring A] [PriceGroup A] [PriceOne A]

@[zprice_rule Nat.cast group num 1]
theorem le_valZ_natCast (n : ℕ) : 0 ≤ valZ (n : A) :=
  price_iff_valZ.mp (.natCast n)

@[zprice_rule Int.cast group num 1]
theorem le_valZ_intCast (n : ℤ) : 0 ≤ valZ (n : A) :=
  price_iff_valZ.mp (.intCast n)

@[zprice_rule OfNat.ofNat group num 3]
theorem le_valZ_ofNat (n : ℕ) [n.AtLeastTwo] : 0 ≤ valZ (ofNat(n) : A) :=
  price_iff_valZ.mp (.ofNat n)

end

/-! ## Signs on K -/

namespace ZPrice
variable [Zoom]

@[zprice_rule mon sign]
theorem monUp (p : ℝ) : Up (mon p) := (mon_pos _).le

@[zprice_rule _root_.abs sign]
theorem absUp (x : K) : Up |x| := abs_nonneg _

@[zprice_rule KC.abs sign]
theorem kcAbsUp (x : KC) : Up x.abs := x.abs_nonneg

@[zprice_rule KC.normSq sign]
theorem normSqUp (x : KC) : Up x.normSq := x.normSq_nonneg

@[zprice_rule K.pi sign]
theorem piUp : Up K.pi := K.pi_pos.le

@[zprice_rule OfNat.ofNat sign]
theorem zeroBoth : Up 0 ∧ Dn 0 := ⟨le_refl _, le_refl _⟩

@[zprice_rule OfNat.ofNat sign]
theorem oneUp : Up 1 := zero_le_one

@[zprice_rule Neg.neg sign]
theorem signNeg (x : K) :
    (Up (-x) → Dn x) ∧ (Dn (-x) → Up x) ∧ (Up x → Dn (-x)) ∧ (Dn x → Up (-x)) :=
  ⟨neg_nonneg.mp, neg_nonpos.mp, neg_nonpos.mpr, neg_nonneg.mpr⟩

-- All signed partial sums with no cancellation

@[expose, price_def] def stripe (x y z : K) :=
  (Up x → Up y → Up z ∧ valZ z ≤ valZ x ∧ valZ z ≤ valZ y) ∧
  (Dn x → Dn y → Dn z ∧ valZ z ≤ valZ x ∧ valZ z ≤ valZ y) ∧
  (Up z → (Dn x → Up y ∧ valZ y ≤ valZ z ∧ valZ y ≤ valZ x) ∧
          (Dn y → Up x ∧ valZ x ≤ valZ z ∧ valZ x ≤ valZ y)) ∧
  (Dn z → (Up x → Dn y ∧ valZ y ≤ valZ z ∧ valZ y ≤ valZ x) ∧
          (Up y → Dn x ∧ valZ x ≤ valZ z ∧ valZ x ≤ valZ y))

private theorem positive {x y z : K} (h : x+y=z) (a : Up x) (b : Up y) :
    Up z ∧ valZ z ≤ valZ x ∧ valZ z ≤ valZ y := by
  subst z
  exact ⟨add_nonneg a b,
    valZ_le_valZ.mpr (fun _ g => g.of_le a (le_add_of_nonneg_right b)),
    valZ_le_valZ.mpr (fun _ g => g.of_le b (le_add_of_nonneg_left a))⟩

private theorem negative {x y z : K} (h : x+y=z) (a : Dn x) (b : Dn y) :
    Dn z ∧ valZ z ≤ valZ x ∧ valZ z ≤ valZ y := by
  simpa only [Up, Dn, neg_nonneg, valZ_neg] using
    positive (z := -z) (by rw [← neg_add, h]) (neg_nonneg.mpr a) (neg_nonneg.mpr b)

private theorem stripeOf {x y z : K} (h : x+y=z) : stripe x y z := by
  have l : z + -x = y := by rw [← h, ← sub_eq_add_neg, add_sub_cancel_left]
  have r : z + -y = x := by rw [← h, ← sub_eq_add_neg, add_sub_cancel_right]
  refine ⟨positive h, negative h, fun u => ⟨fun d => ?_,fun d => ?_⟩,
    fun d => ⟨fun u => ?_, fun u => ?_⟩⟩
  · simpa only [valZ_neg] using positive l u (neg_nonneg.mpr d)
  · simpa only [valZ_neg] using positive r u (neg_nonneg.mpr d)
  · simpa only [valZ_neg] using negative l d (neg_nonpos.mpr u)
  · simpa only [valZ_neg] using negative r d (neg_nonpos.mpr u)

@[zprice_rule HAdd.hAdd sign]
theorem stripeAdd (x y : K) : stripe x y (x+y) := stripeOf rfl

@[zprice_rule HSub.hSub sign]
theorem stripeSub (x y : K) : stripe (x-y) y x := stripeOf (sub_add_cancel x y)

@[zprice_rule HMul.hMul sign]
theorem signMul (x y : K) :
    (Up x → Up y → Up (x*y)) ∧ (Dn x → Dn y → Up (x*y)) ∧
    (Up x → Dn y → Dn (x*y)) ∧ (Dn x → Up y → Dn (x*y)) :=
  ⟨mul_nonneg, mul_nonneg_of_nonpos_of_nonpos,
   mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg⟩

@[zprice_rule Inv.inv sign]
theorem signInv (x : K) :
    (Up x → Up x⁻¹) ∧ (Dn x → Dn x⁻¹) :=
  ⟨inv_nonneg.mpr, inv_nonpos.mpr⟩

@[zprice_rule HDiv.hDiv sign]
theorem signDiv (x y : K) :
    (Up x → Up y → Up (x/y)) ∧ (Dn x → Dn y → Up (x/y)) ∧
    (Up x → Dn y → Dn (x/y)) ∧ (Dn x → Up y → Dn (x/y)) :=
  ⟨div_nonneg, div_nonneg_of_nonpos,
   div_nonpos_of_nonneg_of_nonpos, div_nonpos_of_nonpos_of_nonneg⟩

@[zprice_rule HPow.hPow sign]
theorem signPow (x : K) (n : ℕ) : Up x → Up (x^n) := fun h => pow_nonneg h _

@[zprice_rule HPow.hPow sign]
theorem signSq (x : K) : Up (x^2) := sq_nonneg _

end ZPrice

/-! ## Examples -/

section

variable [Zoom] {p q : ℝ} {x y z : K}

example (hx : Price p x) (hy : High q y) (hp : 2 ≤ p) :
    High (q+1) (x*y) := by
  zprice [hx,hy,hp]

example (hx : ExactPrice p x) (hy : High p y) :
    ExactPrice (-p) (3.5 / (x + y)) := by
  zprice [hx,hy]

example (h : High p x) : x ≠ mon p := by
  zprice [h]

example {a : KC} (h : Price p a) (n : ℕ) :
    Price (n*p) ((a.re)^n) := by
  zprice [h]

example (h : x ∈ disc p y) (g : y ∈ disc p z) :
    x ∈ disc p z := by
  zprice [h,g,sub_add_sub_cancel x y z]

example [Fintype ι] {X Y : Matrix ι ι K} (h : Price p X) (g : Price q Y)
    (i j : ι) : Price (p+q) ((X * Y) i j) := by
  zprice [h,g]

example (h : High p x) : |x| < mon p := by
  zprice +sign [h]

example (h : Price (2*p) (x^2 + y^2)) :
    Price p y := by
  zprice +sign [h]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
