module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Core

/-!
# FP arithmetic

Integers, rationals, Gaussian rationals. Natural-number arithmetic
that respects the unary size.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

variable {α K : Type} [Code α] [Code K]

class Sums (K : Type) [Code K] [AddCommMonoid K] : Prop where
  sum : F (fun x : List K => x.sum)

class Products (K : Type) [Code K] [CommMonoid K] : Prop where
  product : F (fun x : List K => x.prod)

section Add
variable [AddCommMonoid K] [Sums K]

@[fun_prop] theorem F.list_sum {s : α → List K} (hs : F s) :
    F (fun x => (s x).sum) := Sums.sum.comp hs

@[fun_prop] theorem F.add {f g : α → K} (hf : F f) (hg : F g) :
    F (fun x => f x + g x) :=
  (hf.cons (hg.cons (.const []))).list_sum.congr (by simp)

@[fun_prop] theorem F.sum_range {n : α → ℕ} {f : α → ℕ → K}
    (hn : F n) (hf : F (fun x : α × ℕ => f x.1 x.2)) :
    F (fun x => ∑ i ∈ Finset.range (n x), f x i) :=
  (hn.tabulate hf).list_sum.congr fun x => by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

end Add

section Mul
variable [CommMonoid K] [Products K]

@[fun_prop] theorem F.list_prod {s : α → List K} (hs : F s) :
    F (fun x => (s x).prod) := Products.product.comp hs

@[fun_prop] theorem F.mul {f g : α → K} (hf : F f) (hg : F g) :
    F (fun x => f x * g x) :=
  (hf.cons (hg.cons (.const []))).list_prod.congr (by simp)

@[fun_prop] theorem F.pow {f : α → K} {n : α → ℕ} (hf : F f) (hn : F n) :
    F (fun x => f x ^ (n x)) :=
  (hn.replicate hf).list_prod.congr (by simp)

@[fun_prop] theorem F.prod_range {n : α → ℕ} {f : α → ℕ → K}
    (hn : F n) (hf : F (fun x : α × ℕ => f x.1 x.2)) :
    F (fun x => ∏ i ∈ Finset.range (n x), f x i) :=
  (hn.tabulate hf).list_prod.congr fun x => by
    rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]

end Mul

@[fun_prop] theorem F.natCast [Semiring K] [Sums K] {f : α → ℕ} (hf : F f) :
    F (fun x => (f x : K)) :=
  (hf.replicate (.const (1 : K))).list_sum.congr (by simp)

section Ring
variable [CommRing K] [Products K]

@[fun_prop] theorem F.neg {f : α → K} (hf : F f) : F (fun x => -f x) :=
  ((const (-1)).mul hf).congr (by simp)

@[fun_prop] theorem F.sub [Sums K] {f g : α → K} (hf : F f) (hg : F g) :
    F (fun x => f x - g x) := (hf.add hg.neg).congr (by simp [sub_eq_add_neg])

end Ring

instance : Sums ℕ := ⟨F.ident.sum_nat⟩
instance : Sums ℚ := ⟨F.sumQ⟩
instance : Products Gauss := ⟨F.prodG⟩

open QuadraticAlgebra

@[fun_prop] theorem F.gauss {f g : α → ℚ} (hf : F f) (hg : F g) :
    F (fun x => (⟨f x, g x⟩ : Gauss)) := out_copy (equivProd _ _) (hf.pair hg)

@[fun_prop] theorem F.re {f : α → Gauss} (hf : F f) : F (fun x => (f x).re) :=
  ((copy (equivProd _ _)).comp hf).fst

@[fun_prop] theorem F.im {f : α → Gauss} (hf : F f) : F (fun x => (f x).im) :=
  ((copy (equivProd _ _)).comp hf).snd

scoped instance : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r => ne_of_gt (lt_of_lt_of_le (by norm_num) (sq_nonneg r))⟩

@[fun_prop] theorem F.ratCast_gauss {f : α → ℚ} (hf : F f) : F (fun x => (f x : Gauss)) :=
  hf.gauss (.const 0)

instance : Products ℚ where
  product := by
    apply F.congr (f := fun s => (s.map (fun r : ℚ => (r : Gauss))).prod.re)
    · fun_prop
    · intro s
      change (s.map (algebraMap ℚ Gauss)).prod.re = _
      rw [← map_list_prod]; rfl

instance : Sums Gauss where
  sum := by
    apply F.congr (f := fun s => ⟨(s.map re).sum, (s.map im).sum⟩)
    · fun_prop
    · intro s
      induction s with
      | nil => rfl
      | cons z s ih =>
        rw [List.sum_cons, ← ih]
        rfl

@[fun_prop] theorem F.inv_rat {f : α → ℚ} (hf : F f) :
    F (fun x => (f x)⁻¹) := invQ.comp hf

@[fun_prop] theorem F.div_rat {f g : α → ℚ} (hf : F f) (hg : F g) :
    F (fun x => f x / g x) :=
  (hf.mul hg.inv_rat).congr (by simp [div_eq_mul_inv])

@[fun_prop] theorem F.star_gauss {f : α → Gauss} (hf : F f) : F (fun x => star (f x)) :=
  (hf.re.add ((const 0).mul hf.im)).gauss hf.im.neg

@[fun_prop] theorem F.smul_gauss {f : α → ℚ} {g : α → Gauss} (hf : F f) (hg : F g) :
    F (fun x => f x • g x) :=
  (hf.mul hg.re).gauss (hf.mul hg.im)

@[fun_prop] theorem F.inv_gauss {f : α → Gauss} (hf : F f) : F (fun x => (f x)⁻¹) := by
  change F (fun x => (QuadraticAlgebra.norm (f x))⁻¹ • star (f x))
  simp only [QuadraticAlgebra.norm_def]
  fun_prop

@[fun_prop] theorem F.div_gauss {f g : α → Gauss} (hf : F f) (hg : F g) :
    F (fun x => f x / g x) :=
  (hf.mul hg.inv_gauss).congr (by simp [div_eq_mul_inv])

@[fun_prop] theorem F.intCast_rat {f : α → ℤ} (hf : F f) : F (fun x => (f x : ℚ)) :=
  castZ.comp hf

@[fun_prop] theorem F.intCast_gauss {f : α → ℤ} (hf : F f) : F (fun x => (f x : Gauss)) :=
  hf.intCast_rat.ratCast_gauss.congr (by simp)

@[fun_prop] theorem F.floor {f : α → ℚ} (hf : F f) : F (fun x => ⌊f x⌋) := floorQ.comp hf

@[fun_prop] theorem F.num {f : α → ℚ} (hf : F f) : F (fun x => (f x).num) := numQ.comp hf

/-- Denominator (binary). -/
def denZ (r : ℚ) : ℤ := r.den

@[fun_prop] theorem F.den {f : α → ℚ} (hf : F f) : F (fun x => denZ (f x)) := denQ.comp hf

instance : Sums ℤ where
  sum := by
    apply F.congr (f := fun s => ⌊(s.map (fun x : ℤ => (x : ℚ))).sum⌋)
    · fun_prop
    · intro; rw [← Int.cast_list_sum, Int.floor_intCast]

instance : Products ℤ where
  product := by
    apply F.congr (f := fun s => ⌊(s.map (fun x : ℤ => (x : ℚ))).prod⌋)
    · fun_prop
    · intro; rw [← Int.cast_list_prod, Int.floor_intCast]

/-- Convert binary back to unary with a cap. -/
def cap (b : ℕ) (z : ℤ) := min b z.toNat

@[fun_prop] theorem F.toCap {b : α → ℕ} {z : α → ℤ} (hb : F b) (hz : F z) :
    F (fun x => cap (b x) (z x)) := capN.comp (hb.pair hz)

/-- To produce a unary output it suffices to compute in binary and give
a unary upper bound. -/
theorem F.of_cast {f b : α → ℕ} (hf : F (fun x => (f x : ℤ))) (hb : F b)
    (h : ∀ x, f x ≤ b x) : F f :=
  (hb.toCap hf).congr (by simp [cap, h])

class Compare (K : Type) [Code K] [LinearOrder K] : Prop where
  le : F (fun x : K × K => x.1 ≤ x.2)

section Order
variable [LinearOrder K] [Compare K]

@[fun_prop] theorem F.le {f g : α → K} (hf : F f) (hg : F g) : F (fun x => f x ≤ g x) :=
  Compare.le.comp (hf.pair hg)

@[fun_prop] theorem F.lt {f g : α → K} (hf : F f) (hg : F g) : F (fun x => f x < g x) :=
  (hg.le hf).not.congr (by simp)

@[fun_prop] theorem F.ge {f g : α → K} (hf : F f) (hg : F g) : F (fun x => f x ≥ g x) := hg.le hf
@[fun_prop] theorem F.gt {f g : α → K} (hf : F f) (hg : F g) : F (fun x => f x > g x) := hg.lt hf

@[fun_prop] theorem F.min' {f g : α → K} (hf : F f) (hg : F g) :
    F (fun x => min (f x) (g x)) := by simpa [min_def] using (hf.le hg).ite hf hg

@[fun_prop] theorem F.max' {f g : α → K} (hf : F f) (hg : F g) :
    F (fun x => max (f x) (g x)) := by simpa [max_def] using (hf.le hg).ite hg hf

@[fun_prop] theorem F.abs' [CommRing K] [Products K] {f : α → K} (hf : F f) :
    F (fun x => |f x|) := hf.max' hf.neg

end Order

instance : Compare ℤ where
  le := by
    apply F.congr (f := fun x => cap 1 (x.1 - x.2) = 0)
    · fun_prop
    · intro; unfold cap; apply propext; omega

instance : Compare ℕ where
  le := by
    apply F.congr (f := fun x => (x.1 : ℤ) ≤ x.2)
    · fun_prop
    · simp

instance : Compare ℚ where
  le := by
    apply F.congr (f := fun x => 0 ≤ ⌊x.2 - x.1⌋)
    · fun_prop
    · simp [Int.floor_nonneg]

@[fun_prop] theorem F.ceil_rat {f : α → ℚ} (hf : F f) : F (fun x => ⌈f x⌉) :=
  hf.neg.floor.neg.congr (by simp [Int.floor_neg])

@[fun_prop] theorem F.round_rat {f : α → ℚ} (hf : F f) : F (fun x => round (f x)) := by
  simp_rw [round_eq]
  fun_prop

@[fun_prop] theorem F.ediv {f g : α → ℤ} (hf : F f) (hg : F g) :
    F (fun x => f x / g x) := by
  apply F.congr (f := fun x => if 0 ≤ g x then ⌊(f x : ℚ) / (g x)⌋
    else -⌊(f x : ℚ) / ((-g x : ℤ) : ℚ)⌋)
  · fun_prop
  · intro x
    have aux (b : ℤ) (hb : 0 ≤ b) : ⌊(f x : ℚ) / b⌋ = f x / b := by
      lift b to ℕ using hb
      rw [Int.cast_natCast, Int.floor_div_natCast, Int.floor_intCast]
    split
    · exact aux _ ‹_›
    · rw [aux _ (by omega), Int.ediv_neg, neg_neg]

@[fun_prop] theorem F.emod {f g : α → ℤ} (hf : F f) (hg : F g) :
    F (fun x => f x % g x) := by
  simp_rw [Int.emod_def]
  fun_prop

@[fun_prop] theorem F.dvd_int {f g : α → ℤ} (hf : F f) (hg : F g) :
    F (fun x => f x ∣ g x) := by
  simp_rw [Int.dvd_iff_emod_eq_zero]; fun_prop

@[fun_prop] theorem F.mul_nat {f g : α → ℕ} (hf : F f) (hg : F g) :
    F (fun x => f x * g x) := mulN.comp (hf.pair hg)

@[fun_prop] theorem F.succ {f : α → ℕ} (hf : F f) : F (fun x => (f x).succ) :=
  hf.add (.const 1)

@[fun_prop] theorem F.sub_nat {f g : α → ℕ} (hf : F f) (hg : F g) :
    F (fun x => f x - g x) := by
  apply F.congr (f := fun x => cap (f x) ((f x : ℤ) - (g x)))
  · fun_prop
  · intro; unfold cap; omega

@[fun_prop] theorem F.div_nat {f g : α → ℕ} (hf : F f) (hg : F g) :
    F (fun x => f x / g x) :=
  of_cast (by simp_rw [Int.natCast_ediv]; fun_prop) hf (fun _ => Nat.div_le_self ..)

@[fun_prop] theorem F.mod_nat {f g : α → ℕ} (hf : F f) (hg : F g) :
    F (fun x => f x % g x) :=
  of_cast (by simp_rw [Int.natCast_emod]; fun_prop) hf (fun _ => Nat.mod_le ..)

@[fun_prop] theorem F.dvd_nat {f g : α → ℕ} (hf : F f) (hg : F g) :
    F (fun x => f x ∣ g x) := by
  simp_rw [Nat.dvd_iff_mod_eq_zero]; fun_prop

@[fun_prop] theorem F.prime {f : α → ℕ} (hf : F f) : F (fun x => (f x).Prime) := by
  apply F.congr (f := fun x => 2 ≤ f x ∧ AllLt (f x) (fun d => Imp (d ∣ f x) (d = 1)))
  · fun_prop
  · simp [Nat.prime_def_lt, AllLt, Imp]

@[fun_prop] theorem F.pow_nat {f : α → ℕ} (hf : F f) (k : ℕ) : F (fun x => f x ^ k) := by
  induction k with
  | zero => simp; fun_prop
  | succ k hk => simp_rw [pow_succ]; exact hk.mul_nat hf

/-- Capped power; varying exponent. -/
def capPow (b x y : ℕ) := min b (x ^ y)

@[fun_prop] theorem F.cap_pow {b f g : α → ℕ} (hb : F b) (hf : F f) (hg : F g) :
    F (fun x => capPow (b x) (f x) (g x)) := by
  apply F.congr (f := fun x => cap (b x) ((f x : ℤ) ^ (g x)))
  · fun_prop
  · intro; rw [← Int.natCast_pow, cap, Int.toNat_natCast]; rfl

/-- Binary length (one at zero). -/
def bits (z : ℤ) := z.natAbs.log2 + 1

@[fun_prop] theorem F.bitsZ {f : α → ℤ} (hf : F f) : F (fun x => bits (f x)) :=
  (sizeZ.comp hf).succ

@[fun_prop] theorem F.log2 {f : α → ℕ} (hf : F f) : F (fun x => (f x).log2) :=
  (sizeZ.comp hf.natCast).congr (by simp)

theorem lt_two_pow_bits (z : ℤ) : |z| < 2 ^ bits z := by
  have : z.natAbs < (2:ℕ) ^ bits z := Nat.lt_log2_self
  simpa using (Int.ofNat_lt.mpr this)

theorem lt_two_pow_bits_num (q : ℚ) : |q| < 2 ^ bits q.num := by
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  calc
    |q| = |(q.num : ℚ)/q.den| := by rw [Rat.num_div_den]
    _ ≤ |(q.num : ℚ)| := by
      rw [abs_div, abs_of_nonneg (by positivity : (0:ℚ) ≤ q.den)]
      exact div_le_self (abs_nonneg _) hd
    _ < _ := by exact_mod_cast lt_two_pow_bits _

/-- Factorial with binary output. -/
def facZ (n : ℕ) := (n.factorial : ℤ)

@[fun_prop] theorem F.fac {f : α → ℕ} (hf : F f) :
    F (fun x => facZ (f x)) := by
  apply F.congr (f := fun x => ∏ i ∈ Finset.range (f x), ((i+1 : ℕ):ℤ))
  · fun_prop
  · intro x; induction f x with
    | zero => simp [facZ]
    | succ n ih => rw [Finset.prod_range_succ, ih]; simp [facZ, Nat.factorial, mul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
