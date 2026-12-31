module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Coordinate Taylor calculus

Shared tools for the many uses of Taylor polynomials, homogeneous jets,
and finite-dimensional interpolation.

1. Coefficient and polynomial basics with multiset indices.
2. Degree and homogeneity.
3. Remainder estimates, characterization, diagonal formulas.
4. Leibniz convolution and Taylor algebra.
5. Simplex interpolation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor

set_option autoImplicit false

@[expose] public section

noncomputable section

open Extensions

open _root_.Filter
open scoped Topology _root_.ContDiff

/-! ## 1. Coordinate Taylor polynomials

Vector-valued polynomial algebra with arbitrary finite sets of allowed
multi-indices. Also coefficient calculus for general functions of sufficient
regularity; everything centered at zero.

* `coeff f s`: derivative (coefficient of the normalized monomial `mon s`)
* `poly S a`: polynomial given coefficient data
* `part S f`: polynomial formed from coefficients in `S`
* `IsPolyOn S f`: `f` equals this polynomial
* `pack S f : S → E`, `unpack`: passing between polynomials and finite data

We work with actual functions. Usually write these in lambda form, i.e.
`fun x => f x + g x`.
-/

section Poly

/-! ### Multi-indices and monomials

For coordinate variables indexed by `ι`, use `Multiset ι` for multi-indices.
Write `s.card` for total degree, `s.count i` for exponent at `i`; addition
and subtraction of multi-indices are the multiset operations.
`mon s x` is the monomial normalized by dividing by `fact s`, so the
coefficient in a Taylor expansion is just a derivative (`powMon` for
the unnormalized version).

We especially use multi-indices homogeneous of degree `n` (`layer ι n`)
and through degree `n` (`through ι n`).

-/

section Monomial

variable {ι : Type*} {n : ℕ}

section Sets

variable (ι) [Fintype ι] [DecidableEq ι]

/-- Multi-indices of degree exactly `n`. -/
def layer : ℕ → Finset (Multiset ι)
  | 0 => {0}
  | n + 1 => Finset.univ.biUnion fun i => (layer n).image (i ::ₘ ·)

/-- Multi-indices through total degree `n`, inclusive. -/
def through (n : ℕ) : Finset (Multiset ι) :=
  (Finset.range (n + 1)).biUnion (layer ι)

@[simp] theorem layer_zero : layer ι 0 = {0} := rfl

variable {ι} {s : Multiset ι}

@[simp] theorem mem_layer : s ∈ layer ι n ↔ s.card = n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    simp only [layer, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, ih]
    constructor
    · rintro ⟨i, t, rfl, rfl⟩
      simp
    · induction s using Multiset.induction_on with
      | empty => simp
      | cons i t _ => exact fun h => ⟨i, t, by simpa using h, rfl⟩

@[simp] theorem mem_through : s ∈ through ι n ↔ s.card ≤ n := by
  simp [through]

theorem layer_subset_through : layer ι n ⊆ through ι n :=
  fun _ h => mem_through.mpr (mem_layer.mp h).le

theorem through_mono : Monotone (through ι) :=
  fun _ _ h _ hs => mem_through.mpr ((mem_through.mp hs).trans h)

@[simp] theorem through_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    through ι 0 = {0} := by ext; simp

end Sets

section Power

/-- Unnormalized monomial. -/
def powMon (s : Multiset ι) (x : ι → ℝ) : ℝ := (s.map x).prod

variable (s t : Multiset ι) (i : ι) (x y : ι → ℝ)

@[simp] theorem powMon_empty : powMon 0 x = 1 := by simp [powMon]

@[simp] theorem powMon_cons : powMon (i ::ₘ s) x = x i * powMon s x := by simp [powMon]

@[simp] theorem powMon_singleton : powMon {i} x = x i := by simp [powMon]

theorem powMon_add : powMon (s + t) x = powMon s x * powMon t x := by simp [powMon]

theorem powMon_mul : powMon s (x * y) = powMon s x * powMon s y := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih => rw [powMon_cons, Pi.mul_apply, ih, powMon_cons, powMon_cons, mul_mul_mul_comm]

theorem powMon_const (c : ℝ) : powMon s (fun _ => c) = c ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih => rw [powMon_cons, ih, Multiset.card_cons, pow_succ']

theorem powMon_smul (c : ℝ) : powMon s (c • x) = c ^ s.card * powMon s x :=
  (powMon_mul s (fun _ => c) x).trans (by rw [powMon_const])

variable [Fintype ι]

theorem norm_powMon_le : ‖powMon s x‖ ≤ ‖x‖ ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [powMon_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (norm_le_pi_norm x i) ih (norm_nonneg _) (norm_nonneg _)

theorem contDiff_powMon {m : ℕ∞ω} : ContDiff ℝ m (powMon s) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [funext (powMon_empty (ι := ι))]
    exact contDiff_const
  | cons i s ih =>
    rw [funext (powMon_cons s i)]
    exact (contDiff_apply ℝ ℝ i).mul ih

variable [DecidableEq ι]

theorem sum_count : ∑ i, s.count i = s.card :=
  Multiset.sum_count_eq_card fun i _ => Finset.mem_univ i

theorem powMon_eq_prod : powMon s x = ∏ i, x i ^ s.count i := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [powMon_cons, ih, mul_comm]
    simp only [Multiset.count_cons, pow_add, Finset.prod_mul_distrib]
    simp [pow_ite]

theorem pd_powMon :
    pd i (powMon s) x = s.count i * powMon (s.erase i) x := by
  induction s using Multiset.induction_on with
  | empty => rw [funext powMon_empty, pd_const]; simp
  | cons j s ih =>
    rw [funext (powMon_cons s j),
      pd_fun_mul (differentiable_apply j |>.differentiableAt)
        ((contDiff_powMon s).differentiable one_ne_zero x),
      pd_proj, ih]
    split
    · subst j
      rw [Multiset.erase_cons_head, Multiset.count_cons_self, Nat.cast_add, Nat.cast_one]
      by_cases hi : i ∈ s
      · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
        rw [powMon_cons, Multiset.erase_cons_head]
        ring
      · simp [Multiset.count_eq_zero_of_notMem hi]
    · rename_i h
      rw [Multiset.erase_cons_tail s h, Multiset.count_cons_of_ne (Ne.symm h),
        powMon_cons, zero_mul, zero_add, mul_left_comm]

end Power

variable [Fintype ι] [DecidableEq ι] (s t : Multiset ι) (i : ι) (x y : ι → ℝ)

/-- Multi-factorial. -/
def fact (s : Multiset ι) : ℕ := ∏ i, (s.count i).factorial

@[simp] theorem fact_empty : fact (0 : Multiset ι) = 1 := by simp [fact]

theorem fact_pos : 0 < fact s := Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem fact_real_pos : 0 < (fact s : ℝ) := by exact_mod_cast fact_pos s

theorem fact_real_ne : (fact s : ℝ) ≠ 0 := (fact_real_pos s).ne'

theorem fact_cons : fact (i ::ₘ s) = (s.count i + 1) * fact s := by
  unfold fact
  conv_rhs =>
    rhs
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Multiset.count_cons_self,
    Nat.factorial_succ, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun _ hj =>
    congrArg _ (Multiset.count_cons_of_ne (Finset.mem_erase.mp hj).1 _)

@[simp] theorem fact_singleton : fact {i} = 1 := by simpa using fact_cons 0 i

/-- The normalized monomial; coefficient convention: bare derivative. -/
def mon (s : Multiset ι) (x : ι → ℝ) : ℝ := (fact s : ℝ)⁻¹ * powMon s x

@[simp] theorem mon_empty : mon 0 x = 1 := by simp [mon]

@[simp] theorem mon_singleton : mon {i} x = x i := by simp [mon]

theorem powMon_eq : powMon s x = fact s * mon s x := by
  rw [mon, mul_inv_cancel_left₀ (fact_real_ne s)]

theorem mul_mon : x i * mon s x = (s.count i + 1 : ℝ) * mon (i ::ₘ s) x := by
  unfold mon
  rw [fact_cons, powMon_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv,
    mul_assoc _ (fact s : ℝ)⁻¹ (x i * _), mul_inv_cancel_left₀ (by positivity),
    mul_left_comm]

theorem mon_smul (c : ℝ) : mon s (c • x) = c ^ s.card * mon s x := by
  rw [mon, powMon_smul, mul_left_comm, ← mon]

theorem mon_mul : mon s (x * y) = powMon s x * mon s y := by
  rw [mon, powMon_mul, mul_left_comm, ← mon]

theorem mon_mul_mon :
    mon s x * mon t x =
      (fact s : ℝ)⁻¹ * (fact t : ℝ)⁻¹ * fact (s + t) * mon (s + t) x := by
  rw [mul_assoc _ (fact (s + t) : ℝ), ← powMon_eq, powMon_add, mon, mon, mul_mul_mul_comm]

@[simp] theorem mon_zero : mon s 0 = if s = 0 then 1 else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons => simp [mon]

theorem norm_mon_le : ‖mon s x‖ ≤ ‖x‖ ^ s.card := by
  rw [mon, norm_mul, norm_inv, Real.norm_natCast]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
    (by exact_mod_cast fact_pos s))).trans (norm_powMon_le s x)

theorem contDiff_mon {m : ℕ∞ω} : ContDiff ℝ m (mon s) :=
  contDiff_const.mul (contDiff_powMon s)

theorem differentiable_mon : Differentiable ℝ (mon s) :=
  (contDiff_mon s).differentiable one_ne_zero

theorem pd_mon : pd i (mon s) = if i ∈ s then mon (s.erase i) else 0 := by
  funext x
  change pd i (fun x => _ * powMon s x) x = _
  rw [pd_const_mul, pd_powMon]
  split
  · rename_i h
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
    rw [fact_cons, Multiset.erase_cons_head, Multiset.count_cons_self,
      Nat.cast_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (by positivity)]
    rfl
  · rename_i h
    simp [Multiset.count_eq_zero_of_notMem h]

@[simp] theorem pd_mon_cons : pd i (mon (i ::ₘ s)) = mon s := by simp [pd_mon]

theorem pds_mon (l : List ι) :
    pds l (mon s) = if (l : Multiset ι) ≤ s then mon (s - (l : Multiset ι)) else 0 := by
  induction l using List.reverseRecOn generalizing s with
  | nil => simp
  | append_singleton l i ih =>
    rw [pds_append, pds_cons, pds_nil, pd_mon, ← Multiset.coe_add,
      add_comm (l : Multiset ι)]
    change _ = if i ::ₘ (l : Multiset ι) ≤ s then mon (s - (i ::ₘ l)) else 0
    split
    · rename_i h
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem h
      simp only [Multiset.cons_le_cons_iff, Multiset.sub_cons, Multiset.erase_cons_head, ih]
    · rename_i h
      rw [ite_eq_right (fun h' => h (Multiset.mem_of_le h' (by simp)))]
      exact funext fun _ => pds_zero

end Monomial

/-! ### Polynomials -/

variable {ι E F G α : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f g : (ι → ℝ) → E} {x : ι → ℝ} {s t : Multiset ι}
variable {S T U : Finset (Multiset ι)}

/-- Derivative at zero. -/
def coeff (f : (ι → ℝ) → E) (s : Multiset ι) : E := pds s.toList f 0

/-- Polynomial from coefficients. -/
def poly (S : Finset (Multiset ι)) (a : Multiset ι → E) (x : ι → ℝ) : E :=
  ∑ s ∈ S, mon s x • a s

/-- Extract a polynomial from a function. -/
def part (S : Finset (Multiset ι)) (f : (ι → ℝ) → E) : (ι → ℝ) → E :=
  poly S (coeff f)

/-- Polynomial function with multi-indices in `S`. -/
structure IsPolyOn (S : Finset (Multiset ι)) (f : (ι → ℝ) → E) : Prop where
  part_eq : part S f = f

def pack (S : Finset (Multiset ι)) (f : (ι → ℝ) → E) (s : S) : E :=
  coeff f s

def unpack (a : S → E) (x : ι → ℝ) : E :=
  ∑ s : S, mon s.val x • a s

/-! ### Coefficients -/

omit [Fintype ι] in
@[simp] theorem coeff_empty : coeff f 0 = f 0 := by simp [coeff]

omit [Fintype ι] in
theorem coeff_congr (h : f =ᶠ[𝓝 0] g) : coeff f = coeff g :=
  funext fun _ => (h.pds _).eq_of_nhds

theorem coeff_coe {l : List ι} (hf : ContDiffAt ℝ l.length f 0) :
    coeff f l = pds l f 0 :=
  (pds_perm (Multiset.coe_eq_coe.mp (Multiset.coe_toList _).symm) hf).symm

theorem coeff_pds {l : List ι} (hf : ContDiffAt ℝ (s.card + l.length) f 0) :
    coeff (pds l f) s = coeff f (s + (l : Multiset ι)) := by
  let l' := s.toList ++ l
  have e : (l' : Multiset ι) = s + (l : Multiset ι) := by
    rw [← Multiset.coe_add, Multiset.coe_toList]
  rw [← e, coeff_coe (by simpa [l'] using hf), pds_append]
  rfl

theorem coeff_pd (i : ι) (hf : ContDiffAt ℝ (s.card + 1) f 0) :
    coeff (pd i f) s = coeff f (i ::ₘ s) :=
  (coeff_pds (l := [i]) hf).trans (by rw [add_comm]; rfl)

theorem coeff_add (hf : ContDiffAt ℝ s.card f 0) (hg : ContDiffAt ℝ s.card g 0) :
    coeff (fun x => f x + g x) s = coeff f s + coeff g s :=
  pds_add (by simpa using hf) (by simpa using hg)

theorem coeff_clm (L : E →L[ℝ] F) (hf : ContDiffAt ℝ s.card f 0) :
    coeff (fun x => L (f x)) s = L (coeff f s) :=
  pds_clm_comp L (by simpa using hf)

omit [Fintype ι] in
@[simp] theorem coeff_zero : coeff (fun _ => (0 : E)) s = 0 := pds_zero

theorem coeff_const_smul (c : ℝ) :
    coeff (fun x => c • f x) s = c • coeff f s :=
  pds_const_smul c

theorem coeff_neg : coeff (fun x => -f x) s = -coeff f s := pds_neg

theorem coeff_sub (hf : ContDiffAt ℝ s.card f 0) (hg : ContDiffAt ℝ s.card g 0) :
    coeff (fun x => f x - g x) s = coeff f s - coeff g s := by
  simpa only [sub_eq_add_neg, coeff_neg] using coeff_add hf hg.neg

theorem coeff_smul_const {f : (ι → ℝ) → ℝ} (hf : ContDiffAt ℝ s.card f 0) (v : E) :
    coeff (fun x => f x • v) s = coeff f s • v :=
  coeff_clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v) hf

theorem coeff_sum {u : Finset α} {f : α → (ι → ℝ) → E}
    (hf : ∀ i ∈ u, ContDiffAt ℝ s.card (f i) 0) :
    coeff (fun x => ∑ i ∈ u, f i x) s = ∑ i ∈ u, coeff (f i) s :=
  pds_fun_sum fun i hi => by simpa using hf i hi

theorem coeff_mon :
    coeff (mon s) t = if t = s then 1 else 0 := by
  rw [coeff, pds_mon, Multiset.coe_toList]
  by_cases he : t = s
  · simp [he]
  by_cases h : t ≤ s
  · simp [he, h, tsub_eq_zero_iff_le, show ¬ s ≤ t from fun h' => he (h.antisymm h')]
  · simp [he, h]

theorem coeff_mon_smul (v : E) :
    coeff (fun x => mon s x • v) t = if t = s then v else 0 := by
  simp [coeff_smul_const (contDiff_mon s).contDiffAt, coeff_mon]

theorem coeff_const (v : E) :
    coeff (fun _ => v) s = if s = 0 then v else 0 := by
  simpa using coeff_mon_smul (s := 0) (t := s) v

/-! ### The polynomial constructor and extensionality -/

variable {a b : Multiset ι → E} {k : ℕ∞ω}

theorem poly_congr (h : ∀ s ∈ S, a s = b s) : poly S a = poly S b := by
  funext x
  exact Finset.sum_congr rfl fun s hs => congrArg _ (h s hs)

theorem coeff_poly : coeff (poly S a) s = if s ∈ S then a s else 0 := by
  unfold poly
  rw [coeff_sum]
  · simp [coeff_mon_smul]
  · exact fun t _ => (contDiff_mon t).contDiffAt.smul contDiffAt_const

theorem contDiff_poly : ContDiff ℝ k (poly S a) :=
  .sum fun s _ => (contDiff_mon s).smul contDiff_const

theorem isPolyOn_poly : IsPolyOn S (poly S a) :=
  ⟨poly_congr fun _ hs => coeff_poly.trans (ite_eq_left hs)⟩

theorem isPolyOn_part : IsPolyOn S (part S f) := isPolyOn_poly

theorem coeff_part : coeff (part S f) s = if s ∈ S then coeff f s else 0 :=
  coeff_poly

theorem part_eq_iff :
    part S f = part S g ↔ ∀ s ∈ S, coeff f s = coeff g s := by
  refine ⟨fun h s hs => ?_, poly_congr⟩
  simpa [coeff_part, hs] using congr(coeff $h s)

theorem part_congr (h : f =ᶠ[𝓝 0] g) : part S f = part S g :=
  congrArg (poly S) (coeff_congr h)

namespace IsPolyOn

theorem contDiff (hf : IsPolyOn S f) : ContDiff ℝ k f := by
  rw [← hf.part_eq]; exact contDiff_poly

theorem contDiffAt (hf : IsPolyOn S f) : ContDiffAt ℝ k f x :=
  hf.contDiff.contDiffAt

theorem differentiable (hf : IsPolyOn S f) : Differentiable ℝ f :=
  hf.contDiff.differentiable one_ne_zero

theorem ext (hf : IsPolyOn S f) (hg : IsPolyOn S g)
    (h : ∀ s ∈ S, coeff f s = coeff g s) : f = g := by
  rw [← hf.part_eq, ← hg.part_eq]
  exact poly_congr h

theorem eq_sum (hf : IsPolyOn S f) (x : ι → ℝ) :
    f x = ∑ s ∈ S, mon s x • coeff f s :=
  congrFun hf.part_eq.symm x

protected theorem coeff_zero (hf : IsPolyOn S f) (h : s ∉ S) : coeff f s = 0 := by
  rw [← hf.part_eq, coeff_part, ite_eq_right h]

theorem mono (hf : IsPolyOn S f) (h : S ⊆ T) : IsPolyOn T f :=
  ⟨Eq.trans (by
    funext x
    exact (Finset.sum_subset h fun s _ hs => by rw [hf.coeff_zero hs, smul_zero]).symm)
    hf.part_eq⟩

theorem restrict (hf : IsPolyOn S f) (h : ∀ s ∈ S, s ∉ T → coeff f s = 0) :
    IsPolyOn T f := by
  refine ⟨(isPolyOn_part.mono Finset.subset_union_right).ext
    (hf.mono Finset.subset_union_left) (fun s hs => ?_)⟩
  rw [coeff_part]
  split
  · rfl
  · rename_i ht
    exact (h s ((Finset.mem_union.mp hs).resolve_right ht) ht).symm

end IsPolyOn

/-! ### Linear operations -/

theorem part_zero : part S (fun _ => (0 : E)) = fun _ => 0 := by
  funext; simp [part, poly]

theorem part_add (hf : ∀ s ∈ S, ContDiffAt ℝ s.card f 0)
    (hg : ∀ s ∈ S, ContDiffAt ℝ s.card g 0) :
    part S (fun x => f x + g x) = fun x => part S f x + part S g x := by
  funext x
  rw [part, part, part, poly, poly, poly, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s hs => by rw [coeff_add (hf s hs) (hg s hs), smul_add]

theorem part_const_smul (c : ℝ) :
    part S (fun x => c • f x) = fun x => c • part S f x := by
  funext x
  simp only [part, poly, coeff_const_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem part_clm (L : E →L[ℝ] F) (hf : ∀ s ∈ S, ContDiffAt ℝ s.card f 0) :
    part S (fun x => L (f x)) = fun x => L (part S f x) := by
  funext x
  rw [part, part, poly, poly, map_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [coeff_clm L (hf s hs), map_smul]

theorem part_neg : part S (fun x => -f x) = fun x => -part S f x := by
  simpa using part_const_smul (f := f) (S := S) (-1)

theorem part_sub (hf : ∀ s ∈ S, ContDiffAt ℝ s.card f 0)
    (hg : ∀ s ∈ S, ContDiffAt ℝ s.card g 0) :
    part S (fun x => f x - g x) = fun x => part S f x - part S g x := by
  simp only [sub_eq_add_neg]
  rw [part_add hf, part_neg]
  exact fun s hs => (hg s hs).neg

namespace IsPolyOn

theorem zero : IsPolyOn S (fun _ => (0 : E)) := ⟨part_zero⟩

theorem add (hf : IsPolyOn S f) (hg : IsPolyOn S g) :
    IsPolyOn S (fun x => f x + g x) :=
  ⟨(part_add (fun _ _ => hf.contDiffAt) (fun _ _ => hg.contDiffAt)).trans
    (by rw [hf.part_eq, hg.part_eq])⟩

theorem neg (hf : IsPolyOn S f) : IsPolyOn S (fun x => -f x) :=
  ⟨part_neg.trans (by rw [hf.part_eq])⟩

theorem sub (hf : IsPolyOn S f) (hg : IsPolyOn S g) :
    IsPolyOn S (fun x => f x - g x) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem clm (hf : IsPolyOn S f) (L : E →L[ℝ] F) : IsPolyOn S (fun x => L (f x)) :=
  ⟨(part_clm L (fun _ _ => hf.contDiffAt)).trans (by rw [hf.part_eq])⟩

theorem const_smul (hf : IsPolyOn S f) (c : ℝ) : IsPolyOn S (fun x => c • f x) :=
  ⟨(part_const_smul c).trans (by rw [hf.part_eq])⟩

theorem smul_const {f : (ι → ℝ) → ℝ} (hf : IsPolyOn S f) (v : E) :
    IsPolyOn S (fun x => f x • v) :=
  hf.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight v)

theorem sum {u : Finset α} {f : α → (ι → ℝ) → E} (hf : ∀ i ∈ u, IsPolyOn S (f i)) :
    IsPolyOn S (fun x => ∑ i ∈ u, f i x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).add
      (ih fun i h => hf i (Finset.mem_insert_of_mem h))

protected theorem mon (hs : s ∈ S) : IsPolyOn S (Taylor.mon s) := by
  constructor
  funext
  simp [part, poly, coeff_mon, hs]

protected theorem powMon (hs : s ∈ S) : IsPolyOn S (Taylor.powMon s) := by
  rw [funext (powMon_eq s)]
  exact (IsPolyOn.mon hs).const_smul _

theorem const (v : E) (h : 0 ∈ S) : IsPolyOn S (fun _ => v) := by
  simpa using (IsPolyOn.mon h).smul_const v

theorem proj {i : ι} (h : {i} ∈ S) : IsPolyOn S (fun x => x i) := by
  simpa only [funext (mon_singleton i)] using IsPolyOn.mon h

end IsPolyOn

/-- To prove a property of polynomials, reduce to single monomials and addition. -/
@[elab_as_elim] theorem IsPolyOn.induction
    {motive : (f : (ι → ℝ) → E) → IsPolyOn S f → Prop} (hf : IsPolyOn S f)
    (zero : motive _ .zero)
    (term : ∀ s (hs : s ∈ S) (v : E), motive (fun x => mon s x • v)
      ((IsPolyOn.mon hs).smul_const v))
    (add : ∀ f g (hf : IsPolyOn S f) (hg : IsPolyOn S g), motive f hf → motive g hg →
      motive _ (hf.add hg)) : motive f hf := by
  have aux (U : Finset (Multiset ι)) (hU : U ⊆ S) :
      motive (part U f) (isPolyOn_part.mono hU) := by
    induction U using Finset.induction_on with
    | empty =>
      have e : part ∅ f = fun _ => 0 := by funext; simp [part, poly]
      simpa only [e] using zero
    | insert s U hs ih =>
      have ht := hU (Finset.mem_insert_self ..)
      have e : part (insert s U) f = fun x => mon s x • coeff f s + part U f x :=
        funext fun _ => Finset.sum_insert hs
      simpa only [e] using add _ _ _ _ (term s ht (coeff f s))
        (ih (Finset.subset_insert _ _ |>.trans hU))
  simpa only [hf.part_eq] using aux S (Finset.Subset.refl S)

/-! ### Differentiation and multiplication -/

protected theorem IsPolyOn.pd (hf : IsPolyOn S f) (i : ι)
    (h : ∀ t, i ::ₘ t ∈ S → t ∈ T) : IsPolyOn T (pd i f) := by
  induction hf using IsPolyOn.induction with
  | zero =>
    rw [show pd i (fun _ => (0 : E)) = fun _ => 0 from funext fun _ => pd_const _]
    exact .zero
  | add f g hf hg ihf ihg =>
    rw [show pd i (fun x => f x + g x) = fun x => pd i f x + pd i g x from
      funext fun _ => pd_add (hf.differentiable _) (hg.differentiable _)]
    exact ihf.add ihg
  | term s hs v =>
    rw [show pd i (fun x => mon s x • v) = fun x => pd i (mon s) x • v from
      funext fun _ => pd_smul_const (differentiable_mon _ _) v]
    apply IsPolyOn.smul_const
    rw [pd_mon]
    split
    · rename_i hi
      exact .mon (h _ (by rwa [Multiset.cons_erase hi]))
    · exact .zero

theorem IsPolyOn.bilinear (B : E →L[ℝ] F →L[ℝ] G) {g : (ι → ℝ) → F}
    (hf : IsPolyOn S f) (hg : IsPolyOn T g) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) :
    IsPolyOn U (fun x => B (f x) (g x)) := by
  rw [← hf.part_eq]
  simp only [part, poly, map_sum, sum_apply, map_smul, smul_apply]
  apply IsPolyOn.sum
  intro s hs
  rw [← hg.part_eq]
  simp only [part, poly, map_sum, map_smul, Finset.smul_sum, smul_smul]
  apply IsPolyOn.sum
  intro t ht
  simp only [mon_mul_mon]
  exact ((IsPolyOn.mon (h s hs t ht)).const_smul _).smul_const _

theorem IsPolyOn.smul {f : (ι → ℝ) → ℝ}
    (hf : IsPolyOn S f) (hg : IsPolyOn T g) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) :
    IsPolyOn U (fun x => f x • g x) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg h

theorem IsPolyOn.mul {f g : (ι → ℝ) → ℝ}
    (hf : IsPolyOn S f) (hg : IsPolyOn T g) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) :
    IsPolyOn U (fun x => f x * g x) :=
  hf.smul hg h

section Pi

variable {κ : Type*} [Fintype κ] {H : κ → Type*}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
variable {v : (ι → ℝ) → ∀ i, H i}

theorem coeff_apply (hv : ContDiffAt ℝ s.card v 0) (i : κ) :
    coeff (fun x => v x i) s = coeff v s i :=
  coeff_clm (ContinuousLinearMap.proj i) hv

theorem part_apply (hv : ∀ s ∈ S, ContDiffAt ℝ s.card v 0) (i : κ) :
    part S (fun x => v x i) = fun x => part S v x i := by
  simpa only [ContinuousLinearMap.proj_apply] using part_clm (ContinuousLinearMap.proj i) hv

theorem IsPolyOn.apply (hv : IsPolyOn S v) (i : κ) :
    IsPolyOn S (fun x => v x i) :=
  hv.clm (ContinuousLinearMap.proj i)

theorem IsPolyOn.pi (hv : ∀ i, IsPolyOn S (fun x => v x i)) : IsPolyOn S v := by
  constructor
  funext x i
  exact (congrFun (part_apply (fun _ _ => contDiffAt_pi.mpr fun j => (hv j).contDiffAt) i)
    x).symm.trans (congrFun (hv i).part_eq x)

end Pi

/-! ### Packing -/

theorem isPolyOn_unpack {p : S → E} : IsPolyOn S (unpack p) :=
  .sum fun s _ => (IsPolyOn.mon s.property).smul_const _

@[simp] theorem pack_unpack (p : S → E) : pack S (unpack p) = p := by
  funext s
  unfold pack unpack
  rw [coeff_sum]
  · simp [coeff_mon_smul]
  · exact fun t _ => (contDiff_mon t.val).contDiffAt.smul contDiffAt_const

@[simp] theorem unpack_pack : unpack (pack S f) = part S f :=
  isPolyOn_unpack.ext isPolyOn_part fun s hs =>
    (congrFun (pack_unpack (pack S f)) ⟨s, hs⟩).trans (by rw [coeff_part, ite_eq_left hs]; rfl)

protected theorem IsPolyOn.unpack_pack (hf : IsPolyOn S f) : unpack (pack S f) = f := by
  rw [unpack_pack, hf.part_eq]

theorem coeff_unpack (p : S → E) (s : S) : coeff (unpack p) s = p s :=
  congrFun (pack_unpack p) s

theorem unpack_injective : Function.Injective (unpack : (S → E) → _) :=
  Function.LeftInverse.injective pack_unpack

theorem contDiff_uncurry_unpack :
    ContDiff ℝ k (fun z : (S → E) × (ι → ℝ) => unpack z.1 z.2) :=
  .sum fun s _ => ((contDiff_mon s.val).comp contDiff_snd).smul
    ((contDiff_apply ℝ E s).comp contDiff_fst)

variable (p q : S → E) (x : ι → ℝ)

theorem unpack_add : unpack (p + q) x = unpack p x + unpack q x := by
  simp [unpack, Finset.sum_add_distrib]

theorem unpack_smul (c : ℝ) : unpack (c • p) x = c • unpack p x := by
  rw [unpack, unpack, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Evaluation as a linear map. -/
def unpackL : (S → E) →L[ℝ] E where
  toFun p := unpack p x
  map_add' _ _ := unpack_add ..
  map_smul' _ _ := unpack_smul ..
  cont := by
    change Continuous (fun p => unpack p x)
    unfold unpack
    exact continuous_finsetSum _ fun s _ => continuous_const.smul (continuous_apply s)

theorem unpackL_apply : unpackL x p = unpack p x := rfl

end Poly

/-! ## 2. Degree and homogeneous polynomials

`IsPoly n` and `IsHom n` specialize `IsPolyOn` to bounded degree and
homogeneous degree. Thus dot notation includes common operations
(`.add`, `.sum`, `.clm`, etc).

`cut n f` is the Taylor polynomial through order n; `piece n f`
its homogeneous part of degree n.
-/

section Degree

variable {ι E F G α : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f g : (ι → ℝ) → E} {x : ι → ℝ} {s t : Multiset ι}
variable {S T U : Finset (Multiset ι)}

variable {m n : ℕ}

/-- Polynomial of degree at most `n`. -/
abbrev IsPoly (n : ℕ) := IsPolyOn (E := E) (through ι n)

/-- Homogeneous polynomial of degree `n`. -/
abbrev IsHom (n : ℕ) := IsPolyOn (E := E) (layer ι n)

/-- Taylor polynomial at zero through order `n`. -/
def cut (n : ℕ) := part (E := E) (through ι n)

/-- Degree-`n` homogeneous part at zero. -/
def piece (n : ℕ) := part (E := E) (layer ι n)

theorem IsPoly.mono (hf : IsPoly n f) (h : n ≤ m) : IsPoly m f :=
  IsPolyOn.mono hf (through_mono h)

theorem IsHom.isPoly (hf : IsHom n f) : IsPoly n f :=
  IsPolyOn.mono hf layer_subset_through

theorem isPoly_cut : IsPoly n (cut n f) := isPolyOn_part
theorem isHom_piece : IsHom n (piece n f) := isPolyOn_part

theorem IsPoly.cut_eq (hf : IsPoly n f) : cut n f = f := hf.part_eq
theorem IsHom.piece_eq (hf : IsHom n f) : piece n f = f := hf.part_eq

theorem coeff_cut : coeff (cut n f) s = if s.card ≤ n then coeff f s else 0 := by
  simp [cut, coeff_part]

theorem coeff_piece : coeff (piece n f) s = if s.card = n then coeff f s else 0 := by
  simp [piece, coeff_part]

protected theorem IsPoly.coeff_zero (hf : IsPoly n f) (h : n < s.card) : coeff f s = 0 :=
  IsPolyOn.coeff_zero hf (by simp [h.not_ge])

protected theorem IsHom.coeff_zero (hf : IsHom n f) (h : s.card ≠ n) : coeff f s = 0 :=
  IsPolyOn.coeff_zero hf (by simp [h])

/-! ### Linear operations

Wrappers to keep the `IsPoly` / `IsHom` head (for dot notation chaining).
-/

variable {κ : Type*} [Fintype κ] {H : κ → Type*}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]
variable {v : (ι → ℝ) → ∀ i, H i}

namespace IsPoly

theorem zero : IsPoly n (fun _ : ι → ℝ => (0 : E)) := IsPolyOn.zero

theorem add (hf : IsPoly n f) (hg : IsPoly n g) : IsPoly n (fun x => f x + g x) :=
  IsPolyOn.add hf hg

theorem sub (hf : IsPoly n f) (hg : IsPoly n g) : IsPoly n (fun x => f x - g x) :=
  IsPolyOn.sub hf hg

theorem neg (hf : IsPoly n f) : IsPoly n (fun x => -f x) := IsPolyOn.neg hf

theorem const_smul (hf : IsPoly n f) (c : ℝ) : IsPoly n (fun x => c • f x) :=
  IsPolyOn.const_smul hf c

theorem smul_const {f : (ι → ℝ) → ℝ} (hf : IsPoly n f) (v : E) :
    IsPoly n (fun x => f x • v) :=
  IsPolyOn.smul_const hf v

theorem clm (hf : IsPoly n f) (L : E →L[ℝ] F) : IsPoly n (fun x => L (f x)) :=
  IsPolyOn.clm hf L

theorem sum {u : Finset α} {f : α → (ι → ℝ) → E}
    (hf : ∀ i ∈ u, IsPoly n (f i)) : IsPoly n (fun x => ∑ i ∈ u, f i x) :=
  IsPolyOn.sum hf

theorem pi (hv : ∀ i, IsPoly n (fun x => v x i)) : IsPoly n v := IsPolyOn.pi hv

theorem apply (hv : IsPoly n v) (i : κ) : IsPoly n (fun x => v x i) :=
  IsPolyOn.apply hv i

end IsPoly

namespace IsHom

theorem zero : IsHom n (fun _ : ι → ℝ => (0 : E)) := IsPolyOn.zero

theorem add (hf : IsHom n f) (hg : IsHom n g) : IsHom n (fun x => f x + g x) :=
  IsPolyOn.add hf hg

theorem sub (hf : IsHom n f) (hg : IsHom n g) : IsHom n (fun x => f x - g x) :=
  IsPolyOn.sub hf hg

theorem neg (hf : IsHom n f) : IsHom n (fun x => -f x) := IsPolyOn.neg hf

theorem const_smul (hf : IsHom n f) (c : ℝ) : IsHom n (fun x => c • f x) :=
  IsPolyOn.const_smul hf c

theorem smul_const {f : (ι → ℝ) → ℝ} (hf : IsHom n f) (v : E) :
    IsHom n (fun x => f x • v) :=
  IsPolyOn.smul_const hf v

theorem clm (hf : IsHom n f) (L : E →L[ℝ] F) : IsHom n (fun x => L (f x)) :=
  IsPolyOn.clm hf L

theorem sum {u : Finset α} {f : α → (ι → ℝ) → E}
    (hf : ∀ i ∈ u, IsHom n (f i)) : IsHom n (fun x => ∑ i ∈ u, f i x) :=
  IsPolyOn.sum hf

theorem pi (hv : ∀ i, IsHom n (fun x => v x i)) : IsHom n v := IsPolyOn.pi hv

theorem apply (hv : IsHom n v) (i : κ) : IsHom n (fun x => v x i) :=
  IsPolyOn.apply hv i

end IsHom

/-! ### Algebra -/

theorem IsHom.const (c : E) : IsHom 0 (fun _ : ι → ℝ => c) :=
  IsPolyOn.const c (by simp)

theorem IsPoly.const (c : E) : IsPoly n (fun _ : ι → ℝ => c) :=
  IsPolyOn.const c (by simp)

theorem IsHom.proj (i : ι) : IsHom 1 (fun x => x i) := IsPolyOn.proj (by simp)
theorem IsPoly.proj (i : ι) : IsPoly 1 (fun x => x i) := (IsHom.proj i).isPoly

protected theorem IsHom.id : IsHom 1 (fun x : ι → ℝ => x) := .pi IsHom.proj
protected theorem IsPoly.id : IsPoly 1 (fun x : ι → ℝ => x) := IsHom.id.isPoly

protected theorem IsHom.mon (s : Multiset ι) : IsHom s.card (mon s) :=
  IsPolyOn.mon (by simp)

protected theorem IsHom.powMon (s : Multiset ι) : IsHom s.card (powMon s) :=
  IsPolyOn.powMon (by simp)

protected theorem IsPoly.mon (s : Multiset ι) : IsPoly s.card (mon s) :=
  (IsHom.mon s).isPoly

protected theorem IsPoly.powMon (s : Multiset ι) : IsPoly s.card (powMon s) :=
  (IsHom.powMon s).isPoly

theorem IsPoly.bilinear (B : E →L[ℝ] F →L[ℝ] G) {g : (ι → ℝ) → F}
    (hf : IsPoly m f) (hg : IsPoly n g) : IsPoly (m + n) (fun x => B (f x) (g x)) :=
  IsPolyOn.bilinear B hf hg (by
    simp only [mem_through, Multiset.card_add]
    exact fun _ hs _ ht => Nat.add_le_add hs ht)

theorem IsHom.bilinear (B : E →L[ℝ] F →L[ℝ] G) {g : (ι → ℝ) → F}
    (hf : IsHom m f) (hg : IsHom n g) : IsHom (m + n) (fun x => B (f x) (g x)) :=
  IsPolyOn.bilinear B hf hg (by
    simp only [mem_layer, Multiset.card_add]
    exact fun _ hs _ ht => congrArg₂ _ hs ht)

theorem IsPoly.smul {f : (ι → ℝ) → ℝ} (hf : IsPoly m f) (hg : IsPoly n g) :
    IsPoly (m + n) (fun x => f x • g x) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem IsPoly.mul {f g : (ι → ℝ) → ℝ} (hf : IsPoly m f) (hg : IsPoly n g) :
    IsPoly (m + n) (fun x => f x * g x) := hf.smul hg

theorem IsPoly.pow {f : (ι → ℝ) → ℝ} (hf : IsPoly m f) (n : ℕ) :
    IsPoly (n * m) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero, zero_mul]; exact .const _
  | succ n ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.mul hf

theorem IsHom.smul {f : (ι → ℝ) → ℝ} (hf : IsHom m f) (hg : IsHom n g) :
    IsHom (m + n) (fun x => f x • g x) :=
  hf.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem IsHom.mul {f g : (ι → ℝ) → ℝ} (hf : IsHom m f) (hg : IsHom n g) :
    IsHom (m + n) (fun x => f x * g x) := hf.smul hg

theorem IsHom.pow {f : (ι → ℝ) → ℝ} (hf : IsHom m f) (n : ℕ) :
    IsHom (n * m) (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero, zero_mul]; exact .const _
  | succ n ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.mul hf

theorem IsPoly.prod {u : Finset α} {f : α → (ι → ℝ) → ℝ} {d : α → ℕ}
    (hf : ∀ i ∈ u, IsPoly (d i) (f i)) :
    IsPoly (∑ i ∈ u, d i) (fun x => ∏ i ∈ u, f i x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | insert _ _ hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hf _ (Finset.mem_insert_self ..)).mul (ih fun i h => hf i (Finset.mem_insert_of_mem h))

theorem IsPoly.comp [DecidableEq κ] {g : (κ → ℝ) → ι → ℝ}
    (hf : IsPoly m f) (hg : IsPoly n g) :
    IsPoly (m * n) (fun x => f (g x)) := by
  rw [← hf.part_eq]
  unfold part poly
  apply IsPoly.sum
  intro s hs
  apply IsPoly.smul_const
  unfold mon
  apply IsPoly.const_smul
  simp only [powMon_eq_prod]
  exact (IsPoly.prod (fun i _ => (hg.apply i).pow (s.count i))).mono (by
    rw [← Finset.sum_mul, sum_count]
    exact Nat.mul_le_mul_right _ (mem_through.mp hs))

theorem IsPoly.comp_one [DecidableEq κ] {g : (κ → ℝ) → ι → ℝ}
    (hf : IsPoly m f) (hg : IsPoly 1 g) :
    IsPoly m (fun x => f (g x)) := by simpa using hf.comp hg

/-! ### Piece and cut -/

theorem cut_apply :
    cut n f x = ∑ s ∈ through ι n, mon s x • coeff f s := rfl

theorem piece_apply :
    piece n f x = ∑ s ∈ layer ι n, mon s x • coeff f s := rfl

theorem cut_eq_iff :
    cut n f = cut n g ↔ ∀ s : Multiset ι, s.card ≤ n → coeff f s = coeff g s := by
  simp [cut, part_eq_iff]

theorem piece_eq_iff :
    piece n f = piece n g ↔ ∀ s : Multiset ι, s.card = n → coeff f s = coeff g s := by
  simp [piece, part_eq_iff]

theorem cut_congr (h : f =ᶠ[𝓝 0] g) : cut n f = cut n g := part_congr h
theorem piece_congr (h : f =ᶠ[𝓝 0] g) : piece n f = piece n g := part_congr h

@[simp] theorem cut_zero : cut 0 f x = f 0 := by simp [cut_apply]
@[simp] theorem piece_zero : piece 0 f x = f 0 := by simp [piece_apply]

@[simp] theorem cut_at_zero : cut n f 0 = f 0 := by simp [cut_apply]

theorem cut_sum : cut n f x = ∑ k ∈ Finset.range (n + 1), piece k f x :=
  Finset.sum_biUnion (by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun s hi hj =>
      h ((mem_layer.mp hi).symm.trans (mem_layer.mp hj)))

theorem cut_succ : cut (n + 1) f x = cut n f x + piece (n + 1) f x := by
  rw [cut_sum, Finset.sum_range_succ, cut_sum]

theorem cut_cut (h : m ≤ n) : cut m (cut n f) = cut m f :=
  cut_eq_iff.mpr fun _ hs => coeff_cut.trans (ite_eq_left (hs.trans h))

theorem piece_cut (h : m ≤ n) : piece m (cut n f) = piece m f :=
  piece_eq_iff.mpr fun _ hs => coeff_cut.trans (ite_eq_left (hs.le.trans h))

private theorem reg_cut (hf : ContDiffAt ℝ n f 0) :
    ∀ s ∈ through ι n, ContDiffAt ℝ s.card f 0 :=
  fun _ hs => hf.of_le (by exact_mod_cast mem_through.mp hs)

theorem cut_add (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    cut n (fun x => f x + g x) = fun x => cut n f x + cut n g x :=
  part_add (reg_cut hf) (reg_cut hg)

theorem cut_sub (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    cut n (fun x => f x - g x) = fun x => cut n f x - cut n g x :=
  part_sub (reg_cut hf) (reg_cut hg)

theorem cut_clm (L : E →L[ℝ] F) (hf : ContDiffAt ℝ n f 0) :
    cut n (fun x => L (f x)) = fun x => L (cut n f x) :=
  part_clm L (reg_cut hf)

theorem IsPoly.degree_zero (hf : IsPoly 0 f) (x : ι → ℝ) : f x = f 0 :=
  (congrFun hf.cut_eq.symm x).trans cut_zero

theorem IsHom.scale (hf : IsHom n f) (r : ℝ) (x : ι → ℝ) :
    f (r • x) = r ^ n • f x := by
  rw [← hf.piece_eq, piece_apply, piece_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s hs => by rw [mon_smul, mem_layer.mp hs, smul_smul]

theorem IsHom.at_zero (hf : IsHom n f) (hn : n ≠ 0) : f 0 = 0 := by
  simpa [hn] using hf.scale 0 0

theorem IsPoly.lower (hf : IsPoly (n + 1) f) (h : piece (n + 1) f = 0) : IsPoly n f := by
  refine ⟨?_⟩
  change cut n f = f
  funext x
  exact Eq.trans (by rw [cut_succ, h]; simp) (congrFun hf.cut_eq x)

/-! ### Differentiation -/

protected theorem IsPoly.pd (hf : IsPoly (n + 1) f) (i : ι) : IsPoly n (pd i f) :=
  IsPolyOn.pd hf i (by simp)

protected theorem IsHom.pd (hf : IsHom (n + 1) f) (i : ι) : IsHom n (pd i f) :=
  IsPolyOn.pd hf i (by simp)

theorem pd_cut (hf : ContDiffAt ℝ (n + 1) f 0) (i : ι) :
    pd i (cut (n + 1) f) = cut n (pd i f) := by
  apply (isPoly_cut.pd i).ext isPoly_cut
  intro s hs
  have h := mem_through.mp hs
  rw [coeff_pd _ isPoly_cut.contDiffAt, coeff_cut, coeff_cut, ite_eq_left (by simpa using h),
    ite_eq_left h, coeff_pd _ (hf.of_le (add_le_add_left (by exact_mod_cast h) _))]

theorem pd_piece (hf : ContDiffAt ℝ (n + 1) f 0) (i : ι) :
    pd i (piece (n + 1) f) = piece n (pd i f) := by
  apply (isHom_piece.pd i).ext isHom_piece
  intro s hs
  obtain rfl := (mem_layer.mp hs).symm
  rw [coeff_pd _ isHom_piece.contDiffAt, coeff_piece, coeff_piece, ite_eq_left (by simp),
    ite_eq_left rfl, coeff_pd _ hf]

protected theorem IsPoly.pds {l : List ι} (hf : IsPoly (n + l.length) f) :
    IsPoly n (pds l f) := by
  induction l using List.reverseRecOn generalizing f with
  | nil => exact hf
  | append_singleton l i ih =>
    rw [pds_append]
    apply ih
    exact IsPoly.pd (by simpa [Nat.add_assoc] using hf) i

theorem pds_cut {l : List ι} (hf : ContDiffAt ℝ (n + l.length) f 0) :
    pds l (cut (n + l.length) f) = cut n (pds l f) := by
  apply isPoly_cut.pds.ext isPoly_cut
  intro s hs
  have h := mem_through.mp hs
  rw [coeff_pds isPoly_cut.contDiffAt, coeff_cut, coeff_cut, ite_eq_left (by simpa using h),
    ite_eq_left h, coeff_pds (hf.of_le (add_le_add_left (by exact_mod_cast h) _))]

theorem IsPoly.pds_top {l : List ι} (hf : IsPoly l.length f) (x : ι → ℝ) :
    pds l f x = coeff f l :=
  (IsPoly.pds (by simpa using hf)).degree_zero x |>.trans (coeff_coe hf.contDiffAt).symm

theorem IsPoly.pds_zero {l : List ι} (hf : IsPoly n f) (h : n < l.length) (x : ι → ℝ) :
    pds l f x = 0 := by
  rw [(hf.mono h.le).pds_top]
  exact hf.coeff_zero h

/-! ### Euler identities -/

theorem coeff_proj_smul (hf : ContDiffAt ℝ s.card f 0) (i : ι) :
    coeff (fun x => x i • f x) s = (s.count i : ℝ) • coeff f (s.erase i) := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hf
    have hd : ContDiffAt ℝ s.card (pd j f) 0 := hf.pd j le_rfl
    have e : pd j (fun x => x i • f x) =ᶠ[𝓝 0]
        fun x => x i • pd j f x + (if i = j then (1 : ℝ) else 0) • f x := by
      filter_upwards [hf.eventually (by simp)] with x hx
      rw [pd_fun_smul (differentiable_apply i |>.differentiableAt) (hx.differentiableAt (by simp)),
        pd_proj, add_comm]
    rw [← coeff_pd, coeff_congr e, coeff_add, coeff_const_smul, ih hd]
    · have hs := Multiset.card_le_card (Multiset.erase_le i s)
      rw [coeff_pd j (hf.of_le (add_le_add_left (by exact_mod_cast hs) _))]
      split
      · subst j
        rw [Multiset.count_cons_self, Multiset.erase_cons_head]
        by_cases hi : i ∈ s
        · rw [Multiset.cons_erase hi, Nat.cast_add, add_smul, Nat.cast_one]
        · simp [Multiset.count_eq_zero_of_notMem hi]
      · rename_i hij
        rw [Multiset.count_cons_of_ne hij, Multiset.erase_cons_tail s (Ne.symm hij),
          zero_smul, add_zero]
    · exact (contDiff_apply ℝ ℝ i).contDiffAt.smul hd
    · exact contDiffAt_const.smul (hf.of_le (by simp))
    · exact (contDiff_apply ℝ ℝ i).contDiffAt.smul hf

theorem coeff_x_pd (hf : ContDiffAt ℝ (s.card + 1) f 0) (i : ι) :
    coeff (fun x => x i • pd i f x) s = (s.count i : ℝ) • coeff f s := by
  rw [coeff_proj_smul (hf.pd i le_rfl)]
  by_cases hi : i ∈ s
  · obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hi
    rw [Multiset.erase_cons_head, coeff_pd i (hf.of_le (by simp))]
  · simp [Multiset.count_eq_zero_of_notMem hi]

theorem coeff_euler (hf : ContDiffAt ℝ (s.card + 1) f 0) :
    coeff (fun x => ∑ i, x i • pd i f x) s = (s.card : ℝ) • coeff f s := by
  rw [coeff_sum]
  · simp only [coeff_x_pd hf, ← Finset.sum_smul, ← Nat.cast_sum, sum_count]
  · exact fun i _ => (contDiff_apply ℝ ℝ i).contDiffAt.smul (hf.pd i le_rfl)

theorem IsPolyOn.x_pd (hf : IsPolyOn S f) (i : ι) :
    IsPolyOn S (fun x => x i • pd i f x) := by
  let T := (S.filter (i ∈ ·)).image (·.erase i)
  have e (t : Multiset ι) : t ∈ T ↔ i ::ₘ t ∈ S := by
    constructor
    · intro h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      rw [Multiset.cons_erase (Finset.mem_filter.mp hs).2]
      exact (Finset.mem_filter.mp hs).1
    · intro h
      exact Finset.mem_image.mpr ⟨i ::ₘ t, Finset.mem_filter.mpr ⟨h, by simp⟩, by simp⟩
  apply (IsPolyOn.proj (i := i) (Finset.mem_singleton_self _)).smul
    (hf.pd i (fun t => (e t).mpr))
  intro s hs t ht
  obtain rfl := Finset.mem_singleton.mp hs
  exact (e t).mp ht

theorem IsHom.euler (hf : IsHom n f) (x : ι → ℝ) :
    ∑ i, x i • pd i f x = (n : ℝ) • f x := by
  suffices (fun x => ∑ i, x i • pd i f x) = fun x => (n : ℝ) • f x from congrFun this x
  apply IsPolyOn.ext (IsPolyOn.sum fun i _ => hf.x_pd i) (hf.const_smul n)
  intro s hs
  rw [coeff_euler hf.contDiffAt, coeff_const_smul, mem_layer.mp hs]

/-! ### Powers of linear forms -/

section

variable (w : ι → ℝ)

theorem isHom_dot : IsHom 1 (fun x => w ⬝ᵥ x) :=
  .sum fun i _ => (IsHom.proj i).const_smul _

theorem isHom_dot_pow : IsHom n (fun x => (w ⬝ᵥ x) ^ n) := by
  simpa using (isHom_dot w).pow n

theorem pd_dot (i : ι) : pd i (fun x => w ⬝ᵥ x) x = w i := by
  unfold dotProduct
  rw [pd_fun_sum]
  · simp [pd_const_mul, pd_proj]
  · exact fun j _ => (IsHom.proj j |>.const_smul (w j)).differentiable _

theorem pd_dot_pow (i : ι) :
    pd i (fun x => (w ⬝ᵥ x) ^ (n + 1)) = fun x => ((n : ℝ) + 1) * w i * (w ⬝ᵥ x) ^ n := by
  funext x
  induction n with
  | zero => simp [pd_dot]
  | succ n ih =>
    simp only [pow_succ _ (n + 1)]
    rw [pd_fun_mul ((isHom_dot_pow w).differentiable _) ((isHom_dot w).differentiable _),
      pd_dot, ih, pow_succ, Nat.cast_succ]
    ring

theorem coeff_dot_pow (hs : s.card = n) :
    coeff (fun x => (w ⬝ᵥ x) ^ n) s = n.factorial * powMon s w := by
  subst n
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.card_cons, ← coeff_pd i (isHom_dot_pow w).contDiffAt, pd_dot_pow]
    change coeff (fun x => (_ * w i) • (w ⬝ᵥ x) ^ s.card) s = _
    rw [coeff_const_smul, ih, smul_eq_mul, powMon_cons, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_mul_mul_comm]

theorem dot_pow_eq_sum (n : ℕ) (x : ι → ℝ) :
    (w ⬝ᵥ x) ^ n = ∑ s ∈ layer ι n, mon s x * (n.factorial * powMon s w) :=
  ((isHom_dot_pow w).eq_sum x).trans
    (Finset.sum_congr rfl fun s hs => by rw [smul_eq_mul, coeff_dot_pow w (mem_layer.mp hs)])

end

/-! ### Diagonal rescaling -/

section

variable (w : ι → ℝ)

private theorem diag_hom : IsHom 1 (fun x => w * x) :=
  .pi fun i => (IsHom.proj i).const_smul _

private theorem pd_diag (i : ι) : pd i (fun x => w * x) x = w i • Pi.single i 1 := by
  funext j
  rw [← pd_apply ((diag_hom w).differentiable x)]
  simp only [Pi.mul_apply, pd_const_mul, pd_proj, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split
  · subst j; rfl
  · simp

theorem coeff_diag (hf : ContDiffAt ℝ s.card f 0) :
    coeff (fun x => f (w * x)) s = powMon s w • coeff f s := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hf
    have hc : ContinuousAt (fun x => w * x) 0 := (diag_hom w).differentiable.continuous.continuousAt
    rw [ContinuousAt, mul_zero] at hc
    have e : pd i (fun x => f (w * x)) =ᶠ[𝓝 0] fun x => w i • pd i f (w * x) := by
      filter_upwards [hc.eventually (hf.eventually (by simp))] with x hx
      rw [pd_fun_comp (hx.differentiableAt (by simp)) ((diag_hom w).differentiable _),
        pd_diag, map_smul]
      rfl
    rw [← coeff_pd i, coeff_congr e, coeff_const_smul, ih (hf.pd i le_rfl),
      coeff_pd i hf, smul_smul, powMon_cons]
    exact ContDiffAt.comp (g := f) _ (by simpa using hf) (diag_hom w).contDiffAt

theorem coeff_scale (c : ℝ) (hf : ContDiffAt ℝ s.card f 0) :
    coeff (fun x => f (c • x)) s = c ^ s.card • coeff f s :=
  (coeff_diag (fun _ => c) hf).trans (by rw [powMon_const])

theorem part_diag (hf : ∀ s ∈ S, ContDiffAt ℝ s.card f 0) :
    part S (fun x => f (w * x)) = fun x => part S f (w * x) := by
  funext x
  exact Finset.sum_congr rfl fun s hs => by
    rw [coeff_diag w (hf s hs), smul_smul, mon_mul, mul_comm]

theorem cut_scale (c : ℝ) (hf : ContDiffAt ℝ n f 0) :
    cut n (fun x => f (c • x)) = fun x => cut n f (c • x) :=
  part_diag (fun _ => c) (reg_cut hf)

theorem IsPolyOn.diag (hf : IsPolyOn S f) : IsPolyOn S (fun x => f (w * x)) :=
  ⟨(part_diag w (fun _ _ => hf.contDiffAt)).trans (by rw [hf.part_eq])⟩

end

end Degree

/-! ## 3. Taylor estimates and characterization

The polynomial `cut n f` matches derivatives through order n. We prove
remainder estimates from a bound on the (n+1)st derivative, including
higher-order versions estimating derivatives of the remainder. At just n
derivatives we still get the little-o remainder; this characterizes
`cut`.

Also identify homogeneous parts with diagonal and ordered-index
expansions, and characterize homogeneity by scaling.
-/

section Approx

open _root_.Set

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n m : ℕ} {C : ℝ}

/-! ### Iterated mean-value estimate -/

private theorem hasDeriv_barrier (k : ℕ) (C r t : ℝ) :
    HasDerivAt (fun s => C * (r * s) ^ (k + 1) / (k + 1).factorial)
      (C * (r * t) ^ k / k.factorial * r) t := by
  have h : HasDerivAt (fun s => r * s) r t := by simpa using (hasDerivAt_id' t).const_mul r
  convert! ((h.pow (k + 1)).const_mul C).div_const ((k + 1).factorial : ℝ) using 1
  rw [Nat.factorial_succ]
  simp
  field_simp

private theorem segment_estimate {f : X → E} {x : X} {k : ℕ} (h0 : f 0 = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (t • x))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (t • x)‖ ≤ C * (‖x‖ * t) ^ k / k.factorial) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖f (t • x)‖ ≤ C * (‖x‖ * t) ^ (k + 1) / (k + 1).factorial := by
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => f (t • x)) (fderiv ℝ f (t • x) x) t := by
    have h : HasDerivAt (fun t => t • x) x t := by simpa using (hasDerivAt_id' t).smul_const x
    exact (hf t ht).hasFDerivAt.comp_hasDerivAt t h
  intro t
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) _ (hasDeriv_barrier k C ‖x‖)
  · intro s hs
    exact ((fderiv ℝ f _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC s (Ico_subset_Icc_self hs)) (norm_nonneg _))
  · simp [h0]

theorem norm_iterated_le_flat {f : X → E} {x : X}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n f (t • x))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n f (t • x)‖ ≤ C)
    (h0 : ∀ k < n, iteratedFDeriv ℝ k f 0 = 0)
    (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ C * ‖x‖ ^ (n - m) / (n - m).factorial := by
  suffices ∀ t ∈ Icc (0 : ℝ) 1,
    ‖iteratedFDeriv ℝ m f (t • x)‖ ≤ C * (‖x‖ * t) ^ (n - m) / (n - m).factorial from
      by simpa using this 1 (by simp)
  induction hm using Nat.decreasingInduction with
  | self => simpa using hC
  | of_succ m hm ih =>
    rw [show n - m = n - (m + 1) + 1 by omega]
    apply segment_estimate (h0 m hm)
    · exact fun t ht => (hf t ht).differentiableAt_iteratedFDeriv (by exact_mod_cast hm)
    · intro t ht
      rw [norm_fderiv_iteratedFDeriv]
      exact ih t ht

theorem norm_le_flat {f : X → E} {x : X}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n f (t • x))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n f (t • x)‖ ≤ C)
    (h0 : ∀ k < n, iteratedFDeriv ℝ k f 0 = 0) :
    ‖f x‖ ≤ C * ‖x‖ ^ n / n.factorial := by
  simpa only [norm_iteratedFDeriv_zero, Nat.sub_zero] using
    norm_iterated_le_flat hf hC h0 (Nat.zero_le n)

/-! ### Fréchet derivatives of polynomials -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f g : (ι → ℝ) → E} {x : ι → ℝ}

theorem iterated_apply (hf : ContDiffAt ℝ n f x) (v : Fin n → ι → ℝ) :
    iteratedFDeriv ℝ n f x v =
      ∑ i : Fin n → ι, (∏ k, v k (i k)) • pds (List.ofFn i) f x := by
  simp only [pds_ofFn hf]
  exact cmm_apply_eq_sum _ _

theorem iterated_apply_zero (hf : ContDiffAt ℝ n f 0) (v : Fin n → ι → ℝ) :
    iteratedFDeriv ℝ n f 0 v =
      ∑ i : Fin n → ι, (∏ k, v k (i k)) • coeff f (List.ofFn i) := by
  rw [iterated_apply hf]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_coe (by simpa using hf)]

theorem IsPoly.iterated_top (hf : IsPoly n f) (x : ι → ℝ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n f 0 := by
  ext v
  rw [iterated_apply hf.contDiffAt, iterated_apply_zero hf.contDiffAt]
  exact Finset.sum_congr rfl fun i _ => by rw [IsPoly.pds_top (by simpa using hf)]

theorem IsPoly.iterated_zero (hf : IsPoly m f) (h : m < n) (x : ι → ℝ) :
    iteratedFDeriv ℝ n f x = 0 := by
  ext v
  rw [iterated_apply hf.contDiffAt]
  exact Finset.sum_eq_zero fun i _ => by rw [hf.pds_zero (by simpa using h), smul_zero]

theorem iterated_cut_zero (hf : ContDiffAt ℝ m f 0) (h : m ≤ n) :
    iteratedFDeriv ℝ m (cut n f) 0 = iteratedFDeriv ℝ m f 0 := by
  ext v
  rw [iterated_apply_zero isPoly_cut.contDiffAt, iterated_apply_zero hf]
  simp [coeff_cut, h]

theorem iterated_piece_zero (hf : ContDiffAt ℝ n f 0) :
    iteratedFDeriv ℝ n (piece n f) 0 = iteratedFDeriv ℝ n f 0 := by
  ext v
  rw [iterated_apply_zero isHom_piece.contDiffAt, iterated_apply_zero hf]
  simp [coeff_piece]

theorem iterated_sub_cut_zero (hf : ContDiffAt ℝ m f 0) (h : m ≤ n) :
    iteratedFDeriv ℝ m (f - cut n f) 0 = 0 := by
  rw [iteratedFDeriv_sub_apply hf isPoly_cut.contDiffAt, iterated_cut_zero hf h, sub_self]

/-! ### Taylor estimates -/

private theorem contDiffAt_base {f : X → E} {x : X} {k : ℕ∞ω}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ k f (t • x)) : ContDiffAt ℝ k f 0 := by
  simpa using hf 0 (by simp)

theorem norm_iterated_sub_cut_le
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) f (t • x))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (t • x)‖ ≤ C)
    (hm : m ≤ n + 1) :
    ‖iteratedFDeriv ℝ m (f - cut n f) x‖ ≤
      C * ‖x‖ ^ (n + 1 - m) / (n + 1 - m).factorial := by
  refine norm_iterated_le_flat (fun t ht => (hf t ht).sub isPoly_cut.contDiffAt) ?_ ?_ hm
  · intro t ht
    rw [iteratedFDeriv_sub_apply (hf t ht) isPoly_cut.contDiffAt,
        isPoly_cut.iterated_zero (Nat.lt_succ_self n), sub_zero]
    exact hC t ht
  · intro k hk
    exact iterated_sub_cut_zero ((contDiffAt_base hf).of_le (by exact_mod_cast hk.le)) (by omega)

theorem norm_sub_cut_le
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) f (t • x))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (t • x)‖ ≤ C) :
    ‖f x - cut n f x‖ ≤ C * ‖x‖ ^ (n + 1) / (n + 1).factorial := by
  simpa only [norm_iteratedFDeriv_zero, Nat.sub_zero, Pi.sub_apply] using
    norm_iterated_sub_cut_le hf hC (Nat.zero_le _)

theorem norm_iterated_sub_cut_le_osc
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ n f (t • x))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n f (t • x) - iteratedFDeriv ℝ n f 0‖ ≤ C)
    (hm : m ≤ n) :
    ‖iteratedFDeriv ℝ m (f - cut n f) x‖ ≤ C * ‖x‖ ^ (n - m) / (n - m).factorial := by
  refine norm_iterated_le_flat (fun t ht => (hf t ht).sub isPoly_cut.contDiffAt) ?_ ?_ hm
  · intro t ht
    rw [iteratedFDeriv_sub_apply (hf t ht) isPoly_cut.contDiffAt,
        isPoly_cut.iterated_top, iterated_cut_zero (contDiffAt_base hf) le_rfl]
    exact hC t ht
  · intro k hk
    exact iterated_sub_cut_zero ((contDiffAt_base hf).of_le (by exact_mod_cast hk.le)) hk.le

open Asymptotics

private theorem eventually_segment {P : X → Prop} (h : ∀ᶠ y in 𝓝 0, P y) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ t ∈ Icc (0 : ℝ) 1, P (t • x) := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp h
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx t ht => h ?_⟩
  rw [dist_zero_right] at *
  rw [norm_smul, Real.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hx

theorem isLittleO_iterated_sub_cut (hf : ContDiffAt ℝ n f 0) (hm : m ≤ n) :
    iteratedFDeriv ℝ m (f - cut n f) =o[𝓝 0] fun x => ‖x‖ ^ (n - m) := by
  rw [isLittleO_iff]
  intro c hc
  have h : ∀ᶠ y in 𝓝 0, ‖iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n f 0‖ ≤ c :=
    (hf.continuousAt_iteratedFDeriv le_rfl).eventually (Metric.closedBall_mem_nhds _ hc)
      |>.mono fun _ hy => by rwa [← dist_eq_norm_sub]
  filter_upwards [eventually_segment (hf.eventually (by simp)), eventually_segment h]
    with x hx h
  rw [Real.norm_of_nonneg (by positivity)]
  refine (norm_iterated_sub_cut_le_osc hx h hm).trans ?_
  apply div_le_self (by positivity)
  exact_mod_cast Nat.factorial_pos _

theorem isLittleO_sub_cut (hf : ContDiffAt ℝ n f 0) :
    (f - cut n f) =o[𝓝 0] fun x => ‖x‖ ^ n := by
  simpa only [isLittleO_iff, norm_iteratedFDeriv_zero, Nat.sub_zero] using
    isLittleO_iterated_sub_cut hf (Nat.zero_le _)

/-! ### Uniqueness and ray limits -/

theorem tendsto_scale_of_isLittleO {f : X → E}
    (hf : f =o[𝓝 0] (fun x => ‖x‖ ^ n)) (x : X) :
    Tendsto (fun t : ℝ => (t ^ n)⁻¹ • f (t • x)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).smul_const x
  apply IsLittleO.tendsto_inv_smul_nhds_zero
  apply (hf.comp_tendsto h).trans_isBigO
  rw [isBigO_iff]
  exact ⟨‖x‖ ^ n, Eventually.of_forall fun t => by
    simp [norm_smul, mul_pow, mul_comm]⟩

theorem tendsto_scale (hf : ContDiffAt ℝ n f 0)
    (hz : ∀ k < n, piece k f x = 0) :
    Tendsto (fun t : ℝ => (t ^ n)⁻¹ • f (t • x)) (𝓝[>] 0) (𝓝 (piece n f x)) := by
  have h := tendsto_scale_of_isLittleO (isLittleO_sub_cut hf) x
  rw [← zero_add (piece n f x)]
  apply (h.add_const (piece n f x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [Pi.sub_apply, cut_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    isHom_piece.scale, smul_sub, inv_smul_smul₀ (pow_ne_zero n ht.ne'), sub_add_cancel]
  intro k hk
  rw [isHom_piece.scale, hz k (Finset.mem_range.mp hk), smul_zero]

theorem tendsto_scale_iff (hf : ContDiffAt ℝ n f 0) {a : E} :
    Tendsto (fun t : ℝ => (t ^ n)⁻¹ • f (t • x)) (𝓝[>] 0) (𝓝 a) ↔
      (∀ k < n, piece k f x = 0) ∧ piece n f x = a := by
  constructor
  · induction n generalizing a with
    | zero =>
      intro h
      have h' : ∀ k < 0, piece k f x = 0 := by simp
      exact ⟨h', tendsto_nhds_unique (tendsto_scale hf h') h⟩
    | succ n ih =>
      intro h
      have hlow : Tendsto (fun t : ℝ => (t ^ n)⁻¹ • f (t • x)) (𝓝[>] 0) (𝓝 0) := by
        rw [← zero_smul ℝ a]
        apply ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
          from nhdsWithin_le_nhds).smul h).congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        change 0 < t at ht
        rw [smul_smul, pow_succ, mul_inv_rev, mul_inv_cancel_left₀ ht.ne']
      obtain ⟨hz, hp⟩ := ih (hf.of_le (by simp)) hlow
      have h' (k) (hk : k < n + 1) : piece k f x = 0 :=
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hz k) (fun e => e ▸ hp)
      exact ⟨h', tendsto_nhds_unique (tendsto_scale hf h') h⟩
  · rintro ⟨hz, rfl⟩
    exact tendsto_scale hf hz

theorem piece_eq_of_tendsto_scale (hf : ContDiffAt ℝ n f 0) {a : E}
    (h : Tendsto (fun t : ℝ => (t ^ n)⁻¹ • f (t • x)) (𝓝[>] 0) (𝓝 a)) :
    piece n f x = a :=
  ((tendsto_scale_iff hf).mp h).2

theorem cut_eq_of_tendsto_scale (hf : ContDiffAt ℝ n f 0) {a : E}
    (h : Tendsto (fun t : ℝ => (t ^ n)⁻¹ • f (t • x)) (𝓝[>] 0) (𝓝 a)) :
    cut n f x = a := by
  obtain ⟨hz, rfl⟩ := (tendsto_scale_iff hf).mp h
  rw [cut_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  exact fun k hk => hz k (Finset.mem_range.mp hk)

theorem cut_eq_zero_iff (hf : ContDiffAt ℝ n f 0) :
    cut n f = 0 ↔ f =o[𝓝 0] fun x => ‖x‖ ^ n := by
  constructor
  · intro h
    simpa only [h, sub_zero] using isLittleO_sub_cut hf
  · intro h
    exact funext fun x => cut_eq_of_tendsto_scale hf (tendsto_scale_of_isLittleO h x)

theorem cut_congr_iff (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    cut n f = cut n g ↔ (f - g) =o[𝓝 0] fun x => ‖x‖ ^ n := by
  rw [← cut_eq_zero_iff (f := f - g) (hf.sub hg)]
  have h : cut n (f - g) = cut n f - cut n g := cut_sub hf hg
  rw [h, sub_eq_zero]

theorem IsPoly.eq_cut (hg : IsPoly n g) (hf : ContDiffAt ℝ n f 0)
    (h : (f - g) =o[𝓝 0] fun x => ‖x‖ ^ n) : g = cut n f :=
  hg.cut_eq.symm.trans ((cut_congr_iff hf hg.contDiffAt).mpr h).symm

theorem IsHom.of_scale (hf : ContDiffAt ℝ n f 0)
    (h : ∀ r : ℝ, 0 < r → ∀ x, f (r • x) = r ^ n • f x) : IsHom n f := by
  constructor
  funext x
  apply piece_eq_of_tendsto_scale hf
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [h t ht, inv_smul_smul₀ (pow_ne_zero n ht.ne')]

theorem IsHom.comp {κ : Type*} [Fintype κ] [DecidableEq κ] {g : (κ → ℝ) → ι → ℝ}
    (hf : IsHom m f) (hg : IsHom n g) : IsHom (m * n) (fun x => f (g x)) := by
  refine .of_scale (hf.contDiffAt.comp _ hg.contDiffAt) (fun r _ x => ?_)
  rw [hg.scale, hf.scale, ← pow_mul, Nat.mul_comm]

/-! ### Ordered expansion -/

theorem piece_succ (hf : ContDiffAt ℝ (n + 1) f 0) (x : ι → ℝ) :
    ((n + 1 : ℕ) : ℝ) • piece (n + 1) f x = ∑ i, x i • piece n (pd i f) x := by
  simpa only [pd_piece hf] using ((isHom_piece (f := f) (n := n + 1)).euler x).symm

theorem factorial_piece (hf : ContDiffAt ℝ n f 0) (x : ι → ℝ) :
    (n.factorial : ℝ) • piece n f x =
      ∑ i : Fin n → ι, (∏ k, x (i k)) • coeff f (List.ofFn i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hf
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm, mul_smul, piece_succ hf, Finset.smul_sum]
    conv_rhs =>
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, ih (hf.pd i le_rfl), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ, coeff_pd i (by simpa using hf), smul_smul]
    simp

theorem piece_diagonal (hf : ContDiffAt ℝ n f 0) (x : ι → ℝ) :
    piece n f x = (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0 (fun _ => x) := by
  rw [iterated_apply_zero hf, ← factorial_piece hf, inv_smul_smul₀]
  exact_mod_cast (Nat.factorial_pos n).ne'

theorem ordered_layer (a : Multiset ι → E) (x : ι → ℝ) :
    (n.factorial : ℝ) • (∑ s ∈ layer ι n, mon s x • a s) =
      ∑ i : Fin n → ι, (∏ k, x (i k)) • a (List.ofFn i) := by
  have hp : IsHom n (poly (layer ι n) a) := isPolyOn_poly
  have h := factorial_piece (n := n) hp.contDiffAt x
  change (n.factorial : ℝ) • poly (layer ι n) a x = _
  simpa [hp.piece_eq, coeff_poly] using h

theorem piece_bound (hf : ContDiffAt ℝ n f 0) (x : ι → ℝ) :
    ‖piece n f x‖ ≤ ‖iteratedFDeriv ℝ n f 0‖ * ‖x‖ ^ n / n.factorial := by
  rw [piece_diagonal hf, norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using (iteratedFDeriv ℝ n f 0).le_opNorm (fun _ => x)

/-! ### Translation -/

theorem pds_translate (l : List ι) (a : ι → ℝ) :
    pds l (fun x => f (a + x)) = fun x => pds l f (a + x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [pds_cons, ih, pds_cons, pd, fderiv_comp_add_left]
    rfl

theorem coeff_translate (a : ι → ℝ) (s : Multiset ι) :
    coeff (fun x => f (a + x)) s = pds s.toList f a := by
  simp only [coeff, pds_translate, add_zero]

theorem cut_translate (a : ι → ℝ) :
    cut n (fun x => f (a + x)) x =
      ∑ s ∈ through ι n, mon s x • pds s.toList f a := by
  simp only [cut_apply, coeff_translate]

theorem IsPoly.translate (hf : IsPoly n f) (a : ι → ℝ) : IsPoly n (fun x => f (a + x)) :=
  hf.comp_one ((IsPoly.const _).add .id)

theorem IsPoly.add_eq_sum (hf : IsPoly n f) (a x : ι → ℝ) :
    f (a + x) = ∑ s ∈ through ι n, mon s x • pds s.toList f a :=
  (congrFun (hf.translate a).cut_eq.symm x).trans (cut_translate a)

theorem norm_remainder_le {a : ι → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) f (a + t • x))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (a + t • x)‖ ≤ C) :
    ‖f (a + x) - ∑ s ∈ through ι n, mon s x • pds s.toList f a‖ ≤
      C * ‖x‖ ^ (n + 1) / (n + 1).factorial := by
  rw [← cut_translate]
  apply norm_sub_cut_le (f := fun x => f (a + x))
  · exact fun t ht => (hf t ht).comp _ (contDiffAt_const.add contDiffAt_id)
  · intro t ht
    rw [iteratedFDeriv_comp_add_left]
    exact hC t ht

end Approx

/-! ## 4. Taylor algebra

Leibniz convolution for derivative coefficients; cutting commutes with
multiplication and composition, modulo cutting.
-/

section Alg

variable {ι E F G : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : (ι → ℝ) → E} {g : (ι → ℝ) → F}
variable {s : Multiset ι} {n : ℕ}

section

variable (B : E →L[ℝ] F →L[ℝ] G)

omit [Fintype ι] [DecidableEq ι] in
private theorem degrees {p : Multiset ι × Multiset ι} (h : p ∈ s.antidiagonal) :
    p.1.card ≤ s.card ∧ p.2.card ≤ s.card := by
  rw [← Multiset.mem_antidiagonal.mp h, Multiset.card_add]
  omega

omit [DecidableEq ι] in
private theorem regB {k : ℕ∞ω} (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    ContDiffAt ℝ k (fun x => B (f x) (g x)) 0 :=
  (B.contDiff.comp_contDiffAt _ hf).clm_apply hg

/-- Leibniz convolution. The multiset antidiagonal counts decompositions
with multiplicity, supplying the binomial factors. -/
theorem coeff_bilinear (hf : ContDiffAt ℝ s.card f 0) (hg : ContDiffAt ℝ s.card g 0) :
    coeff (fun x => B (f x) (g x)) s =
      (s.antidiagonal.map (fun p => B (coeff f p.1) (coeff g p.2))).sum := by
  induction s using Multiset.induction_on generalizing f g with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hf hg
    have e : pd i (fun x => B (f x) (g x)) =ᶠ[𝓝 0]
        fun x => B (pd i f x) (g x) + B (f x) (pd i g x) := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with x hf hg
      exact pd_bilinear B (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
    have h : (s.card : ℕ∞ω) ≤ s.card + 1 := by simp
    have f' := hf.pd i le_rfl
    have g' := hg.pd i le_rfl
    rw [← coeff_pd i (regB B hf hg), coeff_congr e,
        coeff_add (regB B f' (hg.of_le h)) (regB B (hf.of_le h) g'),
        ih f' (hg.of_le h), ih (hf.of_le h) g', Multiset.antidiagonal_cons,
        Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map, add_comm]
    refine congrArg₂ (· + ·)
      (congrArg _ (Multiset.map_congr rfl ?_)) (congrArg _ (Multiset.map_congr rfl ?_))
    · intro p hp
      rw [coeff_pd i (hg.of_le (add_le_add_left (by exact_mod_cast (degrees hp).2) _))]
      rfl
    · intro p hp
      rw [coeff_pd i (hf.of_le (add_le_add_left (by exact_mod_cast (degrees hp).1) _))]
      rfl

theorem cut_bilinear (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    cut n (fun x => B (f x) (g x)) = cut n (fun x => B (cut n f x) (cut n g x)) := by
  refine cut_eq_iff.mpr fun s hs => ?_
  have h : (s.card : ℕ∞ω) ≤ n := by exact_mod_cast hs
  rw [coeff_bilinear B (hf.of_le h) (hg.of_le h), coeff_bilinear B
    isPoly_cut.contDiffAt isPoly_cut.contDiffAt]
  refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
  rw [coeff_cut, coeff_cut, ite_eq_left ((degrees hp).1.trans hs), ite_eq_left ((degrees hp).2.trans hs)]

end

theorem coeff_smul {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ s.card f 0) (hg : ContDiffAt ℝ s.card g 0) :
    coeff (fun x => f x • g x) s =
      (s.antidiagonal.map (fun p => coeff f p.1 • coeff g p.2)).sum :=
  coeff_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem coeff_mul {f g : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ s.card f 0) (hg : ContDiffAt ℝ s.card g 0) :
    coeff (fun x => f x * g x) s =
      (s.antidiagonal.map (fun p => coeff f p.1 * coeff g p.2)).sum :=
  coeff_smul hf hg

open Asymptotics

theorem cut_smul {f : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    cut n (fun x => f x • g x) = cut n (fun x => cut n f x • cut n g x) :=
  cut_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem cut_mul {f g : (ι → ℝ) → ℝ}
    (hf : ContDiffAt ℝ n f 0) (hg : ContDiffAt ℝ n g 0) :
    cut n (fun x => f x * g x) = cut n (fun x => cut n f x * cut n g x) :=
  cut_smul hf hg

theorem cut_comp_inner {g : E → F}
    (hg : ContDiffAt ℝ n g (f 0)) (hf : ContDiffAt ℝ n f 0) :
    cut n (fun x => g (f x)) = cut n (fun x => g (cut n f x)) := by
  by_cases hn : n = 0
  · subst n; ext; simp
  have hcut : ContDiffAt ℝ n (cut n f) 0 := isPoly_cut.contDiffAt
  have hg' : ContDiffAt ℝ n g (cut n f 0) := by rwa [cut_at_zero]
  apply (cut_congr_iff (hg.comp _ hf) (hg'.comp _ hcut)).mpr
  have ht : Tendsto (cut n f) (𝓝 0) (𝓝 (f 0)) := by
    simpa [ContinuousAt] using hcut.continuousAt
  have hb := (hg.hasStrictFDerivAt (by exact_mod_cast hn)).isBigO_sub
  exact (hb.comp_tendsto (hf.continuousAt.tendsto.prodMk_nhds ht)).trans_isLittleO
    (isLittleO_sub_cut hf)

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {u : (ι → ℝ) → κ → ℝ} {v : (κ → ℝ) → E}

theorem cut_comp_outer (hv : ContDiffAt ℝ n v 0) (hu : ContDiffAt ℝ n u 0) (h : u 0 = 0) :
    cut n (fun x => v (u x)) = cut n (fun x => cut n v (u x)) := by
  by_cases hn : n = 0
  · subst n; ext; simp [h]
  have hv' : ContDiffAt ℝ n v (u 0) := h.symm ▸ hv
  apply (cut_congr_iff (hv'.comp _ hu) (isPoly_cut.contDiffAt.comp _ hu)).mpr
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt, h] using hu.continuousAt
  have hb : u =O[𝓝 0] fun x => x := by
    simpa [h] using (hu.differentiableAt (by exact_mod_cast hn)).isBigO_sub
  exact ((isLittleO_sub_cut hv).comp_tendsto ht).trans_isBigO (hb.norm_norm.pow n)

theorem cut_comp (hv : ContDiffAt ℝ n v 0) (hu : ContDiffAt ℝ n u 0) (h : u 0 = 0) :
    cut n (fun x => v (u x)) = cut n (fun x => cut n v (cut n u x)) :=
  (cut_comp_outer hv hu h).trans (cut_comp_inner isPoly_cut.contDiffAt hu)

end Alg

/-! ## 5. Simplex interpolation

Polynomials of degree ≤ n are determined by their values at integer
nodes on the standard simplex of side n, indexed by multi-indices.
We give explicit Lagrange polynomials and recover coefficients by
linear combinations, also in scaled versions.

* `node s i` is the exponent of `i` in `s`.
* `lagrange n t` is one at node `t`, zero at the other nodes through `n`.
* `dual n s t` is its coefficient at `s`.
* `interp n a` is the polynomial with node values `a t`.
* `IsPoly.coeff_eq_sum`: coefficient as sum over nodes.
-/

section Nodes

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ} {s t : Multiset ι} {f g : (ι → ℝ) → E} {x : ι → ℝ}

/-- Integer node. -/
def node (s : Multiset ι) (i : ι) : ℝ := s.count i

/-- `x` choose `m`. -/
def binPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range m, (m - j : ℝ)⁻¹ * (x - j)

/-- Simplex Lagrange basis (for `s.card ≤ n`). -/
def lagrange (n : ℕ) (s : Multiset ι) (x : ι → ℝ) : ℝ :=
  (∏ i, binPoly (s.count i) (x i)) *
    binPoly (n - s.card) (n - ∑ i, x i)

/-- Weights recovering coefficient `s` from node values. -/
def dual (n : ℕ) (s t : Multiset ι) : ℝ := coeff (lagrange n t) s

/-- Interpolate given node data. -/
def interp (n : ℕ) (a : Multiset ι → E) (x : ι → ℝ) : E :=
  ∑ t ∈ through ι n, lagrange n t x • a t

/-! ### Nodes -/

omit [Fintype ι] in
@[simp] theorem node_empty : node (0 : Multiset ι) = 0 := by ext; simp [node]

omit [Fintype ι] in
theorem node_nonneg (s : Multiset ι) (i : ι) : 0 ≤ node s i := Nat.cast_nonneg _

theorem sum_node (s : Multiset ι) : ∑ i, node s i = s.card := by
  simp [node, ← Nat.cast_sum]

theorem norm_node_le (s : Multiset ι) : ‖node s‖ ≤ s.card := by
  rw [← sum_node]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => node_nonneg s i)).mpr
  intro i
  rw [Real.norm_of_nonneg (node_nonneg s i)]
  exact Finset.single_le_sum (fun i _ => node_nonneg s i) (Finset.mem_univ _)

@[simp] theorem binPoly_self (m : ℕ) : binPoly m m = 1 :=
  Finset.prod_eq_one fun j hj =>
    inv_mul_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_range.mp hj).ne'))

theorem binPoly_zero {k m : ℕ} (h : k < m) : binPoly m k = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

theorem lagrange_node_self (hs : s.card ≤ n) : lagrange n s (node s) = 1 := by
  rw [lagrange, sum_node, ← Nat.cast_sub hs]
  simp [node]

theorem lagrange_node (ht : t.card ≤ n) :
    lagrange n s (node t) = if s = t then 1 else 0 := by
  split
  · subst s; exact lagrange_node_self ht
  · rename_i h
    rw [lagrange, sum_node, ← Nat.cast_sub ht]
    by_cases hst : s ≤ t
    · have : s.card < t.card := lt_of_not_ge fun he => h (Multiset.eq_of_le_of_card_le hst he)
      rw [binPoly_zero (by omega), mul_zero]
    · rw [Multiset.le_iff_count, not_forall] at hst
      obtain ⟨i, hi⟩ := hst
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      exact binPoly_zero (lt_of_not_ge hi)

theorem isPoly_binPoly {f : (ι → ℝ) → ℝ} (hf : IsPoly 1 f) (m : ℕ) :
    IsPoly m (fun x => binPoly m (f x)) := by
  unfold binPoly
  simpa using IsPoly.prod (u := Finset.range m)
    (fun j _ => (hf.sub (.const (j : ℝ))).const_smul (m - j : ℝ)⁻¹)

theorem isPoly_lagrange (hs : s.card ≤ n) : IsPoly n (lagrange n s) := by
  have h : IsPoly 1 (fun x : ι → ℝ => n - ∑ i, x i) :=
    .sub (.const _) (.sum fun i _ => .proj i)
  have h' := (IsPoly.prod (u := Finset.univ)
    (fun i _ => isPoly_binPoly (.proj i) (s.count i))).mul (isPoly_binPoly h (n - s.card))
  rw [sum_count, Nat.add_sub_of_le hs] at h'
  exact h'

variable {a : Multiset ι → E}

theorem isPoly_interp : IsPoly n (interp n a) :=
  .sum fun _ hs => (isPoly_lagrange (mem_through.mp hs)).smul_const _

theorem interp_node (hs : s.card ≤ n) : interp n a (node s) = a s := by
  simp [interp, lagrange_node hs, hs]

theorem coeff_interp :
    coeff (interp n a) s = ∑ t ∈ through ι n, dual n s t • a t := by
  unfold interp
  rw [coeff_sum]
  · exact Finset.sum_congr rfl fun t ht =>
      coeff_smul_const (isPoly_lagrange (mem_through.mp ht)).contDiffAt _
  · exact fun t ht => ((isPoly_lagrange (mem_through.mp ht)).smul_const _).contDiffAt

/-! ### The dual identity -/

private theorem reverse_inverse {α : Type*} [DecidableEq α] (S : Finset α)
    (a b : α → α → ℝ)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∑ k ∈ S, a i k * b k j = if i = j then 1 else 0) :
    ∀ i ∈ S, ∀ j ∈ S, ∑ k ∈ S, b i k * a k j = if i = j then 1 else 0 := by
  let m (q : α → α → ℝ) : Matrix S S ℝ := Matrix.of fun i j => q i j
  have iff (p q : α → α → ℝ) : m p * m q = 1 ↔
      ∀ i ∈ S, ∀ j ∈ S, ∑ k ∈ S, p i k * q k j = if i = j then 1 else 0 := by
    rw [← Matrix.ext_iff]
    simp [Matrix.mul_apply, m, Matrix.one_apply, ← Finset.sum_attach S]
  exact (iff b a).mp (mul_eq_one_comm.mp ((iff a b).mpr h))

theorem sum_dual_mon (hs : s.card ≤ n) (ht : t.card ≤ n) :
    ∑ u ∈ through ι n, dual n s u * mon t (node u) = if s = t then 1 else 0 := by
  refine reverse_inverse _ (fun u t => mon t (node u)) _ ?_ _ (mem_through.mpr hs)
    _ (mem_through.mpr ht)
  intro i hi j hj
  calc
    _ = lagrange n j (node i) := ((isPoly_lagrange (mem_through.mp hj)).eq_sum _).symm
    _ = _ := by
      rw [lagrange_node (mem_through.mp hi)]
      simp only [eq_comm]

theorem dual_zero (hs : n < s.card) (ht : t.card ≤ n) : dual n s t = 0 :=
  (isPoly_lagrange ht).coeff_zero hs

theorem IsPoly.coeff_eq_sum (hf : IsPoly n f) (s : Multiset ι) :
    coeff f s = ∑ t ∈ through ι n, dual n s t • f (node t) := by
  by_cases hs : s.card ≤ n
  · conv_rhs => arg 2; ext t; rw [hf.eq_sum (node t)]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ t ∈ through ι n, (if s = t then (1 : ℝ) else 0) • coeff f t := by simp [hs]
      _ = _ := Finset.sum_congr rfl fun t ht => by
        rw [← sum_dual_mon hs (mem_through.mp ht), Finset.sum_smul]
  · have h := lt_of_not_ge hs
    rw [hf.coeff_zero h, Finset.sum_eq_zero]
    exact fun t ht => by rw [dual_zero h (mem_through.mp ht), zero_smul]

theorem IsPoly.interp_eq (hf : IsPoly n f) : interp n (fun t => f (node t)) = f :=
  isPoly_interp.ext hf fun s _ => coeff_interp.trans (hf.coeff_eq_sum s).symm

theorem IsPoly.ext_node (hf : IsPoly n f) (hg : IsPoly n g)
    (h : ∀ s : Multiset ι, s.card ≤ n → f (node s) = g (node s)) : f = g := by
  refine hf.ext hg fun s _ => ?_
  rw [hf.coeff_eq_sum, hg.coeff_eq_sum]
  exact Finset.sum_congr rfl fun t ht => by rw [h t (mem_through.mp ht)]

/-! ### Rescaling -/

theorem IsPoly.diag (hf : IsPoly n f) (w : ι → ℝ) : IsPoly n (fun x => f (w * x)) :=
  IsPolyOn.diag w hf

theorem IsPoly.scale (hf : IsPoly n f) (r : ℝ) : IsPoly n (fun x => f (r • x)) :=
  hf.diag (fun _ => r)

theorem IsPoly.sum_dual_diag (hf : IsPoly n f) (w : ι → ℝ) (s : Multiset ι) :
    ∑ t ∈ through ι n, dual n s t • f (w * node t) = powMon s w • coeff f s :=
  ((hf.diag w).coeff_eq_sum s).symm.trans (coeff_diag w hf.contDiffAt)

theorem IsPoly.sum_dual_scale (hf : IsPoly n f) (r : ℝ) (s : Multiset ι) :
    ∑ t ∈ through ι n, dual n s t • f (r • node t) = r ^ s.card • coeff f s :=
  ((hf.scale r).coeff_eq_sum s).symm.trans (coeff_scale r hf.contDiffAt)

theorem sum_dual_cut (f : (ι → ℝ) → E) (r : ℝ) (hs : s.card ≤ n) :
    ∑ t ∈ through ι n, dual n s t • cut n f (r • node t) = r ^ s.card • coeff f s :=
  (isPoly_cut.sum_dual_scale r s).trans (by rw [coeff_cut, ite_eq_left hs])

end Nodes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor
