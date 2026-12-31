module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic.Helpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial dial

A single natural number parameter in a family of WKB programs. We vary it
to extract selection rules on coefficients. It is important that this works
**without** having to run the program at continuously varying parameters,
or analytically extend the operators in the dial parameter.

* `PolyAt`: restricted power series behavior in a natural-number parameter,
  using only uniform polynomial approximation. Singles out the tangent,
  which is unique even though we only have samples on the naturals.
* `LinkMap`: quantitative linear operation, through which one can push tangents.
* `Dial`, `Twist`: a rule connecting the tangent with a derivation on
  multivariate series: Euler-like, or differentiation in one of the variables.

See also `Logic.API` for context.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc Raw Polynomial Filter

variable [Zoom] {X Y : Type} {U : Set X} {V : Set Y}

structure PolyAt (U : Set X) (f : ℕ → X → KC) (y : X → KC) : Prop where
  bounded : ∃ p : ℝ, (∀ n, PriceOn U p (f n)) ∧ PriceOn U p y
  approx : ∀ p : ℝ, ∃ N : ℕ, ∀ x ∈ U, ∃ P : Polynomial KC, P.natDegree ≤ N ∧
    (∀ n : ℕ, Price p (f n x - P.eval (n : KC))) ∧ Price p (y x - P.coeff 1)

/-- A bounded linear map on an admissible class. -/
structure LinkMap (U : Set X) (V : Set Y)
    (S : (X → KC) → Prop) (J : (X → KC) → Y → KC) : Prop where
  zero : S 0
  add {f g} : S f → S g → S (f + g)
  smul (c : KC) {f} : S f → S (c • f)
  map_add {f g} : S f → S g → Set.EqOn (J (f + g)) (J f + J g) V
  map_smul (c : KC) {f} : S f → Set.EqOn (J (c • f)) (c • J f) V
  price : ∃ w : ℝ, ∀ ⦃f p⦄, S f → PriceOn U p f → PriceOn V (p - w) (J f)

structure Dial (σ : Type) where
  raise : MI σ
  rate : MI σ → KC
  rate_add (i j) : rate (i + j) = rate i + rate j
  le {i} : rate i ≠ 0 → raise ≤ i

/-- Dial tangent rule, through a degree set. -/
def Twist {σ : Type} (τ : Dial σ) (D : Set (MI σ)) (U : Set X)
    (f : ℕ → Series σ (X → KC)) : Prop :=
  ∀ ⦃i⦄, i + τ.raise ∈ D →
    PolyAt U (fun n => f n i) (τ.rate (i + τ.raise) • f 0 (i + τ.raise))

namespace PolyAt

/-! ### Algebra -/

variable {f g : ℕ → X → KC} {y z : X → KC}

theorem congr (h : PolyAt U f y) (hf : ∀ n, Set.EqOn (f n) (g n) U) (hy : Set.EqOn y z U) :
    PolyAt U g z where
  bounded := by
    obtain ⟨p, hp, hy'⟩ := h.bounded
    exact ⟨p, fun n => (hp n).congr (hf n), hy'.congr hy⟩
  approx p := by
    obtain ⟨N, hN⟩ := h.approx p
    refine ⟨N, fun x hx => ?_⟩
    simpa only [hf _ hx, hy hx] using hN x hx

theorem comp {a : Y → X} (h : PolyAt U f y) (ha : Set.MapsTo a V U) :
    PolyAt V (fun n x => f n (a x)) (fun x => y (a x)) where
  bounded :=
    let ⟨p, hf, hy⟩ := h.bounded
    ⟨p, fun n _ hx => hf n _ (ha hx), fun _ hx => hy _ (ha hx)⟩
  approx p :=
    let ⟨N, hN⟩ := h.approx p
    ⟨N, fun _ hx => hN _ (ha hx)⟩

theorem mono {U' : Set X} (h : PolyAt U f y) (hs : U' ⊆ U) : PolyAt U' f y :=
  h.comp (a := id) hs

theorem const (hy : ∃ p, PriceOn U p y) : PolyAt U (fun _ => y) 0 where
  bounded :=
    let ⟨p, hp⟩ := hy
    ⟨p, fun _ => hp, .zero⟩
  approx _ := ⟨0, fun x _ => ⟨C (y x), by simp⟩⟩

theorem zero : PolyAt U 0 0 :=
  const ⟨0, .zero⟩

theorem one : PolyAt U 1 0 :=
  const ⟨0, fun _ _ => Price.one⟩

theorem nat : PolyAt U (fun n _ => (n : KC)) 1 where
  bounded := ⟨0, fun n _ _ => .natCast n, fun _ _ => Price.one⟩
  approx _ := ⟨1, fun _ _ => ⟨Polynomial.X, by simp⟩⟩

theorem neg (h : PolyAt U f y) : PolyAt U (-f) (-y) where
  bounded :=
    let ⟨p, hf, hy⟩ := h.bounded
    ⟨p, fun n => (hf n).neg, hy.neg⟩
  approx p := by
    obtain ⟨N, hN⟩ := h.approx p
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨P, d, v, l⟩ := hN x hx
    refine ⟨-P, by simpa only [natDegree_neg], fun n => ?_, ?_⟩
    · rw [eval_neg, Pi.neg_apply, Pi.neg_apply, ← neg_sub']
      exact (v n).neg
    · rw [coeff_neg, Pi.neg_apply, ← neg_sub']
      exact l.neg

theorem add (h : PolyAt U f y) (k : PolyAt U g z) : PolyAt U (f + g) (y + z) where
  bounded :=
    let ⟨p, hf, hy⟩ := h.bounded
    let ⟨q, hg, hz⟩ := k.bounded
    ⟨min p q, fun n => ((hf n).mono (min_le_left ..)).add ((hg n).mono (min_le_right ..)),
      (hy.mono (min_le_left ..)).add (hz.mono (min_le_right ..))⟩
  approx p := by
    obtain ⟨N, hN⟩ := h.approx p
    obtain ⟨M, hM⟩ := k.approx p
    refine ⟨max N M, fun x hx => ?_⟩
    obtain ⟨P, d, v, l⟩ := hN x hx
    obtain ⟨Q, d', v', l'⟩ := hM x hx
    refine ⟨P + Q, (natDegree_add_le ..).trans (max_le_max d d'), fun n => ?_, ?_⟩
    · rw [eval_add, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact (v n).add (v' n)
    · rw [coeff_add, Pi.add_apply, add_sub_add_comm]
      exact l.add l'

theorem sub (h : PolyAt U f y) (k : PolyAt U g z) : PolyAt U (f - g) (y - z) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem sum {I : Type} {s : Finset I} {f : I → ℕ → X → KC} {y : I → X → KC}
    (h : ∀ i ∈ s, PolyAt U (f i) (y i)) :
    PolyAt U (∑ i ∈ s, f i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (U := U)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem price_product {a b c d : KC} {p q r : ℝ}
    (ha : Price p a) (hb : Price q b)
    (hc : Price (max p (r - q)) (a - c)) (hd : Price (max q (r - p)) (b - d)) :
    Price r (a * b - c * d) := by
  have hc' : Price p c := by
    simpa only [sub_sub_cancel] using ha.sub (hc.mono (le_max_left ..))
  apply Price.sub_trans (b := c * b)
  · rw [← sub_mul]
    exact ((hc.mono (le_max_right ..)).mul hb).mono (by rw [sub_add_cancel])
  · rw [← mul_sub]
    exact (hc'.mul (hd.mono (le_max_right ..))).mono (by rw [add_sub_cancel])

private theorem first_mul (P Q : Polynomial KC) :
    (P * Q).coeff 1 = P.coeff 1 * Q.eval ((0 : ℕ) : KC) + P.eval ((0 : ℕ) : KC) * Q.coeff 1 := by
  have e : Finset.antidiagonal (1 : ℕ) = {(1, 0), (0, 1)} := by decide
  rw [coeff_mul, e, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [coeff_zero_eq_eval_zero, Nat.cast_zero]

theorem mul (h : PolyAt U f y) (k : PolyAt U g z) :
    PolyAt U (f * g) (y * g 0 + f 0 * z) := by
  obtain ⟨p, hf, hy⟩ := h.bounded
  obtain ⟨q, hg, hz⟩ := k.bounded
  constructor
  · exact ⟨p+q, fun n _ hx => (hf n _ hx).mul (hg n _ hx),
      fun _ hx => ((hy _ hx).mul (hg 0 _ hx)).add ((hf 0 _ hx).mul (hz _ hx))⟩
  intro r
  obtain ⟨N, hN⟩ := h.approx (max p (r - q))
  obtain ⟨M, hM⟩ := k.approx (max q (r - p))
  refine ⟨N+M, fun x hx => ?_⟩
  obtain ⟨P, d, v, l⟩ := hN x hx
  obtain ⟨Q, d', v', l'⟩ := hM x hx
  refine ⟨P * Q, natDegree_mul_le.trans (add_le_add d d'), fun n => ?_, ?_⟩
  · rw [eval_mul]
    exact price_product (hf n x hx) (hg n x hx) (v n) (v' n)
  · rw [first_mul, Pi.add_apply, add_sub_add_comm]
    exact (price_product (hy x hx) (hg 0 x hx) l (v' 0)).add
      (price_product (hf 0 x hx) (hz x hx) (v 0) l')

theorem pow (h : PolyAt U f y) (m : ℕ) :
    PolyAt U (f ^ m) ((m : X → KC) * f 0 ^ (m-1) * y) := by
  induction m with
  | zero => simpa using one (U := U)
  | succ m ih =>
    rw [pow_succ]
    convert ih.mul h using 1
    rw [Pi.pow_apply]
    cases m <;> simp
    ring

theorem prod {I : Type} [DecidableEq I] {s : Finset I}
    {f : I → ℕ → X → KC} {y : I → X → KC} (h : ∀ i ∈ s, PolyAt U (f i) (y i)) :
    PolyAt U (∏ i ∈ s, f i) (∑ i ∈ s, y i * ∏ j ∈ s.erase i, f j 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using one (U := U)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.erase_insert hi]
    convert (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) using 1
    rw [Finset.prod_apply, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
    have hij : i ≠ j := by rintro rfl; exact hi hj
    rw [Finset.erase_insert_of_ne hij,
      Finset.prod_insert (fun he => hi (Finset.mem_of_mem_erase he)), mul_left_comm]

theorem close (h : ∀ p : ℝ, ∃ g z, PolyAt U g z ∧ (∀ n, PriceOn U p (f n - g n)) ∧
    PriceOn U p (y - z)) : PolyAt U f y where
  bounded := by
    obtain ⟨g, z, hg, he, hl⟩ := h 0
    obtain ⟨q, hf, hy⟩ := hg.bounded
    refine ⟨min 0 q, fun n => ?_, ?_⟩
    · simpa only [sub_add_cancel] using
        ((he n).mono (min_le_left 0 q)).add ((hf n).mono (min_le_right ..))
    · simpa only [sub_add_cancel] using
        (hl.mono (min_le_left 0 q)).add (hy.mono (min_le_right ..))
  approx p := by
    obtain ⟨g, z, hg, he, hl⟩ := h p
    obtain ⟨N, hN⟩ := hg.approx p
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨P, d, v, l⟩ := hN x hx
    exact ⟨P, d, fun n => (he n x hx).sub_trans (v n), (hl x hx).sub_trans l⟩

theorem lim {v : ℕ → ℕ → X → KC} {w : ℕ → X → KC}
    (h : ∀ k, PolyAt U (v k) (w k))
    (hv : ∀ p, ∀ᶠ k in atTop, ∀ n, PriceOn U p (v k n - f n))
    (hw : ∀ p, ∀ᶠ k in atTop, PriceOn U p (w k - y)) :
    PolyAt U f y := by
  apply close
  intro p
  obtain ⟨k, hk, hl⟩ := ((hv p).and (hw p)).exists
  exact ⟨_, _, h k, fun n => (hk n).sub_symm, hl.sub_symm⟩

/-! ### Interpolation criterion

Use the grid of naturals of size `N`. Its Lagrange weights (both
prediction of any value and recovery of the tangent) have unit
price or better since built over the standard scalars.
-/

private def interp (N : ℕ) (a : ℕ → KC) : Polynomial KC :=
  Lagrange.interpolate (Finset.range N) Nat.cast a

private def row (P : Polynomial KC) : Option ℕ → KC
  | none => P.coeff 1
  | some n => P.eval (n : KC)

private def weight (N : ℕ) (o : Option ℕ) (i : ℕ) : KC :=
  row (Lagrange.basis (Finset.range N) Nat.cast i) o

private theorem price_weight (N o i) : Price 0 (weight N o i) := by
  let P := Lagrange.basis (Finset.range N) (Nat.cast : ℕ → ℂ) i
  have e : Lagrange.basis (Finset.range N) Nat.cast i = P.map KC.complex := by
    simp only [P, Lagrange.basis, Lagrange.basisDivisor, Polynomial.map_prod,
      Polynomial.map_mul, map_C, map_inv₀, map_sub KC.complex, map_natCast KC.complex,
      Polynomial.map_sub, map_X]
  unfold weight
  rw [e]
  cases o with
  | none =>
    rw [row, coeff_map]
    exact .complex _
  | some n =>
    rw [row, ← map_natCast KC.complex, eval_map_apply]
    exact .complex _

private theorem row_interp (N a o) :
    row (interp N a) o = ∑ i ∈ Finset.range N, weight N o i * a i := by
  rw [interp, Lagrange.interpolate_apply]
  cases o
  · simp only [row, finsetSum_coeff, coeff_C_mul, weight]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · simp only [row, eval_finsetSum, eval_mul, eval_C, weight]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..

private def out (f : ℕ → X → KC) (y : X → KC) : Option ℕ → X → KC
  | none => y
  | some n => f n

private theorem stencil (h : PolyAt U f y) (p : ℝ) :
    ∀ᶠ N in atTop, ∀ o, PriceOn U p
      (out f y o - ∑ i ∈ Finset.range N, weight N o i • f i) := by
  obtain ⟨M, hM⟩ := h.approx p
  filter_upwards [eventually_gt_atTop M] with N hN
  intro o x hx
  obtain ⟨P, d, v, l⟩ := hM x hx
  apply Price.sub_trans (b := row P o)
  · cases o
    · exact l
    · exact v _
  have e : P = interp N (fun i => P.eval (i : KC)) := by
    apply Lagrange.eq_interpolate Nat.cast_injective.injOn
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (d.trans_lt hN))
  rw [e, row_interp, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, ← mul_sub]
  simpa only [zero_add] using (price_weight N o i).mul (v i).sub_symm

private theorem of_stencil
    (b : ∃ p, (∀ n, PriceOn U p (f n)) ∧ PriceOn U p y)
    (h : ∀ p, ∃ N, ∀ o, PriceOn U p
      (out f y o - ∑ i ∈ Finset.range N, weight N o i • f i)) :
    PolyAt U f y where
  bounded := b
  approx p := by
    obtain ⟨N, hN⟩ := h p
    refine ⟨N, fun x hx => ?_⟩
    let P := interp N (fun i => f i x)
    have t (o) : Price p (out f y o x - row P o) := by
      rw [row_interp]
      simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hN o x hx
    refine ⟨P, natDegree_le_iff_degree_le.mpr (le_of_lt ?_), fun n => t (some n), t none⟩
    rw [← Finset.card_range N]
    exact Lagrange.degree_interpolate_lt _ Nat.cast_injective.injOn

theorem price (h : PolyAt U f y) {p : ℝ} (hf : ∀ n, PriceOn U p (f n)) :
    PriceOn U p y := by
  obtain ⟨N, hN⟩ := (h.stencil p).exists
  intro x hx
  have t : Price p ((∑ i ∈ Finset.range N, weight N none i • f i) x) := by
    rw [Finset.sum_apply]
    refine Price.sum fun i _ => ?_
    simpa only [Pi.smul_apply, smul_eq_mul, zero_add] using
      (price_weight N none i).mul (hf i x hx)
  simpa only [Pi.sub_apply, sub_add_cancel, out] using (hN none x hx).add t

theorem uniq (h : PolyAt U f y) (k : PolyAt U f z) : Set.EqOn y z U := by
  intro x hx
  exact eq_of_price fun _ => (h.sub k).price (by rw [sub_self]; exact fun _ => .zero) x hx

theorem cover {I : Type} [Finite I] {V : I → Set Y} {e : I → Y → X}
    (h : ∀ i, PolyAt (V i) (fun n t => f n (e i t)) (fun t => y (e i t)))
    (hc : ∀ x ∈ U, ∃ i, x ∈ e i '' V i) :
    PolyAt U f y where
  bounded := by
    choose p hf hy using fun i => (h i).bounded
    obtain ⟨q, hq⟩ := (Set.finite_range p).bddBelow
    refine ⟨q, fun n x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨i, t, ht, rfl⟩ := hc x hx
      exact (hf i n t ht).mono (hq ⟨i, rfl⟩)
    · obtain ⟨i, t, ht, rfl⟩ := hc x hx
      exact (hy i t ht).mono (hq ⟨i, rfl⟩)
  approx p := by
    choose N hN using fun i => (h i).approx p
    obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
    refine ⟨M, fun x hx => ?_⟩
    obtain ⟨i, t, ht, rfl⟩ := hc x hx
    obtain ⟨P, d, v, l⟩ := hN i t ht
    exact ⟨P, d.trans (hM ⟨i, rfl⟩), v, l⟩

end PolyAt

/-! ### Bounded linear maps -/

variable {S : (X → KC) → Prop} {J : (X → KC) → Y → KC}

namespace LinkMap

variable (L : LinkMap U V S J)
include L

theorem map_zero : Set.EqOn (J 0) 0 V := by
  simpa using L.map_smul 0 L.zero

theorem neg {f} (hf : S f) : S (-f) := by
  simpa using L.smul (-1) hf

theorem sub {f g} (hf : S f) (hg : S g) : S (f - g) := by
  rw [sub_eq_add_neg]
  exact L.add hf (L.neg hg)

theorem map_neg {f} (hf : S f) : Set.EqOn (J (-f)) (-J f) V := by
  simpa using L.map_smul (-1) hf

theorem map_sub {f g} (hf : S f) (hg : S g) : Set.EqOn (J (f - g)) (J f - J g) V := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact (L.map_add hf (L.neg hg)).trans (fun _ ht => congrArg (_ + ·) (L.map_neg hg ht))

theorem sum {I : Type} {s : Finset I} {f : I → X → KC} (h : ∀ i ∈ s, S (f i)) :
    S (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => L.add) L.zero h

theorem map_sum {I : Type} {s : Finset I} {f : I → X → KC} (h : ∀ i ∈ s, S (f i)) :
    Set.EqOn (J (∑ i ∈ s, f i)) (∑ i ∈ s, J (f i)) V := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using L.map_zero
  | @insert i s hi ih =>
    have hs := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (L.map_add (h i (Finset.mem_insert_self ..)) (L.sum hs)).trans
      (fun _ ht => congrArg (_ + ·) (ih hs ht))

end LinkMap

namespace PolyAt

variable {f : ℕ → X → KC} {y : X → KC}

theorem map (h : PolyAt U f y) (L : LinkMap U V S J)
    (hf : ∀ n, S (f n)) (hy : S y) :
    PolyAt V (fun n => J (f n)) (J y) := by
  obtain ⟨w, hw⟩ := L.price
  apply of_stencil
  · obtain ⟨p, v, l⟩ := h.bounded
    exact ⟨_, fun n => hw (hf n) (v n), hw hy l⟩
  intro p
  obtain ⟨N, hN⟩ := (h.stencil (p + w)).exists
  refine ⟨N, fun o => ?_⟩
  have e : out (fun n => J (f n)) (J y) o = J (out f y o) := by cases o <;> rfl
  rw [e]
  have ho : S (out f y o) := by cases o; exact hy; exact hf _
  have hs := fun i (_ : i ∈ Finset.range N) => L.smul (weight N o i) (hf i)
  have a := hw (L.sub ho (L.sum hs)) (hN o)
  rw [add_sub_cancel_right] at a
  refine a.congr (fun t ht => ?_)
  rw [L.map_sub ho (L.sum hs) ht, Pi.sub_apply, Pi.sub_apply, L.map_sum hs ht,
    Finset.sum_apply, Finset.sum_apply]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => L.map_smul _ (hf i) ht)

/-! ### Two analytic operations -/

theorem invNear (h : PolyAt U f y) {e : ℝ} (he : 0 < e)
    (ht : ∀ n x, x ∈ U → Price e (f n x - 1)) :
    PolyAt U f⁻¹ (-y / (f 0)^2) := by
  have low (n x) (hx : x ∈ U) : Low 0 (f n x) := by
    simpa only [sub_sub_cancel] using
      ExactPrice.one.low.sub ((ht n x hx).sub_symm.high he)
  have hy : PriceOn U e y := by
    simpa only [sub_zero] using (h.sub one).price ht
  have loop (m : ℕ) : ∃ g z, PolyAt U g z ∧
      (∀ n, PriceOn U (m*e) ((f n)⁻¹ - g n)) ∧ PriceOn U (m*e) (-y / (f 0)^2 - z) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      refine ⟨0, 0, zero, fun n x hx => ?_, ?_⟩
      · simpa using (low n x hx).inv
      · rw [sub_zero]
        intro x hx
        have p := ((hy x hx).mono he.le).neg.mul ((low 0 x hx).inv.pow 2)
        rw [Pi.div_apply, Pi.pow_apply, Pi.neg_apply, div_eq_mul_inv, ← inv_pow]
        simpa only [neg_zero, mul_zero, add_zero] using p
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      obtain ⟨g, z, k, v, l⟩ := ih
      refine ⟨_, _, one.add (k.mul (one.sub h)), fun n x hx => ?_, fun x hx => ?_⟩
      · convert (v n x hx).mul (ht n x hx).sub_symm using 1
        change (f n x)⁻¹ - (1 + g n x * (1 - f n x)) = ((f n x)⁻¹ - g n x) * (1 - f n x)
        have := (low n x hx).ne_zero
        field_simp
        ring
      · convert ((l x hx).mul (ht 0 x hx).sub_symm).sub ((v 0 x hx).mul (hy x hx)) using 1
        simp only [zero_add, zero_sub, Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Pi.add_apply,
          Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.inv_apply]
        have := (low 0 x hx).ne_zero
        field_simp
        ring
  apply close
  intro p
  obtain ⟨m, hm⟩ := exists_nat_gt (p / e)
  have hle := ((div_lt_iff₀ he).mp hm).le
  obtain ⟨g, z, k, v, l⟩ := loop m
  exact ⟨g, z, k, fun n => (v n).mono hle, l.mono hle⟩

variable [ArcTheory]

theorem of_arc {e q : ℝ} {a : X → K → KC} {ν : X → K}
    (ha : ∀ x ∈ U, Arc (a x)) (hb : ∀ x ∈ U, ∀ t ∈ delta, Price q (a x t))
    (he : 0 < e) (hn : PriceOn U e ν) :
    PolyAt U (fun n x => a x (n * ν x)) (fun x => ν x • coeffZ (a x) 1) := by
  have small (n : ℕ) (x) (hx : x ∈ U) : Price e (n * ν x) := by
    simpa only [zero_add] using (Price.natCast n).mul (hn x hx)
  constructor
  · exact ⟨q, fun n x hx => hb x hx _ (mem_delta.mpr ((small n x hx).high he)),
      fun x hx => ((hn x hx).smul ((ha x hx).price_coeffZ (hb x hx) 1)).mono
        (le_add_of_nonneg_left he.le)⟩
  intro p
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((p-q) / e))
  have d : 1 < N := by exact_mod_cast (lt_of_le_of_lt (le_max_left ..) hN)
  have budget : p ≤ q + N*e :=
    sub_le_iff_le_add'.mp ((div_le_iff₀ he).mp ((le_max_right ..).trans hN.le))
  refine ⟨N, fun x hx => ⟨∑ i ∈ Finset.range N, monomial i ((ν x)^i • coeffZ (a x) i),
    ?_, fun n => ?_, ?_⟩⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun _ hi =>
      (natDegree_monomial_le _).trans (Finset.mem_range.mp hi).le
  · convert ((ha x hx).price_sub_sum_range (hb x hx) he (small n x hx) N).mono budget using 1
    rw [eval_finsetSum]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [eval_monomial, mul_pow, mul_smul, mul_comm, KC.smul_def ((n : K) ^ i),
      KC.ofK_pow, KC.ofK_natCast]
  · simp [finsetSum_coeff, coeff_monomial, d]

theorem wave_nat [ElemTheory] {e : ℝ} {ν : X → K} (he : 0 < e) (hn : PriceOn U e ν) :
    PolyAt U (fun n x => KC.wave (n * ν x))
      (fun x => 2 * (K.pi : KC) * KC.I * ν x) := by
  have ha : Arc KC.wave := Arc.id.wave (fun t ht => by
    simpa using (mem_delta.mp ht).price)
  refine (of_arc (fun _ _ => ha) (fun _ _ t _ => .wave t) he hn).congr (fun _ _ _ => rfl) ?_
  intro x _
  dsimp only
  rw [coeffZ_one, HasDifZ.id.wave.difZ, KC.wave_zero, KC.ofK_one, KC.smul_def]
  ring

end PolyAt

/-! ## Series -/

variable {σ : Type}

namespace Dial

variable (τ : Dial σ)

@[simp] theorem rate_zero : τ.rate 0 = 0 :=
  (left_eq_add.mp (by simpa only [add_zero] using τ.rate_add 0 0))

variable {R : Type}

def derive [SMul KC R] (f : Series σ R) : Series σ R :=
  ⟨fun i => τ.rate (i + τ.raise) • f (i + τ.raise)⟩

theorem derive_apply [SMul KC R] (f : Series σ R) (i) :
    τ.derive f i = τ.rate (i + τ.raise) • f (i + τ.raise) := rfl

variable [Finite σ] [CommSemiring R] [Algebra KC R]

-- Same shift trick as Series.lower_mul.

private theorem shift_der (f : Series σ R) (i) :
    (Series.single τ.raise (1 : R) * τ.derive f) i = τ.rate i • f i := by
  classical
  rw [Series.single_mul_apply]
  split
  next h => rw [one_mul, derive_apply, tsub_add_cancel_of_le h]
  next h =>
    have : τ.rate i = 0 := by_contradiction (fun h' => h (τ.le h'))
    rw [this, zero_smul]

theorem derive_mul (f g : Series σ R) :
    τ.derive (f * g) = τ.derive f * g + f * τ.derive g := by
  suffices h : Series.single τ.raise (1 : R) * τ.derive (f * g) =
      Series.single τ.raise (1 : R) * (τ.derive f * g + f * τ.derive g) by
    classical
    apply Series.ext; intro i
    have e (a : Series σ R) : (Series.single τ.raise (1 : R) * a) (i + τ.raise) = a i := by
      rw [Series.single_mul_apply, ite_eq_left le_add_self, one_mul, add_tsub_cancel_right]
    rw [← e, h, e]
  rw [mul_add, ← mul_assoc, mul_left_comm _ f]
  apply Series.ext; intro i
  rw [shift_der, Series.mul_apply, Series.add_apply, Series.mul_apply _ g, Series.mul_apply f,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [shift_der, shift_der, ← MI.mem_split.mp hk, rate_add, add_smul,
    smul_mul_assoc, mul_smul_comm]

end Dial

namespace Twist

variable {τ : Dial σ} {D : Set (MI σ)} {f g : ℕ → Series σ (X → KC)}

theorem congr (h : Twist τ D U f) (d : MI.Down D)
    (hf : ∀ n i, i ∈ D → Set.EqOn (f n i) (g n i) U) :
    Twist τ D U g := by
  intro i hi
  refine (h hi).congr (fun n => hf n _ (d.mem hi le_self_add)) (fun x hx => ?_)
  rw [Pi.smul_apply, Pi.smul_apply, hf 0 _ hi hx]

theorem comp {a : Y → X} (h : Twist τ D U f) (ha : Set.MapsTo a V U) :
    Twist τ D V (fun n => ⟨fun i t => f n i (a t)⟩) :=
  fun _ hi => (h hi).comp ha

theorem mono {U' : Set X} (h : Twist τ D U f) (hs : U' ⊆ U) :
    Twist τ D U' f :=
  fun _ hi => (h hi).mono hs

theorem through {D' : Set (MI σ)} (h : Twist τ D U f) (hs : D' ⊆ D) :
    Twist τ D' U f :=
  fun _ hi => h (hs hi)

theorem add (h : Twist τ D U f) (k : Twist τ D U g) : Twist τ D U (f + g) := by
  intro i hi
  rw [Pi.add_apply, Series.add_apply, smul_add]
  exact (h hi).add (k hi)

theorem neg (h : Twist τ D U f) : Twist τ D U (-f) := by
  intro i hi
  rw [Pi.neg_apply, Series.neg_apply, smul_neg]
  exact (h hi).neg

theorem sub (h : Twist τ D U f) (k : Twist τ D U g) : Twist τ D U (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem zero : Twist τ D U 0 := by
  intro i hi
  rw [Pi.zero_apply, Series.zero_apply, smul_zero]
  exact PolyAt.zero

theorem sum {I : Type} {s : Finset I} {f : I → ℕ → Series σ (X → KC)}
    (h : ∀ i ∈ s, Twist τ D U (f i)) : Twist τ D U (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem const {r : Series σ (X → KC)} (d : MI.Down D)
    (hb : ∀ i ∈ D, ∃ p, PriceOn U p (r i))
    (hr : ∀ i ∈ D, τ.rate i ≠ 0 → Set.EqOn (r i) 0 U) :
    Twist τ D U (fun _ => r) := by
  intro i hi
  refine (PolyAt.const (hb i (d.mem hi le_self_add))).congr (fun _ _ _ => rfl) ?_
  intro x hx
  by_cases e : τ.rate (i + τ.raise) = 0
  · simp only [e, zero_smul]
  rw [Pi.smul_apply, hr _ hi e hx, Pi.zero_apply, smul_zero]

theorem map (h : Twist τ D U f) (d : MI.Down D) (L : LinkMap U V S J)
    (hf : ∀ n i, i ∈ D → S (f n i)) :
    Twist τ D V (fun n => ⟨fun i => J (f n i)⟩) := by
  intro i hi
  exact ((h hi).map L (fun n => hf n i (d.mem hi le_self_add)) (L.smul _ (hf 0 _ hi))).congr
    (fun _ _ _ => rfl) (L.map_smul _ (hf 0 _ hi))

theorem lim {v : ℕ → ℕ → Series σ (X → KC)} (d : MI.Down D)
    (h : ∀ k, Twist τ D U (v k))
    (hl : ∀ i ∈ D, ∀ p, ∀ᶠ k in atTop, ∀ n, PriceOn U p (v k n i - f n i)) :
    Twist τ D U f := by
  intro i hi
  refine PolyAt.lim (fun k => h k hi) (hl i (d.mem hi le_self_add)) ?_
  intro p
  obtain ⟨q, hq⟩ := exists_price (τ.rate (i + τ.raise))
  filter_upwards [hl _ hi (p-q)] with k hk
  rw [← smul_sub]
  intro x hx
  exact (hq.mul (hk 0 x hx)).mono (by rw [add_sub_cancel])

theorem cover {I : Type} [Finite I] {V : I → Set Y} {e : I → Y → X}
    (h : ∀ i, Twist τ D (V i) (fun n => ⟨fun j t => f n j (e i t)⟩))
    (hc : ∀ x ∈ U, ∃ i, x ∈ e i '' V i) :
    Twist τ D U f :=
  fun _ hj => PolyAt.cover (e := e) (fun i => h i hj) hc

variable [Finite σ]

theorem C {y : X → KC} (hb : ∃ p, PriceOn U p y) :
    Twist τ D U (fun _ => Series.C y) := by
  intro i _
  have he : τ.rate (i + τ.raise) • (Series.C y (i + τ.raise)) = 0 := by
    by_cases e : i + τ.raise = 0
    · rw [e, Dial.rate_zero, zero_smul]
    · rw [Series.C_ne _ e, smul_zero]
  rw [he]
  apply PolyAt.const
  classical
  rw [Series.C_apply]
  split
  · exact hb
  · exact ⟨0, .zero⟩

theorem one : Twist τ D U 1 :=
  C (y := 1) ⟨0, fun _ _ => Price.one⟩

theorem mul (h : Twist τ D U f) (k : Twist τ D U g) (d : MI.Down D) :
    Twist τ D U (f * g) := by
  intro i hi
  change PolyAt _ _ (τ.derive (f 0 * g 0) i)
  rw [Dial.derive_mul, Series.add_apply, Series.mul_apply, Series.mul_apply,
    ← Finset.sum_add_distrib]
  have e : (fun n => (f * g) n i) =
      ∑ j ∈ i.split, (fun n => f n j.1) * fun n => g n j.2 := by
    funext n
    rw [Finset.sum_apply, Pi.mul_apply, Series.mul_apply]
    rfl
  rw [e]
  refine PolyAt.sum fun j hj => ?_
  rw [← MI.mem_split.mp hj] at hi
  exact (h (d.mem hi (add_le_add_left le_self_add _))).mul
    (k (d.mem hi (add_le_add_left le_add_self _)))

theorem pow (h : Twist τ D U f) (d : MI.Down D) (m : ℕ) : Twist τ D U (f ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ m ih => rw [pow_succ]; exact ih.mul h d

theorem prod {I : Type} {s : Finset I} {f : I → ℕ → Series σ (X → KC)}
    (d : MI.Down D) (h : ∀ i ∈ s, Twist τ D U (f i)) : Twist τ D U (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ a b => mul a b d) one h

end Twist

/-! ## Operations on profiles -/

namespace LinkMap

/-- Uniform differentiation on slices. Take `a y := id` for a single global derivative. -/
theorem dif [ArcTheory] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (w q : ℝ) (a : Y → A → X) (b v : Y → A)
    (ha : ∀ y ∈ V, Set.MapsTo (a y) (disc w (b y)) U) (hv : PriceOn V q v) :
    LinkMap U V (fun f => ∀ y ∈ V, Hol (fun t => f (a y t)) (disc w (b y)))
      (fun f y => difZ (fun t => f (a y t)) (b y) (v y)) where
  zero _ _ := .const 0
  add hf hg y hy := (hf y hy).add (hg y hy)
  smul c _ hf y hy := (Hol.const c).mul (hf y hy)
  map_add hf hg y hy := HolAt.difZ_add ⟨w, hf y hy⟩ ⟨w, hg y hy⟩ (v y)
  map_smul c f hf y hy := by
    have h : HolAt (fun t => f (a y t)) (b y) := ⟨w, hf y hy⟩
    simpa only [difZ_const, zero_mul, zero_add, Pi.smul_apply, smul_eq_mul] using
      (HolAt.const c).difZ_mul h (v y)
  price := by
    refine ⟨w-q, fun _ p hf hp y hy => ?_⟩
    rw [show p - (w-q) = p+q-w by ring]
    exact (hf y hy).price_difZ_disc (fun _ ht => hp _ (ha _ hy ht)) (by simp) (hv y hy)

variable [RawTheory]

theorem clockMean (U : Set X) (i : Type) [Finite i] :
    LinkMap (Prod.snd ⁻¹' U : Set (Clock i × X)) U
      (fun f => ∀ x ∈ U, Lifts (fun t => f (t, x))) Clock.mean where
  zero _ _ := LiftsOn.const 0
  add hf hg x hx := (hf x hx).add (hg x hx)
  smul c _ hf x hx := (LiftsOn.const c).mul (hf x hx)
  map_add _ _ x _ := congrFun (Clock.mean_add ..) x
  map_smul c f _ x _ := Clock.mean_map (fun _ => LinearMap.mulLeft K c) f x
  price := ⟨0, fun _ _ hf hp x hx => by
    rw [sub_zero]
    exact clockMean_price (hf x hx) (fun _ => hp _ hx)⟩

variable {α : Type} [LinearOrder α] [Finite α]

theorem before (U : Set X) (ι : α → Type) [∀ a, Finite (ι a)] (s : Set α) :
    LinkMap (Prod.snd ⁻¹' U : Set (Clocks ι × X)) (Prod.snd ⁻¹' U)
      (fun f => ∀ x ∈ U, Lifts (fun θ => f (θ, x))) (Clocks.before s) where
  zero _ _ := LiftsOn.const 0
  add hf hg x hx := (hf x hx).add (hg x hx)
  smul c _ hf x hx := (LiftsOn.const c).mul (hf x hx)
  map_add _ _ z _ := congrFun (Clocks.before_add ..) z
  map_smul c f _ z _ := Clocks.before_map_congr (f := f) (x := z.2)
    (LinearMap.mulLeft K c) (fun _ _ => rfl)
  price := ⟨0, fun _ _ hf hp z hz => by
    rw [sub_zero]
    exact before_price_at (hf z.2 hz) (fun _ => hp _ hz) s z.1⟩

end LinkMap

/-! ## Twisting the WKB solution

With static operators and background at degree zero along the dial,
`Twist` for the inputs propagates to the outputs. Proved by the
whole-series invariant mechanism of `Logic.Helpers`.
-/

structure Homogeneous {Θ : Type} (o : Raw.Ops Θ) (z : Raw.Zone Θ) : Prop where
  smulF (c : KC) {f} : z.saneF f → z.saneF (c • f)
  smulY (c : KC) {f} : z.saneY f → z.saneY (c • f)
  T_smul (c : KC) {f} : z.saneF f → o.T (c • f) = c • o.T f
  C_smul (c : KC) {f} : z.saneY f → o.C (c • f) = c • o.C f

variable {α : Type} {ι : α → Type} {β : Type}

def TwistMat (τ : Dial σ) (D : Set (MI σ)) (f : ℕ → Meter σ ι) : Prop :=
  ∀ i j, Twist τ D Set.univ (fun n => entry (f n) i j)

variable {τ : Dial σ} {D : Set (MI σ)}

namespace TwistMat

variable {f g : ℕ → Meter σ ι}

theorem congr (h : TwistMat τ D f) (d : MI.Down D)
    (e : ∀ n i, i ∈ D → f n i = g n i) : TwistMat τ D g := by
  intro i j
  refine (h i j).congr d (fun n m hm x _ => ?_)
  exact congrArg (fun v => v x i j) (e n m hm)

theorem add (h : TwistMat τ D f) (k : TwistMat τ D g) : TwistMat τ D (f + g) :=
  fun i j => (h i j).add (k i j)

theorem sub (h : TwistMat τ D f) (k : TwistMat τ D g) : TwistMat τ D (f - g) :=
  fun i j => (h i j).sub (k i j)

/-- A linear operation potentially coupling all entries. -/
theorem map (h : TwistMat τ D f) (d : MI.Down D)
    (B : GM ι → Prop) (L : GM ι → GM ι) (w : ℝ)
    (zero : B 0)
    (add : ∀ ⦃a b⦄, B a → B b → B (a+b))
    (smul : ∀ (c : KC) ⦃a⦄, B a → B (c • a))
    (map_add : ∀ ⦃a b⦄, B a → B b → L (a+b) = L a + L b)
    (map_smul : ∀ (c : KC) ⦃a⦄, B a → L (c • a) = c • L a)
    (price : ∀ ⦃a p⦄, B a → Price p a → Price (p-w) (L a))
    (inB : ∀ n m, m ∈ D → B (f n m)) :
    TwistMat τ D (fun n => operate L (f n)) := by
  let packer (v : (Fin 4 × Fin 4) × (Clocks ι × K4) → KC) : GM ι :=
    fun x => Matrix.of fun i j => v ((i,j),x)
  have t : Twist τ D (Set.univ : Set ((Fin 4 × Fin 4) × _))
      (fun n => ⟨fun m z => f n m z.2 z.1.1 z.1.2⟩) :=
    Twist.cover (e := Prod.mk) (fun ij => h ij.1 ij.2) (fun z _ => ⟨z.1,z.2,trivial,rfl⟩)
  intro i j
  have lk : LinkMap Set.univ Set.univ (fun v => B (packer v))
      (fun v x => L (packer v) x i j) :=
    { zero := zero
      add := fun a b => add a b
      smul := fun c _ a => smul c a
      map_add := fun a b x _ => congrArg (fun v => v x i j) (map_add a b)
      map_smul := fun c _ a x _ => congrArg (fun v => v x i j) (map_smul c a)
      price := ⟨w, fun _ _ a ha x _ =>
        price a (fun _ _ _ => ha _ trivial) x i j⟩ }
  exact t.map d lk inB

variable [RawTheory] [Finite α] [∀ a, Finite (ι a)] [LinearOrder α] {w : ℝ}

theorem before (h : TwistMat τ D f) (d : MI.Down D)
    (hf : ∀ n m, m ∈ D → UniformZ w (f n m)) (s : Set α) :
    TwistMat τ D (fun n => operate (Clocks.before s) (f n)) := by
  intro i j
  have t := (h i j).map d (LinkMap.before Set.univ ι s) (fun n m hm x _ =>
    (LiftsOn.id.pair (LiftsOn.const x)).post (uniform_matrix.mp (hf n m hm) i j).lifts)
  exact t.congr d (fun n m _ z _ => (Clocks.before_apply_apply s (f n m) z i j).symm)

theorem proj (h : TwistMat τ D f) (d : MI.Down D)
    (hf : ∀ n m, m ∈ D → UniformZ w (f n m)) (a : α) :
    TwistMat τ D (fun n => operate (Clocks.proj a) (f n)) :=
  ((h.before d hf (Set.Iio a)).sub (h.before d hf (Set.Iic a))).congr d
    (fun n m _ => (Clocks.proj_eq a (f n m)).symm)

end TwistMat

variable [Finite α] [∀ a, Finite (ι a)] [LinearOrder α]

/-- Input conditions to run the dial through the solver using just
one slice (`k`) of the case family. -/
structure Turnstile (F : Frame σ β ι) (L : β → Loom ι) (g : β → Meter σ ι)
    (seed : β → Threads σ ι) (τ : Dial σ) (D : Set (MI σ)) (k : ℕ → β) : Prop where
  ready : Ready F L g seed
  through : D ⊆ F.D
  down : MI.Down D
  loom (n) : L (k n) = L (k 0)
  zone (n) : F.zone (k n) = F.zone (k 0)
  scales (a) : Homogeneous ((L (k 0)).ops a) (F.zone (k 0) a)
  star (n) : g (k n) 0 = g (k 0) 0
  bed : TwistMat τ D (fun n => g (k n))
  seeds (a) : TwistMat τ D (fun n => seed (k n) a)

variable {F : Frame σ β ι} {L : β → Loom ι} {g : β → Meter σ ι}
variable {seed : β → Threads σ ι} {k : ℕ → β}

/-! ### Background checks -/

namespace Ready

variable [RawTheory] (h : Ready F L g seed)
include h

theorem patch_zero (b θ x) : Patch F.w (freeze (g b 0) θ) x where
  nonneg := h.works.width_pos.le
  hol := by
    have hz := h.works.down.zero
    exact ((h.works.master.ok_uniform hz (h.ground.fits.ok hz) b).freeze θ).hol x
  price y _ := (h.ground.star b (θ,y)).price
  symm y _ := (h.ground.star b (θ,y)).symmetric
  pos := by rw [KC.neg_re]; exact neg_pos.mpr (h.ground.star b (θ,x)).negative
  low := by rw [KC.neg_re]; exact (h.ground.star b (θ,x)).lower.neg

theorem C_price (b a) {y : GM ι} (ys : (F.zone b a).saneY y) (yu : UniformZ F.w y)
    {p : ℝ} (yp : Price p y) : Price (p - 10001*F.w) (((L b).ops a).C y) := by
  let m := h.works.contracts b a
  have t : Price (p - 10001*F.w + F.w) (lin (L b).Λ (freeze (g b 0) 0) y) := by
    rw [show p - 10001*F.w + F.w = p - 10000*F.w by ring]
    exact fun z => RawTheory.L_price (h.patch_zero b 0 z.2) (h.works.lambda_price b)
      ((yu.freeze z.1).hol _) (fun _ _ => yp _)
  have gw := h.ground.gw b a
  have t' := m.pay (m.T (m.sane gw ys) t)
  have ym := m.of_pay (p := p-F.w) (by rw [sub_add_cancel]; exact yp)
  have c := m.pay (m.contract gw ys ym)
  have le : p - 10001*F.w ≤ p-F.w + F.gain := by
    linarith only [h.works.width_pos, m.gain_pos]
  simpa only [sub_add_cancel] using (c.mono le).add t'

end Ready

namespace Turnstile

variable (t : Turnstile F L g seed τ D k)
include t

theorem twist_T (a) {f : ℕ → Meter σ ι} (h : TwistMat τ D f)
    (hf : ∀ n m, m ∈ D → (F.zone (k n) a).saneF (f n m)) :
    TwistMat τ D (fun n => operate ((L (k n)).ops a).T (f n)) := by
  let c := t.ready.works.contracts (k 0) a
  have h₁ : TwistMat τ D (fun n => operate ((L (k 0)).ops a).T (f n)) := by
    refine h.map t.down (F.zone (k 0) a).saneF _ F.w
      c.linear.zeroF (fun _ _ => c.linear.addF)
      (fun _ _ => (t.scales a).smulF _)
      (fun _ _ => c.linear.T_add) (fun _ _ => (t.scales a).T_smul _)
      ?_ ?_
    · intro _ _ hx hp
      exact c.pay (c.T hx (by rw [sub_add_cancel]; exact hp))
    · intro n m hm
      rw [← t.zone n]
      exact hf n m hm
  exact h₁.congr t.down (fun n m _ => by rw [t.loom n])

variable [RawTheory]

theorem twist_C (a) {f : ℕ → Meter σ ι} (h : TwistMat τ D f)
    (hf : ∀ n m, m ∈ D → (F.zone (k n) a).saneY (f n m))
    (hu : ∀ n m, m ∈ D → UniformZ F.w (f n m)) :
    TwistMat τ D (fun n => operate ((L (k n)).ops a).C (f n)) := by
  let c := t.ready.works.contracts (k 0) a
  have h₁ : TwistMat τ D (fun n => operate ((L (k 0)).ops a).C (f n)) := by
    refine h.map t.down (fun x => (F.zone (k 0) a).saneY x ∧ UniformZ F.w x) _
      (10001*F.w) ⟨c.linear.zeroY, .zero⟩
      (fun _ _ hx hy => ⟨c.linear.addY hx.1 hy.1, hx.2.add hy.2⟩) ?_
      (fun _ _ hx hy => c.linear.C_add hx.1 hy.1) (fun _ _ hx => (t.scales a).C_smul _ hx.1)
      (fun _ _ hx => t.ready.C_price (k 0) a hx.1 hx.2) ?_
    · intro r x hx
      have hr : UniformZ F.w (fun _ : Clocks ι × K4 => r) :=
        ⟨LiftsOn.const _, fun _ => .const _⟩
      exact ⟨(t.scales a).smulY _ hx.1,
        uniform_matrix.mpr fun i j => hr.mul (uniform_matrix.mp hx.2 i j)⟩
    · intro n m hm
      rw [← t.zone n]
      exact ⟨hf n m hm, hu n m hm⟩
  exact h₁.congr t.down (fun n m _ => by rw [t.loom n])

omit [RawTheory] in
/-- Simultaneous invariants: grammar for the original family and twisting along the dial. -/
def rule (_ : Turnstile F L g seed τ D k) : WebRule σ β ι :=
  fun f => Across F.D F.G f ∧ Twist τ D Set.univ (fun n => f (k n))

variable [ArcTheory] [Finite σ]

theorem web : Web F.D t.rule where
  zero := ⟨t.ready.works.master.web.zero, .zero⟩
  one := ⟨t.ready.works.master.web.one, .one⟩
  half := by
    obtain ⟨p, hp⟩ := exists_price (EE.half : KC)
    exact ⟨t.ready.works.master.web.half, .C ⟨p, fun _ _ => hp⟩⟩
  add hf hg := ⟨t.ready.works.master.web.add hf.1 hg.1, hf.2.add hg.2⟩
  neg hf := ⟨t.ready.works.master.web.neg hf.1, hf.2.neg⟩
  mul hf hg := ⟨t.ready.works.master.web.mul hf.1 hg.1, hf.2.mul hg.2 t.down⟩
  dx {f} hf i := by
    obtain ⟨p, hp⟩ := exists_price (Pi.single i 1 : K4)
    refine ⟨t.ready.works.master.web.dx hf.1 i, hf.2.map t.down
      (LinkMap.dif (U := Set.univ) (V := Set.univ (α := Clocks ι × K4)) F.w p
         (fun z x => (z.1,x)) Prod.snd (fun _ => Pi.single i 1)
        (fun _ _ _ _ => trivial) (fun _ _ => hp)) ?_⟩
    intro n m hm z _
    have hu := t.ready.works.master.uniform (t.through hm) (hf.1 (t.through hm)) (k n)
    exact (hu.freeze z.1).hol z.2
  lim h hl :=
    ⟨t.ready.works.master.web.lim (fun j => (h j).1) hl,
      Twist.lim t.down (fun j => (h j).2) (fun m hm p =>
        (hl m (t.through hm) p).mono fun _ he n z _ => he (k n) z)⟩

section

omit [ArcTheory] [RawTheory]

theorem rule_C {v : β → Scalar ι} (hv : F.G 0 v)
    (hs : ∀ n, v (k n) = v (k 0)) (hb : ∃ p, Price p (v (k 0))) :
    t.rule (fun b => Series.C (v b)) := by
  obtain ⟨p, hp⟩ := hb
  exact ⟨t.ready.works.master.across_C hv,
    (Twist.C ⟨p, priceOn_of_price hp⟩).congr t.down
      (fun n _ _ => by dsimp only; rw [hs n]; exact Set.eqOn_refl ..)⟩

omit [Finite σ] in
theorem mk_entries {v : β → Meter σ ι}
    (hv : ∀ i ∈ F.D, OK F.G i (fun b => v b i)) (hs : TwistMat τ D (fun n => v (k n))) :
    Entries t.rule v :=
  fun i j => ⟨fun _ hm => hv _ hm i j, hs i j⟩

omit [Finite σ] in
theorem get {v : β → Meter σ ι} (h : Entries t.rule v) :
    TwistMat τ D (fun n => v (k n)) :=
  fun i j => (h i j).2

theorem input : WebInput t.rule g where
  entries := t.mk_entries (fun _ hm => t.ready.ground.fits.ok hm) t.bed
  det := t.rule_C t.ready.ground.fits.det (fun n => by rw [t.star n])
    ⟨_, fun z => (t.ready.ground.star (k 0) z).price_inv_det⟩
  vol := t.rule_C t.ready.ground.fits.vol (fun n => by rw [t.star n])
    ⟨_, fun z => (t.ready.ground.star (k 0) z).price_root t.ready.works.width_pos.le⟩

omit [Finite σ] in
theorem starts (a) : Entries t.rule (fun b => seed b a) :=
  t.mk_entries (fun _ hm => (t.ready.seed_ok.yok hm a).ok) (t.seeds a)

end

omit [ArcTheory] [Finite σ] in
private theorem unif {v : β → Meter σ ι}
    (hv : ∀ i ∈ F.D, OK F.G i (fun b => v b i)) (n m) (hm : m ∈ D) :
    UniformZ F.w (v (k n) m) :=
  t.ready.works.master.ok_uniform (t.through hm) (hv m (t.through hm)) (k n)

theorem net : Net F L t.rule where
  web := t.web
  lambda := t.rule_C t.ready.works.lambda (fun n => by rw [t.loom n])
    ⟨_, fun _ => t.ready.works.lambda_price (k 0)⟩
  proj hv hs a := t.mk_entries
    (fun m hm => t.ready.works.master.ok_proj hm (hv m hm) a)
    ((t.get hs).proj t.down (t.unif hv) a)
  mean hv hs := t.mk_entries
    (fun m hm => t.ready.works.master.ok_mean hm (hv m hm))
    ((t.get hs).before t.down (t.unif hv) Set.univ)
  C hv hs := t.mk_entries
    (fun m hm => (t.ready.works.C hm (hv m hm)).ok)
    (t.twist_C _ (t.get hs)
      (fun n m hm => (hv m (t.through hm)).sane (k n))
      (t.unif fun m hm => (hv m hm).ok))
  T hv ho hs := t.mk_entries
    (fun m hm => (t.ready.works.T hm (hv m hm) (ho m hm)).ok)
    (t.twist_T _ (t.get hs) (fun n m hm =>
      t.ready.works.sane (t.through hm) (hv m (t.through hm)) (ho m (t.through hm)) (k n)))

/-! ### Conclusions -/

variable [Theory]

theorem solve (a) :
    TwistMat τ D (fun n => (L (k n)).solve (g (k n)) (seed (k n)) a) :=
  t.get (t.net.solve_entries t.ready t.input t.starts a)

theorem fabric :
    TwistMat τ D (fun n => (L (k n)).fabric (g (k n)) (seed (k n))) :=
  t.get (t.net.fabric_input t.ready t.input t.starts).entries

theorem dens :
    TwistMat τ D (fun n => Logic.dens (L (k n)).Λ
      ((L (k n)).fabric (g (k n)) (seed (k n)))) :=
  t.get (t.net.dens_entries t.ready t.input t.starts)

theorem corr :
    TwistMat τ D (fun n => (L (k n)).corr (g (k n)) (seed (k n))) :=
  t.get (t.net.corr_entries t.ready t.input t.starts)

omit [Theory] [ArcTheory] [RawTheory] in
private theorem fabric_det_ne (b z) :
    ((L b).fabric (g b) (seed b) 0 z).det ≠ 0 := by
  rw [Loom.fabric_zero]
  exact (t.ready.ground.star b z).det_ne

theorem upper :
    TwistMat τ D (fun n => upper ((L (k n)).fabric (g (k n)) (seed (k n)))) :=
  t.get (t.web.upper_entries (t.net.fabric_input t.ready t.input t.starts) t.fabric_det_ne)

theorem volume :
    Twist τ D Set.univ (fun n => volume ((L (k n)).fabric (g (k n)) (seed (k n)))) :=
  (t.web.volume_rule (t.net.fabric_input t.ready t.input t.starts) t.fabric_det_ne).2

end Turnstile

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Logic
