module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
import OAI.NumberTheory.Transcendence.Shared.Grid.Mv

/-!
# Interpolation on Witt grids

For integer forms `L_i`, we simultaneously interpolate products of selectors
`∏ᵢ sel (a_i * L_i(y) - b_i)` (with arbitrary Witt-vector parameters).
For n>0 the selector is a cardinal polynomial: one at zero, vanishing
elsewhere on the q^n-grid. Multiplied by `q^c` the grid side is then large
enough to interpolate these products, since Witt operations in coordinates
are fixed polynomials.

We invoke `OAI.NumberTheory.Transcendence.Grid.eval_mvL_interp` for multivariate interpolation.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e n : ℕ} [Fact q.Prime]
local notation "W" => TruncatedWittVector q e
local notation "G" => ZMod (q ^ e)

variable {R S F : Type} [CommRing R] [CommRing S] [Field F]

/-- Indicator of zero on the `q^n` grid (for n > 0). -/
public def sel (n : ℕ) (x : W R) : R :=
  ∏ i, (1 - x.coeff i ^ (q ^ n - 1))

public theorem map_sel (f : R →+* S) (n : ℕ) (x : W R) :
    f (sel n x) = sel n (map f x) := by
  simp [sel]

public theorem sel_sub_enc (hn : n ≠ 0) (g : Grid q e n F)
    (x y : Fin n → G) :
    sel n (g.enc x - g.enc y) = if x = y then 1 else 0 := by
  have hq : q ^ n - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (Fact.out : q.Prime).one_lt hn)
  split
  · rename_i h
    simp [h, sel, hq]
  rename_i h
  rw [← map_sub]
  have : g.enc (x - y) ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (fun e => h (g.injective e))
  rw [ne_eq, TruncatedWittVector.ext_iff, not_forall] at this
  obtain ⟨i, hi⟩ := this
  rw [TruncatedWittVector.coeff_zero] at hi
  have h0 : 0 ∈ g.grid := by simpa using g.inside 0 i
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h1 := g.unit_pow (g.inside (x - y) i) h0 hi
  rw [sub_zero] at h1
  exact sub_eq_zero.mpr h1.symm

variable {A I : Type}
local notation "P" => MvPolynomial (A × Fin e)

private def coords (x : A → W F) (i : A × Fin e) : F :=
  (x i.1).coeff i.2

open MvPolynomial hiding map

section Degree

variable [Fintype A] [Fintype I]

omit [Fact q.Prime] [Fintype A] in
private theorem degree_sel (f : I → W (P R)) :
    totalDegree (∏ i, sel n (f i)) ≤ q ^ n * ∑ i, ∑ j, totalDegree ((f i).coeff j) := by
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold sel
  refine (totalDegree_finsetProd ..).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (totalDegree_sub ..).trans (max_le (by simp) ?_)
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

variable (q e F) in
/-- Choose a degree bound uniform in the parameters by first working
over a coefficient ring of *all* functions on the parameter space. -/
private theorem degree_bound (L : I → A → ℤ) :
    ∃ d : ℕ, ∀ n (a b : I → W F),
      ∃ p : P F, p.totalDegree ≤ q ^ n * d ∧
        ∀ y, eval (coords y) p =
          ∏ i, sel n (a i * (∑ j, L i j • y j) - b i) := by
  let B := (I → W F) × (I → W F)
  let R := B → F
  let const (f : B → W F) : W (P R) :=
    .mk q fun j => C (fun u => (f u).coeff j)
  let Y (i : A) : W (P R) := .mk q fun j => X (i, j)
  let v (i : I) : W (P R) :=
    const (fun u => u.1 i) * (∑ j, L i j • Y j) - const (fun u => u.2 i)
  refine ⟨∑ i, ∑ j, totalDegree ((v i).coeff j), fun n a b => ?_⟩
  let p := ∏ i, sel n (v i)
  let specialize := Pi.evalRingHom (fun _ : B => F) (a, b)
  refine ⟨MvPolynomial.map specialize p, ?_, ?_⟩
  · refine le_trans ?_ (degree_sel v)
    unfold totalDegree
    exact Finset.sup_mono (support_map_subset ..)
  intro y
  let ev := (eval (coords y)).comp (MvPolynomial.map specialize)
  have econst (f : B → W F) : map ev (const f) = f (a, b) := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (C _)) = _
    rw [map_C, eval_C]
    rfl
  have eY (i : A) : map ev (Y i) = y i := by
    ext j
    rw [coeff_map]
    change eval _ (MvPolynomial.map _ (X _)) = _
    rw [map_X, eval_X]
    rfl
  change ev (∏ i, sel n (v i)) = _
  simp only [map_prod, map_sel, v, map_sub, map_mul, econst, map_sum, map_zsmul, eY]

end Degree

/-- Encode an n-tuple of labels, componentwise. -/
@[expose]
public def Grid.vec (g : Grid q e n F) (y : Fin n → A → G) (j : A) : W F :=
  g.enc (fun i => y i j)

private def nodes (g : Grid q e n F) :
    (Fin n → A → G) ≃ (A × Fin e → g.grid) :=
  Equiv.ofBijective (fun y ij => ⟨coords (g.vec y) ij, g.inside ..⟩)
    ⟨by
      intro x y h
      funext i j
      have : g.vec x j = g.vec y j := by
        ext k
        exact congrArg Subtype.val (congrFun h (j, k))
      exact congrFun (g.injective this) i,
    by
      intro z
      let v (i : A) : W F := .mk q (fun j => (z (i, j)).val)
      choose x hx using fun i => g.covers (v i) (fun j => (z (i, j)).property)
      refine ⟨fun i j => x j i, ?_⟩
      funext ⟨i, j⟩
      apply Subtype.ext
      change (g.enc (x i)).coeff j = _
      rw [hx]
      rfl⟩

open OAI.NumberTheory.Transcendence.Grid

variable [Fintype A] [DecidableEq A]

private theorem interpolation_kernel (g : Grid q e n F) (z : A → W F) :
    ∃ k : (Fin n → A → G) → F, ∀ p : P F, p.totalDegree < q ^ n →
      ∑ y, k y * eval (coords (g.vec y)) p = eval (coords z) p := by
  let node (_ : A × Fin e) (i : g.grid) := i.val
  refine ⟨(fun y => eval (coords z) (mvL node (nodes g y))), ?_⟩
  intro p hp
  have hdeg (b) : degreeOf b p < Fintype.card g.grid := by
    rw [Fintype.card_coe, g.card]
    exact (degreeOf_le_totalDegree ..).trans_lt hp
  refine Eq.trans ?_ (eval_mvL_interp (z := node) (fun _ => Subtype.val_injective) hdeg _)
  apply Fintype.sum_equiv (nodes g)
  intro y
  exact mul_comm ..

variable (q e F) in
/-- For products of selectors on the n-grid, interpolate from the (n+c)-grid,
with fixed c. The weights are independent of the parameters a,b. -/
public theorem interpolation [Fintype I] (L : I → A → ℤ) :
    ∃ c : ℕ, ∀ n (g : Grid q e (n + c) F) (z : A → W F),
      ∃ k : (Fin (n + c) → A → G) → F, ∀ (a b : I → W F),
        (∑ y, k y * ∏ i, sel n (a i * (∑ j, L i j • g.vec y j) - b i)) =
          ∏ i, sel n (a i * (∑ j, L i j • z j) - b i) := by
  have hq : q.Prime := Fact.out
  obtain ⟨d, hd⟩ := degree_bound q e F L
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt d hq.one_lt
  refine ⟨c, fun n g z => ?_⟩
  obtain ⟨k, hk⟩ := interpolation_kernel g z
  refine ⟨k, fun a b => ?_⟩
  obtain ⟨p, hdeg, hp⟩ := hd n a b
  simp_rw [← hp]
  apply hk
  rw [pow_add]
  exact hdeg.trans_lt (Nat.mul_lt_mul_of_pos_left hc (pow_pos hq.pos _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
