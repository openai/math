module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Group

/-!
# Discriminant normalization at a fiber

For sections in a BG pencil, multiplication and trace compute the power series
of a fixed matrix of degree-bounded polynomials (`G`). This Gram matrix gives
the discriminant square of the grouped jet change, up to a scalar and variable power.
See `DivTable.fsquare`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Interp.Lapis

open PowerSeries DivTable
open scoped Classical
variable {T : Tower} {S : DivTable T} {n : ℕ+} {K : Type} [Field K]

variable (σ : AlgebraicClosure ℚ →+* K) {d h : ℕ}

def prod (z : S.Mon n d → K) (w : S.Mon n h → K) : S.Mon n (d+h) → K :=
  (S.sections σ).symm ((S.sections σ z).gmul (S.sections σ w))

lemma read_prod (z : S.Mon n d → K) (w : S.Mon n h → K) (a : S.Index n) :
    a.read S σ (prod σ z w) = a.read S σ z * a.read S σ w := by
  simp only [prod, Index.read_eq, Index.jet_eq, LinearEquiv.apply_symm_apply]
  exact Common.LineBundle.Total.read_gmul ..

variable (z : S.Mon n d → K)

def arr (p q : S.Slice n) : K⟦X⟧ :=
  if q.1 = p.1 then group p.2 (p.1.read S σ z * X^q.2.val) else 0

/-- Multiplication by z on grouped series. -/
def M : Matrix (S.Gen n) (S.Gen n) K⟦X⟧ :=
  .of fun i j => arr σ z (S.slot n i) (S.slot n j)

lemma grouped_prod (w : S.Mon n h → K) :
    S.grouped σ (prod σ z w) = (M σ z).mulVec (S.grouped σ w) := by
  funext i
  let p := S.slot n i
  let f (q : S.Slice n) := arr σ z p q * group q.2 (q.1.read S σ w)
  change group p.2 (p.1.read S σ (prod σ z w)) = ∑ j, f (S.slot n j)
  rw [read_prod, group_mul p.1.pos, (S.slot n).sum_comp f, Fintype.sum_sigma]
  symm
  rw [Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ _)]
  · simp [f, arr]
  · intro b _ hne
    simp [f, arr, hne]

lemma trace_M (l : ℕ) :
    (M σ z).trace.coeff l =
      ∑ a : S.Index n, (a.mult : K) * (a.read S σ z).coeff (l*a.mult) := by
  change coeff l (∑ i, (fun p => arr σ z p p) (S.slot n i)) = _
  rw [(S.slot n).sum_comp (fun p => arr σ z p p), Fintype.sum_sigma, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm l]
  simp [arr, map_sum, coeff_group, coeff_mul_X_pow]

def genMon (g : S.Gen n) : S.Mon n ((S.pencil n).start g) :=
  ⟨⟨g, 0, 0⟩, by change _ + 0 + 0 = _; simp⟩

def gen (g : S.Gen n) : S.Mon n ((S.pencil n).start g) → K :=
  Pi.single (genMon g) 1

lemma grouped_gen (i g : S.Gen n) :
    S.grouped σ (gen g) i = S.Flocal σ n i g := by
  rw [grouped, gen, Index.read_single, Index.term, group_map]
  simp only [genMon, pow_zero, mul_one]
  rfl

/-- Product action on generators expressed in BG basis. -/
def N : Matrix (S.Gen n) (S.Gen n) K⟦X⟧ :=
  .of fun i g => S.encode (prod σ z (gen g)) i

lemma trace_N (l : ℕ) (hl : d < l) :
    (N σ z).trace.coeff l = 0 := by
  rw [Matrix.trace, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [Matrix.diag_apply, N, Matrix.of_apply, encode, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  split_ifs with hm
  · have hw := m.prop
    unfold P2.PencilData.weight at hw
    rw [hm] at hw
    have : l ≠ m.1.x := by omega
    simp [coeff_X_pow, this]
  · exact map_zero _

lemma similar : M σ z * S.Flocal σ n = S.Flocal σ n * N σ z := by
  ext i g : 1
  have grouped_prod := grouped_prod σ z (gen g)
  rw [grouped_eq] at grouped_prod
  rw [Matrix.mul_apply]
  simp_rw [← grouped_gen]
  exact congrFun grouped_prod.symm i

theorem residue (l : ℕ) (hl : d < l) :
    ∑ a : S.Index n, (a.mult : K) * (a.read S σ z).coeff (l*a.mult) = 0 := by
  rw [← trace_M, ← trace_N σ z l hl]
  congr 1
  have u : IsUnit (S.Flocal σ n).det := by
    have t := (S.det_unit n).map (map σ)
    rwa [RingHom.map_det] at t
  rw [← mul_one (M σ z), ← Matrix.mul_nonsing_inv _ u, ← mul_assoc,
    similar, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ u, one_mul]

/-! ## Trace Gram matrix -/

variable {e : ℕ}

def flip (j : Fin e) : Fin e :=
  ⟨if j.val = 0 then 0 else e-j.val, by split <;> omega⟩

def charge (j : Fin e) : ℕ := if j.val = 0 then 0 else 1

lemma flip_flip (j : Fin e) : flip (flip j) = j := by
  apply Fin.ext
  simp only [flip]
  split_ifs <;> omega

lemma group_zero (he : 0 < e) (f : K⟦X⟧) (j : Fin e) :
    group (⟨0, he⟩ : Fin e) (f * X^j.val) =
      group (flip j) f * X^(charge j) := by
  ext (_|k)
  · simp only [coeff_group, coeff_mul_X_pow', flip, charge, mul_zero]
    split_ifs <;> first | rfl | omega | simp_all
  · simp only [coeff_group, coeff_mul_X_pow', flip, charge]
    rw [Nat.mul_succ]
    split_ifs with h <;> try omega
    · simp_all [Nat.mul_succ]
    · simp [show e*k+e-j.val = e*k+(e-j.val) by omega]

def flipSlice (p : S.Slice n) : S.Slice n := ⟨p.1, flip p.2⟩

def reflection (S : DivTable T) (n : ℕ+) : Equiv.Perm (S.Gen n) :=
  (S.slot n).trans ((Function.Involutive.toPerm flipSlice
    (by rintro ⟨a, j⟩; simp [flipSlice, flip_flip])).trans (S.slot n).symm)

def diagonal (p : S.Slice n) : K⟦X⟧ :=
  C (p.1.mult : K) * X^(charge p.2)

/-- Trace pairing matrix on the grouped fiber. -/
def gram (S : DivTable T) (n : ℕ+) : Matrix (S.Gen n) (S.Gen n) K⟦X⟧ :=
  (Matrix.diagonal (fun i => diagonal (S.slot n i))).submatrix id (reflection S n).symm

def shift (S : DivTable T) (n : ℕ+) :=
  ∑ i, charge (S.slot n i).2

def scale (S : DivTable T) (n : ℕ+) : K :=
  ((reflection S n).sign.val : K) * ∏ i, ((S.slot n i).1.mult : K)

lemma det_gram :
    (gram S n).det = C (scale S n : K) * X^(shift S n) := by
  simp [gram, Matrix.det_permute', Matrix.det_diagonal, diagonal, scale, shift,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]

include σ in
lemma scale_ne_zero : (scale S n : K) ≠ 0 := by
  let : CharZero K := ⟨fun i j h => by
    exact Nat.cast_injective (σ.injective (by simpa using h))⟩
  exact mul_ne_zero (by exact_mod_cast (reflection S n).sign.ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (S.slot n i).1.pos.ne')

abbrev Family (S : DivTable T) (n : ℕ+) (K : Type) := S.Index n → K⟦X⟧

def readings (z : S.Mon n d → K) : Family S n K := fun a => a.read S σ z

def gr (v : Family S n K) (i) := group (S.slot n i).2 (v (S.slot n i).1)

lemma gram_gr (v : Family S n K) (i) :
    (gram S n).mulVec (gr v) i =
      diagonal (S.slot n i) * group (flip (S.slot n i).2) (v (S.slot n i).1) := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single_of_mem (reflection S n i) (Finset.mem_univ _)]
  · rw [gram, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq, Matrix.diagonal_apply_eq, gr,
      show reflection S n i = (S.slot n).symm (flipSlice (S.slot n i)) from rfl,
      Equiv.apply_symm_apply]
    rfl
  · intro j _ hj
    have h : i ≠ (reflection S n).symm j := by rintro rfl; simp at hj
    simp [gram, h]

def tr (v : Family S n K) : K⟦X⟧ :=
  ∑ a : S.Index n, C (a.mult : K) * group (⟨0, a.pos⟩ : Fin a.mult) (v a)

lemma coeff_tr (v : Family S n K) (q : ℕ) :
    (tr v).coeff q = ∑ a : S.Index n, (a.mult : K) * (v a).coeff (a.mult*q) := by
  simp only [tr, map_sum, coeff_C_mul, coeff_group, add_zero]

lemma tr_pair (v w : Family S n K) :
    dotProduct (gr w) ((gram S n).mulVec (gr v)) = tr (v*w) := by
  simp_rw [dotProduct, gram_gr, gr]
  rw [(S.slot n).sum_comp (fun p =>
    group p.2 (w p.1) * (diagonal p * group (flip p.2) (v p.1))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.mul_apply, group_mul a.pos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [group_zero, diagonal]
  ring

open scoped Matrix

def G (S : DivTable T) (σ : AlgebraicClosure ℚ →+* K) (n : ℕ+) :=
  (S.Flocal σ n)ᵀ * gram S n * S.Flocal σ n

lemma G_entry (i j : S.Gen n) :
    G S σ n i j = tr (readings σ (prod σ (gen j) (gen i))) := by
  rw [show readings σ (prod σ (gen j) (gen i)) = readings σ (gen j) * readings σ (gen i)
      from funext (read_prod σ _ _),
    ← tr_pair, G, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, Matrix.mul_apply, ← grouped_gen]
  rfl

def Δ (S : DivTable T) (σ : AlgebraicClosure ℚ →+* K) (n : ℕ+) := (S.Flocal σ n).det ^ 2

lemma det_G :
    (G S σ n).det = C (scale S n : K) * (Δ S σ n * X^(shift S n)) := by
  rw [G, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_gram, Δ]
  ring

abbrev Poly (K : Type) [Field K] : Subring K⟦X⟧ := Polynomial.coeToPowerSeries.ringHom.range

lemma of_bounded (b : ℕ) (f : K⟦X⟧) (hf : ∀ i, b < i → f.coeff i = 0) :
    f ∈ Poly K := by
  use trunc (b+1) f
  change ((trunc (b+1) f : Polynomial K) : K⟦X⟧) = f
  ext i
  rw [Polynomial.coeff_coe, coeff_trunc]
  split
  · rfl
  · exact (hf _ (by omega)).symm

lemma bounded {f : K⟦X⟧} (hf : f ∈ Poly K) : ∃ b, ∀ i, b < i → f.coeff i = 0 := by
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p.natDegree, fun i hi => (Polynomial.coeff_coe p i).trans
    (Polynomial.coeff_eq_zero_of_natDegree_lt hi)⟩

lemma polyG :
    (G S σ n).det ∈ Poly K ∧ ∀ i j, (G S σ n).adjugate i j ∈ Poly K := by
  refine good_det_adj (· ∈ Poly K) (fun _ _ => add_mem) (fun _ _ => mul_mem) (fun _ => neg_mem)
    (one_mem _) _ fun i j => ?_
  rw [G_entry]
  refine of_bounded ((S.pencil n).start j + (S.pencil n).start i) _ fun q hq => ?_
  rw [coeff_tr, ← residue σ (prod σ (gen j) (gen i)) q hq]
  simp [readings, mul_comm q]

lemma polyΔ : Δ S σ n ∈ Poly K := by
  obtain ⟨b, hb⟩ := bounded (polyG (S:=S) (n:=n) σ).1
  refine of_bounded b _ fun q hq => ?_
  specialize hb (q+shift S n) (by omega)
  rw [det_G, coeff_C_mul, coeff_mul_X_pow] at hb
  exact (mul_eq_zero.mp hb).resolve_left (scale_ne_zero σ)

end BSD.P4.Interp.Lapis

namespace BSD.P4.Interp.DivTable

open PowerSeries
open scoped Classical

/-- The squared determinant of the grouped jet matrix is polynomial. -/
theorem fsquare {T : Tower} {K : Type} [Field K] (U : DivTable T)
    (σ : AlgebraicClosure ℚ →+* K) (n : ℕ+) :
    ∃ p : Polynomial K, (p : K⟦X⟧) = (U.Flocal σ n).det ^ 2 :=
  Lapis.polyΔ σ

end BSD.P4.Interp.DivTable

end OAI.NumberTheory.BirchSwinnertonDyer
