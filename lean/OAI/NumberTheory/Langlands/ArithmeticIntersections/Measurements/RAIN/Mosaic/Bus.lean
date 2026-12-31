module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.KernelIso

/-!
# Mosaic: a fresh oscillator as point-evaluation bus

Measurements J:main; adding a grade-one wire at fixed cost.
Here is the algebraic heart of the fresh-variable simulation.

In the final application the new oscillator has zero delta and runs
from low time (powers index) to high time (coefficient extraction index); thus we can:

* insert polynomials in the new variable at any intermediate
  sites (subject to the usual rules — vertical supplies);
* hence in particular `Grid.channel`, interpolating
  Chair-indexed choices. `channel_gauss` controls coefficient loss so
  that the interpolation doesn't cost too much;
* evaluate in that variable at output — `kernel_eval`. The extraction
  on old variables is untouched! Also get the powers from the input;
  precompose with the Lagrange matrix to get a diagonal calculation.

For specializing use `Grid.channel_pass`, which says evaluating the interpolants
indeed selects the indicated node.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic

open OC Oscillator Literal

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L : Type}

/-- A polynomial on `S` and a fresh variable, of degree ≤ d
in the latter, recorded together with its specialization there.
Presented as a sum. -/
inductive Pipe (S : Set Var) (o : Var) (z : QpBar p) (d : ℕ) :
    Poly p Var → Poly p Var → Prop
  | zero : Pipe S o z d 0 0
  | mono {k : ℕ} {P : Poly p Var} (deg : k ≤ d) (uses : Uses P S) :
      Pipe S o z d (P * (MvPolynomial.X o)^k) (z^k • P)
  | add {P P' Q Q'} : Pipe S o z d P P' → Pipe S o z d Q Q' →
      Pipe S o z d (P + Q) (P' + Q')

namespace Pipe

variable {S : Set Var} {o : Var} {z : QpBar p} {d d' : ℕ} {P P' Q Q' : Poly p Var}

lemma const (hp : Uses P S) : Pipe S o z d P P := by
  simpa using (mono (o := o) (z := z) (Nat.zero_le d) hp)

lemma sum {I : Type} (t : Finset I) (f g : I → Poly p Var) (h : ∀ i, Pipe S o z d (f i) (g i)) :
    Pipe S o z d (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (S := S) (o := o) (z := z) (d := d))
  | insert i t hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot]
    exact (h i).add ih

lemma mul (h : Pipe S o z d P P') (h' : Pipe S o z d' Q Q') :
    Pipe S o z (d+d') (P * Q) (P' * Q') := by
  induction h with
  | zero => rw [zero_mul, zero_mul]; exact .zero
  | add _ _ a b => rw [add_mul, add_mul]; exact a.add b
  | @mono k P hk hp =>
    induction h' with
    | zero => rw [mul_zero, mul_zero]; exact .zero
    | add _ _ a b => rw [mul_add, mul_add]; exact a.add b
    | @mono l Q hl hq =>
      rw [mul_mul_mul_comm, ← pow_add, smul_mul_assoc, mul_smul_comm, ← mul_smul, ← pow_add]
      exact .mono (add_le_add hk hl) (hp.mul hq)

end Pipe

/-- Leaf for the fresh oscillator. -/
abbrev endLeaf (f : Frame s) (r : Port) (n : ℕ) (low : Bool) : Bundle s :=
  .leaf (f.space n) (r.time low) (f.scores _ _ (r.score_continuous none low))

def caps (m n : ℕ) : Caps := (fun _ => m, fun _ => n)

variable (f : Frame s) (o : Var) (r : Port) (m n : ℕ)

/-- Extracting against the fresh variable is a shift on monomials. -/
private lemma shift (hr : r.rowFirst = false) :
    ∃ (u : Iso (endLeaf f r m true)
          (f.lhs (Osc.single o r (0 : L → Poly p Var)) noPenalty (caps m n)))
      (v : Iso (endLeaf f r n false)
          (f.rhs (Osc.single o r (0 : L → Poly p Var)) noPenalty (caps m n))),
      ∀ l i b a k,
        f.kernel (Osc.single o r (0 : L → Poly p Var)) (caps m n) l i
           (v.row i b) (u.row i a) (MvPolynomial.X o ^ k) =
         if k + a.val = b.val then 1 else 0 := by
  let N := Osc.single o r (0 : L → Poly p Var)
  let u := f.singleIso noPenalty (caps m n).1 true o r (0 : L → Poly p Var)
  let v := f.singleIso noPenalty (caps m n).2 false o r (0 : L → Poly p Var)
  refine ⟨u.symm, v.symm, ?_⟩
  intro l i b a k
  have hrow (x y : ℕ) :
      N.rowIx (Finsupp.single o y) (Finsupp.single o x) = Finsupp.single o y := by
    ext j
    rw [Osc.rowIx_apply]
    by_cases h : o = j
    · subst j; simp [N, hr]
    · simp [Finsupp.single_eq_of_ne (Ne.symm h)]
  rw [Frame.kernel, f.foot_single noPenalty _ false, f.foot_single noPenalty _ true]
  change N.extract l (Finsupp.single o (v.row i ((v.row i).symm b)).val)
    (Finsupp.single o (u.row i ((u.row i).symm a)).val) _ = _
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Osc.extract_apply, Osc.powerIx,
    hrow, hrow, Osc.ex_apply, Osc.powers_single]
  have hpower : N.power o l = MvPolynomial.X o := by simp [N, Osc.power]
  rw [hpower, ← pow_add, MvPolynomial.coeff_X_pow]
  simp only [(Finsupp.single_injective _).eq_iff]

/-- Evaluate the output coefficient vector at z. Recovers the specialized
calculation on old caps, times `z^a` for fresh input monomial a. -/
theorem kernel_eval (M : Osc p L) (hm : M.Valid) (fresh : o ∉ M.dom)
    (hr : r.Good) (dir : r.rowFirst = false) (c : Caps) :
    ∃ (c' : Caps)
      (u : Iso (f.lhs M noPenalty c ⊗ᵦ endLeaf f r m true)
          (f.lhs (M.insert o r 0) noPenalty c'))
      (v : Iso (f.rhs M noPenalty c ⊗ᵦ endLeaf f r n false)
          (f.rhs (M.insert o r 0) noPenalty c')),
      ∀ l i y x a z d P P',
        d + a.val ≤ n * f.k i → Pipe M.dom o z d P P' →
        ∑ᶠ b, z^b.val * f.kernel (M.insert o r 0) c' l i
                 (v.row i (y, b)) (u.row i (x, a)) P =
          z^a.val * f.kernel M c l i y x P' := by
  obtain ⟨in1, out1, step⟩ := shift (p := p) (L := L) f o r m n dir
  have hd : Disjoint M.dom (Osc.single o r (0 : L → Poly p Var)).dom := by
    simpa using fresh
  obtain ⟨in2, out2, pair⟩ := f.kernel_union noPenalty hm (Osc.valid_single_zero hr) hd
    (Caps.merge_left (a := c) (b := caps m n)) (Caps.merge_right hd)
  let i₁ := ((Iso.refl (f.lhs M noPenalty c)).pair in1)
  let o₁ := ((Iso.refl (f.rhs M noPenalty c)).pair out1)
  unfold Osc.insert
  refine ⟨_, i₁.trans in2.symm, o₁.trans out2.symm, ?_⟩
  intro l i y x a z d P P' le h
  let := Fintype.ofFinite ((endLeaf f r n false).Row i)
  rw [finsum_eq_sum_of_fintype]
  induction h with
  | zero => simp
  | add _ _ h k =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, h, k]
  | @mono k P hk hp =>
    let c' := Caps.merge M.dom c (caps m n)
    have ee b :
        f.kernel (M.union (Osc.single o r 0)) c' l i
          ((o₁.trans out2.symm).row i (y, b)) ((i₁.trans in2.symm).row i (x, a))
          (P * (MvPolynomial.X o)^k) =
        f.kernel M c l i y x P * if k + a.val = b.val then 1 else 0 := by
      let N := Osc.single o r (0 : L → Poly p Var)
      change f.kernel (M.union N) c' l i
        ((out2.row i).symm (y, out1.row i b)) ((in2.row i).symm (x, in1.row i a)) _ = _
      rw [pair _ _ _ _ _ _ hp ((uses_X.mpr (by simp)).pow _),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply, step]
    conv_lhs => arg 2; ext b; rw [ee]
    let hit : (endLeaf f r n false).Row i :=
      ⟨k + a.val, Nat.lt_succ_of_le ((Nat.add_le_add_right hk _).trans le)⟩
    rw [Finset.sum_eq_single_of_mem hit (Finset.mem_univ _)]
    · rw [ite_eq_left rfl, mul_one, pow_add, map_smul, smul_eq_mul]; ring
    · intro b _ h
      rw [ite_eq_right (fun e => h (Fin.ext e.symm)), mul_zero, mul_zero]

/-! ## Interpolate a diagonal factor -/

section
open Filter MvPolynomial

/-- Interpolation matrices at a grid of n points; coefficient size
cost linear in n (so bounded after normalization by scale). -/
structure Grid (p : ℕ) [Fact p.Prime] where
  cost : ℕ
  point {n : ℕ} : Fin n → QpBar p
  lag {n : ℕ} : Fin n → ℕ → QpBar p
  val {n : ℕ} (j k : Fin n) :
    ∑ᶠ h : Fin (n+1), lag j h * point k ^ h.val = if j = k then 1 else 0
  integral {n : ℕ} (j : Fin n) : Grade (point j) 0
  small {n : ℕ} (j : Fin n) (h : ℕ) : Grade (lag j h) (-(cost : ℝ) * n)
  fixed : ∀ᶠ E in stages p, ∀ {n : ℕ} (j : Fin n), point j ∈ E ∧ ∀ h, lag j h ∈ E

namespace Grid

variable (g : Grid p) {α : Type} {k : ℕ}

lemma decode {n k : ℕ} (hk : n = k) (j l : Fin k) (y : QpBar p) :
    (if j = l then y else 0) =
      ∑ᶠ a : Fin (n+1), g.lag j a * (g.point l ^ a.val * y) := by
  subst n
  simp only [← mul_assoc]
  rw [← finsum_mul,g.val]
  split <;> simp

def fee (f : Frame s) : ℝ := g.cost * (f.m : ℝ)

lemma grade (f : Frame s) : ∀ᶠ i in s.U, ∀ j : Fin (s.K i), ∀ h,
    Grade (g.lag j h) (-g.fee f * f.k i) := by
  filter_upwards [f.mul_k] with i he
  rw [← he]
  simpa only [fee, neg_mul, mul_assoc, ← Nat.cast_mul] using
    (fun j : Fin (f.m * f.k i) => g.small j)

/-- One channel of the point-evaluation bus. Introduce one more variable
and use polynomials in that variable as a proxy for the Chair-sized wire. -/
def channel (P : Fin k → Poly p α) : Poly p (Option α) :=
  ∑ j : Fin k, ∑ h : Fin (k+1),
    rename some (P j) * C (g.lag j h) * X none ^ h.val

lemma channel_tame (P : ∀ i, Fin (s.K i) → Poly p α)
    (ht : Tame s (fun i => Set.range (P i))) :
    Tame s (fun i => {g.channel (P i)}) := by
  obtain ⟨D, hD⟩ := ht.bound.exists
  apply tame_of_bound (D+g.cost+1)
  filter_upwards [hD, g.fixed] with E hd he
  filter_upwards [hd] with i hi Q hq
  obtain rfl := Set.mem_singleton_iff.mp hq
  simp only [channel, add_mul, one_mul]
  refine bound_sum (fun j _ => bound_sum fun h _ => PolyBound.mul (PolyBound.mul ?_ ?_) ?_)
  · exact (hi _ ⟨j, rfl⟩).rename some
  · apply bound_C _ ((he j).2 h.val)
    simpa only [neg_mul, Nat.cast_mul] using g.small j h.val
  · exact (bound_X.pow h.val).mono (by rw [mul_one]; exact Nat.lt_succ_iff.mp h.isLt)

lemma channel_gauss (d : α → ℝ) (P : ∀ i, Fin (s.K i) → Poly p α)
    (score : ℝ)
    (h : ∀ r < score, ∀ᶠ i in s.U, ∀ j, Gauss d (P i j) (r * f.k i)) :
    ∀ r < score - g.fee f, ∀ᶠ i in s.U, Gauss (Option.elim · 0 d)
      (g.channel (P i)) (r * f.k i) := by
  intro r hr
  filter_upwards [h _ (lt_sub_iff_add_lt.mp hr), g.grade f] with i hi he
  refine gauss_sum (fun j _ => gauss_sum fun h _ => ?_)
  have a := (hi j).rename (f := some) (c := (Option.elim · 0 d)) (fun _ => le_rfl)
  apply ((a.mul (gauss_C (he j h))).mul ((gauss_X none).pow h.val)).mono
  dsimp
  exact le_of_eq (by ring)

/-- Pointwise specialization of the channel, after substituting actual
old signals for the old inputs, fresh variable for fresh input. -/
lemma channel_pass {S : Set Var} (P : Fin k → Poly p α) (Z : α → Poly p Var)
    (h : ∀ j, Uses (bind₁ Z (P j)) S) (l : Fin k) :
    Pipe S o (g.point l) k (bind₁ (Option.elim · (X o) Z) (g.channel P))
      (bind₁ Z (P l)) := by
  let Q j := bind₁ Z (P j)
  have eqn :
      ∑ j : Fin k, ∑ h : Fin (k+1),
        (g.point l ^ h.val) • (Q j * C (g.lag j h)) =
      Q l := by
    have aux j : (∑ h : Fin (k+1), (g.point l ^ h.val) • (Q j * C (g.lag j h))) =
        (if j = l then 1 else 0 : QpBar p) • Q j := by
      rw [← g.val, finsum_eq_sum_of_fintype, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro h _
      rw [mul_comm (g.lag j h), mul_smul, Algebra.smul_def (g.lag j h), mul_comm (Q j)]
      rfl
    simp [aux]
  change Pipe S o (g.point l) k _ (Q l)
  rw [← eqn]
  simp only [channel, map_sum, map_mul, map_pow, bind₁_C_right, bind₁_X_right, bind₁_rename]
  refine Pipe.sum _ _ _ fun j => Pipe.sum _ _ _ fun i => ?_
  exact Pipe.mono (Nat.lt_succ_iff.mp i.isLt) ((h j).mul (by simp))

end Grid
end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Mosaic
