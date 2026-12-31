module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCross

/-!
# Wick product and high-probability bounds

API for the purely Gaussian parts of the estimates, V.D5 and Rf3.
`wick_mul11`, etc., are multiplication formulas. `Open.wickEval` and
`Open.wickEval_vec` do Wick realization, with an explicit power of
the loss `√D` according to the degree; the bounds account for
adaptability over parameters.

For example the budget `D` in `gauss` might be `log N`, or larger for
union bounds over large grids. The factor `√(max 1 D)` is **not** an
extra logarithmic loss per realization slot beyond `√D`: we measure
in the usual (external) asymptotic notation, so can absorb costs
depending on the standard tail parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Micro Ultra Filter

/-- The underlying Wick multiplication formulas and tail estimate.

For the products see also the wrappers (`wick_mul11`, etc.), which
take bilinear maps. -/
class WickTheory : Prop where
  wickWeight_one {K : Type} [Fintype K] (g : K → ℝ) (i : K) :
    wickWeight g (slots1 i) = g i

  wickWeight_cons {K : Type} [Fintype K] [DecidableEq K] (g : K → ℝ) {d : ℕ}
      (k : K) (l : Fin (d+1) → K) :
    wickWeight g (Fin.cons k l) =
      g k * wickWeight g l -
      ∑ i, if k = l i then wickWeight g (i.removeNth l) else 0

  wick_iter11 {K Z : Type} [Fintype K] [AddCommGroup Z] [Module ℝ Z]
      (g : K → ℝ) (f : K → K → Z) :
    wick1 g (fun i => wick1 g (f i)) =
      wick2 g (cross11₂ f) + cross11₀ f

  wick_iter12 {K Z : Type} [Fintype K] [AddCommGroup Z] [Module ℝ Z]
      (g : K → ℝ) (f : K → K × K → Z) :
    wick1 g (fun i => wick2 g (f i)) =
      wick3 g (cross12₃ f) + wick1 g (cross12₁ f)

  wick_iter13 {K Z : Type} [Fintype K] [AddCommGroup Z] [Module ℝ Z]
      (g : K → ℝ) (f : K → K × K × K → Z) :
    wick1 g (fun i => wick3 g (f i)) =
      wick4 g (cross13₄ f) + wick2 g (cross13₂rest f) + wick2 g (cross13₂head f)

  wick_iter23 {K Z : Type} [Fintype K] [AddCommGroup Z] [Module ℝ Z]
      (g : K → ℝ) (f : K × K → K × K × K → Z) :
    wick2 g (fun i => wick3 g (f i)) =
      wick5 g (cross23₅ f) + wick3 g (cross23₃ f) + wick1 g (cross23₁ f)

  /-- Tail cost, dimension-independent, in the all-input orientation. -/
  wick_tail (d q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℝ) {K I P X : Type} [Fintype K] [Fintype I]
        (e : I ≃ (Fin d → K)) {f : P → Arr (I × X)} {a : ℝ},
      Fac (mask false) f a →
      GaussGood D q { g | ∀ p, Ball 1
        (wickEval e g (fun i x => f p (i,x)))
        (C * (a * Real.sqrt (max 1 D)^d)) }

export WickTheory (wickWeight_one wickWeight_cons wick_iter11 wick_iter12
  wick_iter13 wick_iter23 wick_tail)

/-! ## Evaluations and linear maps -/

section
variable {K I : Type} [Fintype K] [Fintype I]
variable {d : ℕ} (e : I ≃ (Fin d → K)) (g : K → ℝ)
variable {X Y : Type} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]

theorem wick1_apply [WickTheory] (f : K → X) :
    wick1 g f = ∑ i, g i • f i := by
  simp only [wick1, wickEval_apply, wickWeight_one]

theorem wickEval_pi {J : Type} (f : I → J → X) (j : J) :
    wickEval e g f j = wickEval e g (fun i => f i j) :=
  map_wickEval (LinearMap.proj j) _ _ _

theorem map_wickEval' {R : Type} [Semiring R] [Algebra ℝ R]
    [Module R X] [IsScalarTower ℝ R X] [Module R Y] [IsScalarTower ℝ R Y]
    (L : X →ₗ[R] Y) (f : I → X) :
    L (wickEval e g f) = wickEval e g (fun i => L (f i)) :=
  map_wickEval (L.restrictScalars ℝ) _ _ _

theorem wickEval_smul {S : Type} [DistribSMul S X] [SMulCommClass ℝ S X]
    (s : S) (f : I → X) :
    wickEval e g (s • f) = s • wickEval e g f := by
  simp only [wickEval_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem wickEval_reindex {J : Type} [Fintype J] (p : J ≃ I)
    (f : I → X) :
    wickEval (p.trans e) g (fun j => f (p j)) = wickEval e g f := by
  rw [wickEval_apply, wickEval_apply]
  exact p.sum_comp (fun i => wickWeight g (e i) • f i)

theorem wickWeight_perm (l : Fin d → K) (p : Equiv.Perm (Fin d)) :
    wickWeight g (l ∘ p) = wickWeight g l := by
  classical
  have h (k : K) :
      (Finset.univ.filter fun i => (l ∘ p) i = k).card =
      (Finset.univ.filter fun i => l i = k).card := by
    simp only [Finset.card_filter, Function.comp_apply]
    exact Equiv.sum_comp p (fun i => if l i = k then (1 : ℕ) else 0)
  simp only [wickWeight, h]

theorem wickEval_perm {J : Type} [Fintype J] (p : Equiv.Perm (Fin d))
    (a : J ≃ I) (E : J ≃ (Fin d → K)) (h : ∀ j, E j = e (a j) ∘ p)
    (f : I → X) :
    wickEval E g (fun j => f (a j)) = wickEval e g f := by
  rw [← wickEval_reindex e g a f]
  simp only [wickEval_apply, h, wickWeight_perm, Equiv.trans_apply]

end

/-! ## Triple product -/

theorem wick_iter111 [WickTheory] {K Z : Type} [Fintype K] [AddCommGroup Z] [Module ℝ Z]
    (g : K → ℝ) (f : K → K → K → Z) :
    wick1 g (fun i => wick1 g (fun j => wick1 g (f i j))) =
      wick3 g (fun l => f l.1 l.2.1 l.2.2) +
      wick1 g (fun i =>
        (∑ j, f j j i) + (∑ j, f j i j) + (∑ j, f i j j)) := by
  have h :
      (fun i => wick1 g (fun j => wick1 g (f i j))) =
      (fun i => wick2 g (cross11₂ (f i))) + (fun i => cross11₀ (f i)) :=
    funext fun i => wick_iter11 g (f i)
  rw [h, map_add, wick_iter12 g (fun i => cross11₂ (f i)), add_assoc, ← map_add]
  rfl

/-! ## Multiplication formulas -/

section
variable {K : Type} [Fintype K]
variable {R : Type} [CommSemiring R] [Algebra ℝ R]
variable {X Y Z W : Type}
  [AddCommGroup X] [Module ℝ X] [Module R X] [IsScalarTower ℝ R X]
  [AddCommGroup Y] [Module ℝ Y] [Module R Y] [IsScalarTower ℝ R Y]
  [AddCommGroup Z] [Module ℝ Z] [Module R Z] [IsScalarTower ℝ R Z]
  [AddCommGroup W] [Module ℝ W] [Module R W] [IsScalarTower ℝ R W]

private theorem wick_binary {I J : Type} [Fintype I] [Fintype J] {d d' : ℕ}
    (e : I ≃ (Fin d → K)) (e' : J ≃ (Fin d' → K))
    (B : X →ₗ[R] Y →ₗ[R] Z) (g : K → ℝ) (f : I → X) (u : J → Y) :
    B (wickEval e g f) (wickEval e' g u) =
    wickEval e g (fun i => wickEval e' g (fun j => B (f i) (u j))) :=
  (map_wickEval' e g (B.flip (wickEval e' g u)) f).trans
    (congrArg (wickEval e g) (funext fun i => map_wickEval' e' g (B (f i)) u))

variable [WickTheory]

theorem wick_mul11 (B : X →ₗ[R] Y →ₗ[R] Z) (g : K → ℝ) (f : K → X) (u : K → Y) :
    B (wick1 g f) (wick1 g u) =
      wick2 g (cross11₂ (fun i j => B (f i) (u j))) +
      cross11₀ (fun i j => B (f i) (u j)) :=
  (wick_binary slots1 slots1 B g f u).trans
    (wick_iter11 g (fun i j => B (f i) (u j)))

theorem wick_mul12 (B : X →ₗ[R] Y →ₗ[R] Z) (g : K → ℝ)
    (f : K → X) (u : K × K → Y) :
    B (wick1 g f) (wick2 g u) =
      wick3 g (cross12₃ (fun i j => B (f i) (u j))) +
      wick1 g (cross12₁ (fun i j => B (f i) (u j))) :=
  (wick_binary slots1 slots2 B g f u).trans
    (wick_iter12 g (fun i j => B (f i) (u j)))

theorem wick_mul13 (B : X →ₗ[R] Y →ₗ[R] Z) (g : K → ℝ)
    (f : K → X) (u : K × K × K → Y) :
    B (wick1 g f) (wick3 g u) =
      wick4 g (cross13₄ (fun i j => B (f i) (u j))) +
      wick2 g (cross13₂rest (fun i j => B (f i) (u j))) +
      wick2 g (cross13₂head (fun i j => B (f i) (u j))) :=
  (wick_binary slots1 slots3 B g f u).trans
    (wick_iter13 g (fun i j => B (f i) (u j)))

theorem wick_mul23 (B : X →ₗ[R] Y →ₗ[R] Z) (g : K → ℝ)
    (f : K × K → X) (u : K × K × K → Y) :
    B (wick2 g f) (wick3 g u) =
      wick5 g (cross23₅ (fun i j => B (f i) (u j))) +
      wick3 g (cross23₃ (fun i j => B (f i) (u j))) +
      wick1 g (cross23₁ (fun i j => B (f i) (u j))) :=
  (wick_binary slots2 slots3 B g f u).trans
    (wick_iter23 g (fun i j => B (f i) (u j)))

theorem wick_mul111 (B : X →ₗ[R] Y →ₗ[R] Z →ₗ[R] W) (g : K → ℝ)
    (f : K → X) (u : K → Y) (v : K → Z) :
    B (wick1 g f) (wick1 g u) (wick1 g v) =
      wick3 g (fun l => B (f l.1) (u l.2.1) (v l.2.2)) +
      wick1 g (fun i =>
        (∑ j, B (f j) (u j) (v i)) +
        (∑ j, B (f j) (u i) (v j)) +
        (∑ j, B (f i) (u j) (v j))) :=
  ((map_wickEval' slots1 g ((B.flip (wick1 g u)).flip (wick1 g v)) f).trans
    (congrArg (wick1 g) (funext fun i => wick_binary slots1 slots1 (B (f i)) g u v))).trans
    (wick_iter111 g (fun i j k => B (f i) (u j) (v k)))

theorem wick_sym111 (B : X →ₗ[R] X →ₗ[R] X →ₗ[R] W)
    (hs : ∀ x y z, B x y z = B y z x)
    (g : K → ℝ) (f : K → X) :
    B (wick1 g f) (wick1 g f) (wick1 g f) =
      wick3 g (fun l => B (f l.1) (f l.2.1) (f l.2.2)) +
      wick1 g (fun i => (3 : ℕ) • ∑ j, B (f i) (f j) (f j)) := by
  rw [wick_mul111]
  refine congrArg (_ + ·) (congrArg (wick1 g) (funext fun i => ?_))
  have h₁ (j) : B (f j) (f j) (f i) = B (f i) (f j) (f j) := (hs ..).symm
  have h₂ (j) : B (f j) (f i) (f j) = B (f i) (f j) (f j) := hs ..
  simp only [h₁, h₂, three_nsmul, add_assoc]

end

/-! ## High probability -/

variable {K : Hy Type} [∀ [UIdx], Fintype K] {D E : Hy ℝ}

/-- One can prove a high-probability bound by proving a stronger tail
estimate (up to constants). -/
theorem gauss_le (h : max 1 D ≲ max 1 E) : gauss K D ≤ gauss K E := by
  obtain ⟨C, -, h⟩ := h
  intro s hs q
  obtain ⟨n, hn⟩ := exists_nat_gt (q * C)
  obtain ⟨t, ht, sub⟩ := hs n
  refine ⟨t, ?_, sub⟩
  filter_upwards [h, ht] with _ h ht
  have hp (x : ℝ) : 0 ≤ max 1 x := le_trans zero_le_one (le_max_left ..)
  rw [abs_of_nonneg (hp _), abs_of_nonneg (hp _)] at h
  refine le_trans ht (Real.exp_le_exp.mpr (neg_le_neg ?_))
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn.le (hp E)

variable {I P X : Hy Type} [∀ [UIdx], Fintype I]
variable {d : ℕ} {b : Budget} {A : Hy ℝ}

section
variable [WickTheory]

/-- High probability estimate with an ℓ² readout. All slots are oriented
input. The parameters can be chosen after seeing the realization. -/
theorem Open.wickEval_vec {f : Family (P → Arr (I × X))}
    (h : Open b (mask false) f A) (e : Family (I ≃ (Fin d → K))) :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K D, ∀ p : Family P,
      OBall b 1 (wickEval e g (fun i x => f p (i,x))) (A * Real.sqrt (max 1 D)^d) := by
  obtain ⟨a, h, ha⟩ := h
  intro q
  obtain ⟨C, -, htail⟩ := wick_tail d q
  let r : Hy ℝ := C * (a * Real.sqrt (max 1 D)^d)
  refine ⟨{g | ∀ p, Ball 1 (wickEval e g (fun i x => f p (i,x))) r},
    h.mono fun h => htail D e h, fun g hg p => ?_⟩
  exact ⟨r, hg.mono fun h => h p, (Budget.Bound.const C).mul_left (ha.mul .rfl)⟩

variable [MaskTheory]

theorem Open.wickEval {f : Family (P → Arr I)}
    (h : Open b (mask false) f A) (e : Family (I ≃ (Fin d → K))) :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K D, ∀ p : Family P,
      ‖SmoothBranching.Stat.wickEval e g (f p)‖ ≲[b] A * Real.sqrt (max 1 D)^d := by
  have hx : Open b (mask false) (fun p (k : I × Unit) => f p k.1) A :=
    h.pull Prod.fst (.of_forall fun h => Prod.ext h (Subsingleton.elim ..))
      (.of_forall fun _ _ => rfl)
  exact (hx.wickEval_vec e).mono fun _ h p => by
    simpa only [Wt.one_apply, one_mul, wickEval_pi] using (h p).coord ()

/-- Crude aggregate bound on the realization weights (also covers the
individual coordinates). -/
theorem gauss_weight (e : Family (I ≃ (Fin d → K))) :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K D,
      OBall b 1 (fun i => (wickWeight g (e i) : ℂ))
        (Real.sqrt (Fintype.card I) * Real.sqrt (max 1 D)^d) := by
  have hv : MaskOBd b (mask2 true false) (fun k : I × I => unit k.2 k.1) 1 :=
    MaskOBd.vec (T := LinearMap.id) (.of_ball (.of_forall Bd.id))
  have hw : MaskOBd b (mask2 false false) (fun k : I × I => unit k.1 k.2)
      (Real.sqrt (Fintype.card I)) := by
    simpa only [Finset.card_univ, one_mul, mask2] using
      hv.swap.move (y := false) Finset.univ
        (.of_forall fun _ k hk => absurd (Finset.mem_univ k) hk)
  filter_upwards [hw.const.wickEval_vec (P := Unit) e] with g hg
  apply (hg ()).congr
  classical
  refine .of_forall (funext fun i => ?_)
  rw [wickEval_pi, wickEval_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

theorem gauss_ball :
    ∀ᶠ (g : Family (K → ℝ)) in gauss K D,
      OBall b 1 (fun k => (g k : ℂ)) (Real.sqrt (Fintype.card K) * Real.sqrt (max 1 D)) := by
  simpa only [wickWeight_one, pow_one] using
    gauss_weight (K := K) (D := D) (b := b) slots1

end

/-! ## Deterministic bounds -/

theorem wickWeight_zero {K : Type} [Fintype K] (g : K → ℝ) (l : Fin 0 → K) :
    wickWeight g l = 1 := by
  simp [wickWeight, Polynomial.hermite_zero]

/-- Deterministic growth control, as useful for instance with a polynomial budget. -/
theorem wickWeight_bound [WickTheory] {g : Family (K → ℝ)}
    (h : ∀ k : Family K, g k ≲[b] 1)
    (l : Family (Fin d → K)) :
    wickWeight g l ≲[b] 1 := by
  classical
  induction d using Nat.twoStepInduction with
  | zero =>
    simp only [wickWeight_zero]
    exact .rfl
  | one =>
    refine (Budget.Bound.of_ev_eq ?_).trans (h (slots1.symm l))
    refine .of_forall ?_
    intro i
    rw [← wickWeight_one g (slots1.symm l), Equiv.apply_symm_apply]
  | more d ih ih' =>
    let k : Family K := l 0
    let m : Family (Fin (d+1) → K) := Fin.tail l
    have hs (s : Finset (Fin (d+1))) :
        (∑ i ∈ s, if k = m i then wickWeight g (i.removeNth m) else 0) ≲[b] 1 := by
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact .zero
      | @insert i s hi hs =>
        simp only [Finset.sum_insert hi]
        refine .add ?_ hs
        by_cases he : Ev (k = m i)
        · exact (Budget.Bound.of_ev_eq (he.mono fun h => ite_eq_left h)).trans (ih (i.removeNth m))
        · exact (Budget.Bound.of_ev_eq ((ev_not.mpr he).mono fun h => ite_eq_right h)).trans .zero
    refine (Budget.Bound.of_ev_eq ?_).trans (((h k).mul_left (ih' m)).sub (hs Finset.univ))
    refine .of_forall ?_
    intro i
    rw [← wickWeight_cons, show Fin.cons k m = l from Fin.cons_self_tail l]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
