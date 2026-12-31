module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Gram.Gram
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPULowWComp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Local

/-!
# Accurate right inverses at word level

Proof of the Neumann algorithms contract (`Low.Gram.SolverOk`; part of
programming the rows of the servo).

We don't need to invert a large, entry-dependent, word multiplication
matrix. There is a right inverse for the leading scalar matrix; and not
only does it resist small errors, the errors are of positive weight and
we can iterate to very high accuracy. Concretely each step computes the
current full residual, computes an update with the scalar right inverse
entry by entry (ordinary Gram formula), adds the update.

Stage sizes:
* Programs built at the low precision can handle the scalar matrix sizes.
* Word depth bounds on inputs live well below even that precision level;
  between their level and the level of the output bound we can pick
  convenient intermediate levels.
* In particular, a depth bound for our iteration can just say the depth
  is standard at level 1261; external induction supports that.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Gram

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

sb_fix_matrix

section
open scoped FilterAll Ultra.LocalTactic
open Ultra Param Weyl Feas
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Matrix.Norms.Elementwise Classical

/-! ## The programs and a step of their error algebra -/

section
variable {I : Type} (s : Finset I) (t : Finset Lane) (D : Problem I)

def right (l : Lane) (i : I) : Matrix Unit TT ℝ :=
  Matrix.of (fun _ r => polar (s ×ˢ Finset.univ) t D.entries l (i, r))

def resid (x : Lane → WOp Unit TT) (i : I) : EndW :=
  D.rhs i - ∑ l ∈ t, D.coef i l * x l

def correct (r : I → EndW) (l : Lane) : WOp Unit TT :=
  ∑ i ∈ s, WOp.C (right s t D l i) * r i

irreducible_def route : ℕ → Lane → WOp Unit TT :=
  Nat.rec 0 (fun _ x => x + correct s t D (resid t D x))

lemma route_zero : route s t D 0 = 0 := by simp only [route]; rfl

lemma route_succ (j) (l : Lane) : route s t D (j+1) l =
    route s t D j l + correct s t D (resid t D (route s t D j)) l := by simp only [route]; rfl

def scalar (i : I) (l : Lane) : Matrix TT Unit ℝ :=
  (D.coef i l).coeff 0

lemma right_eq (h : (mat (s ×ˢ Finset.univ) t D.entries).det ≠ 0)
    {i k : I} (hi : i ∈ s) (hk : k ∈ s) :
    ∑ l ∈ t, scalar D i l * right s t D l k = if i = k then 1 else 0 := by
  ext a b
  have e := mul_polar _ _ _ h (i := (i, a)) (k := (k, b))
    (Finset.mem_product.mpr ⟨hi, Finset.mem_univ a⟩)
    (Finset.mem_product.mpr ⟨hk, Finset.mem_univ b⟩)
  simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_unique]
  exact e.trans (by by_cases i = k <;> simp [*, Matrix.one_apply])

lemma correct_eq (h : (mat (s ×ˢ Finset.univ) t D.entries).det ≠ 0)
    (r : I → EndW) {i : I} (hi : i ∈ s) :
    ∑ l ∈ t, WOp.C (scalar D i l) * correct s t D r l = r i := by
  simp only [correct, WOp.mul_sum, ← WOp.mul_assoc, ← WOp.C_mul]
  rw [Finset.sum_comm]
  simp only [← WOp.sum_mul, ← map_sum]
  rw [Finset.sum_eq_single_of_mem i hi, right_eq _ _ _ h hi hi, ite_eq_left rfl, WOp.C_one,
    WOp.one_mul]
  intro k hk e
  rw [right_eq _ _ _ h hi hk, ite_eq_right (Ne.symm e), map_zero, WOp.zero_mul]

lemma resid_succ (h : (mat (s ×ˢ Finset.univ) t D.entries).det ≠ 0)
    (j : ℕ) {i : I} (hi : i ∈ s) :
    resid t D (route s t D (j+1)) i =
      -(∑ l ∈ t, (D.coef i l - WOp.C (scalar D i l)) *
        correct s t D (resid t D (route s t D j)) l) := by
  rw [resid]
  simp only [route_succ, WOp.mul_add, Finset.sum_add_distrib,
    WOp.sub_mul, Finset.sum_sub_distrib]
  rw [correct_eq _ _ _ h _ hi, neg_sub, sub_add_eq_sub_sub]
  rfl

irreducible_def undo (x : EndW) : ℕ → EndW :=
  Nat.rec 0 (fun _ y => y + (1 - x*y))

lemma undo_zero (x : EndW) : undo x 0 = 0 := by simp only [undo]; rfl

lemma undo_succ (x : EndW) (j) : undo x (j+1) = undo x j + (1 - x * undo x j) := by
  simp only [undo]

lemma undo_resid (x : EndW) (j) :
    1 - x * undo x (j+1) = -((x - 1) * (1 - x * undo x j)) := by
  rw [undo_succ, WOp.mul_add, sub_add_eq_sub_sub, WOp.sub_mul, WOp.one_mul, neg_sub]

@[upar_def] def count : Hy ℕ := giant 1261

@[instance_reducible] public def machinery : Solver where
  solve s D := route s active D count
  invert x := undo x count

/-! ## Depth and cost -/

end

variable {I : Type}

section Cost
open scoped Ultra.ShowStd Ultra.UPar

variable [Scale]
variable {m n : Type} [Fintype m] [Fintype n]

def Paid (a : Hy ℝ) (x : Hy (WOp m n)) : Prop :=
  Cost a x ∧ Std 1261 x.depth

@[local_rule]
lemma local_Paid : Local₂ 1261 (@Paid _ m n _ _) := by
  show_local; decide

variable {a b : Hy ℝ}

namespace Paid
variable {x y : Hy (WOp m n)}

lemma of_eq (h : Paid a x) (e : Ev (y = x)) : Paid a y :=
  ⟨h.1.of_eq e, h.2.congr (e.mono fun v => congrArg _ v.symm)⟩

lemma zero : Paid a (0 : Hy (WOp m n)) := ⟨.zero, .const _⟩

lemma neg (h : Paid a x) : Paid a (-x) :=
  ⟨h.1.neg, h.2.congr (.of_forall (WOp.depth_neg _).symm)⟩

lemma add (h : Paid a x) (g : Paid a y) : Paid a (x+y) :=
  ⟨h.1.add g.1, std_depth_add h.2 g.2⟩

lemma sum {s : Hy (Finset I)} {f : Hy (I → WOp m n)} (hs : Std YY s)
    (h : ∀ i : Hy I, Ev (i ∈ s) → Paid a (f i)) :
    Paid a (∑ i ∈ s, f i) :=
  ⟨Cost.sum hs (fun i w => (h i w).1), std_depth_sum (fun i w => (h i w).2)⟩

lemma out (h : Paid a x) : Ev (x.depth ≤ boxOut) :=
  (h.2.lt_giant (l := 1263) (by decide)).mono le_of_lt

variable [Fact Scale.Ok]

lemma mono (h : Paid a x) (e : Ev (b ≤ a)) : Paid b x :=
  ⟨h.1.mono e, h.2⟩

lemma mul {p : Type} [Fintype p] {z : Hy (WOp n p)}
    (h : Paid a x) (g : Paid b z) : Paid (a+b) (x*z) :=
  ⟨cost_word_mul scaleOk h.1 g.1 (h.2.mono (by decide)) (g.2.mono (by decide)),
    (h.2.map₂ g.2 (·+·)).of_le (.of_forall (WOp.depth_mul_le ..))⟩

end Paid

omit [Scale] in
lemma std_set : Std ReaderLvl active := by
  unfold active laneN laneR; show_std []

omit [Scale] in
lemma std_count : Std 1261 count := by unfold count; show_std []

omit [Scale] in
lemma std_box : Std 1261 boxIn := by unfold boxIn; show_std []

variable {s : Hy (Finset I)} {D : Hy (Problem I)}

lemma paid_right (g : Good s D) {i : Hy I} {l : Hy Lane} (hi : Ev (i ∈ s))
    (hl : Ev (l ∈ active)) :
    Paid 0 (WOp.C (right s active D l i)) := by
  let M : Hy (Matrix Unit TT ℝ) := right s active D l i
  have f : Ev (∃ j, ‖M‖ ≤ ‖M () j‖) := by
    refine .of_forall ?_
    intro
    obtain ⟨j, _, w⟩ := Finset.univ.exists_max_image (fun j => ‖M () j‖) Finset.univ_nonempty
    refine ⟨j, (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => w k (Finset.mem_univ _))⟩
  obtain ⟨j, e⟩ := ev_exists.mp f
  have w : Cost 0 (M () j) := .of_real_one <| Budget.Bound.mono
    (g.rank.bound_polar (hi.mono fun v => Finset.mem_product.mpr ⟨v, Finset.mem_univ j⟩) hl)
    level_le_sub
  exact ⟨w.norm.of_le (e.mono fun v => (WOp.norm_C M).le.trans v),
    (Std.const 0).congr (.of_forall (WOp.depth_C _).symm)⟩

variable [Fact Scale.Ok]

lemma route_solves (hs : Std ReaderLvl s) (g : Good s D) :
    Solves s D (route s active D count) := by
  have loc : Local 1261 (fun j : Hy ℕ =>
      (∀ l : Hy Lane, Ev (l ∈ active) → Paid (-5) (route s active D j l)) ∧
      (∀ i : Hy I, Ev (i ∈ s) → Paid (-5 + j * (q0/2))
        (resid active D (route s active D j) i))) := by
    show_local
  refine (fun ⟨h, k⟩ => ?done) (loc.induction ?_ ?_ count std_count)
  case done =>
    refine ⟨fun l w => (h l w).out, fun l w => (h l w).1, fun i w => ?_⟩
    exact (((k i w).mono (by upar)).neg.1.of_eq (.of_forall (neg_sub ..).symm)).bound
  · constructor
    · exact fun _ _ => Paid.zero.of_eq (.of_forall (congrFun (route_zero ..) _))
    intro i w
    have p : Paid (-5) (D.rhs i) := ⟨g.cost _ w, std_box.of_le (g.size _ w)⟩
    refine (p.mono (by upar)).of_eq (.of_forall ?_)
    intro
    simp only [resid, route_zero, Pi.zero_apply, WOp.mul_zero, Finset.sum_const_zero, sub_zero]
  rintro j _ ⟨h, k⟩
  have corr (l : Hy Lane) (hl : Ev (l ∈ active)) :
      Paid (-5+j*(q0/2)) (correct s active D (resid active D (route s active D j)) l) :=
    Paid.sum (hs.mono (by decide)) (fun i hi =>
      ((paid_right g hi hl).mul (k i hi)).mono (.of_forall (zero_add _).ge))
  constructor
  · exact fun l hl => ((h l hl).add ((corr l hl).mono (by upar))).of_eq
      (.of_forall (route_succ ..))
  intro i hi
  refine ((Paid.sum (std_set.mono (by decide)) ?_).neg).of_eq
    (filter_all _ => resid_succ _ _ _ ¡g.rank.nonsingular _ ¡hi)
  intro l hl
  have p : Paid (q0/2) (D.coef i l - WOp.C (scalar D i l)) :=
    ⟨g.positive i l hi hl,
      std_depth_sub (std_box.of_le (g.depth i l hi hl))
        ((Std.const 0).congr (.of_forall (WOp.depth_C _).symm))⟩
  exact (p.mul (corr l hl)).mono (by upar)

lemma undo_inverts {x : Hy EndW} (d : Ev (x.depth ≤ boxIn))
    (h : ‖x - 1‖ ≲[sub] hh ^ (4*q0)) : Inverts x (undo x count) := by
  have xerr : Paid (4*q0) (x-1) :=
    ⟨h, std_depth_sub (std_box.of_le d) (.const _)⟩
  have loc : Local 1261 (fun j : Hy ℕ =>
      Paid 0 (undo x j) ∧ Paid (j * (4*q0)) (1 - x * undo x j)) := by
    show_local
  refine (fun ⟨v, w⟩ => ?done) (loc.induction ?_ ?_ count std_count)
  case done =>
    exact ⟨v.out, v.1.bound_one,
      ((w.mono (by upar)).neg.1.of_eq (.of_forall (neg_sub ..).symm)).bound⟩
  · constructor
    · exact Paid.zero.of_eq (.of_forall (undo_zero _))
    · have u : Paid 0 (1 : Hy EndW) := ⟨Cost.const 1, .const _⟩
      exact (u.mono (by upar)).of_eq
        (.of_forall (by intro; rw [undo_zero, WOp.mul_zero, sub_zero]))
  rintro j _ ⟨v, w⟩
  exact ⟨(v.add (w.mono (by upar))).of_eq (.of_forall (undo_succ ..)),
    ((xerr.mul w).neg.mono (by upar)).of_eq (.of_forall (undo_resid ..))⟩

end Cost

/-! ## The scalar inverse in execution

Detail for varying finite sets. For a matrix with standard dimension at
the precision level, all products for computing the determinant have
suitable bounds, and even the full permutation sum is affordable.
-/

section

variable {Ω : Hy Type} [∀ [UIdx], Fintype Ω] [∀ [UIdx], Nonempty Ω]
  [∀ [UIdx], DecidableEq Ω]

omit [∀ [UIdx], Nonempty Ω] in
lemma std_perm {k : ℕ} (hs : Std k (Fintype.card Ω)) :
    Std k (Finset.univ (α := Equiv.Perm Ω)).card := by
  simpa only [Finset.card_univ, Fintype.card_perm] using hs.map Nat.factorial

lemma bound_det {k : ℕ} {b : Budget} (hp : b.StdPowers k)
    (hs : Std k (Fintype.card Ω)) {M : Family (Matrix Ω Ω ℝ)}
    (h : ∀ i j : Family Ω, M i j ≲[b] 1) : ‖M.det‖ ≲[b] 1 := by
  simp only [Matrix.det_apply']
  apply Budget.Bound.norm_sum'
  intro σ _
  refine Budget.Bound.mul_left (b.bound_one.mpr (hp.std_ok ((std_perm hs).map _))) ?_
  suffices (∏ i, M (σ i) i) ≲[b] 1 by
    have hz (a : ℤˣ) : ‖((a : ℤ) : ℝ)‖ = 1 := by rcases Int.units_eq_one_or a with rfl|rfl <;> simp
    simp only [norm_mul, hz, one_mul]
    exact this.abs
  exact prod_bound _ _ (hp (by simpa only [Finset.card_univ])) (fun i _ => h _ _)

variable {P : Plan} {W : Work}

lemma feasible_det (hs : Std P.k (Fintype.card Ω)) {M : Vars (Matrix Ω Ω ℝ)}
    (h : ∀ i j : Family Ω, Comp P W (M i j)) : Comp P W M.det := by
  simp only [Matrix.det_apply']
  refine Comp.sum_std _ ((std_perm hs).mono P.early.le) _ (fun σ _ => Comp.mul ?_ ?_)
  · rcases ev_or.mp (.of_forall (Int.units_eq_one_or σ.sign)) with e|e
    · exact Comp.one.congr (here_all by simp [¡e])
    · exact Comp.one.neg.congr (here_all by simp [¡e])
  · have hk : Std P.k (Finset.univ (α := Ω)).card := by simpa only [Finset.card_univ]
    refine Comp.prod_std _ (hk.mono P.early.le) _ (fun _ _ => h _ _) (fun a =>
      prod_bound _ _ (P.powers hk) (fun i _ => ?_))
    exact Budget.Bound.max (.refl _) ((h _ i).bound a).abs

lemma feasible_inv (hs : Std P.k (Fintype.card Ω)) {M : Vars (Matrix Ω Ω ℝ)}
    (h : ∀ i j : Family Ω, Comp P W (M i j))
    (unit : ∀ [Point], Active W → Ev (M.det ≠ 0))
    (b : ∀ [Point], Active W → ∀ i j : Family Ω, M⁻¹ i j ≲[P.poly] 1)
    (i j : Family Ω) : Comp P W (M⁻¹ i j) := by
  have sep [Point] (a : Active W) : 1 ≲[P.poly] M.det := by
    have e : (M⁻¹).det ≲[P.poly] 1 :=
      Budget.Bound.trans (.of_abs_le (.of_forall (le_abs_self _))) (bound_det P.powers hs (b a))
    have w : Ev (1 = (M⁻¹).det * M.det) :=
      filter_all _ => by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
        inv_mul_cancel₀ ¡(unit a)]
    exact Budget.Bound.trans (.of_ev_eq w) (e.mul_left (.refl _))
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((feasible_det hs h).inv sep).mul (feasible_det hs (fun p q => ?_))
  simp only [Matrix.updateRow_apply, Pi.single_apply]
  by_cases v : Ev (p = j)
  · by_cases w : Ev (q = i)
    · exact Comp.one.congr (here_all by simp [¡v, ¡w])
    · exact Comp.zero.congr (here_all by simp [¡v, ¡(ev_not.mpr w)])
  · exact (h p q).congr (here_all by simp [¡(ev_not.mpr v)])

end

section

variable [Session] {W : Work}

omit [Session] in
private lemma back_pad [DecidableEq I] {s t : Finset I} {r : Finset Lane} {M : I → Lane → ℝ}
    (i k : t) (e : t = s) :
    (mat t r M)⁻¹ i k = back s r M i k := by
  subst s
  exact (back_in _ _ _ i.2 k.2).symm

lemma feasible_back [DecidableEq I] {s : Hy (Finset I)} {M : Var (I → Lane → ℝ)}
    (hs : Std ReaderLvl s)
    (h : ∀ [Point], Active W → Onto (Budget.level YY) s active M)
    (c : ∀ (i : Hy I) (l : Hy Lane), Ev (i ∈ s) → Ev (l ∈ active) → Comp (plan .low) W (M i l))
    {i k : Hy I} (hi : Ev (i ∈ s)) (hk : Ev (k ∈ s)) :
    Comp (plan .low) W (back s active M i k) := by
  -- A modification to have genuine families of matrix indices.
  let t : Hy (Finset I) := insert i (insert k s)
  have e : Ev (t = s) :=
    filter_all _ => by simp only [t, Finset.insert_eq_of_mem ¡hk, Finset.insert_eq_of_mem ¡hi]
  let ii : Family (↥t) := ⟨i, Finset.mem_insert_self ..⟩
  let kk : Family (↥t) := ⟨k, Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
  have : ∀ [UIdx], Nonempty (↥t) := ⟨ii⟩
  have em (a : Family (↥t)) : Ev (a.1 ∈ s) :=
    e.mono fun v => v.subset a.2
  have card : Std (plan .low).k (Fintype.card (↥t)) :=
    (hs.congr (x' := t) (e.mono Eq.symm)).map (fun r => Fintype.card (↥r))
  suffices Comp (plan .low) W ((mat t active M)⁻¹ ii kk) by
    exact this.congr (here_all back_pad ii kk ¡e)
  apply feasible_inv card
  · intro a b
    exact Comp.sum_fixed_type _ ((std_set.map Finset.card).mono (plan .low).early.le) _
      (fun l hl => (c a l (em a) hl).mul (c b l (em b) hl))
  · intro _ v
    exact filter_all _ => (congrArg (fun r => (mat r active M).det) ¡e).trans_ne
      ¡(h v).nonsingular
  · intro _ v a b
    exact Budget.Bound.trans (.of_ev_eq (filter_all _ => back_pad a b ¡e))
      (((h v).bound_back (em a) (em b)).mono
        ((Budget.level_mono YY_le_TicketLvl).trans (plan .low).stage_le_poly))

variable {s : Hy (Finset I)} {D : Var (Problem I)}

lemma feasible_right (hs : Std ReaderLvl s) (h : Ready W s D)
    {i : Hy I} {l : Hy Lane} (hi : Ev (i ∈ s)) (hl : Ev (l ∈ active)) :
    Comp (plan .low) W (right s active D l i) := by
  have hs' := hs.map (· ×ˢ Finset.univ (α := TT))
  have c (p : Hy (I × TT)) (j : Hy Lane) (e : Ev (p ∈ s ×ˢ Finset.univ)) (g : Ev (j ∈ active)) :
      Comp (plan .low) W (D.entries p j) :=
    ((h.coef p.1 j (e.mono fun v => (Finset.mem_product.mp v).1) g).coeff 0).entry p.2 ()
  refine Comp.matrix_fixed fun _ k => ?_
  simp only [right, Matrix.of_apply, polar]
  apply Comp.sum_fixed_type _ ((hs'.map Finset.card).mono (plan .low).early.le)
  intro p hp
  apply (c p l hp hl).mul
  exact feasible_back hs' (M := D.entries) (fun a => (h.good a).rank) c hp
    (hi.mono fun w => Finset.mem_product.mpr ⟨w, Finset.mem_univ k⟩)

lemma feasible_route (hs : Std ReaderLvl s) (h : Ready W s D) :
    ∀ l : Hy Lane, Ev (l ∈ active) →
      CompW (plan .low) W (route s active D count l) := by
  have loc : Local ReaderLvl (fun j : Hy ℕ => ∀ l : Hy Lane, Ev (l ∈ active) →
      CompW (plan .low) W (route s active D j l)) := by
    show_local
  refine loc.induction ?_ ?_ count (std_count.mono (by decide))
  · intro l _
    simp only [route_zero, Pi.zero_apply]
    exact .zero
  intro j _ ih l hl
  simp only [route_succ]
  refine (ih l hl).add ?_
  unfold correct
  refine CompW.sum_fixed_type _ ((hs.map Finset.card).mono (plan .low).early.le) _
    (fun i hi => (CompW.C (feasible_right hs h hi hl)).mul ?_)
  unfold resid
  exact (h.rhs i hi).sub (CompW.sum_fixed_type _
    ((std_set.map Finset.card).mono (plan .low).early.le) _
    (fun u hu => (h.coef i u hi hu).mul (ih u hu)))

end

public theorem machinery_ok : @SolverOk machinery := by
  let := machinery
  exact {
    solve ok _ _ _ hs h := by
      have := ok.fact
      exact route_solves hs h
    invert ok _ d h := by
      have := ok.fact
      exact undo_inverts d h
    run hs h := feasible_route hs h
  }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.CPU.Low.Gram.machinery SmoothBranching.CPU.Low.Gram.machinery_ok

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Low.Gram
