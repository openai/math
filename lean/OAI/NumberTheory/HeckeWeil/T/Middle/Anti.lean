module
public import OAI.NumberTheory.HeckeWeil.T.Middle.Path
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Exterior

/-!
# Split kernel and norm bound
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X Y : Type}

namespace Middle

variable {P : Price E C} (B : Backing P)
variable {Z : Type}

/-- Each column supported on at most one row, with small coefficients. -/
def LeanCol (A : Matrix Y X B.F) : Prop :=
  (∀ y z x, A y x ≠ 0 → A z x ≠ 0 → y = z) ∧
  ∀ y x, C.scalar (B.e (A y x)) ≤ 0

lemma lean_mul [Fintype Y] {A : Matrix Z Y B.F} {D : Matrix Y X B.F}
    (ha : LeanCol B A) (hd : LeanCol B D) : LeanCol B (A * D) := by
  simp only [LeanCol, Matrix.mul_apply]
  have cell x :
      (∀ z z', ∑ y, A z y * D y x ≠ 0 → ∑ y, A z' y * D y x ≠ 0 → z = z') ∧
      (∀ z, C.scalar (B.e (∑ y, A z y * D y x)) ≤ 0) := by
    by_cases h : ∃ y, D y x ≠ 0
    · obtain ⟨y, hy⟩ := h
      have e z : ∑ y, A z y * D y x = A z y * D y x :=
        Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun r _ hr => by
          rw [show D r x = 0 from by_contra fun n => hr (hd.1 _ _ _ n hy), mul_zero]
      simp_rw [e, map_mul, C.scalar_mul]
      exact ⟨fun _ _ h k => ha.1 _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul k),
        fun _ => add_nonpos (ha.2 ..) (hd.2 ..)⟩
    · push Not at h; simp [h]
  exact ⟨fun _ _ x => (cell x).1 _ _, fun _ x => (cell x).2 _⟩

open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

variable {n k : ℕ}

private lemma good_sign (i : Fin n) (s : Finset (Fin n)) :
    C.scalar (B.e (sign B.F i s)) ≤ 0 := by
  simp [C.scalar_nonpos, sign]

lemma lean_contract (i : Fin n) : LeanCol B (contract (b := k) _ i) := by
  refine ⟨fun y z x => ?_, fun y x => ?_⟩
  · intro h g
    apply Subtype.ext
    simp [contract] at h g; grind
  · rw [contract]; split
    · exact good_sign ..
    · simp

lemma lean_create (i : Fin n) : LeanCol B (create (b := k) _ i) := by
  refine ⟨fun y z x => ?_, fun y x => ?_⟩
  · intro h g
    apply Subtype.ext
    simp [create] at h g; grind
  · rw [create]; split
    · exact good_sign ..
    · simp

private lemma cap {I : Type} [Fintype I] [Nonempty I] {f : I → WithBot ℝ}
    {c : ℝ} (h : ∀ i, f i ≤ ↑c) :
    soft C.c f ≤ ↑(c + C.c * Real.log (Nat.card I)) := by
  simpa [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card] using OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg h

variable {I R : Type} [Finite I] [Nonempty I]

lemma toll [Finite R] [Nonempty R] (M : Matrix (I × (R × R)) I B.F)
    (hm : ∀ i j, LeanCol B (Matrix.of fun u v => M (i, u, v) j)) :
    C.toll 0 0 (M.map B.e) ≤
      ↑(C.c * Real.log (Nat.card R) + 2 * C.c * Real.log (Nat.card I)) := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite R
  rw [← C.feeOp_eq, two_mul, add_mul, ← add_assoc, ← zero_add (C.c * Real.log (Nat.card R))]
  refine (C.feeOp_bound _).trans ?_
  rw [C.mass_eq, soft_prod']
  refine cap fun j => ?_
  rw [soft_prod]
  refine cap fun i => ?_
  rw [soft_prod']
  refine cap fun v => ?_
  rw [← C.mass_eq]
  exact C.mass_sparse (fun _ _ h k => (hm i j).1 _ _ v
    (fun e => h ((congrArg B.e e).trans (map_zero _)))
    (fun e => k ((congrArg B.e e).trans (map_zero _)))) (fun _ => (hm i j).2 _ _)

variable (o a b : E)

/-- Cost bound for half of telescoping kernel. -/
def purse (s t : E) [Finite R] (M : Matrix (I × (R × R)) I B.F) : Prop :=
  B.Q.choi (View.atom s I) (out I R o a b) M + C.toll 0 0 (M.map B.e) ≤
    ↑((dist s t + C.c) * Real.log (Nat.card R) + 2 * C.c * Real.log (Nat.card I))

variable [DecidableEq I]

lemma telescope (he : dist a o + dist o b = dist a b) (hI : 1 < Nat.card I) :
    ∃ (W : Type) (_ : Finite W) (_ : Nonempty W)
      (L M : Matrix (I × (W × W)) I B.F),
      purse B o a b a b L ∧ purse B o a b b a M ∧
      ∀ i u v j, L (i, u, v) j + M (i, u, v) j =
        (if i = j then (if u = v then 1 else 0) else 0) := by
  let n := Nat.card I
  let σ : I ≃ Fin n := Finite.equivFin I
  obtain ⟨k, hk, h₁, h₂⟩ := exists_level n (by exact Nat.card_pos) (d := 1) (c := 0)
    (by rw [abs_zero, one_mul]; exact Real.log_pos (by exact_mod_cast hI))
  rw [one_mul, sub_nonpos] at h₁
  rw [one_mul, neg_zero, sub_nonpos] at h₂
  have : Nonempty (Level n k) := nonempty_Level (by omega)
  have : Nonempty (Level n (k + 1)) := nonempty_Level (by omega)
  have : Nonempty (Level n (k + 2)) := nonempty_Level hk
  refine ⟨Level n (k + 1), inferInstance, inferInstance,
    path (fun j => contract _ (σ j)) (fun i => create _ (σ i)),
    path' (fun i => create (b := k) _ (σ i)) (fun j => contract _ (σ j)), ?_, ?_, ?_⟩
  · unfold purse
    refine (add_le_add (path_cost _ _ _ _ _ _ h₁) (toll B _ (fun i j =>
      lean_mul B (lean_contract B (σ j)) (lean_create B (σ i))))).trans ?_
    rw [he, add_mul, add_assoc, ← WithBot.coe_add]
  · unfold purse
    refine (add_le_add (path'_cost _ _ _ _ _ _ h₂) (toll B _ (fun i j =>
      lean_mul B (lean_create B (σ i)) (lean_contract B (σ j))))).trans ?_
    rw [he, dist_comm, add_mul, add_assoc, ← WithBot.coe_add]
  · intro i u v j
    simp only [path, path', Matrix.of_apply]
    rw [← Matrix.add_apply, anticommutator]
    simp only [Equiv.apply_eq_iff_eq]
    split <;> simp [Matrix.one_apply]

end Middle

end OAI.NumberTheory.HeckeWeil.T
