module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExecVectorSearch

/-!
# Matrices on a listed type

For square matrices (especially Hessians), we show how to also
access the inverse if known to be of moderate size. The solve uses
vector search. Dimension at most `base^5`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow
open Ultra

variable {M : Model} {P : Plan} {U W : Work}

open scoped Matrix Matrix.Norms.Elementwise

variable {ι : Var Type} {L : Slice (Listing ι)}

/-- Entry access, for square matrices with listed indices. Assumes a nonempty index
type at all rows. -/
def MatAccess (P : Plan) (W : Work) (L : Slice (Listing ι))
    {E : Type} [Coords E] (A : Slice (Matrix ι ι E)) : Prop :=
  ∀ ⦃U⦄, U ⊒[P] W → ∀ i j : Slice ι, Runs P U (L.rank i) → Runs P U (L.rank j) →
    Comp P U (A i j)

namespace MatAccess

section

variable {E : Type} [Coords E] {A B : Slice (Matrix ι ι E)}

theorem mono (h : MatAccess P W L A) (e : U ⊒[P] W) : MatAccess P U L A :=
  fun _ r => h (r.trans e)

theorem congr (h : MatAccess P W L A) (e : Here W (A = B)) : MatAccess P W L B :=
  fun _ r i j hi hj => (h r i j hi hj).congr (here_all by dsimp only at *; rw [¿(e.mono r)])

theorem transpose (h : MatAccess P W L A) : MatAccess P W L Aᵀ :=
  fun _ r i j hi hj => h r j i hj hi

theorem row (h : MatAccess P W L A) {i : Slice ι} (hi : Runs P W (L.rank i)) :
    VecAccess P W L (fun j => A i j) :=
  fun _ r j hj => h r i j (hi.mono r) hj

theorem col (h : MatAccess P W L A) {j : Slice ι} (hj : Runs P W (L.rank j)) :
    VecAccess P W L (fun i => A i j) :=
  h.transpose.row hj

theorem of_rows (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ i : Slice ι, Runs P U (L.rank i) →
    VecAccess P U L (fun j => A i j)) :
    MatAccess P W L A :=
  fun _ r i j hi hj => h r i hi .rfl j hj

theorem of_cols (h : ∀ ⦃U⦄, U ⊒[P] W → ∀ j : Slice ι, Runs P U (L.rank j) →
    VecAccess P U L (fun i => A i j)) :
    MatAccess P W L A :=
  fun _ r i j hi hj => h r j hj .rfl i hi

theorem norm [NormedAddCommGroup E] [CompNorm E]
    [∀ [p : UIdx] [Query p], Nonempty ι] [∀ [p : UIdx] [Query p], Fintype ι]
    (h : MatAccess P W L A) (b : Runs P W L.n) :
    Comp P W ‖A‖ := by
  have s : VecAccess P W L (fun i => ‖fun j => A i j‖) :=
    fun _ r _ hi => ((h.mono r).row hi).norm (b.mono r)
  refine s.of_max b (here_all norm_le_pi_norm (fun i j => A i j)) (here_all ?_)
  dsimp only
  obtain ⟨i, g⟩ := Finite.exists_max (fun i => ‖fun j => A i j‖)
  exact ⟨i, (norm_le_pi_norm (fun i j => A i j) i).antisymm
    ((pi_norm_le_iff_of_nonempty _).mpr g)⟩

end

end MatAccess

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coords E] [CoordSpace E]

theorem VecAccess.sub {x y : Slice (ι → E)}
    (h : VecAccess P W L x) (g : VecAccess P W L y) : VecAccess P W L (x - y) :=
  fun _ r i hi => (h r i hi).sub (g r i hi)

variable {K : Type} [NormedField K] [NormedSpace ℝ K]
  [Coords K] [CoordSpace K] [CompField K]
  {A B : Slice (Matrix ι ι K)}

theorem MatAccess.one [∀ [p : UIdx] [Query p], DecidableEq ι] :
    MatAccess P W L (1 : Slice (Matrix ι ι K)) :=
  fun _ _ _ _ hi hj => (Comp.ite (P := P) (.of_rank_eq hi hj) Comp.kone Comp.zero).congr
    (here_all (Matrix.one_apply ..).symm)

variable [∀ [p : UIdx] [Query p], Nonempty ι] [∀ [p : UIdx] [Query p], Fintype ι]

theorem VecAccess.dot {x y : Slice (ι → K)} (h : VecAccess P W L x) (g : VecAccess P W L y)
    (b : Comp P W (L.n : Var ℝ)) :
    Comp P W (x ⬝ᵥ y) :=
  VecAccess.sum (x := fun i => x i * y i)
    (fun _ r i hi => (h r i hi).kmul (g r i hi)) b

theorem MatAccess.mulVec {x : Slice (ι → K)}
    (h : MatAccess P W L A) (g : VecAccess P W L x)
    (b : Comp P W (L.n : Var ℝ)) :
    VecAccess P W L (A *ᵥ x) :=
  fun _ r _ hi => ((h.mono r).row hi).dot (g.mono r) (b.mono r)

theorem VecAccess.vecMul {x : Slice (ι → K)}
    (g : VecAccess P W L x) (h : MatAccess P W L A)
    (b : Comp P W (L.n : Var ℝ)) :
    VecAccess P W L (x ᵥ* A) :=
  fun _ r _ hi => (g.mono r).dot ((h.mono r).col hi) (b.mono r)

theorem MatAccess.mul (h : MatAccess P W L A) (g : MatAccess P W L B)
    (b : Comp P W (L.n : Var ℝ)) :
    MatAccess P W L (A * B) :=
  fun _ r _ _ hi hj => ((h.mono r).row hi).dot ((g.mono r).col hj) (b.mono r)

omit [CompField K] in
theorem MatAccess.trace (h : MatAccess P W L A) (b : Comp P W (L.n : Var ℝ)) :
    Comp P W (A.trace) :=
  VecAccess.sum (x := fun i => A i i) (fun _ r i hi => h r i i hi hi) b

private theorem norm_mulVec_le {I R : Type} [Fintype I] [NormedField R] (D : Listing I)
    (A : Matrix I I R) (x : I → R) :
    ‖A *ᵥ x‖ ≤ D.n * (‖A‖ * ‖x‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have term (j : I) : ‖A i j * x j‖ ≤ ‖A‖ * ‖x‖ :=
    (norm_mul_le ..).trans (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
      (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _))
  change ‖∑ j, A i j * x j‖ ≤ _
  simpa [D.card] using norm_sum_le_of_le Finset.univ (fun j _ => term j)

namespace MatAccess

variable [CompNorm K] [∀ [p : UIdx] [Query p], DecidableEq ι]

theorem solve {x : Slice (ι → K)}
    (h : MatAccess P W L A) (g : VecAccess P W L x)
    (b : Comp P W (L.n : Var ℝ))
    (size : Here W (L.n ≤ P.base ^ 5)) (unit : Here W (IsUnit A))
    (bound : ∀ [Point], Active W → ‖A⁻¹‖ ≲[P.poly] 1) :
    VecAccess P W L (A⁻¹ *ᵥ x) := by
  have count := b.safe.run
  have cx := g.norm count
  have ca := h.norm count
  refine VecAccess.of_residual P count size (fun y => ‖A *ᵥ y - x‖) ?_ ?_ ?_
  · intro U e y a
    exact (((h.mono e).mulVec a (b.mono e)).sub (g.mono e)).norm (count.mono e)
  · intro _ p
    have : Ev (‖A⁻¹ *ᵥ x‖ ≤ L.n * (‖A⁻¹‖ * ‖x‖)) :=
      .of_forall (norm_mulVec_le ..)
    ugrow [this, b.bound p, bound p, cx.bound p]
  · intro _ p y _
    have d : Ev (IsUnit A.det) :=
      filter_all _ => (Matrix.isUnit_iff_isUnit_det _).mp ¡(unit.ev p)
    constructor
    · intro eq
      have : Ev (‖A *ᵥ y - x‖ ≤ L.n * (‖A‖ * ‖y - A⁻¹ *ᵥ x‖)) :=
        filter_all _ => by
          have g := norm_mulVec_le L A (y - A⁻¹ *ᵥ x)
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ¡d,
            Matrix.one_mulVec] at g
          exact g
      ugrow [this, b.bound p, ca.bound p, eq]
    · intro eq
      have : Ev (‖y - A⁻¹ *ᵥ x‖ ≤ L.n * (‖A⁻¹‖ * ‖A *ᵥ y - x‖)) :=
        filter_all _ => by
          have g := norm_mulVec_le L (A⁻¹) (A *ᵥ y - x)
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ¡d,
            Matrix.one_mulVec] at g
          exact g
      ugrow [this, b.bound p, bound p, eq]

/-- Access to the inverse given invertibility and a moderate bound
on the inverse. -/
theorem inv (h : MatAccess P W L A)
    (b : Comp P W (L.n : Var ℝ))
    (size : Here W (L.n ≤ P.base ^ 5)) (unit : Here W (IsUnit A))
    (bound : ∀ [Point], Active W → ‖A⁻¹‖ ≲[P.poly] 1) :
    MatAccess P W L (A⁻¹) := by
  suffices MatAccess P W L (A⁻¹ * 1) from this.congr (here_all mul_one _)
  refine of_cols (fun U e j hj => ?_)
  exact (h.mono e).solve (MatAccess.one.col hj) (b.mono e) (size.mono e)
    (unit.mono e) (fun p => bound (p.up e))

end MatAccess

/-! ### Hy indices -/

section few
variable {G : Type} [Coords G] {τ : Hy Type} {J : Family (Listing τ)}
    [∀ [UIdx], Finite τ] {Z : Vars (Matrix τ τ G)}

theorem Comp.matAccess (h : Comp P W Z) (s : Std P.stage J.n) :
    MatAccess P W J Z :=
  fun _ r _ _ hi hj =>
    ((h.mono r).rows.app_few (.of_rank s hi)).app_few (.of_rank s hj)

theorem MatAccess.feasible [∀ [UIdx], Nonempty τ] (h : MatAccess P W J Z)
    (s : Std P.stage J.n) :
    Comp P W Z :=
  .matrix fun i j => h .rfl i j (.rank_fixed s i) (.rank_fixed s j)

end few

namespace Comp

theorem submatrix {I J S T G : Hy Type} [∀ [UIdx], Coords G]
    [∀ [UIdx], Finite I] [∀ [UIdx], Finite J] [∀ [UIdx], Finite S] [∀ [UIdx], Finite T]
    {Z : Vars (Matrix I J G)} (h : Comp P W Z)
    (r : Family (S → I)) (c : Family (T → J)) :
    Comp P W (Z.submatrix r c) :=
  of_coord fun i =>
    (h.coord (i.map (fun x => (r x.1, c x.2.1, x.2.2)))).congr
      (here_all by dsimp only; cases i <;> rfl)

private def pad {I R : Type} [Zero R] [One R] (X : Matrix I I R) :
    Matrix (I ⊕ Unit) (I ⊕ Unit) R :=
  Matrix.fromBlocks X 0 0 1

section
variable {I R : Type} [NormedField R] [Fintype I]

private theorem norm_pad (X : Matrix I I R) : ‖pad X‖ ≤ ‖X‖ + 1 := by
  refine (Matrix.norm_le_iff (by positivity)).mpr ?_
  rintro (i|_) (j|_)
  · exact (Matrix.norm_entry_le_entrywise_sup_norm X).trans (le_add_of_nonneg_right zero_le_one)
  · exact (norm_zero.trans_le (by positivity))
  · exact (norm_zero.trans_le (by positivity))
  · exact (norm_one.trans_le (le_add_of_nonneg_left (norm_nonneg _)))

private theorem pad_mul [DecidableEq I] (X : Matrix I I R) (h : IsUnit X) :
    pad X * pad X⁻¹ = 1 := by
  have g := Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det _).mp h)
  simp [pad, Matrix.fromBlocks_multiply, g]

end

variable {τ : Hy Type} [∀ [UIdx], Fintype τ] {Z : Vars (Matrix τ τ K)}

private theorem padded (h : Comp P W Z) : Comp P W (pad Z) := by
  apply matrix
  intro i j
  refine (ite (.fixed (i.isRight = true ∧ j.isRight = true)) kone
    ((h.rows.app_option i.getLeft? zero).app_option j.getLeft? zero)).congr (here_all ?_)
  change (if i.isRight = true ∧ j.isRight = true then 1 else
    j.getLeft?.elim 0 (i.getLeft?.elim 0 fun i j => Z i j)) = pad Z i j
  cases i <;> cases j <;> rfl

variable [CompNorm K] [∀ [UIdx], DecidableEq τ]

private theorem invNE [∀ [UIdx], Nonempty τ]
    (h : Comp P W Z) (s : Std P.stage (Fintype.card τ)) (unit : Here W (IsUnit Z))
    (bound : ∀ [Point], Active W → ‖Z⁻¹‖ ≲[P.poly] 1) :
    Comp P W Z⁻¹ :=
  ((h.matAccess (J := Listing.fixed τ) s).inv (nat_std s)
    (here_all (¡(P.lt_base s)).le.trans (Nat.le_self_pow (by decide) _))
    unit bound).feasible s

/-- Matrix inverse in standard dimension, given invertibility and a
moderate bound on the inverse. Also works for varying emptiness
(by padding with a unit block). -/
theorem mat_inv_std
    (h : Comp P W Z) (s : Std P.stage (Fintype.card τ)) (unit : Here W (IsUnit Z))
    (bound : ∀ [Point], Active W → ‖Z⁻¹‖ ≲[P.poly] 1) :
    Comp P W Z⁻¹ := by
  have eq : Here W ((pad Z)⁻¹ = pad Z⁻¹) :=
    here_all Matrix.inv_eq_right_inv (pad_mul Z ¿unit)
  suffices Comp P W (pad Z)⁻¹ from
    (this.congr eq).submatrix Sum.inl Sum.inl
  refine invNE h.padded ?_ (here_all isUnit_iff_exists_inv.mpr ⟨_, pad_mul Z ¿unit⟩) ?_
  · simpa only [Fintype.card_sum] using s.map (· + Fintype.card Unit)
  · intro _ p
    have : Ev (‖(pad Z)⁻¹‖ ≤ ‖Z⁻¹‖ + 1) :=
      filter_all _ => (congrArg (‖·‖) ¡(eq.ev p)).trans_le (norm_pad _)
    ugrow [this, bound p]

end Comp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas
