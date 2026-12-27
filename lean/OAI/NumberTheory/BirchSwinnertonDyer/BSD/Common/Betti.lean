module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationBasic

/-!
# The Betti lattice

When the absolute Betti lattice is finite free, the chosen coordinates
identify the Betti lattice of a marked motive with the pullback of the
exponential under the point map from the source lattice. No further
geometric assumptions are needed in this file.
-/

@[expose] public noncomputable section

/-! ## Block coordinates -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.OneMotive

variable {Y : GS ℚ} {a : Shape} (M : OneMotive Y a)
variable {R : Type*} [Semiring R]

/-- Insert in first block. -/
def incl : (Y.cofShape → R) →ₗ[R] (M.shape → R) where
  toFun v := Sum.elim (fun i => v (.inl i)) 0
  map_add' := by intros; funext i; cases i; exact rfl; exact (add_zero _).symm
  map_smul' c _ := by funext i; cases i; exact rfl; exact (mul_zero c).symm

/-- Insert in last block. -/
def lift : (a → R) →ₗ[R] (M.shape → R) where
  toFun v := Sum.elim 0 v
  map_add' := by intros; funext i; cases i; exact (add_zero _).symm; exact rfl
  map_smul' c _ := by funext i; cases i; exact (mul_zero c).symm; exact rfl

/-- Restrict to first block. -/
def rest : (M.shape → R) →ₗ[R] (Y.cofShape → R) where
  toFun v i := v (M.left i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma rest_apply (v : M.shape → R) (i : Y.cofShape) : M.rest v i = v (M.left i) := rfl

lemma proj_apply (v : M.shape → R) (i : a) : M.proj v i = v (M.right i) := rfl

@[simp] lemma incl_inl (v : Y.cofShape → R) (i : Y.bettiShape) :
    M.incl v (.inl i) = v (.inl i) := rfl

@[simp] lemma incl_left (v : Y.cofShape → R) (i : Y.cofShape) :
    M.incl v (M.left i) = v i := by
  rcases i with (i | i)
  · rfl
  · exact Fin.elim0 i

@[simp] lemma incl_right (v : Y.cofShape → R) (i : a) :
    M.incl v (M.right i) = 0 := rfl

@[simp] lemma lift_inl (v : a → R) (i : Y.bettiShape) : M.lift v (.inl i) = 0 := rfl

@[simp] lemma lift_left (v : a → R) (i : Y.cofShape) : M.lift v (M.left i) = 0 := by
  rcases i with (i | i)
  · rfl
  · exact Fin.elim0 i

@[simp] lemma lift_right (v : a → R) (i : a) : M.lift v (M.right i) = v i := rfl

@[simp] lemma rest_incl (v : Y.cofShape → R) : M.rest (M.incl v) = v :=
  funext (M.incl_left _)

@[simp] lemma rest_lift (v : a → R) : M.rest (M.lift v) = 0 :=
  funext (M.lift_left _)

@[simp] lemma proj_incl (v : Y.cofShape → R) : M.proj (M.incl v) = 0 := rfl
@[simp] lemma proj_lift (v : a → R) : M.proj (M.lift v) = v := rfl

lemma blocks_ext {v w : M.shape → R} (h₁ : M.rest v = M.rest w)
    (h₂ : M.proj v = M.proj w) : v = w := by
  funext i
  rcases i with (i | i)
  · exact congrFun h₁ (.inl i)
  · exact congrFun h₂ i

@[simp] lemma incl_add_lift (v : M.shape → R) :
    M.incl (M.rest v) + M.lift (M.proj v) = v := by
  apply M.blocks_ext <;> simp

lemma incl_injective : Function.Injective (M.incl (R := R)) :=
  Function.LeftInverse.injective (M.rest_incl)

lemma proj_surjective : Function.Surjective (M.proj (R := R)) :=
  Function.RightInverse.surjective (M.proj_lift)

lemma exact_incl_proj : Function.Exact (M.incl (R := R)) M.proj := by
  intro v
  constructor
  · intro h
    exact ⟨M.rest v, by simpa only [h, map_zero, add_zero] using M.incl_add_lift v⟩
  · rintro ⟨w, rfl⟩
    exact M.proj_incl w

lemma left_injective : Function.Injective M.left := by
  rintro (i | i) (j | j) h
  · exact congrArg _ (Sum.inl.inj h)
  · exact Fin.elim0 j
  · exact Fin.elim0 i
  · exact Fin.elim0 i

lemma right_injective : Function.Injective M.right := fun _ _ h => Sum.inr.inj h

lemma left_ne_right (i : Y.cofShape) (j : a) : M.left i ≠ M.right j := by
  rcases i with (i | i)
  · simp [left_inl, right]
  · exact Fin.elim0 i

@[elab_as_elim] lemma shape_cases {P : M.shape → Prop}
    (l : ∀ i, P (M.left i)) (r : ∀ j, P (M.right j)) : ∀ i, P i :=
  Sum.rec (fun i => l (.inl i)) r

lemma sum_blocks {A : Type*} [AddCommMonoid A] (f : M.shape → A) :
    ∑ i, f i = ∑ i, f (M.left i) + ∑ i, f (M.right i) := by
  rw [← Equiv.sum_comp M.blocks f, Fintype.sum_sum_type]
  rfl

@[simp] lemma rest_single_left (i : Y.cofShape) (r : R) :
    M.rest (Pi.single (M.left i) r) = Pi.single i r := by
  funext j
  simp [rest_apply, Pi.single_apply, M.left_injective.eq_iff]

@[simp] lemma proj_single_left (i : Y.cofShape) (r : R) :
    M.proj (Pi.single (M.left i) r) = 0 := by
  funext j
  exact Pi.single_eq_of_ne (Ne.symm (M.left_ne_right i j)) _

@[simp] lemma rest_single_right (i : a) (r : R) :
    M.rest (Pi.single (M.right i) r) = 0 := by
  funext j
  exact Pi.single_eq_of_ne (M.left_ne_right j i) _

@[simp] lemma proj_single_right (i : a) (r : R) :
    M.proj (Pi.single (M.right i) r) = Pi.single i r := by
  funext j
  simp [proj_apply, Pi.single_apply, M.right_injective.eq_iff]

lemma incl_single (i : Y.cofShape) (r : R) :
    M.incl (Pi.single i r) = Pi.single (M.left i) r := by
  apply M.blocks_ext <;> simp

lemma lift_single (i : a) (r : R) :
    M.lift (Pi.single i r) = Pi.single (M.right i) r := by
  apply M.blocks_ext <;> simp

@[simp] lemma perCol_left (i : Y.cofShape) :
    M.perCol (M.left i) = Y.perCol i := by
  rcases i with (i | i)
  · rfl
  · exact Fin.elim0 i

@[simp] lemma per_incl (v : Y.cofShape → ℂ) : M.per (M.incl v) = Y.per v := by
  rw [per_apply, sum_blocks]
  simp only [incl_left, perCol_left, incl_right, zero_smul, Finset.sum_const_zero, add_zero]
  exact (Y.emptyMotive.per_apply v).symm

@[simp] lemma perZ_incl (v : Y.cofShape → ℤ) : M.perZ (M.incl v) = Y.perZ v := by
  rw [perZ_apply, sum_blocks]
  simp only [incl_left, perCol_left, incl_right, zero_smul, Finset.sum_const_zero, add_zero]
  exact (Y.emptyMotive.perZ_apply v).symm

lemma per_lift (v : a → ℂ) : M.per (M.lift v) = ∑ i, v i • M.log i := by
  rw [per_apply, sum_blocks]
  simp [right]

@[simp] lemma perZ_lift (v : a → ℤ) : M.perZ (M.lift v) = M.logs v := by
  rw [perZ_apply, sum_blocks, logs, Fintype.linearCombination_apply]
  simp [right]

lemma perZ_rest (v : M.shape → ℤ) :
    Y.perZ (M.rest v) = M.perZ v - M.logs (M.proj v) := by
  rw [eq_sub_iff_add_eq, ← perZ_incl M, ← perZ_lift, ← map_add, incl_add_lift]

variable {S : Type*} [Semiring S]

lemma map_incl (f : R →+* S) (v : Y.cofShape → R) :
    f ∘ (M.incl v) = M.incl (f ∘ v) := by
  funext i
  cases i using M.shape_cases <;> simp

lemma map_lift (f : R →+* S) (v : a → R) :
    f ∘ (M.lift v) = M.lift (f ∘ v) := by
  funext i
  cases i using M.shape_cases <;> simp

open Matrix
variable (R)

/-- Matrix of the first block inclusion. -/
def inclMat : Matrix M.shape Y.cofShape R :=
  .of fun i j => if i = M.left j then 1 else 0

/-- Matrix of the last block projection. -/
def projMat : Matrix a M.shape R :=
  .of fun i j => if M.right i = j then 1 else 0

variable {R}

@[simp] lemma map_inclMat (f : R →+* S) : (M.inclMat R).map f = M.inclMat S := by
  ext; simp [inclMat, apply_ite ⇑f]

@[simp] lemma map_projMat (f : R →+* S) : (M.projMat R).map f = M.projMat S := by
  ext; simp [projMat, apply_ite ⇑f]

@[simp] lemma mulVec_inclMat (v : Y.cofShape → R) :
    M.inclMat R *ᵥ v = M.incl v := by
  funext i
  cases i using M.shape_cases with
  | l i => simp [inclMat, mulVec, dotProduct, M.left_injective.eq_iff]
  | r i => simp [inclMat, mulVec, dotProduct, Ne.symm (M.left_ne_right _ _)]

@[simp] lemma mulVec_projMat (v : M.shape → R) :
    M.projMat R *ᵥ v = M.proj v := by
  funext i
  simp [projMat, mulVec, dotProduct, proj_apply]

@[simp] lemma mulVec_inclMat_transpose (v : M.shape → R) :
    (M.inclMat R)ᵀ *ᵥ v = M.rest v := by
  funext i
  simp [inclMat, mulVec, dotProduct, rest_apply]

@[simp] lemma mulVec_projMat_transpose (v : a → R) :
    (M.projMat R)ᵀ *ᵥ v = M.lift v := by
  funext i
  cases i using M.shape_cases with
  | l i => simp [projMat, mulVec, dotProduct, Ne.symm (M.left_ne_right _ _)]
  | r i => simp [projMat, mulVec, dotProduct, M.right_injective.eq_iff]

@[simp] lemma projMat_mul_inclMat : M.projMat R * M.inclMat R = 0 := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, zero_mulVec, mulVec_inclMat, mulVec_projMat, proj_incl]

lemma matrix_blocks :
    M.inclMat R * (M.inclMat R)ᵀ + (M.projMat R)ᵀ * M.projMat R = 1 := by
  apply ext_of_mulVec_single
  intro
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_inclMat_transpose,
    mulVec_inclMat, mulVec_projMat, mulVec_projMat_transpose, incl_add_lift, one_mulVec]

lemma mul_inclMat_apply {ι : Type*} (X : Matrix ι M.shape R) (i : ι) (j : Y.cofShape) :
    (X * M.inclMat R) i j = X i (M.left j) := by
  simp [mul_apply, inclMat]

lemma projMat_mul_apply {ι : Type*} (X : Matrix M.shape ι R) (i : a) (j : ι) :
    (M.projMat R * X) i j = X (M.right i) j := by
  simp [mul_apply, projMat]

lemma inclMat_col (i : Y.cofShape) :
    (M.inclMat R).col i = Pi.single (M.left i) 1 := by
  funext j; simp [inclMat, Pi.single_apply]

lemma projMat_row (i : a) :
    (M.projMat R).row i = Pi.single (M.right i) 1 := by
  funext j; simp [projMat, Pi.single_apply, eq_comm]

end BSD.Common.OneMotive

/-! ## Betti lattice -/

namespace BSD.Common

open Module

namespace GS

variable (Y : GS ℚ)

/-- Remove the empty block of indices. -/
def cofEquiv : Y.cofShape ≃ Y.bettiShape where
  toFun := Sum.elim id (fun i : Fin 0 => Fin.elim0 i)
  invFun := .inl
  left_inv := by rintro (_ | i); exact rfl; exact Fin.elim0 i
  right_inv _ := rfl

variable [Free ℤ Y.betti] [Module.Finite ℤ Y.betti]

/-- Basis of the Betti lattice corresponding to our coordinates. -/
def cofBasis : Basis Y.cofShape ℤ Y.betti :=
  Y.bettiBasis.reindex Y.cofEquiv.symm

lemma cofBasis_apply (i : Y.cofShape) : (Y.cofBasis i : Y.LieOver ℂ) = Y.perCol i := by
  rcases i with (i | i)
  · rw [cofBasis, Basis.reindex_apply, Equiv.symm_symm]
    exact congrArg Subtype.val (Y.bettiCol_eq i).symm
  · exact Fin.elim0 i

/-- Coordinates on the absolute Betti lattice. -/
def ofBetti : Y.betti ≃ₗ[ℤ] (Y.cofShape → ℤ) :=
  Y.cofBasis.equivFun

lemma symm_ofBetti_apply (v : Y.cofShape → ℤ) :
    Y.ofBetti.symm v = Y.toBetti v := by
  apply Subtype.ext
  rw [ofBetti, Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower, cofBasis_apply]
  exact (Y.emptyMotive.perZ_apply _).symm

lemma symm_ofBetti :
    Y.ofBetti.symm.toLinearMap = Y.toBetti :=
  LinearMap.ext (Y.symm_ofBetti_apply)

@[simp] lemma ofBetti_toBetti (v : Y.cofShape → ℤ) :
    Y.ofBetti (Y.toBetti v) = v := by
  rw [← symm_ofBetti_apply, LinearEquiv.apply_symm_apply]

@[simp] lemma toBetti_ofBetti (x : Y.betti) :
    Y.toBetti (Y.ofBetti x) = x := by
  rw [← symm_ofBetti_apply, LinearEquiv.symm_apply_apply]

@[simp] lemma perZ_ofBetti (x : Y.betti) :
    Y.perZ (Y.ofBetti x) = x :=
  congrArg Subtype.val (Y.toBetti_ofBetti x)

lemma toBetti_bijective : Function.Bijective Y.toBetti := by
  rw [← symm_ofBetti]
  exact Y.ofBetti.symm.bijective

lemma perZ_injective : Function.Injective Y.perZ := by
  intro v w h
  exact Y.toBetti_bijective.1 (Subtype.ext h)

lemma ofBetti_cofBasis (i : Y.cofShape) : Y.ofBetti (Y.cofBasis i) = Pi.single i 1 := by
  funext j
  rw [ofBetti, Basis.equivFun_self, Pi.single_apply]
  simp only [eq_comm]

lemma toBetti_single (i : Y.cofShape) (r : ℤ) :
    Y.toBetti (Pi.single i r) = r • Y.cofBasis i := by
  apply Subtype.ext
  rw [Submodule.coe_smul_of_tower, cofBasis_apply]
  exact Y.emptyMotive.perZ_single i r

lemma range_per :
    LinearMap.range Y.per = Submodule.span ℂ (Y.betti : Set (Y.LieOver ℂ)) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [per, OneMotive.per_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [← show Y.perCol i = Y.emptyMotive.perCol i from rfl, ← Y.cofBasis_apply]
    exact (Y.cofBasis i).prop
  · rw [Submodule.span_le]
    intro x hx
    exact ⟨_, (Y.emptyMotive.perZ_eq _).symm.trans (Y.perZ_ofBetti ⟨x, hx⟩)⟩

end GS

namespace OneMotive

variable {Y : GS ℚ} {a : Shape} (M : OneMotive Y a)

lemma per_surjective_of (h : Function.Surjective Y.per) : Function.Surjective M.per := by
  rintro x
  obtain ⟨v, rfl⟩ := h x
  exact ⟨M.incl v, M.per_incl v⟩

/-- Coordinates of the lattice vector corresponding to the compatible
pair (u,y); unspecified if incompatible. -/
def vec (u : a → ℤ) (y : Y.LieOver ℂ) : M.shape → ℤ :=
  Classical.epsilon fun v => M.proj v = u ∧ M.perZ v = y

variable [Free ℤ Y.betti] [Module.Finite ℤ Y.betti]

lemma ext_perZ {v w : M.shape → ℤ} (h : M.proj v = M.proj w)
    (h' : M.perZ v = M.perZ w) : v = w := by
  refine M.blocks_ext (Y.perZ_injective ?_) h
  rw [perZ_rest, perZ_rest, h', h]

variable {u : a → ℤ} {y : Y.LieOver ℂ}

lemma exists_vec (h : Y.expOver ℂ y = Y.extend ℚ ℂ (M.points u)) :
    ∃! v, M.proj v = u ∧ M.perZ v = y := by
  let x : Y.betti := ⟨y - M.logs u, (Y.mem_betti _).mpr (by
    rw [map_sub, exp_logs, h, sub_self])⟩
  let v := M.incl (Y.ofBetti x) + M.lift u
  have h₁ : M.proj v = u := by simp [v]
  have h₂ : M.perZ v = y := by simp [v, x]
  exact ⟨v, ⟨h₁, h₂⟩, fun w hw =>
    M.ext_perZ (hw.1.trans h₁.symm) (hw.2.trans h₂.symm)⟩

lemma vec_spec (h : Y.expOver ℂ y = Y.extend ℚ ℂ (M.points u)) :
    M.proj (M.vec u y) = u ∧ M.perZ (M.vec u y) = y :=
  Classical.epsilon_spec (M.exists_vec h).exists

lemma proj_vec (h : Y.expOver ℂ y = Y.extend ℚ ℂ (M.points u)) :
    M.proj (M.vec u y) = u :=
  (M.vec_spec h).1

lemma perZ_vec (h : Y.expOver ℂ y = Y.extend ℚ ℂ (M.points u)) :
    M.perZ (M.vec u y) = y :=
  (M.vec_spec h).2

@[simp] lemma vec_perZ (v : M.shape → ℤ) : M.vec (M.proj v) (M.perZ v) = v :=
  M.ext_perZ (M.proj_vec (M.exp_perZ v)) (M.perZ_vec (M.exp_perZ v))

open Matrix

variable {ι : Type*} [Fintype ι]
variable (u' : (ι → ℤ) →ₗ[ℤ] (a → ℤ)) (y' : (ι → ℤ) →ₗ[ℤ] Y.LieOver ℂ)

/-- Matrix for a compatible pair of linear maps; unspecified if incompatible. -/
def vecMat : Matrix M.shape ι ℤ :=
  Classical.epsilon fun X => ∀ v, M.proj (X *ᵥ v) = u' v ∧ M.perZ (X *ᵥ v) = y' v

lemma vecMat_spec (h : ∀ v, Y.expOver ℂ (y' v) = Y.extend ℚ ℂ (M.points (u' v))) :
    ∀ v, M.proj (M.vecMat u' y' *ᵥ v) = u' v ∧ M.perZ (M.vecMat u' y' *ᵥ v) = y' v := by
  classical
  let f : (ι → ℤ) →ₗ[ℤ] (M.shape → ℤ) :=
    { toFun v := M.vec (u' v) (y' v)
      map_add' v w := by
        apply M.ext_perZ
        · rw [map_add M.proj, M.proj_vec (h _), M.proj_vec (h _), M.proj_vec (h _), map_add]
        · rw [map_add M.perZ, M.perZ_vec (h _), M.perZ_vec (h _), M.perZ_vec (h _), map_add]
      map_smul' c v := by
        apply M.ext_perZ
        · rw [map_smul M.proj, M.proj_vec (h _), M.proj_vec (h _), map_smul]; rfl
        · rw [map_smul M.perZ, M.perZ_vec (h _), M.perZ_vec (h _), map_smul]; rfl }
  unfold vecMat
  refine Classical.epsilon_spec (p := fun X =>
    ∀ v, M.proj (X *ᵥ v) = u' v ∧ M.perZ (X *ᵥ v) = y' v) ?_
  exact ⟨LinearMap.toMatrix' f, fun v => by
    rw [LinearMap.toMatrix'_mulVec]
    exact M.vec_spec (h v)⟩

end OneMotive

end BSD.Common

/-! ## Morphisms -/

namespace BSD.Common.OneMotive

open CategoryTheory Matrix

variable {Y Z W : GS ℚ} {a b c : Shape}
variable (M : OneMotive Y a) (N : OneMotive Z b) (P : OneMotive W c)

lemma points_apply (u : a → ℤ) : M.points u = ∑ i, u i • M.point i :=
  Fintype.linearCombination_apply ..

lemma logs_apply (u : a → ℤ) : M.logs u = ∑ i, u i • M.log i :=
  Fintype.linearCombination_apply ..

@[simp] lemma points_single (i : a) (r : ℤ) :
    M.points (Pi.single i r) = r • M.point i := by
  rw [points_apply, Finset.sum_eq_single i
    (fun j _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
    (fun h => False.elim (h (Finset.mem_univ i))), Pi.single_eq_same]

@[simp] lemma logs_single (i : a) (r : ℤ) :
    M.logs (Pi.single i r) = r • M.log i := by
  rw [logs_apply, Finset.sum_eq_single i
    (fun j _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
    (fun h => False.elim (h (Finset.mem_univ i))), Pi.single_eq_same]

lemma mulVec_sum_col {ι κ R : Type*} [CommSemiring R] [Fintype κ]
    (d : Matrix ι κ R) (u : κ → R) :
    d *ᵥ u = ∑ i, u i • d.col i := by
  funext j
  simp [mulVec, dotProduct, mul_comm]

lemma points_mulVec (d : Matrix a b ℤ) (u : b → ℤ) :
    M.points (d *ᵥ u) = ∑ i, u i • M.points (d.col i) := by
  rw [mulVec_sum_col, map_sum]
  simp only [map_smul]

lemma logs_mulVec (d : Matrix a b ℤ) (u : b → ℤ) :
    M.logs (d *ᵥ u) = ∑ i, u i • M.logs (d.col i) := by
  rw [mulVec_sum_col, map_sum]
  simp only [map_smul]

@[simp] lemma zero_points : (0 : OneMotive Y a).points = 0 := by
  refine LinearMap.ext fun u => ?_
  simp [points_apply]

@[simp] lemma zero_logs : (0 : OneMotive Y a).logs = 0 := by
  refine LinearMap.ext fun u => ?_
  simp [logs_apply]

@[simp] lemma pullback_point (d : Matrix a b ℤ) (i : b) :
    (M.pullback d).point i = M.points (d.col i) := rfl

@[simp] lemma pullback_log (d : Matrix a b ℤ) (i : b) :
    (M.pullback d).log i = M.logs (d.col i) := rfl

@[simp] lemma pullback_points (d : Matrix a b ℤ) (u : b → ℤ) :
    (M.pullback d).points u = M.points (d *ᵥ u) := by
  rw [points_apply, points_mulVec]
  rfl

@[simp] lemma pullback_logs (d : Matrix a b ℤ) (u : b → ℤ) :
    (M.pullback d).logs u = M.logs (d *ᵥ u) := by
  rw [logs_apply, logs_mulVec]
  rfl

lemma ext_mark {M M' : OneMotive Y a}
    (h : ∀ u, M.points u = M'.points u) (k : ∀ u, M.logs u = M'.logs u) : M = M' := by
  apply OneMotive.ext
  · funext i; simpa using h (Pi.single i 1)
  · funext i; simpa using k (Pi.single i 1)

@[simp] lemma pullback_one : M.pullback 1 = M := by
  apply ext_mark <;> simp

@[simp] lemma pullback_zero : M.pullback (0 : Matrix a b ℤ) = 0 := by
  apply ext_mark <;> simp

@[simp] lemma zero_pullback (d : Matrix a b ℤ) :
    (0 : OneMotive Y a).pullback d = 0 := by
  apply ext_mark <;> simp

lemma pullback_pullback (d : Matrix a b ℤ) (e : Matrix b c ℤ) :
    (M.pullback d).pullback e = M.pullback (d * e) := by
  apply ext_mark <;> simp [mulVec_mulVec]

/-- Morphism condition, for u on targets and d on source lattices.
No condition is imposed on logarithm choices. -/
def IsMap (u : Y ⟶ Z) (d : Matrix b a ℤ) : Prop :=
  ∀ v, u.onPts ℚ (M.points v) = N.points (d *ᵥ v)

lemma isMap_iff (u : Y ⟶ Z) (d : Matrix b a ℤ) :
    M.IsMap N u d ↔ ∀ i, u.onPts ℚ (M.point i) = N.points (d.col i) := by
  constructor
  · intro h i
    simpa using h (Pi.single i 1)
  · intro h v
    rw [points_apply, map_sum, points_mulVec]
    simp only [map_zsmul, h]

lemma isMap_one_iff (N : OneMotive Z a) (u : Y ⟶ Z) :
    M.IsMap N u 1 ↔ ∀ i, u.onPts ℚ (M.point i) = N.point i := by
  constructor
  · intro h i
    have t := h (Pi.single i 1)
    rw [one_mulVec] at t
    simpa using t
  · intro h v
    simp only [points_apply, map_sum, one_mulVec, map_zsmul, h]

lemma isMap_id : M.IsMap M (𝟙 Y) 1 :=
  (M.isMap_one_iff ..).mpr (fun _ => rfl)

lemma isMap_zero : M.IsMap N 0 0 := by
  intro v
  rw [zero_mulVec, map_zero]
  rfl

lemma isMap_empty [IsEmpty a] (u : Y ⟶ Z) (d : Matrix b a ℤ) :
    M.IsMap N u d :=
  (M.isMap_iff ..).mpr (fun i => isEmptyElim i)

lemma isMap_pullback (d : Matrix a b ℤ) :
    (M.pullback d).IsMap M (𝟙 Y) d :=
  M.pullback_points d

lemma isMap_zero_source (u : Y ⟶ Z) :
    (0 : OneMotive Y a).IsMap N u 0 := by
  intro v; simp

lemma isMap_zero_zero (u : Y ⟶ Z) (d : Matrix b a ℤ) :
    (0 : OneMotive Y a).IsMap 0 u d := by
  intro v; simp

namespace IsMap

variable {M N P} {u u' : Y ⟶ Z} {v : Z ⟶ W}
variable {d d' : Matrix b a ℤ} {e : Matrix c b ℤ}

lemma comp (h : M.IsMap N u d) (h' : N.IsMap P v e) :
    M.IsMap P (u ≫ v) (e * d) := by
  intro x
  rw [← mulVec_mulVec, ← h', ← h]
  rfl

lemma add (h : M.IsMap N u d) (h' : M.IsMap N u' d') :
    M.IsMap N (u + u') (d + d') := by
  intro x
  rw [add_mulVec, map_add, ← h, ← h']
  rfl

lemma neg (h : M.IsMap N u d) : M.IsMap N (-u) (-d) := by
  intro x
  rw [neg_mulVec, map_neg, ← h]
  rfl

lemma inv {u : Y ≅ Z} (h : M.IsMap N u.hom d)
    {d' : Matrix a b ℤ} (hd : d * d' = 1) :
    N.IsMap M u.inv d' := by
  intro x
  conv_lhs => rw [← one_mulVec x, ← hd, ← mulVec_mulVec, ← h]
  exact (GS.isoPt u _).symm_apply_apply _

end IsMap

end BSD.Common.OneMotive

end OAI.NumberTheory.BirchSwinnertonDyer
