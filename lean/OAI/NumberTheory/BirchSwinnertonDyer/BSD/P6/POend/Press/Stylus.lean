module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press.Reach
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.March

/-!
# Single-column and single-row wire arrows

Adapt Ad arrow results. Matrices are on the label side;
on wires our writing implements columns going into a book
and rows going out of a book.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
open Ad Macro Roll _root_.Filter Filter _root_.Matrix Matrix

variable {ι : Type}

/-- Label matrix of column. -/
def point (z : ι → ℂ) : Matrix (Fin 2) (ι × Fin 2) ℝ :=
  .of fun a i => rMul (z i.1) a i.2

/-- Label matrix of row. -/
def shaft (z : ι → ℂ) : Matrix (ι × Fin 2) (Fin 2) ℝ :=
  .of fun i a => rMul (z i.1) i.2 a

lemma point_mean (x y : ι → ℂ) :
    point ((1/2:ℝ) • (x+y)) = (1/2:ℝ) • (point x + point y) := by
  ext
  simp only [point, of_apply, Matrix.smul_apply, Matrix.add_apply,
    Pi.smul_apply, Pi.add_apply, rMul_smul, rMul_add]

lemma shaft_mean (x y : ι → ℂ) :
    shaft ((1/2:ℝ) • (x+y)) = (1/2:ℝ) • (shaft x + shaft y) := by
  ext
  simp only [shaft, of_apply, Matrix.smul_apply, Matrix.add_apply,
    Pi.smul_apply, Pi.add_apply, rMul_smul, rMul_add]

variable [Fintype ι] [DecidableEq ι]

lemma point_frame (z : ι → ℂ) (g : Matrix ι ι ℂ) :
    point (g⁻¹ *ᵥ z) = point z * labels g := by
  ext a ⟨i,b⟩
  simp [point,labels,rMat_apply, mul_apply,Fintype.sum_prod_type,mulVec,dotProduct,
    rMul_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,rMul_mul,mul_apply]
  simp

lemma shaft_frame (z : ι → ℂ) (g : Matrix ι ι ℂ) (h : IsUnit g) :
    labels g * shaft (gᵀ *ᵥ z) = shaft z := by
  have e (x) : labels g * shaft x = shaft ((g⁻¹)ᵀ *ᵥ x) := by
    ext ⟨i,a⟩ b
    simp [shaft,labels,rMat_apply, mul_apply,Fintype.sum_prod_type,mulVec,dotProduct,
      rMul_sum,rMul_mul,Matrix.sum_apply]
  rw [e,mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)]
  simp


variable {p : Press}

/-- Single-sheet access. Lower: column arrow from sheet to book.
Upper: row arrow from book to sheet. -/
def Access (σ : Side) (Z : p.Book ι) (x : ℕ → ι → ℂ) (Y : p.Sheet) : Prop :=
  match σ with
  | .lower => Z.Arrow (point ∘ x) Y
  | .upper => Y.Arrow (shaft ∘ x) Z

/-- Similar, for scalar entries. -/
def Entry (σ : Side) (W : p.Sheet) (x : ℕ → ℂ) (Y : p.Sheet) : Prop :=
  match σ with
  | .lower => Y.Lead x W
  | .upper => W.Lead x Y

def merge {α : Type} [Fintype α] [DecidableEq α] (σ : Side) (x y : p.Stock α) : p.Stock α :=
  match σ with
  | .lower => x.high y
  | .upper => x.low y

namespace Access
variable {σ : Side} {Z Z' : p.Book ι} {x y z : ℕ → ι → ℂ} {X Y : p.Sheet}

lemma congr (h : Access σ Z x Y) (e : x =ᶠ[p.e.filter] y) : Access σ Z y Y := by
  cases σ <;> exact Arrow.congr h (e.mono fun _ => congrArg _)

lemma change (h : Access σ Z x Y) (e : Y.full = X.full) : Access σ Z x X := by
  cases σ
  · exact Arrow.change h rfl e
  · exact Arrow.change h e rfl

lemma join (h : Access σ Z x X) (k : Access σ Z x Y) :
    Access σ Z x (merge σ X Y) := by
  cases σ
  · exact arrow_to_high.mpr ⟨h,k⟩
  · exact arrow_from_low.mpr ⟨h,k⟩


lemma mean (h : Access σ Z x Y) (k : Access σ Z' y Y) :
    Access σ (merge σ Z Z') (fun n => (1/2:ℝ) • (x n + y n)) Y := by
  have half : ∀ᶠ _n in p.e.filter, |(1/2:ℝ)| ≤ 1 := by norm_num
  cases σ
  · rw [Access,merge]
    have h' := Arrow.mono h (show Z.full ≤ (Z.high Z').full by simp [full_high]) le_rfl
    have k' := Arrow.mono k (show Z'.full ≤ (Z.high Z').full by simp [full_high]) le_rfl
    exact ((h'.add k').smul half).congr (Eventually.of_forall fun _ => (point_mean ..).symm)
  · rw [Access,merge]
    have h' := Arrow.mono h le_rfl (show (Z.low Z').full ≤ Z.full by simp [full_low])
    have k' := Arrow.mono k le_rfl (show (Z.low Z').full ≤ Z'.full by simp [full_low])
    exact ((h'.add k').smul half).congr (Eventually.of_forall fun _ => (shaft_mean ..).symm)

lemma turn {g} (hg : ∀ᶠ n in p.e.filter, IsUnit (g n)) :
    Access σ (Z.turn g) x Y ↔
      Access σ Z (fun n => σ.reader (g n) *ᵥ x n) Y := by
  cases σ with
  | lower =>
    rw [Access, Roll.turn, arrow_act_source (hg.mono fun _ => ulabels),Access]
    simp only [Function.comp_def, Side.reader, point_frame]
  | upper =>
    rw [Access,Roll.turn,Access]
    conv_lhs => rw [← Y.act_one]
    apply arrow_frame (by simp) (hg.mono fun _ => ulabels)
    filter_upwards [hg] with n hn
    simp [Side.reader, shaft_frame _ _ hn]


lemma tuple {W : ι → p.Sheet} :
    Access σ (multi W) x Y ↔ ∀ i, Entry σ (W i) (fun n => x n i) Y := by
  cases σ
  · exact arrow_from_multi W Y (point ∘ x)
  · exact arrow_to_multi Y W (shaft ∘ x)

lemma plate_iff {W : p.Board} {w : ι → ℤ} {g}
    (hg : ∀ᶠ n in p.e.filter, IsUnit (g n)) :
    Access σ (plate W w g) x Y ↔
      ∀ i, Entry σ (W (w i) (-w i)) (fun n => (σ.reader (g n) *ᵥ x n) i) Y := by
  rw [plate,turn hg,tuple]

end Access

/-! ## Restricting accesses -/

variable (t : Split ι)

/-- Written in dyadic coordinates. -/
def atTwo (x : ℕ → t.V → ℤ) (n : ℕ) : Rank.L t.V := fun i => (x n i : ℤ_[2])

omit [Fintype ι] in
lemma atTwo_single (j : t.V) :
    atTwo t (fun _ => Pi.single j 1) = fun _ => Pi.single j 1 := by
  ext _ i; simp [atTwo,Pi.single_apply, apply_ite Int.cast]

open Cal
variable {t} {Z : p.Book ι} {Y : p.Sheet} {x : ℕ → t.V → ℤ}

lemma Access.probe (h : Access .lower Z (t.target ∘ x) Y) :
    (banded Z).Arrow (p.probe t (atTwo t x)) (banded Y) := by
  let v := t.embed (R := ℤ)
  let z n i := (v (x n) i : ℂ)
  rw [show t.target ∘ x = z from funext fun _ => funext (t.target_cast _)] at h
  rw [Access] at h

  have hp : p.e.Passes p.strip p.strip (point ∘ z) :=
    Eventually.of_forall fun n => sendRead_pass (v (x n)) (p.pages n)
  refine (h.restrict hp).congr (Eventually.of_forall fun i => ?_)
  rw [Wire.run,_root_.dite_eq_left (by exact sendRead_pass (v (x i.1)) (p.pages i.1))]
  unfold Press.probe atTwo
  rw [t.embed_map (x i.1) (Int.cast : ℤ → ℤ_[2]) (by simp)]
  exact sendRead_map (v (x i.1)) (p.pages i.1)

lemma Access.draw (h : Access .upper Z (t.target ∘ x) Y) :
    (banded Y).Arrow (p.draw t (atTwo t x)) (banded Z) := by
  let v := t.embed (R := ℤ)
  let z n i := (v (x n) i : ℂ)
  rw [show t.target ∘ x = z from funext fun _ => funext (t.target_cast _)] at h
  rw [Access] at h

  have hp : p.e.Passes p.strip p.strip (shaft ∘ z) :=
    Eventually.of_forall fun n => sendWrite_pass (v (x n)) (p.pages n)
  refine (h.restrict hp).congr (Eventually.of_forall fun i => ?_)
  rw [Wire.run,_root_.dite_eq_left (by exact sendWrite_pass (v (x i.1)) (p.pages i.1))]
  unfold Press.draw atTwo
  rw [t.embed_map (x i.1) (Int.cast : ℤ → ℤ_[2]) (by simp)]
  exact sendWrite_map (v (x i.1)) (p.pages i.1)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
