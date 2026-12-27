module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Decays.Decays
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Formal.End
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] {W : C}

variable {X Y Z U V : RList}

namespace RMat

lemma band_nonneg (i : Y) (j : X) : 0 ≤ band X Y i j := abs_nonneg _

lemma gain_nonneg (i : Y) (j : X) : 0 ≤ gain X Y i j := by unfold gain; positivity

lemma band_le (i : Y) (j : X) : band X Y i j ≤ gain X Y i j := by
  unfold band gain
  simpa using abs_sub (Y.r i : ℝ) (X.r j)

lemma band_symm (i : Y) (j : X) : band X Y i j = band Y X j i := abs_sub_comm ..

lemma gain_symm (i : Y) (j : X) : gain X Y i j = gain Y X j i := add_comm ..

lemma band_triangle (i : Z) (j : Y) (k : X) :
    band X Z i k ≤ band Y Z i j + band X Y j k :=
  abs_sub_le ..

lemma size_symm (i : Y) (j : X) : size X Y (i, j) = size Y X (j, i) := add_comm ..

lemma size_nonneg (i : Y × X) : 0 ≤ size X Y i := by unfold size; positivity

/-- Transposition (not generally product-reversing over a noncommutative ring). -/
def t (f : RMat W X Y) : RMat W Y X := fun j i => f i j

@[simp] lemma t_apply (f : RMat W X Y) (j : X) (i : Y) : f.t j i = f i j := rfl

open Classical in
/-- Action on the left factor. -/
def L (f : RMat W X Y) (Z : RList) : RMat W (X * Z) (Y * Z) :=
  fun i j => if i.2 = j.2 then f i.1 j.1 else 0

lemma L_apply (f : RMat W X Y) (i : (Y * Z : RList)) (j : (X * Z : RList))
    [Decidable (i.2 = j.2)] :
    f.L Z i j = if i.2 = j.2 then f i.1 j.1 else 0 := by
  by_cases h : i.2 = j.2 <;> simp [L, h]

open Classical in
/-- Action on the right factor. -/
def R (f : RMat W X Y) (Z : RList) : RMat W (Z * X) (Z * Y) :=
  fun i j => if i.1 = j.1 then f i.2 j.2 else 0

lemma R_apply (f : RMat W X Y) (i : (Z * Y : RList)) (j : (Z * X : RList))
    [Decidable (i.1 = j.1)] :
    f.R Z i j = if i.1 = j.1 then f i.2 j.2 else 0 := by
  by_cases h : i.1 = j.1 <;> simp [R, h]

open Classical in
/-- Action on the left factor for a column. -/
def LUnit (f : RMat W 1 Y) (Z : RList) : RMat W Z (Y * Z) :=
  fun i j => if i.2 = j then f i.1 () else 0

lemma LUnit_apply (f : RMat W 1 Y) (i : (Y * Z : RList)) (j : Z)
    [Decidable (i.2 = j)] :
    f.LUnit Z i j = if i.2 = j then f i.1 () else 0 := by
  by_cases h : i.2 = j <;> simp [LUnit, h]

variable [CostCat C]

instance : HMul (RMat W Y Z) (RMat W X Y) (RMat W X Z) where
  hMul f g := fun i k => ∑' j, f i j * g j k

lemma mul_apply (f : RMat W Y Z) (g : RMat W X Y) (i : Z) (k : X) :
    (f * g) i k = ∑' j, f i j * g j k := rfl

variable [Linear ℝ C]

namespace Decay

variable {a a' : ℝ} {g g' : Y → X → ℝ} {f f' : RMat W X Y}

/-- Access the estimate via a family of indices. -/
lemma atIndex (hf : Decay a g f) {I : Type*} (i : I → Y) (j : I → X) :
    Decays (fun p => size X Y (i p, j p)) a (fun p => g (i p) (j p))
      (fun p => f (i p) (j p)) :=
  Decays.reindex hf (fun p => (i p, j p))

lemma relax (hf : Decay a g f) (ha : a' ≤ a) : Decay a' g f :=
  Decays.relax hf ha

lemma of_le (hf : Decay a g f) (hg : ∀ i j, g' i j ≤ g i j) :
    Decay a g' f :=
  Decays.of_le hf (fun _ => hg ..)

lemma zero : Decay a g (0 : RMat W X Y) := Decays.zero

lemma neg (hf : Decay a g f) : Decay a g (-f) := Decays.neg hf

lemma add (hf : Decay a g f) (hf' : Decay a g f') :
    Decay a g (f + f') := Decays.add hf hf'

lemma sub (hf : Decay a g f) (hf' : Decay a g f') :
    Decay a g (f - f') := Decays.sub hf hf'

lemma pull (hf : Decay a g f)
    {k : V → U → ℝ} {f' : RMat W U V}
    (o : V → Y) (n : U → X)
    (hs : Poly (size U V) (fun p => size X Y (o p.1, n p.2)))
    (h : ∀ i j, f' i j ≠ 0 → f' i j = f (o i) (n j) ∧ k i j ≤ g (o i) (n j)) :
    Decay a k f' := by
  have hd := (hf.atIndex (I := V × U) (fun p => o p.1) (fun p => n p.2)).mono hs
  apply Decays.nz
  exact ((hd.reindex Subtype.val).congr (fun p => (h _ _ p.prop).1.symm)).of_le
    fun p => (h _ _ p.prop).2

lemma t (hf : Decay a g f) : Decay a (fun j i => g i j) f.t :=
  (hf.atIndex Prod.snd Prod.fst).mono ((Poly.refl _).congr fun p => size_symm p.1 p.2)

lemma t_gain (hf : Decay a (gain X Y) f) : Decay a (gain Y X) f.t :=
  hf.t.of_le fun i j => (gain_symm i j).le

lemma band_of_gain (hf : Decay a (gain X Y) f) : Decay a (band X Y) f :=
  hf.of_le band_le

end Decay

namespace Regular

variable {f f' : RMat W X Y}

lemma zero : Regular (0 : RMat W X Y) := Decay.zero

lemma neg (hf : Regular f) : Regular (-f) := Decay.neg hf

lemma add (hf : Regular f) (hf' : Regular f') : Regular (f + f') :=
  Decay.add hf hf'

lemma sub (hf : Regular f) (hf' : Regular f') : Regular (f - f') :=
  Decay.sub hf hf'

lemma decay (hf : Regular f) : Decay 0 (band X Y) f := hf

lemma t (hf : Regular f) : Regular f.t :=
  hf.decay.t.of_le fun i j => (band_symm i j).le

lemma L (hf : Regular f) (Z : RList) : Regular (f.L Z) := by
  classical
  refine hf.decay.pull Prod.fst Prod.fst ?_ ?_
  · apply (Poly.refl _).of_le'
    intro p
    rw [abs_of_nonneg (size_nonneg _)]
    simp only [size, RList.r_mul]
    apply add_le_add <;> simp [-Nat.cast_max]
  · intro i j
    rw [L_apply]
    split
    · rename_i h
      intro _
      refine ⟨rfl, ?_⟩
      simp only [band, RList.r_mul, h, Nat.cast_max]
      exact abs_max_sub_max_le_abs ..
    · simp

lemma R (hf : Regular f) (Z : RList) : Regular (f.R Z) := by
  classical
  refine hf.decay.pull Prod.snd Prod.snd ?_ ?_
  · apply (Poly.refl _).of_le'
    intro p
    rw [abs_of_nonneg (size_nonneg _)]
    simp only [size, RList.r_mul]
    apply add_le_add <;> simp [-Nat.cast_max]
  · intro i j
    rw [R_apply]
    split
    · rename_i h
      intro _
      refine ⟨rfl, ?_⟩
      simp only [band, RList.r_mul, h, Nat.cast_max]
      rw [max_comm, max_comm (Z.r j.1 : ℝ)]
      exact abs_max_sub_max_le_abs ..
    · simp

lemma LUnit {f : RMat W 1 Y} (hf : Regular f) (Z : RList) : Regular (f.LUnit Z) := by
  classical
  refine hf.decay.pull Prod.fst (fun _ => ()) ?_ ?_
  · apply (Poly.refl _).of_le'
    intro p
    rw [abs_of_nonneg (size_nonneg _)]
    simp only [size, RList.r_mul]
    apply add_le_add <;> simp [-Nat.cast_max, ell_nonneg]
  · intro i j
    rw [LUnit_apply]
    split
    · rename_i h
      intro _
      refine ⟨rfl, ?_⟩
      simp only [band, RList.r_mul, h, Nat.cast_max]
      simpa using abs_max_sub_max_le_abs (Y.r i.1 : ℝ) 0 (Z.r j)
    · simp

variable [CostLinear ℝ C]

lemma of_const {a : End W} (ha : Tame a) (M : ℝ)
    (h : ∀ i j, f i j ≠ 0 → f i j = sconst a ∧ band X Y i j ≤ M) :
    Regular f :=
  Decays.of_const ha M (fun _ => h _ _)

lemma diag (X : RList) (a : End W) (ha : Tame a) : Regular (diag X a) := by
  classical
  refine of_const ha 0 fun i j => ?_
  rw [diag_apply]
  split
  · subst j; simp [band]
  · simp

lemma one : Regular (1 : RMat W X X) := diag X 1 Tame.one

end Regular

end RMat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
