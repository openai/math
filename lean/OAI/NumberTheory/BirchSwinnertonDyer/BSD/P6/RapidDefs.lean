module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.List
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentDefs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C]

/-- The raw series matrix. -/
def RMat (W : C) (X Y : RList) :=
  Y → X → End (Formal.of W)

variable {W : C} {X Y : RList}

/-- Constant coefficient in the series endomorphism ring. -/
def sconst (a : End W) : End (Formal.of W) := Formal.const a

@[simp] theorem sconst_zero : sconst (0 : End W) = 0 := Formal.const_zero
@[simp] theorem sconst_one : sconst (1 : End W) = 1 := rfl

@[simp] theorem sconst_add (a b : End W) :
    sconst (a + b) = sconst a + sconst b := Formal.const_add a b

@[simp] theorem sconst_mul (a b : End W) :
    sconst (a * b) = sconst a * sconst b := Formal.const_comp b a

theorem sconst_apply (a : End W) (n : ℕ) :
    sconst a n = if n = 0 then a else 0 := rfl

@[simp] theorem sconst_mul_apply (a : End W) (f : End (Formal.of W)) (n : ℕ) :
    (sconst a * f) n = f n ≫ a := Formal.comp_const_apply f a n

@[simp] theorem mul_sconst_apply (f : End (Formal.of W)) (a : End W) (n : ℕ) :
    (f * sconst a) n = a ≫ f n := Formal.const_comp_apply a f n

namespace RMat

instance instAddCommGroup : AddCommGroup (RMat W X Y) :=
  inferInstanceAs (AddCommGroup (Y → X → End (Formal.of W)))

@[ext] theorem ext {f g : RMat W X Y} (h : ∀ i j, f i j = g i j) : f = g :=
  funext fun i => funext (h i)

@[simp] theorem zero_apply (i : Y) (j : X) :
    (0 : RMat W X Y) i j = 0 := rfl

@[simp] theorem add_apply (f g : RMat W X Y) (i : Y) (j : X) :
    (f + g) i j = f i j + g i j := rfl

@[simp] theorem sub_apply (f g : RMat W X Y) (i : Y) (j : X) :
    (f - g) i j = f i j - g i j := rfl

@[simp] theorem neg_apply (f : RMat W X Y) (i : Y) (j : X) :
    (-f) i j = -f i j := rfl

open Classical in
def diag (X : RList) (a : End W) : RMat W X X :=
  fun i j => if i = j then sconst a else 0

instance : One (RMat W X X) := ⟨diag X 1⟩

theorem diag_apply (a : End W) (i j : X) [Decidable (i = j)] :
    diag X a i j = if i = j then sconst a else 0 := by
  by_cases h : i = j <;> simp [diag, h]

theorem one_apply (i j : X) [Decidable (i = j)] :
    (1 : RMat W X X) i j = if i = j then 1 else 0 :=
  diag_apply 1 i j

/-- Gain for regular matrices. -/
def band (X Y : RList) (i : Y) (j : X) : ℝ :=
  |(Y.r i : ℝ) - X.r j|

/-- Gain for rapid matrices. -/
def gain (X Y : RList) (i : Y) (j : X) : ℝ :=
  (Y.r i : ℝ) + X.r j

/-- Entry size parameter. -/
def size (X Y : RList) (i : Y × X) : ℝ :=
  ell (Y.r i.1) + ell (X.r i.2)

end RMat

variable [CostCat C] [Linear ℝ C]

/-- PM weight at most `-c*g` on a fixed delay interval with lower bound `a`, for
all sufficiently small `c ≥ 0`. The gain `g` is usually nonnegative;
then one positive `c` suffices. -/
def Decays {I : Type*} (u : I → ℝ) (a : ℝ) (g : I → ℝ)
    (f : I → End (Formal.of W)) : Prop :=
  ∃ b c, a ≤ b ∧ 0 < c ∧ ∀ c', 0 ≤ c' → c' ≤ c →
    PMWeight u (fun _ => a) (fun _ => b) (fun i => -c' * g i) f

namespace RMat

/-- PM weight bound for the given lower delay and gain function. -/
def Decay (a : ℝ) (g : Y → X → ℝ) (f : RMat W X Y) : Prop :=
  Decays (size X Y) a (fun i => g i.1 i.2) (fun i => f i.1 i.2)

def Regular (f : RMat W X Y) : Prop := Decay 0 (band X Y) f

end RMat

/-- A regular matrix from `X` to `Y`. -/
structure RM (W : C) (X Y : RList) where
  mat : RMat W X Y
  regular : mat.Regular

namespace RM

instance : CoeFun (RM W X Y) (fun _ => Y → X → End (Formal.of W)) where
  coe := mat

@[ext]
lemma ext {f g : RM W X Y} (h : ∀ i j, f i j = g i j) : f = g := by
  cases f; cases g; congr; exact RMat.ext h

lemma mat_injective : Function.Injective (mat : RM W X Y → RMat W X Y) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

/-- Square-root decay in both indices, not just away from the diagonal. -/
def Rapid (f : RM W X Y) : Prop := f.mat.Decay 0 (RMat.gain X Y)

/-- Rapid and positive delay. -/
def Flat (f : RM W X Y) : Prop := ∃ a > 0, f.mat.Decay a (RMat.gain X Y)

/-- A coefficientwise predicate. -/
def Supported (f : RM W X Y) (S : Set (End W)) : Prop :=
  ∀ i j n, f i j n ∈ S

end RM

namespace Grid

def stepGain (G : Grid X) (i j : X) : ℝ :=
  RMat.gain X X i j + G.penalty i j

def colGain (G : Grid X) (i : X) (j : (1 : RList)) : ℝ :=
  RMat.gain 1 X i j + G.colPenalty i

/-- Positive delay with extra-depth penalty for a transition on a grid. -/
def Step (G : Grid X) (T : RM W X X) : Prop :=
  ∃ a > 0, T.mat.Decay a G.stepGain

/-- Extra-depth penalty for a column on a grid. -/
def Col (G : Grid X) (h : RM W 1 X) : Prop :=
  h.mat.Decay 0 G.colGain

end Grid

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
