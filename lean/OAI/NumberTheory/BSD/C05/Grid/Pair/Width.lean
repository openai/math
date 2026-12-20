module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Index
public import OAI.NumberTheory.BSD.C05.Grid.Pair.Rational

/-!
# Double widths

`DWidth ι` is the pair of widths for the two colors.
Order is componentwise PSD order; use `W.PD` (not `0 < W`) for positive definiteness.

Further operations in `Pair.WidthLift`, including `W.lift` along a `DEmb`,
and `s.joinWidth U V` for a split.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.C05

abbrev DWidth (ι : Bool → Type) := ∀ b, Herm (ι b) ℝ

namespace DWidth

variable {ι κ : Bool → Type}

def PD (W : DWidth ι) : Prop := ∀ b, (W b).PD

def Rational (W : DWidth ι) : Prop := ∀ b, (W b).Rational

theorem pd_iff {W : DWidth ι} : W.PD ↔ (W false).PD ∧ (W true).PD := by simp [PD]

theorem rational_iff {W : DWidth ι} : W.Rational ↔ (W false).Rational ∧ (W true).Rational := by
  simp [Rational]

/-- Convenience pairing constructor (`dpair` with result syntactically `DWidth`). -/
def pair (A : Herm (ι false) ℝ) (B : Herm (ι true) ℝ) : DWidth ι := dpair A B

@[simp] theorem pair_false (A : Herm (ι false) ℝ) (B : Herm (ι true) ℝ) :
    pair (ι := ι) A B false = A := rfl

@[simp] theorem pair_true (A : Herm (ι false) ℝ) (B : Herm (ι true) ℝ) :
    pair (ι := ι) A B true = B := rfl

/-- Width supported in color `b`. -/
def single (b : Bool) (A : Herm (ι b) ℝ) : DWidth ι := Pi.single b A

@[simp] theorem single_same (b : Bool) (A : Herm (ι b) ℝ) :
    single (ι := ι) b A b = A :=
  Pi.single_eq_same ..

@[simp] theorem single_ne {b c : Bool} (h : c ≠ b) (A : Herm (ι b) ℝ) :
    single (ι := ι) b A c = 0 :=
  Pi.single_eq_of_ne h _

def pad (W : DWidth ι) (i : DInc ι κ) : DWidth κ :=
  fun b => (W b).pad (i b)

@[simp] theorem pad_apply (W : DWidth ι) (i : DInc ι κ) (b : Bool) :
    pad W i b = (W b).pad (i b) := rfl

def block (U : DWidth ι) (V : DWidth κ) : DWidth (DSum ι κ) :=
  fun b => (U b).block (V b)

@[simp] theorem block_apply (U : DWidth ι) (V : DWidth κ) (b : Bool) :
    block U V b = (U b).block (V b) := rfl

def res (W : DWidth ι) (i : DInc κ ι) : DWidth κ :=
  fun b => (W b).res (i b)

@[simp] theorem res_apply (W : DWidth ι) (i : DInc κ ι) (b : Bool) :
    res W i b = (W b).res (i b) := rfl

def diag (d : ∀ b, ι b → ℝ) : DWidth ι :=
  fun b => Herm.diag (d b)

@[simp] theorem diag_apply (d : ∀ b, ι b → ℝ) (b : Bool) :
    diag d b = Herm.diag (d b) := rfl

theorem single_add (b : Bool) (A B : Herm (ι b) ℝ) :
    single b (A + B) = single b A + single b B := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · simp [h]

theorem single_smul (r : ℝ) (b : Bool) (A : Herm (ι b) ℝ) :
    single b (r • A) = r • single b A := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · simp [h]

theorem single_zero (b : Bool) : single b 0 = (0 : DWidth ι) := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · simp [h]

theorem single_nonneg {b : Bool} {A : Herm (ι b) ℝ} (h : 0 ≤ A) : 0 ≤ single b A := by
  intro c
  by_cases hc : c = b
  · subst c; simpa
  · simp [hc]

theorem pair_single_add (A : Herm (ι false) ℝ) (B : Herm (ι true) ℝ) :
    pair A B = single false A + single true B := by
  apply dpair_ext <;> simp

theorem rational_zero : (0 : DWidth ι).Rational := fun _ => Herm.rational_zero

theorem rational_one : (1 : DWidth ι).Rational := fun _ => Herm.rational_one

namespace Rational
variable {U W : DWidth ι}

theorem add (h : U.Rational) (k : W.Rational) : (U + W).Rational :=
  fun b => (h b).add (k b)

theorem neg (h : U.Rational) : (-U).Rational :=
  fun b => (h b).neg

theorem sub (h : U.Rational) (k : W.Rational) : (U - W).Rational :=
  fun b => (h b).sub (k b)

theorem smul (h : U.Rational) (r : ℚ) : ((r : ℝ) • U).Rational :=
  fun b => (h b).smul _

theorem res (h : U.Rational) (i : DInc κ ι) : (U.res i).Rational :=
  fun b => (h b).res _

theorem pad (h : U.Rational) (i : DInc ι κ) : (U.pad i).Rational :=
  fun b => (h b).pad _

theorem block (h : U.Rational) {V : DWidth κ} (k : V.Rational) : (U.block V).Rational :=
  fun b => (h b).block (k b)

end Rational

theorem rational_diag (d : ∀ b, ι b → ℚ) : (diag fun b i => (d b i : ℝ)).Rational :=
  fun b => Herm.rational_diag (d b)

theorem PD.nonneg {W : DWidth ι} (h : W.PD) : 0 ≤ W :=
  fun b => (h b).nonneg

variable [∀ b, Finite (ι b)]

def det (W : DWidth ι) : ℝ := (W false).det * (W true).det

def delta (W : DWidth ι) : ℝ := (W false).delta * (W true).delta

theorem delta_eq (W : DWidth ι) : W.delta = (W false).delta * (W true).delta := rfl

theorem PD.delta {W : DWidth ι} (h : W.PD) : W.delta = W.det :=
  congrArg₂ (· * ·) (h false).delta (h true).delta

theorem delta_of_not {W : DWidth ι} (h : ¬ W.PD) : W.delta = 0 := by
  obtain ⟨b, hb⟩ := not_forall.mp h
  cases b <;> simp [delta, Herm.delta_of_not hb]

end DWidth
end OAI.NumberTheory.BSD.C05
