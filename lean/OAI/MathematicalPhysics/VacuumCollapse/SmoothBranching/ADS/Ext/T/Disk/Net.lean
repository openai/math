module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseShadow

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.Real.Cardinality

/-!
# Aperture layout for private disk layer C

Heading net as in ADS `tprivate`. We'll give each heading two
pencils: an inner one and a skew one with positive impact, to
start further out and miss the ring. Plus one central pencil.
Each pencil is given its own cell. Each parity of each pencil is
given its own pitch (axial component of normalized velocity).
The pitches are chosen generically to meet a nonresonance test.

Everything here is static, including all headings and pitches.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

class Net [Request] [Design] [Forecast] [Block] where
  pitch : Bool → Year.Cell → ℝ
  range (i a) : pitch i a ∈ Set.Icc (-0.08) (-0.07)
  gap : ℝ
  pos : 0 < gap
  separation {i j a b} : (i,a) ≠ (j,b) → gap ≤ |pitch i a - pitch j b|

variable [Request] [Design]

namespace Net

omit [Request] [Design] in
private theorem apart {A : Type} [Finite A] (f : A → ℝ) (i : Function.Injective f) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b, a ≠ b → d ≤ |f a - f b| := by
  let P := {x : A × A // x.1 ≠ x.2}
  let gap (x : P) := |f x.val.1 - f x.val.2|
  cases isEmpty_or_nonempty P with
  | inl h => exact ⟨1, one_pos, fun a b n => (h.false ⟨(a,b),n⟩).elim⟩
  | inr h =>
    obtain ⟨x, hx⟩ := Finite.exists_min gap
    exact ⟨_, abs_pos.mpr (sub_ne_zero.mpr (i.ne x.prop)), fun a b n => hx ⟨(a,b),n⟩⟩

theorem avoiding [Forecast] [Block] (s : Set ℝ) (h : s.Countable) :
    ∃ _ : Net, ∀ i a, pitch i a ∉ s := by
  let t := Set.Icc (-0.08 : ℝ) (-0.07)
  have it : (t \ s).Infinite := fun g => by
    have : t.Countable := (g.countable.union h).mono (Set.subset_sdiff_union _ _)
    have := Cardinal.Real.Icc_countable_iff.mp this
    norm_num at this
  obtain ⟨f,i⟩ := Countable.exists_injective_nat (Bool × Year.Cell)
  let q := Set.Infinite.natEmbedding _ it
  obtain ⟨d, pos, sep⟩ := apart _ (Subtype.val_injective.comp (q.injective.comp i))
  exact ⟨⟨fun i a => q (f (i,a)), fun _ _ => (q _).prop.1, d, pos, sep _ _⟩,
    fun _ _ => (q _).prop.2⟩

/-! ## Heading net -/

-- Keep the range opaque in sums.

opaque steps : {n : ℕ // n = 200001} := ⟨_,rfl⟩

abbrev Patch := Fin steps.val × Fin steps.val
abbrev Pen := Option (Patch × Bool)

local instance : Nonempty Pen := ⟨none⟩

set_option exponentiation.threshold 4096 in
private theorem card_le : Fintype.card Pen ≤ Fintype.card Year.Color := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, steps.prop]
  exact (show _ ≤ 2^40 by norm_num).trans
    ((Nat.pow_le_pow_right (by decide) (by decide : 40 ≤ 4096)).trans
      ((Slot.base_step _).le.trans (c_start (by decide))))

private def color : Pen ↪ Year.Color :=
  (Function.Embedding.nonempty_of_card_le card_le).some

@[no_expose] def cell (p : Pen) : Year.Cell := ⟨3, color p⟩

theorem cell_injective : Function.Injective cell :=
  fun _ _ h => color.injective (congrArg Year.Cell.color h)

@[no_expose] def cells : Finset Year.Cell := Finset.univ.image cell

theorem mem_cells {a : Year.Cell} : a ∈ cells ↔ ∃ p, cell p = a := by
  simp [cells]

theorem rank {a : Year.Cell} (h : a ∈ cells) : a.rank = 3 := by
  exact (mem_cells (a := a)).mp h |>.elim fun _ he => congrArg Year.Cell.rank he.symm

/-- Cosine and sine of a heading. -/
structure Axis (F : Type) [Field F] where
  x : F
  y : F
  norm : x^2 + y^2 = 1

omit [Request] [Design] in
section
open scoped KArith
namespace Axis

variable {F : Type} [Field F]

def east : Axis F := ⟨1,0,by simp⟩

instance : Inhabited (Axis F) := ⟨east⟩

variable (a : Axis F)

def cw : Axis F := ⟨a.x,-a.y, by rw [neg_sq, a.norm]⟩

def mul (b : Axis F) : Axis F :=
  ⟨a.x*b.x-a.y*b.y, a.x*b.y+a.y*b.x, by
    calc
      _ = (a.x^2+a.y^2)*(b.x^2+b.y^2) := by ring
      _ = 1 := by rw [a.norm, b.norm, one_mul]⟩

def e : Fin 2 → F := ![a.x,a.y]
def f : Fin 2 → F := ![-a.y,a.x]
def mat : Matrix (Fin 2) (Fin 2) F := !![a.x, -a.y; a.y, a.x]

theorem cw_mat : a.cw.mat = a.matᵀ := by
  simp only [cw,mat,neg_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem det : a.mat.det = 1 := by
  simpa [Matrix.det_fin_two, mat, sq] using a.norm

theorem transpose_mul : a.matᵀ * a.mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mat, mul_comm a.y a.x, ← sq,
      add_comm (a.y^2), a.norm]

theorem mul_transpose : a.mat * a.matᵀ = 1 :=
  mul_eq_one_comm.mp a.transpose_mul

def k [Zoom] (a : Axis ℝ) : Axis K :=
  ⟨K.real a.x,K.real a.y,by rw [← map_pow, ← map_pow, ← map_add, a.norm, map_one]⟩

theorem k_mat [Zoom] (a : Axis ℝ) : a.k.mat = a.mat.map K.real := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact (map_neg K.real a.y).symm
  · rfl
  · rfl

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem abs_x : |a.x| ≤ 1 :=
  abs_le_of_sq_le_sq (by rw [one_pow, ← a.norm]; exact le_add_of_nonneg_right (sq_nonneg _))
    zero_le_one

theorem abs_y : |a.y| ≤ 1 :=
  abs_le_of_sq_le_sq (by rw [one_pow, ← a.norm]; exact le_add_of_nonneg_left (sq_nonneg _))
    zero_le_one

theorem abs_mat (i j : Fin 2) : |a.mat i j| ≤ 1 := by
  fin_cases i <;> fin_cases j
  · exact a.abs_x
  · exact (abs_neg a.y).trans_le a.abs_y
  · exact a.abs_y
  · exact a.abs_x

end Axis

private def near (x : ℝ) (i : Fin steps.val) :=
  |x - (i.val / 10^5 - 1)| ≤ 1e-5
private def covers (p : Patch) (a : Axis ℝ) := near a.x p.1 ∧ near a.y p.2

@[no_expose] def center (p : Patch) : Axis ℝ :=
  Classical.epsilon (covers p)

private theorem exists_near {x : ℝ} (h : |x| ≤ 1) : ∃ i, near x i := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have n : 0 ≤ (x + 1)*10^5 := by karith [l]
  refine ⟨⟨_, (Nat.floor_lt n).mpr ?_⟩, ?_⟩
  · rw [steps.prop]; push_cast; karith [u]
  · unfold near
    rw [abs_le]
    dsimp
    constructor
    · karith [Nat.floor_le n]
    · karith [Nat.lt_floor_add_one ((x+1)*10^5)]

private theorem net (a : Axis ℝ) :
    ∃ p, |a.x - (center p).x| < 1e-4 ∧ |a.y - (center p).y| < 1e-4 := by
  have aux {x y : ℝ} {i} (h : near x i) (g : near y i) : |x-y| < 1e-4 :=
    ((abs_sub_le ..).trans (add_le_add h ((abs_sub_comm ..).trans_le g))).trans_lt (by norm_num)
  obtain ⟨i,xi⟩ := exists_near a.abs_x
  obtain ⟨j,yj⟩ := exists_near a.abs_y
  have h : covers (i,j) (center (i,j)) := Classical.epsilon_spec ⟨a,xi,yj⟩
  exact ⟨(i,j), aux xi h.1, aux yj h.2⟩

theorem netK [Zoom] (a : Axis K) :
    ∃ p, |a.x - (center p).k.x| < 1e-4 ∧ |a.y - (center p).k.y| < 1e-4 := by
  obtain ⟨x,h⟩ := Limited.one.of_abs_le (a.abs_x.trans_eq abs_one.symm)
  obtain ⟨y,g⟩ := Limited.one.of_abs_le (a.abs_y.trans_eq abs_one.symm)
  have e := (h.pow 2).add (g.pow 2)
  rw [a.norm] at e
  obtain ⟨p,hx,hy⟩ := net ⟨x,y,e.uniq .one⟩
  have d : Shadows (1e-4:K) 1e-4 := by
    convert Shadows.real 1e-4 using 1
    norm_num
    rw [map_ofNat, one_div]
  exact ⟨p, (h.sub (.real _)).abs.lt d hx, (g.sub (.real _)).abs.lt d hy⟩

/-- Outer pencils are skewed positively by about 0.49 radians. -/
def skew : Axis ℝ := ⟨15/17,8/17,by norm_num⟩

def axisOf : Pen → Axis ℝ
  | none => .east
  | some (p, false) => center p
  | some (p, true) => (center p).mul skew

def innerOf : Pen → Bool
  | none => true
  | some (_,w) => !w

end

@[no_expose] def pen : Year.Cell → Pen := Function.invFun cell
def axis (a : Year.Cell) := axisOf (pen a)
def inner (a : Year.Cell) := innerOf (pen a)

theorem pen_cell (p) : pen (cell p) = p :=
  Function.leftInverse_invFun cell_injective p

end Net

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
