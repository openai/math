module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Horizontal sensor profiles

Chapter "Activation" defines two-clause *sensors*: the increasing branch is
tapped on the input minus a fresh row, and the decreasing branch on that row.
This file is the geometry/data for sensors. Both branches are finite maxima of
lines; often, outside the gain lemma, each is just one line.

We permit sensors with nonpositive peak and decreasing branch with nonpositive
intercept. Only essential strict conditions at horizontal coordinate 0: first
branch negative and strictly below second branch, and a unique prescribed
top line for the decreasing branch at 0. These conditions are preserved by
lowering both branches uniformly, even by amounts larger than the peak.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter Topology

/-- Horizontal slope (= site x-coordinate) and intercept. -/
@[ext]
structure Line where
  a : ℝ
  b : ℝ

def Line.eval (l : Line) (x : ℝ) := l.a * x + l.b

instance : CoeFun Line (fun _ ↦ ℝ → ℝ) := ⟨Line.eval⟩

namespace Line

theorem apply (l : Line) (x : ℝ) : l x = l.a * x + l.b := rfl
@[simp] theorem mk_apply (a b x : ℝ) : (Line.mk a b) x = a * x + b := rfl
@[simp] theorem apply_zero (l : Line) : l 0 = l.b := by simp [apply]

@[fun_prop] theorem continuous (l : Line) : Continuous l := by
  exact (continuous_const.mul continuous_id).add continuous_const

theorem mono {l : Line} (h : 0 ≤ l.a) : Monotone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonneg_left h' h) _

theorem anti {l : Line} (h : l.a ≤ 0) : Antitone l :=
  fun _ _ h' ↦ add_le_add_left (mul_le_mul_of_nonpos_left h' h) _

@[simps] def lower (l : Line) (r : ℝ) : Line := ⟨l.a, l.b - r⟩

@[simp] theorem lower_apply (l : Line) (r x : ℝ) : l.lower r x = l x - r :=
  (add_sub_assoc ..).symm

@[simp] theorem lower_zero (l : Line) : l.lower 0 = l := by ext <;> simp

end Line

/-- Two clauses. The decreasing clause consists of a distinguished
line (`row`, dominant at zero) and the `side` lines. -/
structure Tent where
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  [ne : Nonempty I]
  head : I → Line
  row : Line
  side : J → Line
  head_pos : ∀ i, 0 < (head i).a
  row_neg : row.a < 0
  side_neg : ∀ j, (side j).a < 0
  head_neg : ∀ i, (head i).b < 0
  head_lt : ∀ i, (head i).b < row.b
  side_lt : ∀ j, (side j).b < row.b

attribute [instance] Tent.finI Tent.finJ Tent.ne

namespace Tent

variable (t : Tent) {x y : ℝ}

/-- Increasing branch -/
def f (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.head · x)

def branch : Option t.J → Line
  | none => t.row
  | some j => t.side j

/-- Decreasing branch -/
def g (x : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty (t.branch · x)

/-- Mask/read profile -/
def W (x : ℝ) : ℝ := min (t.f x) (t.g x)

theorem head_le (x : ℝ) (i : t.I) : t.head i x ≤ t.f x :=
  Finset.le_sup' (t.head · x) (Finset.mem_univ i)

theorem row_le (x : ℝ) : t.row x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ none)

theorem side_le (x : ℝ) (j : t.J) : t.side j x ≤ t.g x :=
  Finset.le_sup' (t.branch · x) (Finset.mem_univ (some j))

theorem f_le : t.f x ≤ y ↔ ∀ i, t.head i x ≤ y := by simp [f]

theorem f_lt : t.f x < y ↔ ∀ i, t.head i x < y := by simp [f]

theorem g_le : t.g x ≤ y ↔ t.row x ≤ y ∧ ∀ j, t.side j x ≤ y := by simp [g, branch, Option.forall]

theorem g_lt : t.g x < y ↔ t.row x < y ∧ ∀ j, t.side j x < y := by simp [g, branch, Option.forall]

@[fun_prop] theorem continuous_f : Continuous t.f :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)

@[fun_prop] theorem continuous_g : Continuous t.g :=
  Continuous.finset_sup'_apply _ (fun _ _ ↦ Line.continuous _)

@[fun_prop] theorem continuous_W : Continuous t.W := t.continuous_f.min t.continuous_g

theorem f_mono : Monotone t.f := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.mono (t.head_pos i).le h)

theorem g_anti : Antitone t.g := fun _ _ h ↦
  Finset.sup'_mono_fun (fun i _ ↦ Line.anti (l := t.branch i) (by
    cases i with
    | none => exact t.row_neg.le
    | some j => exact (t.side_neg j).le) h)

theorem f_neg : t.f 0 < 0 := t.f_lt.mpr fun i ↦ by simpa using t.head_neg i
theorem f_lt_row : t.f 0 < t.row.b := t.f_lt.mpr fun i ↦ by simpa using t.head_lt i

@[simp] theorem g_zero : t.g 0 = t.row.b := by
  refine le_antisymm (t.g_le.mpr ⟨by simp, fun j ↦ ?_⟩) (by simpa using t.row_le 0)
  simpa using (t.side_lt j).le

@[simp] theorem W_zero : t.W 0 = t.f 0 := min_eq_left (by simpa using t.f_lt_row.le)

/-- A horizontal cutoff used in the archimedean penalty estimate. -/
def ValidCut (d : ℝ) : Prop := 0 < d ∧ t.f d ≤ 0 ∧ t.f d ≤ t.g d

theorem exists_validCut : ∃ d, t.ValidCut d := by
  have h : ∀ᶠ d in 𝓝[>] (0 : ℝ), t.ValidCut d := by
    have h₁ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < 0 :=
      t.continuous_f.continuousAt.eventually (gt_mem_nhds t.f_neg)
    have h₂ : ∀ᶠ d in 𝓝 (0 : ℝ), t.f d < t.g d :=
      t.continuous_f.continuousAt.eventually_lt t.continuous_g.continuousAt
        (by simpa using t.f_lt_row)
    filter_upwards [self_mem_nhdsWithin, (h₁.and h₂).filter_mono nhdsWithin_le_nhds] with d hd h
    exact ⟨hd, h.1.le, h.2.le⟩
  exact h.exists

/-- Global upper bound for the tent. -/
theorem W_le (x : ℝ) : t.W x ≤ t.row.b := by
  rcases le_total x 0 with h | h
  · exact (min_le_left _ _).trans ((t.f_mono h).trans t.f_lt_row.le)
  · exact (min_le_right _ _).trans ((t.g_anti h).trans (le_of_eq t.g_zero))

theorem ValidCut.nonpos {t : Tent} {d : ℝ} (h : t.ValidCut d) (hx : x ≤ d) :
    t.W x ≤ 0 :=
  (min_le_left _ _).trans ((t.f_mono hx).trans h.2.1)

/-- Two straight lines supplied as the increasing and decreasing branches. -/
def straight (u v : Line) (hu : 0 < u.a) (hv : v.a < 0)
    (hneg : u.b < 0) (hlt : u.b < v.b) : Tent where
  I := Unit
  J := Empty
  head _ := u
  row := v
  side := fun i ↦ i.elim
  head_pos _ := hu
  row_neg := hv
  side_neg := fun i ↦ i.elim
  head_neg _ := hneg
  head_lt _ := hlt
  side_lt := fun i ↦ i.elim

@[simp] theorem f_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).f x = u x :=
  le_antisymm ((f_le _).mpr fun _ ↦ le_rfl) (head_le (straight u v hu hv hn hl) x ())

@[simp] theorem g_straight (u v : Line) (hu hv hn hl) (x : ℝ) :
    (straight u v hu hv hn hl).g x = v x :=
  le_antisymm ((g_le _).mpr ⟨le_rfl, fun i ↦ Empty.elim i⟩) (row_le (straight u v hu hv hn hl) _)

/-- Lower all intercepts by `r`, the increasing branch by an additional `p`
and the non-row taps in the decreasing branch by an additional `q`.
Negative inputs are clipped to zero separately. -/
def damp (r p q : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0 + max p 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0 + max q 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le
    (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  head_lt i := by
    simp only [Line.lower_b]
    linarith only [(t.head_lt i), le_max_right p 0]
  side_lt j := by
    simp only [Line.lower_b]
    linarith only [(t.side_lt j), le_max_right q 0]

/-- Lower all intercepts by `r`, clipped below at zero. -/
def lower (r : ℝ) : Tent where
  I := t.I
  J := t.J
  head i := (t.head i).lower (max r 0)
  row := t.row.lower (max r 0)
  side j := (t.side j).lower (max r 0)
  head_pos := t.head_pos
  row_neg := t.row_neg
  side_neg := t.side_neg
  head_neg i := sub_neg.mpr ((t.head_neg i).trans_le (le_max_right _ _))
  head_lt i := sub_lt_sub_right (t.head_lt i) _
  side_lt j := sub_lt_sub_right (t.side_lt j) _

@[simp] theorem lower_zero : t.lower 0 = t := by simp [lower]

@[simp] theorem f_lower (r x : ℝ) : (t.lower r).f x = t.f x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [f_le, sub_le_iff_le_add, lower, Line.lower_apply]

@[simp] theorem g_lower (r x : ℝ) : (t.lower r).g x = t.g x - max r 0 := by
  apply eq_of_forall_ge_iff
  intro
  simp only [g_le, sub_le_iff_le_add, lower, Line.lower_apply]

@[simp] theorem W_lower (r x : ℝ) : (t.lower r).W x = t.W x - max r 0 := by
  simp [W, sub_eq_add_neg, min_add_add_right]

end Tent

/-- A finite family of sensors, the masks `tent` applied to the respective
signals `z` on labels `L`. -/
structure Sensors (R L : Type) where
  I : Type
  [fin : Fintype I]
  tent : I → Tent
  z : I → L → R

attribute [instance] Sensors.fin

namespace Sensors

variable {R R' L : Type} (S T : Sensors R L)

def empty : Sensors R L := ⟨Empty, Empty.elim, Empty.elim⟩

def append : Sensors R L where
  I := S.I ⊕ T.I
  tent := Sum.elim S.tent T.tent
  z := Sum.elim S.z T.z

instance : Append (Sensors R L) := ⟨append⟩

/-- Lower sensors individually, with negative inputs clipped to zero. -/
def lower (r : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).lower (r i)
  z := S.z

@[simp] theorem lower_zero : S.lower (fun _ => 0) = S := by simp [lower]

/-- See `Tent.damp`. -/
def damp (r p q : S.I → ℝ) : Sensors R L where
  I := S.I
  tent i := (S.tent i).damp (r i) (p i) (q i)
  z := S.z

def map (f : R → R') : Sensors R' L where
  I := S.I
  tent := S.tent
  z i := f ∘ S.z i

/-- Family contains this sensor. -/
def Has (z : L → R) (t : Tent) : Prop := ∃ i, S.z i = z ∧ S.tent i = t

@[simp] theorem has (i : S.I) : S.Has (S.z i) (S.tent i) := ⟨i, rfl, rfl⟩

variable {S} {z : L → R} {t : Tent}

theorem Has.inl (h : S.Has z t) : (S ++ T).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inl i, rfl, rfl⟩

theorem Has.inr (h : S.Has z t) : (T ++ S).Has z t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨Sum.inr i, rfl, rfl⟩

theorem Has.map (f : R → R') (h : S.Has z t) : (S.map f).Has (f ∘ z) t := by
  rcases h with ⟨i, rfl, rfl⟩
  exact ⟨i, rfl, rfl⟩

variable (S)

theorem lower_append (r : S.I → ℝ) (r' : T.I → ℝ) :
    (S ++ T).lower (Sum.elim r r') = S.lower r ++ T.lower r' := by
  change (S.append T).lower _ = (S.lower r).append _
  unfold append lower
  congr 1
  funext i
  cases i <;> rfl

theorem sum_append {M : Type*} [AddCommMonoid M] (f : (S ++ T).I → M) :
    ∑ i, f i = (∑ i, f (Sum.inl i)) + ∑ i, f (Sum.inr i) :=
  Fintype.sum_sum_type _

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
