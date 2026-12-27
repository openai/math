module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Split
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

open MvPolynomial

namespace Presentation
variable {d : Type} (P : Presentation d)

/-- A short certificate that a polynomial operator must act by a unit. -/
inductive UnitCert (D : Finset d) : P.Poly → Prop
 | one : UnitCert D 1
 | via {f g} (e : P.Relates D f g) (h : UnitCert D g) : UnitCert D f
 | mul {f g} (h : UnitCert D f) (k : UnitCert D g) : UnitCert D (f*g)
 | factor {f g} (h : UnitCert D (f*g)) : UnitCert D f

variable {P} {D T : Finset d} {f : P.Poly} {A L : Type*} [Ring A] [Lattice L] [OrderBot L]

lemma UnitCert.eval (m : Model P D A L) (i : T ⊆ D)
    (h : P.UnitCert T f) : IsUnit (m.eval f) := by
  induction h with
  | one => rw [map_one]; exact isUnit_one
  | via e _ ih => rwa [m.eval_eq (e.mono i)]
  | mul _ _ ih ih' => rw [map_mul]; exact ih.mul ih'
  | factor _ ih =>
    rw [map_mul] at ih
    exact (m.commute ..).isUnit_mul_iff.mp ih |>.1

end Presentation

structure Points {d : Type} (P : Presentation d) where
  point : d → ℝ → P.Letter
  shift_point (i a) : P.shift (point i a) = Box.only i (NonemptyInterval.pure a)
  unit_point (i a) : P.UnitCert {i} (X (point i a))

namespace Points

variable {d : Type} {P : Presentation d} (r : Points P)
variable {D : Finset d} {A L : Type*} [Ring A] [Lattice L] [OrderBot L]
variable (m : Model P D A L) {i : d}

attribute [simp] shift_point

lemma live_point (hi : i ∈ D) (a) : P.Live D (r.point i a) := by
  intro j hj
  rw [shift_point]
  exact Box.only_other (ne_of_mem_of_not_mem hi hj).symm

lemma isUnit_point (hi : i ∈ D) (a) : IsUnit (m.eval (X (r.point i a))) :=
  (r.unit_point i a).eval m (Finset.singleton_subset_iff.mpr hi)

lemma push_point (hi : i ∈ D) (a) (B) :
    m.push (m.eval (X (r.point i a))) (m.W B) =
      m.W (B + Box.only i (NonemptyInterval.pure a)) := by
  classical
  have h : Box.only i (NonemptyInterval.pure a) = pointBox (Pi.single i a) := by
    funext j; by_cases hj : j = i <;> simp [hj]
  have hb := m.bounds_X (r.live_point hi a)
  rw [r.shift_point, h] at hb
  rw [h]
  exact hb.push_point (r.isUnit_point m hi a) B

end Points

abbrev Coord (I K : Type) := I × Option K

variable {I K : Type}

section
variable [Fintype K]

def axes (S : Finset I) : Finset (Coord I K) := S ×ˢ Finset.univ

def axis (i : I) : Finset (Coord I K) := axes {i}

@[simp] lemma mem_axes {S} {p : Coord I K} : p ∈ axes S ↔ p.1 ∈ S := by simp [axes]

@[simp] lemma mem_axis {i} {p : Coord I K} : p ∈ axis i ↔ p.1 = i := by simp [axis]

@[simp] lemma axes_univ [Fintype I] : axes (K:=K) (Finset.univ : Finset I) = Finset.univ := by
  ext; simp

lemma axes_mono {S T : Finset I} (h : S ⊆ T) : axes (K:=K) S ⊆ axes T :=
  fun _ hp => mem_axes.mpr (h (mem_axes.mp hp))

lemma axis_subset_axes {S : Finset I} {i} (hi : i ∈ S) : axis (K:=K) i ⊆ axes S :=
  axes_mono (Finset.singleton_subset_iff.mpr hi)

lemma axes_sdiff [DecidableEq I] [DecidableEq K] (S T : Finset I) :
    axes (K:=K) (S \ T) = axes S \ axes T := by ext; simp

end

/-- A cost on one axis with arithmetic allowance `h` and pencil allowances `w`. -/
def charge (h : ℝ) (w : K → ℝ) : Box (Option K)
  | none => seg 0 h
  | some k => seg 0 (w k)

@[simp] lemma charge_none (h) (w : K → ℝ) : charge h w none = seg 0 h := rfl
@[simp] lemma charge_some (h) (w : K → ℝ) (k) : charge h w (some k) = seg 0 (w k) := rfl

@[simp] lemma charge_zero : charge 0 (0 : K → ℝ) = 0 := by
  funext k; cases k <;> simp

lemma charge_nonneg (h) (w : K → ℝ) : 0 ≤ charge h w := by
  intro k; cases k <;> simp [NonemptyInterval.le_def]

lemma charge_mono {h h'} {w w' : K → ℝ} (hh : h ≤ h') (hw : w ≤ w') :
    charge h w ≤ charge h' w' := by
  rintro (_|k)
  · exact ⟨le_rfl,max_le_max_right _ hh⟩
  · exact ⟨le_rfl,max_le_max_right _ (hw k)⟩

lemma charge_add_charge {h h'} {w w' : K → ℝ}
    (hh : 0 ≤ h) (hw : 0 ≤ w) (hh' : 0 ≤ h') (hw' : 0 ≤ w') :
    charge h w + charge h' w' = charge (h+h') (w+w') := by
  funext k
  cases k with
  | none => simp [seg_add_seg hh hh']
  | some k =>
    have h : 0 ≤ w k := hw k
    have h' : 0 ≤ w' k := hw' k
    simp [seg_add_seg h h']

lemma charge_vol [Fintype K] (h) (w : K → ℝ) :
    (charge h w).vol = max h 0 * ∏ k, max (w k) 0 := by
  simp [Box.vol,Box.volOn,Fintype.prod_option]

open Classical

/-- Insert a single-axis shift, with shift zero elsewhere. -/
def onAxis (i : I) (C : Box (Option K)) : Box (Coord I K) :=
  fun p => if p.1 = i then C p.2 else 0

variable {C C' : Box (Option K)} {i j : I} {p : Coord I K}

@[simp] lemma onAxis_same (k) : onAxis i C (i,k) = C k := _root_.ite_eq_left rfl
@[simp] lemma onAxis_other (h : p.1 ≠ i) : onAxis i C p = 0 := _root_.ite_eq_right h

@[simp] lemma onAxis_zero : onAxis i (0 : Box (Option K)) = 0 := by funext p; simp [onAxis]

lemma onAxis_add : onAxis i (C + C') = onAxis i C + onAxis i C' := by
  funext p; by_cases h : p.1 = i <;> simp [onAxis,h]

lemma onAxis_mono (h : C ≤ C') : onAxis i C ≤ onAxis i C' := by
  intro p
  by_cases e : p.1 = i
  · simpa [onAxis,e] using h p.2
  · simp [e]

lemma onAxis_nonneg (h : 0 ≤ C) : 0 ≤ onAxis i C := by
  simpa using onAxis_mono (i:=i) h

@[simp] lemma onAxis_only (k : Option K) (s) :
    onAxis i (Box.only k s) = Box.only (i,k) s := by
  funext ⟨j,l⟩
  by_cases e : j = i <;> by_cases e' : l = k <;>
    simp [onAxis, Box.only, Box.put, e, e']

@[simp] lemma onAxis_put (k) (s) :
    onAxis i (C.put k s) = (onAxis i C).put (i,k) s := by
  funext ⟨j,l⟩
  by_cases e : j = i <;> by_cases e' : l = k <;>
    simp [onAxis, Box.put, e, e']

namespace Box

def row (B : Box (Coord I K)) (i : I) : Box (Option K) := fun k => B (i,k)
def rows (f : I → Box (Option K)) : Box (Coord I K) := fun p => f p.1 p.2

variable {f g : I → Box (Option K)} {B : Box (Coord I K)}

@[simp] lemma row_rows : (rows f).row = f := rfl
@[simp] lemma rows_row : rows B.row = B := rfl

lemma rows_mono (h : f ≤ g) : rows f ≤ rows g := fun p => h p.1 p.2

@[simp] lemma row_mix [Fintype K] (S : Finset I) (A B : Box (Coord I K)) (hi : i ∈ S) :
    (mix (axes S) A B).row i = A.row i := by
  funext k; simp [row, hi]

@[simp] lemma row_mix_notMem [Fintype K] (S : Finset I) (A B : Box (Coord I K)) (hi : i ∉ S) :
    (mix (axes S) A B).row i = B.row i := by
  funext k; simp [row, hi]

@[simp] lemma row_onAxis : (onAxis i C).row i = C := by funext k; simp [row]
@[simp] lemma row_onAxis_other (h : j ≠ i) : (onAxis i C).row j = 0 := by
  funext k; simp [row,h]

@[simp] lemma row_add (A B : Box (Coord I K)) :
    (A+B).row i = A.row i + B.row i := rfl

@[simp] lemma row_put (k s) :
    (B.put (i,k) s).row i = (B.row i).put k s := by
  funext l; simp [row,put]

@[simp] lemma row_put_other (h : j ≠ i) (k s) :
    (B.put (i,k) s).row j = B.row j := by
  funext l; simp [row,h]

lemma volOn_axes [Fintype K] (S : Finset I) :
    B.volOn (axes S) = ∏ j ∈ S, (B.row j).vol := by
  simp only [axes, volOn, Finset.prod_product]; rfl

lemma volOn_axis [Fintype K] : B.volOn (axis i) = (B.row i).vol := by
  rw [axis, volOn_axes, Finset.prod_singleton]

lemma vol_rows [Fintype I] [Fintype K] :
    (rows f).vol = ∏ i, (f i).vol := by
  rw [vol, ← axes_univ, volOn_axes]; rfl

end Box

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
