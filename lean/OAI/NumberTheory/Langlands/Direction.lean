module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Model

/-!
# Sectors and edges in the aperture plane
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
open Real (sqrt exp log)

set_option backward.isDefEq.respectTransparency.types false in
/-- The two signs. -/
inductive Pole where
| plus | minus
deriving DecidableEq, Inhabited, Fintype

namespace Pole

def sign : Pole → ℝ
| plus => 1
| minus => -1

def rev : Pole → Pole
| plus => minus
| minus => plus

variable (s : Pole)

@[simp] lemma sign_plus : plus.sign = 1 := rfl
@[simp] lemma sign_minus : minus.sign = -1 := rfl
@[simp] lemma rev_plus : plus.rev = minus := rfl
@[simp] lemma rev_minus : minus.rev = plus := rfl
@[simp] lemma rev_rev : s.rev.rev = s := by cases s <;> rfl
@[simp] lemma rev_ne : s.rev ≠ s := by cases s <;> decide
@[simp] lemma sign_rev : s.rev.sign = -s.sign := by cases s <;> simp
@[simp] lemma abs_sign : |s.sign| = 1 := by cases s <;> simp
@[simp] lemma sign_mul_sign : s.sign * s.sign = 1 := by cases s <;> simp
@[simp] lemma sign_mul_sign_mul (x : ℝ) : s.sign * (s.sign * x) = x := by
  rw [← mul_assoc,sign_mul_sign,one_mul]
@[simp] lemma sign_sq : s.sign ^ 2 = 1 := by simp [sq]
@[simp] lemma sign_ne : s.sign ≠ 0 := by cases s <;> simp

def axis : Plane := ⟨0,s.sign⟩

/-- Axial frequency. -/
def v (z : Plane) : ℝ := s.sign * z.im

/-- The slope x at unit axial frequency. -/
def slice (x : ℝ) : Plane := ⟨x,s.sign⟩

@[simp] lemma axis_re : s.axis.re = 0 := rfl
@[simp] lemma axis_im : s.axis.im = s.sign := rfl
@[simp] lemma rev_axis : s.rev.axis = -s.axis := by apply Complex.ext <;> simp
@[simp] lemma norm_axis : ‖s.axis‖ = 1 := by
  simp [Complex.norm_def, Complex.normSq_apply]
lemma inner_axis (z) : ⟪s.axis, z⟫ = s.v z := by
  simp [Complex.inner, v]; ring

@[simp] lemma slice_re (x) : (s.slice x).re = x := rfl
@[simp] lemma slice_im (x) : (s.slice x).im = s.sign := rfl
@[simp] lemma v_slice (x) : s.v (s.slice x) = 1 := s.sign_mul_sign
@[simp] lemma v_smul (t : ℝ) (z) : s.v (t • z) = t * s.v z := by
  simp [v]; ring
@[simp] lemma rev_v (z) : s.rev.v z = -s.v z := by simp [v]
@[simp] lemma v_plus (z) : plus.v z = z.im := by simp [v]
@[simp] lemma v_minus (z) : minus.v z = -z.im := by simp [v]

@[fun_prop] lemma continuous_v : Continuous s.v := by unfold v; fun_prop
@[fun_prop] lemma continuous_slice : Continuous s.slice := by
  have e : s.slice = fun (x : ℝ) => x + s.axis := by
    funext; apply Complex.ext <;> simp
  rw [e]; fun_prop

lemma at_slice {z} (hz : s.v z ≠ 0) :
    s.v z • s.slice (z.re / s.v z) = z := by
  apply Complex.ext
  · simp
    field_simp
  · simp
    rw [mul_comm, v, sign_mul_sign_mul]

/-- Wedge of slopes in S, positive axial frequency only. -/
def wedge (S : Set ℝ) : Set Plane := {z | 0 < s.v z ∧ z.re / s.v z ∈ S}

lemma measurable_wedge {S} (hS : MeasurableSet S) : MeasurableSet (s.wedge S) :=
  (measurableSet_lt measurable_const s.continuous_v.measurable).inter
    (hS.preimage (by fun_prop))

@[simp] lemma ray_mem_wedge (t x : ℝ) (S) :
    t • s.slice x ∈ s.wedge S ↔ 0 < t ∧ x ∈ S := by
  simp only [wedge, mem_ofPred_eq, v_smul, v_slice, mul_one]
  refine and_congr_right fun ht => ?_
  simp
  rw [mul_div_cancel_left₀ _ ht.ne']

@[simp] lemma slice_mem_wedge (x : ℝ) (S) :
    s.slice x ∈ s.wedge S ↔ x ∈ S := by simp [wedge]

end Pole

/-- Direction cosine. -/
def chord (z : ℝ) := z / sqrt (1+z^2)

lemma deriv_chord (x) : HasDerivAt chord (1 / sqrt (1+x^2)^3) x := by
  convert! ((hasDerivAt_id' x).div
    (((hasDerivAt_id' x).fun_pow 2).const_add 1 |>.sqrt (by positivity)) (by positivity))
    using 1
  norm_num
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

lemma abs_chord_lt (z) : |chord z| < 1 := by
  rw [chord, abs_div, abs_of_pos (by positivity : 0 < sqrt (1+z^2))]
  rw [div_lt_one (by positivity), Real.lt_sqrt (by positivity), sq_abs]
  linarith

/-- An oriented slope cutoff. The normal points right for plus, left for minus. -/
structure Edge where
  dir : Pole
  slope : ℝ

namespace Edge

/-- Plane vector pointing across the edge. -/
def vec (e : Edge) (s : Pole) : Plane :=
  ⟨e.dir.sign,-e.dir.sign * e.slope * s.sign⟩

/-- Shade swept by the edge. -/
def mass (e : Edge) : ℝ := (1 - e.dir.sign * chord e.slope) / 2

def rev (e : Edge) : Edge := ⟨e.dir.rev,e.slope⟩

variable (e : Edge) (s : Pole)

@[simp] lemma vec_re : (e.vec s).re = e.dir.sign := rfl
@[simp] lemma vec_im : (e.vec s).im = -e.dir.sign * e.slope * s.sign := rfl

lemma vec_ne : e.vec s ≠ 0 :=
  fun h => e.dir.sign_ne (congrArg Complex.re h)

lemma inner_vec (z) :
    ⟪e.vec s, z⟫ = e.dir.sign * (z.re - e.slope * s.v z) := by
  simp [Complex.inner, Pole.v]; ring

lemma inner_vec_axis : ⟪e.vec s, s.axis⟫ = -(e.dir.sign * e.slope) := by
  rw [inner_vec]
  simp [Pole.v]

lemma norm_vec : ‖e.vec s‖ = sqrt (1 + e.slope^2) := by
  simp [Complex.norm_def, Complex.normSq_apply, ← sq, mul_pow]

@[simp] lemma dir_rev : e.rev.dir = e.dir.rev := rfl
@[simp] lemma slope_rev : e.rev.slope = e.slope := rfl
@[simp] lemma rev_rev : e.rev.rev = e := by simp [rev]
@[simp] lemma rev_vec : e.rev.vec s = -e.vec s := by
  apply Complex.ext <;> simp
@[simp] lemma rev_mass : e.rev.mass = 1 - e.mass := by
  simp [mass]; ring

lemma mass_pos : 0 < e.mass := by
  rw [mass]
  have h : |e.dir.sign * chord e.slope| < 1 := by
    rw [abs_mul, Pole.abs_sign, one_mul]; apply abs_chord_lt
  linarith [(abs_lt.mp h).2]

lemma mass_lt : e.mass < 1 := sub_pos.mp (e.rev_mass ▸ e.rev.mass_pos)

lemma mass_bound (h : 0 < e.dir.sign * e.slope) : e.mass ≤ 1 / e.slope ^ 2 := by
  let x := e.dir.sign * e.slope
  have hx : 0 < x := h
  have he : x ^ 2 = e.slope ^ 2 := by simp [x,mul_pow]
  let y := sqrt (1+x^2)
  have hy : 0 < y := by unfold y; positivity
  have hy2 : y ^ 2 = 1+x^2 := Real.sq_sqrt (by positivity)
  rw [mass, chord, ← he, ← mul_div_assoc]
  change (1-x/y)/2 ≤ 1/x^2
  have hxy : x ≤ y := by nlinarith
  have hh : (y-x)*(y+x)=1 := by nlinarith
  have h1 : (y-x)*x^2 ≤ (y-x)*((y+x)*y) := mul_le_mul_of_nonneg_left
    (by nlinarith) (by linarith)
  rw [← mul_assoc (y-x) (y+x), hh] at h1
  field_simp
  linarith

end Edge

/-- Slope cone of positive aperture. -/
structure Cone where
  l : ℝ
  h : ℝ
  lt : l < h

namespace Cone

variable (C : Cone)

def arch : ℝ := Ridge.aperture C.l C.h

def broad {l : ℝ} (hl : 1 ≤ l) : Cone := ⟨l,2*l,by linarith⟩

/-- Edges delimiting C. -/
def edge : Pole → Edge
| .plus => ⟨.plus,C.h⟩
| .minus => ⟨.minus,C.l⟩

lemma arch_eq : C.arch = (chord C.h - chord C.l)/2 := rfl

lemma arch_pos : 0 < C.arch := by
  have hm : StrictMono chord := strictMono_of_deriv_pos (fun x => by
    rw [(deriv_chord x).deriv]; positivity)
  exact half_pos (sub_pos.mpr (hm C.lt))

lemma arch_mass : C.arch = 1 - (C.edge .minus).mass - (C.edge .plus).mass := by
  simp [arch_eq, Edge.mass, edge]; ring

lemma arch_lt : C.arch < 1 := by
  rw [arch_mass]
  linarith [(C.edge .minus).mass_pos, (C.edge .plus).mass_pos]

lemma broad_lower {l : ℝ} (hl : 1 ≤ l) : 1 / (54*l^2) ≤ (broad hl).arch := by
  have hl' : 0 < l := by linarith
  obtain ⟨x,⟨hx,hx'⟩,h⟩ := exists_hasDerivAt_eq_slope chord _
    (show l < 2*l by linarith) (fun z _ => (deriv_chord z).continuousAt.continuousWithinAt)
    (fun z _ => deriv_chord z)
  have hb : sqrt (1+x^2) ≤ 3*l := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith

  rw [show 2*l-l = l by ring, eq_div_iff hl'.ne'] at h
  change _ ≤ (chord (2*l) - chord l) / 2
  rw [← h]
  calc
    _ = 1 / (3*l)^3 * l / 2 := by field_simp; ring
    _ ≤ _ := by gcongr

/-- Interior directions. -/
def wedge (s : Pole) : Set Plane := s.wedge (Ioo C.l C.h)

lemma wedge_iff {s z} : z ∈ C.wedge s ↔ ∀ d, ⟪(C.edge d).vec s,z⟫ < 0 := by
  simp only [Edge.inner_vec]
  constructor
  · rintro ⟨hz,hlo,hhi⟩ d
    have := (lt_div_iff₀ hz).mp hlo
    have := (div_lt_iff₀ hz).mp hhi
    cases d <;> simp [edge] <;> linarith
  · intro H
    have h := H .plus
    have h' := H .minus
    simp [edge] at h h'
    have hv : 0 < s.v z := by nlinarith [C.lt]
    exact ⟨hv,(lt_div_iff₀ hv).mpr (by linarith),(div_lt_iff₀ hv).mpr (by linarith)⟩

end Cone

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
