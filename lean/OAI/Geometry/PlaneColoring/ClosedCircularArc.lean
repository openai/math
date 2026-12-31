module
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Arc data

A short arc is specified by a positively oriented angle interval, in sixths of a
turn. This interval can describe an arc around any center. The functions `trace`,
`body`, and `tip` take the center as an argument.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.Geometry.PlaneColoring

open scoped Real in
/-- Unit vector at angle `t`, measured in sixths of a turn. -/
def ray (t : ℝ) : ℂ :=
  Complex.exp ((↑(t * (π / 3)) : ℂ) * Complex.I)

@[simp] lemma norm_ray (t : ℝ) : ‖ray t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[continuity, fun_prop] lemma continuous_ray : Continuous ray := by
  unfold ray
  fun_prop

@[ext] structure ShortArc where
  start : ℝ
  mem : start ∈ Ico 0 6
  len : ℝ
  pos : 0 < len
  short : len < 1

namespace ShortArc

variable (a : ShortArc)

def stop : ℝ := a.start + a.len

theorem lt : a.start < a.stop := lt_add_of_pos_right _ a.pos

def ends (b : Bool) : ℝ := cond b a.stop a.start

/-- Direction of the tangent pointing into the arc from the chosen endpoint. -/
def tangent (b : Bool) : ℝ := a.ends b + cond b (-(3/2)) (3/2)

def tip (x : ℂ) (b : Bool) : ℂ := x + ray (a.ends b)

def trace (x : ℂ) : Set ℂ := (fun t => x + ray t) '' Icc a.start a.stop

def body (x : ℂ) : Set ℂ := (fun t => x + ray t) '' Ioo a.start a.stop

/-- Antipodal arc. -/
def antipode : ShortArc where
  start := if a.start < 3 then a.start + 3 else a.start - 3
  mem := by
    obtain ⟨h, h'⟩ := a.mem
    split <;> constructor <;> linarith
  len := a.len
  pos := a.pos
  short := a.short

@[simp] theorem len_antipode : a.antipode.len = a.len := rfl

@[simp] theorem antipode_antipode : a.antipode.antipode = a := by
  obtain ⟨h, h'⟩ := a.mem
  ext
  · simp [antipode]
    split_ifs <;> linarith
  · rfl

@[simp] theorem antipode_ne : a.antipode ≠ a := by
  intro h
  have : a.antipode.start = a.start := congrArg start h
  simp [antipode] at this
  split at this <;> linarith

theorem ends_mem (b : Bool) : a.ends b ∈ Icc a.start a.stop := by
  cases b <;> simp [ends, a.lt.le]

theorem body_subset (x : ℂ) : a.body x ⊆ a.trace x :=
  image_mono Ioo_subset_Icc_self

theorem tip_mem (x : ℂ) (b : Bool) : a.tip x b ∈ a.trace x :=
  ⟨_, a.ends_mem b, rfl⟩

theorem body_or_tip {x y : ℂ} (hy : y ∈ a.trace x) :
    y ∈ a.body x ∨ ∃ b, y = a.tip x b := by
  obtain ⟨t, ⟨ht,ht'⟩, rfl⟩ := hy
  rcases ht.eq_or_lt with h|h
  · subst t
    exact .inr ⟨false, rfl⟩
  rcases ht'.eq_or_lt with h'|h'
  · subst t
    exact .inr ⟨true, rfl⟩
  exact .inl ⟨t, ⟨h,h'⟩, rfl⟩

theorem dist_mem {x y : ℂ} (hy : y ∈ a.trace x) : dist x y = 1 := by
  obtain ⟨t, _, rfl⟩ := hy
  simp [dist_eq_norm]

@[simp] theorem dist_tip (x : ℂ) (b : Bool) : dist x (a.tip x b) = 1 :=
  a.dist_mem (a.tip_mem x b)

theorem isCompact_trace (x : ℂ) : IsCompact (a.trace x) :=
  isCompact_Icc.image (continuous_const.add continuous_ray)

theorem isConnected_trace (x : ℂ) : IsConnected (a.trace x) :=
  (isConnected_Icc a.lt.le).image _ (continuous_const.add continuous_ray).continuousOn

theorem isConnected_body (x : ℂ) : IsConnected (a.body x) :=
  (isConnected_Ioo a.lt).image _ (continuous_const.add continuous_ray).continuousOn

end ShortArc
end OAI.Geometry.PlaneColoring
