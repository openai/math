module

public import Mathlib.Topology.Subpath
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

namespace OAI

@[expose] public section

/-! # Intervals and squares for van Kampen

Auxiliary definitions for working mostly with paths of variable starting and ending points.
-/
set_option autoImplicit false

namespace AlgebraicTopology.PathDescent

open scoped unitInterval
open Set unitInterval
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable section

/-- Path with endpoints read off instead of imposed. -/
abbrev Curve (X : Type*) [TopologicalSpace X] := C(I, X)
abbrev ParamSquare (X : Type*) [TopologicalSpace X] := C(I × I, X)

/-- Path read over `[a,b]` (reversal allowed). -/
def part (γ : Curve X) (a b : I) : Curve X := γ.comp ⟨Icc.convexComb a b, by fun_prop⟩

@[simp] lemma part_apply (γ : Curve X) (a b t : I) : part γ a b t = γ (Icc.convexComb a b t) := rfl

@[simp] lemma part_self (γ : Curve X) (a : I) : part γ a a = .const _ (γ a) := by ext; simp
@[simp] lemma part_zero_one (γ : Curve X) : part γ 0 1 = γ := by ext; simp
@[simp] lemma part_const (x : X) (a b : I) : part (.const I x) a b = .const I x := by ext; rfl

lemma convex_nest (a b s t u : I) :
    Icc.convexComb a b (Icc.convexComb s t u) =
      Icc.convexComb (Icc.convexComb a b s) (Icc.convexComb a b t) u := by
  apply Subtype.ext
  simp only [Icc.coe_convexComb]
  ring

lemma part_part (γ : Curve X) (a b s t : I) :
    part (part γ a b) s t = part γ (Icc.convexComb a b s) (Icc.convexComb a b t) := by
  ext; simp only [part_apply, convex_nest]

@[simp]
lemma part_map (f : C(X, Y)) (γ : Curve X) (a b : I) :
    part (f.comp γ) a b = f.comp (part γ a b) := rfl

lemma part_range (γ : Curve X) {a b : I} (h : a ≤ b) : range (part γ a b) = γ '' Icc a b := by
  change range (γ ∘ Icc.convexComb a b) = _
  rw [range_comp, Path.range_subpathAux, uIcc_of_le h]

lemma convex_mono {a b : I} (h : a ≤ b) : Monotone (Icc.convexComb a b) := by
  intro x y xy
  rw [← Subtype.coe_le_coe] at h xy ⊢
  simp only [Icc.coe_convexComb]
  nlinarith

theorem subparam {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) : ∃ t, Icc.convexComb a c t = b := by
  rw [← Set.mem_range, Path.range_subpathAux, uIcc_of_le (hab.trans hbc)]
  exact ⟨hab, hbc⟩

/-- The corresponding *Path*. -/
def asPath (γ : Curve X) : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩

@[simp] theorem asPath_curve (γ : Curve X) : (asPath γ).toContinuousMap = γ := rfl
@[simp] theorem asPath_apply (γ : Curve X) (t : I) : asPath γ t = γ t := rfl

lemma subpath_curve {x y : X} (p : Path x y) (a b : I) :
    (p.subpath a b).toContinuousMap = part p.toContinuousMap a b := rfl

def row (H : ParamSquare X) (t : I) : Curve X := ⟨fun u => H (t, u), by fun_prop⟩
def col (H : ParamSquare X) (u : I) : Curve X := ⟨fun t => H (t, u), by fun_prop⟩
@[simp] lemma row_apply (H : ParamSquare X) (t s : I) : row H t s = H (t, s) := rfl
@[simp] lemma col_apply (H : ParamSquare X) (s t : I) : col H s t = H (t, s) := rfl

def rect (H : ParamSquare X) (a b c d : I) : ParamSquare X :=
  ⟨fun p => H (Icc.convexComb a b p.1, Icc.convexComb c d p.2), by fun_prop⟩

@[simp] lemma rect_apply (H : ParamSquare X) (a b c d : I) (x y : I) :
    rect H a b c d (x, y) = H (Icc.convexComb a b x, Icc.convexComb c d y) := rfl
@[simp] lemma row_map (f : C(X, Y)) (H : ParamSquare X) (t : I) : row (f.comp H) t =
    f.comp (row H t) := rfl
@[simp] lemma col_map (f : C(X, Y)) (H : ParamSquare X) (t : I) : col (f.comp H) t =
    f.comp (col H t) := rfl

lemma row_rect (H : ParamSquare X) (a b c d t : I) :
    row (rect H a b c d) t = part (row H (Icc.convexComb a b t)) c d := rfl

lemma col_rect (H : ParamSquare X) (a b c d t : I) :
    col (rect H a b c d) t = part (col H (Icc.convexComb c d t)) a b := rfl

-- rectangle parameter path operations
lemma path_refl_curve (x : X) : (Path.refl x).toContinuousMap = .const I x := rfl

def halfI : I := ⟨1 / 2, by norm_num⟩

lemma trans_left {x y z : X} (p : Path x y) (q : Path y z) :
    part (p.trans q).toContinuousMap 0 halfI = p.toContinuousMap := by
  ext t
  let u := Icc.convexComb 0 halfI t
  have h : u ≤ halfI := Icc.convexComb_le (a := 0) (b := 1) bot_le t
  change p.trans q u = p t
  rw [← Path.extend_extends', Path.extend_trans_of_le_half p q (show (u : ℝ) ≤ 1/2 from h)]
  have e : 2 * (u : ℝ) = t := by
    dsimp only [u, halfI, Icc.convexComb]
    rw [show ((0 : I) : ℝ) = 0 from rfl]
    ring
  rw [e, Path.extend_extends']

lemma trans_right {x y z : X} (p : Path x y) (q : Path y z) :
    part (p.trans q).toContinuousMap halfI 1 = q.toContinuousMap := by
  ext t
  let u := Icc.convexComb halfI 1 t
  have h : halfI ≤ u := Icc.le_convexComb (a := 0) (b := 1) le_top t
  change p.trans q u = q t
  rw [← Path.extend_extends', Path.extend_trans_of_half_le p q (show 1/2 ≤ (u : ℝ) from h)]
  have e : 2 * (u : ℝ) - 1 = t := by
    dsimp only [u, halfI, Icc.convexComb]
    rw [show ((1 : I) : ℝ) = 1 from rfl]
    ring
  rw [e, Path.extend_extends']

end

end AlgebraicTopology.PathDescent

end

end OAI
