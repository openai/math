module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Blend
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Assay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Rebase
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.LMSMixed

/-!
# Synchronization and graph input for the OC and tangent step

`Floor s S`: raw systems `T i` on an assay `s`. Each contains a common
embedded system `S` after restricting arrows. `Floor.system` is the rebased
version used in synchronization.

`Factory U v X` (`X : Floor s S`): synchronization input `Flow` over
this floor, with graph caps on rows of reference zero (`Decor.Blank`).
The raw systems must satisfy some graph conditions (`Factory.raw`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter
open scoped Ac
set_option autoImplicit false

namespace Fabric

open Rows
variable {R : Ac.{0}} [Tensor R] [Rows R] (F : Fabric R) {X Y : R}

private theorem image_span (G : AF R R) (h : Spans X) (bases : ∀ A : Row R, Spans (G A.obj)) :
    Spans (G X) := by
  induction h with
  | zero h => exact .zero (G.map_isZero h)
  | row A => exact bases A
  | bip _ _ h k => exact .iso (.bip h k) (G.bipIso ..).symm
  | iso _ e h => exact .iso h (G.iso e)

private theorem tensor_span (h : Spans X) (k : Spans Y) : Spans (X ⊗ₒ Y) :=
  image_span (tRight Y) h fun A =>
    image_span (tLeft A.obj) k fun B => Spans.row (A * B)

instance : Mixable F.C where
  orthog := F.eq_zero
  span := by
    rintro ⟨_, h⟩
    induction h with
    | leaf x => exact Spans.row (F.pack x)
    | nil => exact Spans.zero (IsZeroA.zero F.C)
    | plus _ _ h k => exact Spans.bip h k
    | product _ _ h k => exact tensor_span h k

theorem gradeCancel [IsLeftCancelMul (Grade R)] : IsLeftCancelMul (Grade F.C) :=
  inferInstanceAs (IsLeftCancelMul (Grade R))

end Fabric

section
variable {C : Ac.{0}} [Tensor C] [Rows C]

/-- Graph ray via a raw shear. -/
def graphRay (T : LMS C) {A D : Row C} (h : A.Same D) (f : Mor A.obj D.obj)
    (t : ℝ) : T h.sum :=
  T.act (.shear h f) (T.sum h (shift 0 t) 0)

namespace Decor
variable [DecorKit] {S : LMS C}

def Blank (A : Row (decor S).C) : Prop := mark A = 0

namespace Blank

theorem one : Blank (1 : Row (decor S).C) := rfl

theorem pack (A : Row C) : Blank ((decor S).pack (A := A) (0 : S A)) := rfl

variable {A D : Row (decor S).C}

theorem mul (a : Blank A) (d : Blank D) : Blank (A * D) := by
  unfold Blank at *
  change S.mul (mark A) (mark D) = _
  rw [a, d, S.mul_zero_zero]

theorem sum (a : Blank A) (d : Blank D) (h : A.Same D) : Blank h.sum := by
  unfold Blank at *
  change S.sum ((decor S).same h) (mark A) (mark D) = _
  rw [a, d, S.sum_zero_zero]

theorem permit (a : Blank A) (d : Blank D) (h : A.Same D)
    (f : Mor ((decor S).drop A).obj ((decor S).drop D).obj) :
    (decor S).permit ((decor S).state A) f ((decor S).state D) := by
  unfold Blank mark at a d
  rw [a, d]
  exact permit_zero ((decor S).same h) _

end Blank
end Decor
end

variable {F : Type} [Field F] {B : Type} (s : Assay F B)

/-- Systems per step with a common system for small arrows. -/
structure Floor (S : LMS s.fabric.C) where
  T : Step → LMS s.C
  emb (i) : S.Embedding (s.fabric.pull (T i))

section Raw
variable [NumberField F]

/-- Graph information required of raw systems. Almost-everywhere
congruence at geometric steps (positive graph times would suffice),
calibration at local steps, nonzero complementarity for scalars. -/
structure RawGraphs (U : Ultrafilter ℕ+) (v : FinPlace F)
    (T : Step → LMS s.C) : Prop where
  congr {A D : Row s.C} (h : A.Same D) (f g : Mor A.obj D.obj)
    (eq : ∀ᶠ K in U, s.ev f K = s.ev g K) (i : ℕ) (t : ℝ) :
    graphRay (T (.geo i)) h f t = graphRay (T (.geo i)) h g t
  local_eq {A D : Row s.C} (h : A.Same D) (f : Mor A.obj D.obj) (t : ℝ) (ht : 0 < t)
    (bound : ∀ᶠ K in U, ∀ a b, v.toPlace.abv (s.ev f K a b) ≤ Real.exp (-t * K.val))
    (i : ℕ) :
    graphRay (T (.loc i)) h f (Step.rate i * t) =
      graphRay (T (.loc i)) h 0 (Step.rate i * t)
  complementary (f : Mor (tUnit s.C) (tUnit s.C)) (ne : ∀ᶠ K in U, s.ev f K ≠ 0)
    (i : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    graphRay (T (.geo i)) (.refl 1) f t ⊔ graphRay (T (.geo i)) (.refl 1) 0 t = shift 0 t

end Raw

variable [DecorKit] {S : LMS s.fabric.C}

namespace Assay

/-- Double drop, strict on tensor, sum etc. -/
@[instance_reducible] def plain (A : Row (decor S).C) : Row s.C :=
  s.fabric.drop ((decor S).drop A)

variable {A D : Row (decor S).C}

theorem plainSame (h : A.Same D) : (s.plain A).Same (s.plain D) :=
  s.fabric.same ((decor S).same h)

theorem plainDim : (s.plain A).dim = A.dim := rfl

def plainArrow (f : Mor A.obj D.obj) : Mor (s.plain A).obj (s.plain D).obj :=
  s.fabric.arrow ((decor S).arrow f)

theorem small_plainArrow (f : Mor A.obj D.obj) : s.Small (s.plainArrow f) :=
  s.small_arrow ((decor S).arrow f)

theorem plainArrow_injective : Function.Injective (fun f : Mor A.obj D.obj => s.plainArrow f) :=
  s.fabric.arrow_injective.comp (decor S).arrow_injective

def plainIso (e : A.Iso D) : (s.plain A).Iso (s.plain D) :=
  s.fabric.dropIso ((decor S).dropIso e)

def unplainArrow (a : Decor.Blank A) (d : Decor.Blank D) (h : A.Same D)
    (f : Mor (s.plain A).obj (s.plain D).obj) (hf : s.Small f) : Mor A.obj D.obj :=
  (decor S).mkArrow (s.mkSmall ((decor S).same h) f hf) (a.permit d h _)

@[simp] theorem plain_unplainArrow (a : Decor.Blank A) (d : Decor.Blank D)
    (h : A.Same D) (f) (hf) : s.plainArrow (s.unplainArrow a d h f hf) = f := rfl

end Assay

variable {s}
namespace Floor
variable (X : Floor s S)

/-- Decorated restriction and rebase. -/
def system (i : Step) : LMS (decor S).C := rebase (X.emb i)

variable (i : Step) {A D : Row (decor S).C}

/-- Identity, except origin and rank changed. -/
def view (x : X.system i A) : X.T i (s.plain A) := x

def seat (x : X.T i (s.plain A)) : X.system i A := x

@[simp] theorem view_seat (x : X.T i (s.plain A)) : X.view i (A := A) (X.seat i x) = x := rfl

@[simp] theorem seat_view (x : X.system i A) : X.seat i (X.view i x) = x := rfl

theorem view_injective : Function.Injective (fun x : X.system i A => X.view i x) :=
  fun _ _ h => h

theorem view_zero : X.view i (0 : X.system i A) =
    s.fabric.view (X.emb i (Decor.mark A)) := rfl

theorem view_zero' (a : Decor.Blank A) : X.view i (0 : X.system i A) = 0 := by
  unfold Decor.Blank at a
  rw [view_zero, a, (X.emb i).map_zero]
  rfl

/-- Graph ray, used for blank rows. -/
def graph (h : A.Same D) (f : Mor (s.plain A).obj (s.plain D).obj)
    (i : Step) (t : ℝ) : X.system i h.sum :=
  X.seat i (graphRay (X.T i) (s.plainSame h) f t)

end Floor

variable [NumberField F]

structure Factory (U : Ultrafilter ℕ+) (v : FinPlace F) (X : Floor s S) where
  raw : RawGraphs s U v X.T
  flow : Flow X.system v.toPlace.weight
  graph_cap {A D : Row (decor S).C} (a : Decor.Blank A) (d : Decor.Blank D) (h : A.Same D)
    (f : Mor (s.plain A).obj (s.plain D).obj) (b : ℝ) (hb : 0 ≤ b)
    (bound : ∀ᶠ K in U, ∀ (σ : F →+* ℂ) i j, ‖σ (s.ev f K i j)‖ ≤ Real.exp (b * K.val)) :
    flow.cap (X.graph h f) (A.dim * b / h.sum.dim)

namespace Factory
variable {U : Ultrafilter ℕ+} {v : FinPlace F} {X : Floor s S} (p : Factory U v X)

theorem exists_graph_cap {A D : Row (decor S).C} (a : Decor.Blank A) (d : Decor.Blank D)
    (h : A.Same D) (f : Mor (s.plain A).obj (s.plain D).obj) :
    ∃ c, p.flow.cap (X.graph h f) c := by
  obtain ⟨_, hlin, bound⟩ := (s.bd f).arch
  obtain ⟨C, hC⟩ := hlin.linear
  refine ⟨_, p.graph_cap a d h f (max 0 C) (le_max_left ..) (.of_forall ?_)⟩
  intro K σ i j
  exact (bound ..).trans (Real.exp_le_exp.mpr ((hC K).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))))

end Factory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
