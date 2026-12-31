module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Tri.Triangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SimultaneousTheorem

/-!
# Toric pipeline

Major seams for `toric:theorem`.

* `Prepared`: Stage diagrams from paired finite phases.
* `Assembled`: global loom with triangles, after averaging Stage windows.
* `Theorem`: extract packets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
open Mixed
open scoped Ac

/-! ## Stages -/

def Shape.Finite (g : ℕ) (a : Shape) : Prop :=
  ∀ i, g ≤ i → a i = 1

/-- A position within a top shape and width, described by two deletion indices. -/
structure Loc where
  shape : Shape
  w : ℝ
  lo : ℕ → ℚ
  idx : Ix

namespace Loc

variable (p q : Loc)

/-- Step from p to q. -/
structure Via (f : Slice p.shape q.shape) (j : Ix) : Prop where
  lo : q.lo = p.lo + f.lo
  idx : q.idx = p.idx + j
  hop : Hop p.w q.w j

def origin (a : Shape) (w : ℝ) : Loc :=
  ⟨a, w, 0, 0⟩

end Loc

/-- Fixed ambient shape and width. -/
structure Hall where
  g : ℕ
  side : ℚ
  pos : 0 < side
  w : ℝ
  wpos : 0 < w

namespace Hall

variable (H : Hall)

abbrev axes : Set ℕ := Set.Iio H.g

def cube : Shape where
  len i := if i < H.g then H.side else 1
  pos i := by split; exact H.pos; exact zero_lt_one
  eventually_one := (Filter.eventually_ge_atTop H.g).mono fun _ hi => ite_eq_right (not_lt.mpr hi)

structure Fits (p : Loc) : Prop where
  finite : p.shape.Finite H.g
  nonneg (i) : 0 ≤ p.lo i
  le (i) : p.lo i + p.shape i ≤ H.cube i
  hop : Hop H.w p.w p.idx

end Hall

/-- Diagram ranging over children (positions) in a stage. -/
structure Stage (B : Base) where
  hub : Loc → Hub B.R
  tri (p : Loc) : Tri (hub p).X.Cut
  arr (p q : Loc) : Mor (hub p).X.obj (hub q).X.obj

variable {B : Base}

namespace Stage

abbrev X (s : Stage B) (p : Loc) := (s.hub p).X

structure Valid (s : Stage B) (H : Hall) (S : Set GField) : Prop where
  works {p} : H.Fits p → (s.hub p).Works B.pal S p.shape.mult p.w
  id {p} : H.Fits p → s.arr p p = aid _
  comp {p q r : Loc} {f g j k} :
    H.Fits p → H.Fits q → H.Fits r → p.Via q f j → q.Via r g k →
    s.arr p q ≫ₐ s.arr q r = s.arr p r
  link {p q : Loc} {f j} : H.Fits p → H.Fits q → p.Via q f j → q.shape = p.shape →
    (s.hub p).toNode.Link (s.hub q).toNode j (s.arr p q)
  push {p q : Loc} {f j F} : H.Fits p → H.Fits q → p.Via q f j → F ∈ S → ∀ g,
    ((s.X p).map (s.X q) (s.arr p q)).push ((s.hub p).slot F g) =
      (s.hub q).slot F g
  split {p q r : Loc} {f g i} :
    H.Fits p → H.Fits q → H.Fits r → p.Via q f 0 → p.Via r g 0 → Slice.Split i f g →
    (bip.lift (s.arr p q) (s.arr p r)).IsIso
  triangles {p F} : H.Fits p → F ∈ S →
    Tri.Laws B H.axes F p.shape p.w (s.hub p) (s.tri p)
  projects {p q : Loc} {f j F} : H.Fits p → H.Fits q → p.Via q f j → F ∈ S →
    Tri.Projects H.axes F f p.w q.w (s.X p) (s.X q) (s.arr p q) (s.tri p) (s.tri q)

end Stage

/-- Existence of stages achieving any requested dimensions and labels. -/
def Prepared (B : Base) : Prop :=
  ∀ (H : Hall) (F : GField), ∃ S : Set GField,
    Set.Iic F ⊆ S ∧ ∃ s : Stage B, s.Valid H S

/-! ## Assembled -/

namespace Loom

abbrev X (s : Loom B) (a : Shape) (w : ℝ) := (s.spindle a).X w

abbrev Triangles (s : Loom B) :=
  ∀ a w, Tri (s.X a w).Cut

structure Has (s : Loom B) (T : s.Triangles) : Prop extends s.Valid where
  triangles (F a) {w} : 0 ≤ w →
    Tri.Laws B Set.univ F a w ((s.spindle a).hub w) (T a w)
  projects (F) {a b} (f : Slice a b) {w} : 0 ≤ w →
    Tri.Projects Set.univ F f w w (s.X a w) (s.X b w) (s.proj f w) (T a w) (T b w)
  projects_rad (F a) {w v j} : Hop w v j →
    Tri.Projects Set.univ F (.id a) w v (s.X a w) (s.X a v)
      ((s.spindle a).rad w v j) (T a w) (T a v)

end Loom

def Assembled (B : Base) : Prop :=
  ∃ (s : Loom B) (T : s.Triangles), s.Has T

/-! ## Logical seams -/

def Preparation : Prop :=
  ∀ (B : Base) [B.Valid], Prepared B

def Assembly : Prop :=
  ∀ (B : Base) [B.Valid], Prepared B → Assembled B

def Finishing : Prop :=
  ∀ (B : Base) [B.Valid] (s : Loom B) (T : s.Triangles),
    s.Has T → ∃ p : s.Packets, (s.jets p).Laws

theorem of_pipeline (h : Preparation) (u : Assembly) (v : Finishing) : Theorem := by
  intro B _
  obtain ⟨s, T, hs⟩ := u B (h B)
  obtain ⟨p, hp⟩ := v B s T hs
  exact ⟨s, p, hs.toValid, hp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric
