module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Slope
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Module
public import Mathlib.Algebra.Order.Pi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cross
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistDefs

/-!
# Saturated arrows over twists

Specialization of operators across a relation to homogeneous shifts;
restriction of shifts over twists to rectangle twists (pole-only).
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory P2 P3 SharedCat

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type*} [Category* C]

section
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {F G : T ⥤ C} {d : T} {r : T → T → Prop}

/-- Restrict to any subrelation of the shift relation. -/
@[simps]
def SharedCat.Sat.toCross (s : Sat F G d) (h : ∀ x y, r x y → x + d ≤ y) : Cross F G r where
  app x y hr := s.app x y (h x y hr)
  naturality _ _ _ _ := by simp

/-- Restrict to a shift. -/
@[simps]
def P3.Cross.toSat (s : Cross F G r) (h : ∀ x y, x + d ≤ y → r x y) : Sat F G d where
  app x y hr := s.app x y (h x y hr)
  pre g _ := s.pre g.le _ _
  post _ g := s.post g.le _ _

/-- Shifts as operators across an equivalent matching relation. -/
def SharedCat.Sat.equivCross (h : ∀ x y, r x y ↔ x + d ≤ y) : Sat F G d ≃ Cross F G r where
  toFun s := s.toCross fun x y => (h x y).mp
  invFun t := t.toSat fun x y => (h x y).mpr
  left_inv _ := rfl
  right_inv _ := rfl

end

variable {I P S : Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]

section

/-- Inclusion of rectangles. -/
def P3.rects [PartialOrder P] : (I → P) ⥤ Twist I P S :=
  Monotone.functor (f := Twist.rectangle) fun _ _ h => ⟨h, le_rfl⟩

variable [AddCommGroup P] [PartialOrder P]

theorem P3.rects_add_le {x y d : I → P} (h : x + d ≤ y) :
    Twist.rectangle (S := S) x + Twist.rectangle d ≤ Twist.rectangle y :=
  ⟨h, (zero_add (0 : SeamTuple I S)).le⟩

namespace SharedCat.Sat

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]
  {F G : Twist I P S ⥤ C} {d : I → P}

/-- Restrict the shift to rectangles. -/
def rect (s : Sat F G (Twist.rectangle d)) : Sat (rects ⋙ F) (rects ⋙ G) d where
  app _ _ h := s.app _ _ (rects_add_le h)
  pre g _ := s.pre (rects.map g) _
  post _ g := s.post _ (rects.map g)

theorem rect_app (s : Sat F G (Twist.rectangle d)) (x y : I → P) (h : x + d ≤ y) :
    s.rect.app x y h = s.app _ _ (rects_add_le h) := rfl

end SharedCat.Sat

end

section
variable {T : Type*} [AddCommGroup T] [PartialOrder T] [Module ℝ T]
  {u v : T} {J K : Slope} {F G : T ⥤ C}

namespace P3.Cross

/-- Enlarge the range of slopes, restricting the operator. -/
@[simps!]
def enlarge (s : Cross F G (K.Match u v)) (h : K ≤ J) :
    Cross F G (J.Match u v) :=
  s.restrict fun _ _ p => p.mono h

variable [Preadditive C]

/-- Refinement to arbitrary relative precision; we do not require that
the pieces be capable of further refinement. -/
def Refinable (s : Cross F G (J.Match u v)) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∃ (n : ℕ) (K : Fin n → Slope) (h : ∀ i, K i ≤ J)
      (c : ∀ i, Cross F G ((K i).Match u v)),
      (∀ i, r * (K i).hi ≤ (K i).lo) ∧ s = ∑ i, (c i).enlarge (h i)

theorem refinable_one (s : Cross F G ((1 : Slope).Match u v)) : s.Refinable := by
  intro r _ hr
  exact ⟨1, fun _ => 1, fun _ => le_rfl, fun _ => s, fun _ => by simpa using hr.le,
    by simp; rfl⟩

end P3.Cross
end

namespace P3

open Twist

variable [AddCommGroup P] [PartialOrder P] [Module ℝ P]
  [Module ℝ S] [SMulFlip ℝ S]

namespace Slope

theorem match_pi {J : Slope} {u v x y : I → P} :
    J.Match u v x y ↔ ∀ i, J.Match (u i) (v i) (x i) (y i) :=
  ⟨fun h i a ha => h a ha i, fun h a ha i => h i a ha⟩

theorem match_twist {J : Slope} {u v x y : Twist I P S} :
    J.Match u v x y ↔
      J.Match u.pole v.pole x.pole y.pole ∧ J.Match u.seam v.seam x.seam y.seam :=
  ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
   fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩

variable {J : Slope} {u v x y : I → P}

@[simp]
theorem match_rect_iff :
    J.Match (rectangle (S := S) u) (rectangle v) (rectangle x) (rectangle y) ↔
      J.Match u v x y :=
  match_twist.trans (and_iff_left (match_base _ _ _))

theorem Match.rect (h : J.Match u v x y) :
    J.Match (rectangle (S := S) u) (rectangle v) (rectangle x) (rectangle y) :=
  match_rect_iff.mpr h

end Slope

variable {F G : Twist I P S ⥤ C}

namespace Cross
variable {J : Slope} {u v : I → P}

/-- Restrict matched operations to rectangles. -/
def rect (s : Cross F G (J.Match (rectangle u) (rectangle v))) :
    Cross (rects ⋙ F) (rects ⋙ G) (J.Match u v) :=
  s.pull _ _ fun _ _ h => h.rect

theorem rect_app (s : Cross F G (J.Match (rectangle u) (rectangle v)))
    (x y : I → P) (h : J.Match u v x y) :
    s.rect.app x y h = s.app _ _ h.rect := rfl

end Cross

/-- Operations are determined by rectangles. -/
def RectFaithful (F G : Twist I P S ⥤ C) : Prop :=
  ∀ {J u v}, Function.Injective (Cross.rect (F := F) (G := G) (J := J) (u := u) (v := v))

/-- Extension property from rectangles. -/
def RectFull [Preadditive C] (F G : Twist I P S ⥤ C) : Prop :=
  ∀ {J : Slope} {u v} (s : Cross (rects ⋙ F) (rects ⋙ G) (J.Match u v)),
    J.hi ≤ 1 → s.Refinable → ∃ t, Cross.rect t = s

variable [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]

private theorem one_shift {T : Type*} [AddCommGroup T] [PartialOrder T]
    [Module ℝ T] {d : T} (x y : T) : (1 : Slope).Match 0 d x y ↔ x + d ≤ y := by
  simp [add_comm]

theorem RectFaithful.sat (h : RectFaithful F G) (d : I → P) :
    Function.Injective (Sat.rect (F := F) (G := G) (d := d)) := by
  intro s t e
  apply (Sat.equivCross one_shift).injective
  exact h (congrArg (Sat.equivCross one_shift) e)

theorem RectFull.sat [Preadditive C] (h : RectFull F G) (d : I → P) :
    Function.Surjective (Sat.rect (F := F) (G := G) (d := d)) := by
  intro s
  obtain ⟨t, ht⟩ := h (Sat.equivCross one_shift s) (by simp) (Cross.refinable_one _)
  exact ⟨(Sat.equivCross one_shift).symm t, congrArg (Sat.equivCross one_shift).symm ht⟩

end P3
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
