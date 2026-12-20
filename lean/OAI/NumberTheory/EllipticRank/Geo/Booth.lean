module

public import OAI.NumberTheory.EllipticRank.Geo.Paint
public import OAI.NumberTheory.EllipticRank.Housing.Ops

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Apex

namespace Layer

variable (j : Layer p)

def width := j.W*p.mesh

/-- Common hub cell in the layer. -/
def booth : Cell p.e.d :=
  ⟨j.Q,j.paint,⟨fun _ => j.Q, fun _ => j.width⟩⟩

@[scoped lcash_rule lhs] theorem width_eq : j.width = j.W*p.mesh := rfl

theorem booth_good : GoodCell p.e j.booth where
  z_lo := j.Q_ge
  z_hi := by change j.Q ≤ _; grows
  tag_bdd := j.paint_bound
  near i := by change |j.Q - j.Q| ≤ _; grows
  lo i := by change _ ≤ j.width; grows
  hi i := by change j.width ≤ _; grows

end Layer

namespace Shape

variable (s : Shape p) (j : Layer p)

def center (g : Pad p.e.d s.gridN) (i) := s.level j + knot (s.total j) (g i)

/-- Stage cell: one tile of the state box. -/
def booth (g : Pad p.e.d s.gridN) : Cell p.e.d :=
  ⟨s.level j,s.paint,⟨s.center j g,fun _ => s.width j⟩⟩

theorem center_one (g i) : s.center j g i = s.level j + s.total j * knot 1 (g i) := by
  rw [center, ←knot_mul, mul_one]

theorem center_bound (g i) :
    |s.center j g i - s.level j| + s.width j / 2 ≤ s.total j / 2 := by
  rw [center,add_sub_cancel_left]
  exact abs_knot_add (by grows) _

theorem booth_good (g) : GoodCell p.e (s.booth j g) where
  z_lo := s.level_ge j
  z_hi := by change s.level j ≤ _; grows
  tag_bdd := s.paint_bound
  near i := by
    exact (le_trans (le_add_of_nonneg_right (by grows)) (s.center_bound j g i)).trans (by grows)
  lo i := by change _ ≤ s.width j; grows
  hi i := by change s.width j ≤ _; grows

theorem booth_apart {g h} (ne : g ≠ h) : (s.booth j g).box.Apart (s.booth j h).box := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨i,?_⟩
  change (s.width j + s.width j) / 2 ≤ |s.center j g i - s.center j h i|
  rw [center,center,add_sub_add_left_eq_sub,add_self_div_two]
  exact knot_separate hi

theorem booth_cover {q} (h : ∀ i, |q i - s.level j| ≤ s.total j/2) :
    ∃ g, (s.booth j g).box.Mem q := by
  choose g hg using fun i => knot_cover (by grows) (NeZero.pos s.gridN) (h i)
  refine ⟨g,fun i => ?_⟩
  change |q i - s.center j g i| ≤ _
  rw [center, ←sub_sub]
  exact hg i

end Shape

namespace Slot

def booth : Slot p → Cell p.e.d
  | .inl (f,_) => f.1.booth
  | .inr (b,x) => x.s.booth b.1.1 x.grid

theorem booth_good : ∀ x : Slot p, GoodCell p.e x.booth
  | .inl _ => Layer.booth_good _
  | .inr _ => Shape.booth_good ..

theorem booth_zero : ∀ x : Slot p, x.booth.tag 0 = 0
  | .inl u => u.1.1.paint_zero
  | .inr u => u.2.s.paint_zero

end Slot
end OAI.NumberTheory.EllipticRank.Geo
