module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Rings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.BanSlice

/-!
# Strict masks at any box
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open BSD.P2 _root_.CategoryTheory CategoryTheory Probe Vol

variable (R : Realization)

abbrev rGroup (D : R.Rect) := (R.field D).RGroup R.q.up

abbrev forgetR : R.W.arch.obj ⟶ R.q.up.WR := (rGroup R .base).arrow

abbrev RealOp (U : R.sat.C) := R.W.arch.over U ⟶ R.W.arch.over U

abbrev forgetBox (D : R.Rect) : (R.V D).arch.obj ⟶ R.q.up.WR :=
  (rGroup R D).arrow

abbrev RealMove (U : R.sat.C) (D E : R.Rect) :=
  (R.V D).arch.over U ⟶ (R.V E).arch.over U

/-- Geometry of a strict mask: multiplier at tightening depth u
in the left direction; project after multiplication to [0,v]. -/
structure Lens (D : R.Rect) where
  d : Desk
  here : D d.i = d.p
  u : ℝ
  v : ℝ
  pos : 0 < v
  lt : v < u
  lt_one : u < 1

variable {R} {U V : R.sat.C} {D : R.Rect}

namespace Lens
variable (l : Lens R D)

def low := l.d.low D l.v
def high := l.d.high D l.v
def inlet := l.d.high D l.u

theorem split : Box.Split l.d.i D l.low l.high := by
  simpa [l.d.full_self l.here] using! l.d.split D l.pos.le (l.lt.trans l.lt_one).le

theorem inlet_le : l.inlet ≤ l.high := l.d.high_mono le_rfl l.lt.le

def Cut (z z' : R.q.up.WR V) : Prop :=
  (rGroup R l.low).part z' ∧ (rGroup R l.high).part (z-z')

/-- The multiplier at an individual probe; ternary. -/
structure Tint (U : R.sat.C) where
  x : R.B.up.L U ℤ
  small : ∀ u, |x u| ≤ 1
  read : (R.field l.inlet).read x

namespace Tint

variable {l} (m : l.Tint U)

def Bit : Prop := ∀ u, m.x u = 0 ∨ m.x u = 1

/-- Product class (before projection). -/
def product (a : V ⟶ U) (y : R.B.up.RL V) : R.q.up.WR V :=
  R.q.up.Rcls (R.B.up.Rpull a (R.B.up.toRL m.x) * y)

def Represents (f : RealMove R U D D) : Prop :=
  ∀ ⦃V⦄ (a : V ⟶ U) (y : R.B.up.RL V) (z : (R.V D).arch.obj V),
    forgetBox R D z = R.q.up.Rcls y →
    ∀ z', l.Cut (m.product a y) z' ↔ forgetBox R D (f.hom a z) = z'

theorem Represents.unique {m : l.Tint U} {f g : RealMove R U D D}
    (hf : m.Represents f) (hg : m.Represents g) : f = g := by
  refine BanSlice.hom_ext (SliceR.hom_ext _ _ fun a z => ?_)
  refine (R.V D).arch.obj.sheaf.sep ((R.q.up.loc_Rcls (forgetBox R D z)).mono ?_)
  rintro V b ⟨y,e⟩
  rw [(forgetBox R D).natural] at e
  rw [f.hom.natural,g.hom.natural,← RAb.app_eq_iff (forgetBox R D)]
  exact (hf (b ≫ a) y _ e.symm _).mp ((hg (b ≫ a) y _ e.symm _).mpr rfl)

def res (a : V ⟶ U) : l.Tint V :=
  ⟨_, fun _ => m.small _, m.read.pull a⟩

theorem Bit.res {m : l.Tint U} (h : m.Bit) (a : V ⟶ U) : (m.res a).Bit :=
  fun _ => h _

theorem Represents.res {m : l.Tint U} {f : RealMove R U D D} (h : m.Represents f)
    (a : V ⟶ U) : (m.res a).Represents (f.res a) := by
  intro W b y z hz z'
  have e : (m.res a).product b y = m.product (b ≫ a) y := by
    simp only [product]
    congr 2
    ext
    simp [Tint.res]
  rw [e]
  exact h _ y z hz z'

end Tint
end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
