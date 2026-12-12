module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Disk
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard Wire Wire.Register

@[implicit_reducible] def Wire.Register.shift [M : World] {a : ★ Arena} {A : Wire}
    (x : A.Register a) (p : ★ ℝ) : A.Register a := ☆(a.shift x p)

class ShiftKit (M : World) : Prop extends PivotKit M where
  width_eq (t : Temp) : t.width = t.hi - t.lo
  shift_back {a : ★ Arena} {A : Wire} (x : A.Register a) (p q : ★ ℝ) : (x.shift (q-p)).shift (p-q) = x
  shift_caps {a : ★ Arena} {A : Wire} (t u : Temp) (x : A.Register a) :
    t.width = u.width → x.Caps t → (x.shift (u.lo - t.lo)).Caps u
  shift_fee {a : ★ Arena} {A : Wire} {B : Wire} (f : Hom A B) (x : A.Register a) (y : B.Register a) (p : ★ ℝ) :
    fee f (x.shift p) (y.shift p) = fee f x y
  shift_temp {a : ★ Arena} {A : Wire} (t u : Temp) (x : A.Register a) : temp u (x.shift (u.lo - t.lo)) = temp t x
  disk_shift {a : ★ Arena} {A : Wire} (x : A.Field a) (R p : ★ ℝ) :
    x.WireDisk R → ∃ y : A.Field a, y.WireDisk R ∧ ∀ z, y z = (x z).shift p

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

open Arena DigitWindows.PairedData in
theorem ShiftKit.event : ∀ᵂ M, ShiftKit M := by
  eventually M =>
  refine' { toPivotKit := ‡PivotKit.event, .. }
  all_goals transfer

  · intro; rfl
  · intros; rw [shift_shift]; ring_nf; exact shift_zero ..
  · intro a A t u x h k
    have l := k.shift (u.l - t.l)
    unfold Therm.width at h
    rwa [show t.l + _ = u.l by ring, show t.u + _ = u.u by linarith] at l
  · intros; exact defect_shift ..
  · intros; rw [length_shift]; ring
  · exact fun {a _} _ _ p h => ⟨_,h.map (a.wMap_shift p),fun _ => rfl⟩

/-- Kit for all RegisterModel and ValuedLattice API. -/
class RegisterKit (M : World) : Prop where
  toShiftKit : ShiftKit M

attribute [instance] RegisterKit.toShiftKit

theorem RegisterKit.event : ∀ᵂ M, RegisterKit M := by
  eventually M => exact ⟨‡ShiftKit.event⟩

variable [M : World] [Arith M] [ShiftKit M] {ρ : ★ ℝ} {t : Temp}
variable {a : ★ Arena} {A B C : Wire} {x : A.Register a} {y : B.Register a}
variable {u : Temp}

lemma free_shift (f : Hom A B) (x : A.Register a) (y : B.Register a) (p : ★ ℝ) :
    Free ρ f (x.shift p) (y.shift p) ↔ Free ρ f x y := by simp [Free,ShiftKit.shift_fee]

lemma Live.shift (h : Live ρ t x) (e : t.width = u.width) : Live ρ u (x.shift (u.lo - t.lo)) :=
  ⟨ShiftKit.shift_caps _ _ _ e h.caps,(free_shift ..).mpr h.free,(free_shift ..).mpr h.free_neg⟩

namespace RegisterModel

/-- Same board; new representatives shifted up by the cap offset. -/
@[implicit_reducible] def recast (b : RegisterModel ρ a t) (u : Temp) (e : t.width = u.width) :
    RegisterModel ρ a u where
  toValuedLattice := b.toValuedLattice
  good := ⟨e ▸ b.good.pos,e ▸ b.good.limited⟩
  obj y := b.obj (y.shift (t.lo - u.lo))
  covers X := by
    obtain ⟨x,h⟩ := exists_rep X
    exact ⟨_,h.live.shift e,by rw [ShiftKit.shift_back,h.obj]⟩
  size_obj h := by
    rw [b.size_obj (h.shift e.symm),ShiftKit.shift_temp,Temp.unit,Temp.unit,e]
  arr_obj h k f := (b.arr_obj (h.shift e.symm) (k.shift e.symm) f).trans (free_shift ..)

variable {b : RegisterModel ρ a t}

lemma Rep.recast {X : b.Obj A} (h : b.Rep x X) (e : t.width = u.width) :
    (b.recast u e).Rep (x.shift (u.lo - t.lo)) X :=
  ⟨h.live.shift e,by change b.obj ((x.shift _).shift _) = _; rw [ShiftKit.shift_back,h.obj]⟩

lemma rep_recast {X : b.Obj A} {e : t.width = u.width} :
    (b.recast u e).Rep x X ↔ b.Rep (x.shift (t.lo - u.lo)) X := by
  refine ⟨fun h => ⟨h.live.shift e.symm,h.obj⟩,fun h => ?_⟩
  simpa only [ShiftKit.shift_back] using h.recast e

lemma diskRep_recast {X : ★ ℂ → b.Obj A} {R : ★ ℝ} {e : t.width = u.width} :
    (b.recast u e).DiskRep R X ↔ b.DiskRep R X := by
  constructor
  · rintro ⟨x,d,k⟩
    obtain ⟨y,p,q⟩ := ShiftKit.disk_shift x R (t.lo-u.lo) d
    exact ⟨y,p,fun z hz => by rw [q]; exact rep_recast.mp (k z hz)⟩
  · rintro ⟨x,d,k⟩
    obtain ⟨y,p,q⟩ := ShiftKit.disk_shift x R (u.lo-t.lo) d
    exact ⟨y,p,fun z hz => by rw [q]; exact (k z hz).recast e⟩

end RegisterModel

end OAI.AlgebraicGeometry.ZilberPink.Grid
