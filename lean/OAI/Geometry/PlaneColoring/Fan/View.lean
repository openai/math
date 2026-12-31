module

public import OAI.Geometry.PlaneColoring.Fan.Bits

/-!
# Public observations of a Fan

These are the observation symbols downstream schemas may use.
-/

open OAI.Tactic

@[expose] public section
namespace OAI.Geometry.PlaneColoring.Fan

open FiniteModel

structure View (s : Stage) where
  -- point data (pair graphs E R O indexed by pair mask)
  M : s.Slot → V → C → Prop
  m : s.Slot → V → C → Prop  -- m k: at least k colors
  hard : s.Slot → V → Prop
  thru : s.Slot → V → C → Prop
  solid : s.Slot → V → C → Prop
  tame : s.Slot → V → C → Prop
  contact : s.Slot → V → C → Prop
  E : s.Slot → V → Mask → Prop
  R : s.Slot → V → Mask → Prop
  O : s.Slot → V → Mask → Prop
  G : s.Slot → V → Mask → Prop
  -- rail observations (center, dir, sense (+ true), color or mask)
  A : s.Slot → V → D → Bool → C → Prop          -- sample
  B : s.Slot → V → D → Bool → Mask → Prop       -- cluster
  railY : s.Slot → V → D → Bool → C → Prop
  railH : s.Slot → V → D → Bool → C → Prop
  railE : s.Slot → V → D → Bool → Mask → Prop
  -- fan observations and bin ranges
  Y : s.Slot → V → Bin → C → Prop
  H : s.Slot → V → Bin → C → Prop
  innerY : s.Slot → V → Bin → C → Prop
  innerH : s.Slot → V → Bin → C → Prop
  fuzzyY : s.Slot → V → D → Bool → C → Prop
  fuzzyH : s.Slot → V → D → Bool → C → Prop

structure ViewRules {s : Stage} (x : View s) : Prop where
  rigid_M (v : V) (c : C) :
    v.fixed s.lot → s.Rigid fun i => x.M i v c
  rigid_m (v : V) (c : C) :
    v.fixed s.lot → s.Rigid fun i => x.m i v c
  rigid_hard (v : V) :
    v.fixed s.lot → s.Rigid fun i => x.hard i v
  rigid_thru (v : V) (c : C) :
    v.fixed s.lot → s.Rigid fun i => x.thru i v c
  rigid_solid (v : V) (c : C) :
    v.fixed s.lot → s.Rigid fun i => x.solid i v c
  rigid_tame (v : V) (c : C) :
    v.fixed s.lot → s.Rigid fun i => x.tame i v c
  rigid_contact (v : V) (c : C) :
    v.fixed s.lot → s.Rigid fun i => x.contact i v c
  rigid_E (v : V) (c : Mask) :
    v.fixed s.lot → s.Rigid fun i => x.E i v c
  rigid_R (v : V) (c : Mask) :
    v.fixed s.lot → s.Rigid fun i => x.R i v c
  rigid_O (v : V) (c : Mask) :
    v.fixed s.lot → s.Rigid fun i => x.O i v c
  rigid_G (v : V) (c : Mask) :
    v.fixed s.lot → s.Rigid fun i => x.G i v c
  rigid_A (v : V) (d : D) (t : Bool) (c : C) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.A i v d t c
  rigid_B (v : V) (d : D) (t : Bool) (c : Mask) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.B i v d t c
  rigid_railY (v : V) (d : D) (t : Bool) (c : C) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.railY i v d t c
  rigid_railH (v : V) (d : D) (t : Bool) (c : C) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.railH i v d t c
  rigid_railE (v : V) (d : D) (t : Bool) (c : Mask) :
    v.fixed s.lot → d.fixed s.lot → s.Rigid fun i => x.railE i v d t c
  rigid_Y (v : V) (k : Bin) (a : C) : v.fixed s.lot ∧ k.gap = false ∧ k.dir.fixed s.lot →
    s.Rigid fun i => x.Y i v k a
  rigid_innerY (v : V) (k : Bin) (a : C) : v.fixed s.lot ∧ k.gap = false ∧ k.dir.fixed s.lot →
    s.Rigid fun i => x.innerY i v k a
  rigid_fuzzyY (v : V) (d : D) (t : Bool) (a : C) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.fuzzyY i v d t a
  rigid_H (v : V) (k : Bin) (a : C) : v.fixed s.lot ∧ k.gap = false ∧ k.dir.fixed s.lot →
    s.Rigid fun i => x.H i v k a
  rigid_innerH (v : V) (k : Bin) (a : C) : v.fixed s.lot ∧ k.gap = false ∧ k.dir.fixed s.lot →
    s.Rigid fun i => x.innerH i v k a
  rigid_fuzzyH (v : V) (d : D) (t : Bool) (a : C) : v.fixed s.lot ∧ d.fixed s.lot →
    s.Rigid fun i => x.fuzzyH i v d t a

end OAI.Geometry.PlaneColoring.Fan
