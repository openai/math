module

public import OAI.NumberTheory.Langlands.Echo

/-! Drum action with EP lifts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet

open LatticeModifications PIT Coat Cloud
open scoped Ac

variable [Wires.ExtensionKit.{0,0}]
variable (q : Fleet) (w : Height)


variable {g h k : PIT.Grade} {X Y : q.N}

/-- Drummed actuator action on an EP Room. -/
def Taking (e : h + g = k) (a : q.DCar g X Y)
    (f : Mor (q.Room w X h) (q.Room w Y k)) :=
  ∃ u : q.DOver g X Y,
    q.CD.Rep a u ∧ (q.medium w).ok u.arr ∧ q.sp w (u.act e) = f

theorem taking_iff (e : h + g = k) (a : q.DCar g X Y)
    (f : Mor (q.Room w X h) (q.Room w Y k)) :
    q.Taking w e a f ↔ ∃ c, q.LiftD w a c ∧ c.act e = f := by
  constructor
  · rintro ⟨u,r,p,rfl⟩
    let c : q.ECar w g X Y := Car.mk (q.sp w u.arr)
    have s : q.SawD w u c := q.seesD w p
    exact ⟨c, ⟨u,r,s⟩, (s.act e).eq.symm⟩
  rintro ⟨c,⟨u,r,p⟩,rfl⟩
  exact ⟨_,r,p.sees.ok,(p.act e).eq⟩

theorem taking_zero (e : h + g = k) :
    q.Taking w e (0 : q.DCar g X Y) 0 :=
  (q.taking_iff ..).mpr ⟨_,q.liftD_zero ..,Car.act_zero _⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem Taking.unique {q : Fleet} {w : Height} {X Y : q.N} {e : h + g = k}
    {a : q.DCar g X Y} {f f'}
    (u : q.Taking w e a f) (v : q.Taking w e a f') (z) :
    f z - f' z ∈ q.loD w Y k := by
  obtain ⟨c,lc,rfl⟩ := (q.taking_iff ..).mp u
  obtain ⟨d,ld,rfl⟩ := (q.taking_iff ..).mp v
  exact (lc.nearD ld).act e (by simp)

set_option backward.isDefEq.respectTransparency.types false in
theorem Taking.echo {q : Fleet} {w : Height} {X Y : q.N} {e : h + g = k}
    {a : q.DCar g X Y} {f}
    (u : q.Taking w e a f) {b : q.ACar g X Y}
    (v : q.Echo w a b) {c} (r : q.LiftA w b c) (z) :
    f z - (show El (q.Room w Y k) from c.act e z) ∈ q.J w Y k := by
  obtain ⟨c,lc,rfl⟩ := (q.taking_iff ..).mp u
  exact (v.near lc r).act e (by simp)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Fleet
