module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FirstHalfPacket

/-!
# Band geometry

Optical coordinates `(U,t,Y)` with two transverse coordinates `Y`, torus of
period `2π`. Waves live (modulo negligible tails) in a strip of spacetime
frequencies: narrow bin centered at `τ` for the `t` frequency; broader bounds
for the `Y` frequencies; coarser still for the `U` frequency.

Shared by the axial, radiative and full window constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

open StableAttractors StableAttractors.Torus

/-- Frequency strip parameters for transverse waves in an optical box. -/
structure Strip where
  K : Scale
  /-- longitudinal size exponent -/
  m : ℝ
  /-- bin width saving -/
  d : ℝ
  /-- transverse frequency exponent -/
  q : ℝ
  /-- total frequency exponent -/
  w : ℝ
  /-- longitudinal frequency center -/
  τ : ℋ ℝ
  hτ : K.Mag m τ
  dpos : 0 < d
  dle : d ≤ m
  mq : m ≤ q
  qw : q ≤ w

namespace Strip
variable (S : Strip)

structure Rect (t : ℋ ℝ) (ξ : ℋ (X 4)) : Prop where
  u : S.K.Bd S.w (ξ 0)
  t : S.K.Bd (S.m - S.d) (ξ 1 - t)
  y (i : Fin 2) : S.K.Bd S.q (ξ i.succ.succ)

/-- Regular field with spectrum contained in a rectangle, modulo negligible tails. -/
structure In (t : ℋ ℝ) (f : ℋ (X 4 → ℂ)) : Prop where
  reg : S.K.RegT f
  rect (k : ℋ (Z 4)) : ¬ S.K.Negl (fc f k) → S.Rect t (lat k)

/-- Wave band. -/
abbrev Band := S.In S.τ

/-- Multiplier band. -/
abbrev Mult := S.In 0

end Strip

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
