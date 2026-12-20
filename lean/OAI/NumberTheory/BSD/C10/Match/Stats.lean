module
public import OAI.NumberTheory.BSD.C10.Match.Numbers
public import OAI.NumberTheory.BSD.C10.Match.Interval
public import OAI.NumberTheory.BSD.C10.Match.Concentration
public import OAI.NumberTheory.BSD.C10.Twins.Profile
public import OAI.NumberTheory.BSD.C10.Loss.WOn

/-!
# Statistics interface at a layout

Numerical properties of an arbitrary layout read on an ambient profile,
uncentered at this stage. Unnormalized convention (includes zero sectors).
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.C10.Layout
open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open scoped Matrix Matrix.Norms.Frobenius

variable {L M : Stage} [L.Tensor] [M.Tensor] [M.Full] {c : Carrier L M}
    {D E : L.Obj} {R P I : Type} [Fintype R] [Fintype P] [DecidableEq P]
    [Fintype I] [DecidableEq I] [Nonempty I]

local notation "ix" => Idx.of I

structure Stats (d : Layout D E R P I) (π : c.Profile) (pair : Span (c.cube (.of Bool) D))
    (tiny : ℝ) (q : QHerm Bool) (a ε : ℝ) : Prop where
  lo : (π.D ix E).reg (d.interval c pair).lo
  hi : (π.D ix E).reg (d.interval c pair).hi
  len_eq : len (d.interval c pair).hi - len (d.interval c pair).lo = d.mass tiny
  d_eq : (π.D ix E).d (d.interval c pair).hi - (π.D ix E).d (d.interval c pair).lo =
    d.form tiny q
  upper (x : QCol I) {t : ℝ} : t + a * ‖x‖^2 ≤ 0 →
    WOn (π.W ix E) x (d.interval c pair).lo (d.interval c pair).hi t 0 = 0
  lower (x : QCol I) {t : ℝ} : 0 ≤ t →
    WOn (π.W ix E) x (d.interval c pair).lo (d.interval c pair).hi t 0 =
      t * d.mass tiny + (d.form tiny q).eval x
  reg_zone (r : R) : (π.D ix E).reg (d.zone c pair r)
  len_zone (r : R) : len (d.zone c pair r) - len (d.interval c pair).lo = d.weight tiny r
  d_zone (r : R) : (π.D ix E).d (d.zone c pair r) - (π.D ix E).d (d.interval c pair).lo =
    d.weight tiny r • (d.ribbon r).mu q
  spectrum_zone (r : R) (x : QCol I) :
    (spectrum (π.W ix E) x (d.interval c pair).lo (d.zone c pair r)).Concentrated
      (d.weight tiny r) (((d.ribbon r).mu q).eval x) (ε * ∑ i, ‖x i ()‖^4)

end OAI.NumberTheory.BSD.C10.Layout
