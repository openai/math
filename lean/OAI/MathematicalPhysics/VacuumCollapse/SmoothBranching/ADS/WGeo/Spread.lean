module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoGeneric

/-!
# Nondegeneracy at primary poses

Genericity and small-denominator contract. See ADS qecho and hmem,
in particular the finite third-plane exclusion test. Our algebraic
independence in the price residue field handles also short hyperinteger
labels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Pose
open Wave.Mem (plume slip)

variable [Request] [Design] [Book] [Block]

/-- Squared plane separation. -/
def Pose.apart (p : Pose) (i j : Side) : K :=
  (p.T i.1 - p.T j.1)^2 + (beta i - beta j)^2

variable [Loom]

class PoseTheory : Prop where
  clr_val (e : Side) :
    (clr e).val = 2 * e.1.val + if e.2 then 2 else 1
  clr_injective : Function.Injective clr
  clr_ne_zero (e : Side) : clr e ≠ 0
  first : clr (major 0) = 1
  color_clr (g e) : color g (clr e) = g e
  color_off (g i) : i ∉ Set.range clr → color g i = 0
  sum_color (g) : ∑ i, color g i = ∑ e, g e
  loom_short (n : ℕ) : Loom.L ^ n < slip⁻¹
  mass_pos (i) : 0 < mass i
  mass_price (i) : ExactPrice 0 (mass i)
  logPlume_eq : logPlume = K.real (1-a₀) * K.logSize
  haze_pos : 0 < haze
  haze_price : ExactPrice 0 haze
  haze_pow : haze ^ 1024 = slip
  haze_small (x : ℝ) : 0 < x → haze < K.real x
  easy (p : Pose)
    (ht : ∀ i, |p.T i - K.real (book.T i)| ≤ haze)
    (hb : ∀ i, |p.b i - targetB i| ≤ haze) :
    p.Valid
  energy_pos {p : Pose} (hp : p.Valid) (e) : 0 < p.energy e
  energy_price {p : Pose} (hp : p.Valid) (e) : ExactPrice 0 (p.energy e)
  energy_total (p : Pose) (i) : p.energy (major i) + p.energy (minor i) = mass i
  ears_total (p : Pose) : ∑ i, p.ears i = K.real p₀
  beta_price (e) : ExactPrice 0 (beta e)
  beta_apart {e e'} : e ≠ e' → ExactPrice 0 (beta e - beta e')
  T_apart {p : Pose} (hp : p.Valid) {i j} : i ≠ j → ExactPrice 0 (p.T i - p.T j)
  f_err (e) : Price (2*(1-a₀)) (f e - aim e)
  f_eq (e) : beta e * (f e / plume^2) = omega e
  f_pos (e) : 0 < f e
  f_price (e) : ExactPrice 0 (f e)
  f_apart {e e'} : e ≠ e' → ExactPrice 0 (f e - f e')
  omega_apart {e e'} : e ≠ e' → ExactPrice (-2*(1-a₀)) (omega e - omega e')
  omega_injective : Function.Injective omega
  omega_int (e) : IntK (omega e)
  omega_even (e) : IntK (omega e / 2)
  wind_even (i) : IntK (wind i / 2)
  active (p : Pose) (i) : p.can.flag i ≠ 0 ↔ i ∈ Set.range clr
  pin (p : Pose) (i) : p.can.flag i ≠ 0 ∧ |p.can.flag i| = (i.val : K) ↔
    ∃ j, i = clr (major j)
  flag (p : Pose) (e) :
    |p.can.flag (clr e)| = ((clr (major e.1)).val : K)
  impact (p : Pose) (e) : p.can.impact (clr e) = beta e
  valid {p : Pose} (hp : p.Valid) : p.can.Valid true (1-a₀)
  apart {p : Pose} (hp : p.Valid) {i j} : i ≠ j → ExactPrice 0 (p.apart i j)
  exclude {p : Pose} (hp : p.Valid) {i j k} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ExactPrice 0 (p.apart i j - f k * (p.apart k j / f i + p.apart k i / f j))
  sep (p : Pose) {w v : Word} (hw : p.can.Shot w) (hv : p.can.Shot v ∨ v = 0)
      (hne : w ≠ v) :
    slip^3 ≤ |(p.can.F w 0 - p.can.F v 0) * plume^2|

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
