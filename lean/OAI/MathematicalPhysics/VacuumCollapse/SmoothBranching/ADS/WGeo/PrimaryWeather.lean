module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Primary.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace

/-!
# Primary solve: flat optics input

Part of reflecting proof; see ADS §H. This interface gives:

* Width and closure properties of the radial delay and velocity
  (`air` and `afWind`).
* Finer information in the axially symmetric carrier sector,
  where we work with L² size. This includes a Lipschitz estimate
  and cancellation between states of equal energies.
* Still finer information in pose solutions: equatorial level and
  slope.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Mem
open scoped Matrix

variable [Request] [Design] [Book] [Block] [Loom]

namespace Primary

/-- Primary test space. -/
structure Test (p : Pose) (w : ℝ) (x : Sheaf) : Prop where
  valid : p.Valid
  width : w ∈ Prime.widths
  fits : Sheaf.Fits p.can false w x

/-- Carrier sector with norm at the natural scale. -/
structure Nice (p : Pose) (w : ℝ) (x : Sheaf) : Prop extends Test p w x where
  axial : Sheaf.Axial Pose.wind x
  carrier : Pose.CarrierOnly x
  norm (v) : Price (1-a₀) (Pack.knorm2 (x v))

end Primary

open Primary

class WeatherTheory [Through] [Preset] : Prop where
  /- Width and closure. -/
  air_even {p w x} (hx : Test p w x) : EvenZ w (air x)
  wind_reg {p w x} (hx : Test p w x) : RegularZ w (afWind x) Set.univ
  wind_odd {p w x} (hx : Test p w x) (n) : afWind x (-n) = -afWind x n
  air_axial {p w x} (hx : Test p w x) (ha : Sheaf.Axial Pose.wind x) :
    KS2.Axial (air x)
  wind_spin {p w x} (hx : Test p w x) (ha : Sheaf.Axial Pose.wind x) (a n) :
    afWind x (KS2.rotate (KS3.az a) n) = KS3.rotate (KS3.az a) *ᵥ afWind x n
  cost {p w x q} (hx : Test p w x) (hq : Price q x) :
    Price (2*q - c 29) (air x) ∧ Price (2*q - c 29) (afWind x)
  phase {p w x} (hx : Test p w x) (α) :
    air (x.act 1 α) = air x ∧ afWind (x.act 1 α) = afWind x
  arc {p w} {x : K → Sheaf} {q} (hx : ∀ t ∈ delta, Test p w (x t))
      (hq : ∀ t ∈ delta, Price q (x t)) (ha : Arc x) :
    Arc (fun t => air (x t)) ∧ Arc (fun t => afWind (x t))
  joint {P R : Type} [Reps P R] {U : Set P} {p : P → Pose} {w x q}
      (hx : ∀ t ∈ U, Test (p t) w (x t)) (hq : ∀ t ∈ U, Price q (x t))
      (lp : LiftsOn p U) (lx : Sheaf.Joint x U) :
    LiftsOn (fun t : P × KS2 => air (x t.1) t.2) {t | t.1 ∈ U} ∧
    LiftsOn (fun t : P × KS2 => afWind (x t.1) t.2) {t | t.1 ∈ U}
  /- Carrier sector. -/
  fine {p x} (hx : Primary.Nice p (1-a₀) x) :
    Price 0 (air x) ∧ Price 0 (KS2.grad (air x)) ∧
    Price 0 (compensator x) ∧ Price 0 (KS2.grad (compensator x)) ∧
    Price 0 (afWind x) ∧ Price 0 (KS2.grad (fun n => afWind x n ⬝ᵥ n.val))
  cancel {p w x y} (hx : Primary.Nice p w x) (hy : Primary.Nice p w y)
      (hm : ∀ v, waveMass (x v) = waveMass (y v)) :
    Price 0.7 (compensator x - compensator y)
  move {p : K → Pose} {x : K → Sheaf}
      (hx : ∀ t ∈ delta, Primary.Nice (p t) (1-a₀) (x t))
      (hp : Arc p) (hs : ∀ t ∈ delta, High 0.001 (p t - p 0))
      (ha : ∀ e h, Arc (fun t => part (p t) e h (x t))) :
    Arc (fun t => air (x t)) ∧ Arc (fun t => compensator (x t)) ∧
    Arc (fun t => afWind (x t))
  /- At pose solutions. -/
  solution {p : Pose} {S} (hp : p.Valid) (hs : RawSky S) :
    let x := (Preset.cell p S).X
    let n := KS2.longitude 0 0
    Price 0.8 (air x n - level p) ∧
    Shadows (Through.val 0 (budρ 0 x) n) (book.factor * book.total / 2) ∧
    Shadows ((plume * slopeAt x - belt p) / Pose.haze^2) 0 ∧
    ∀ m, Limited (compensator x m)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
