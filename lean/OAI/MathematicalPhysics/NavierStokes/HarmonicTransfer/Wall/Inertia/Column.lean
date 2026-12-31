module

public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.LinearCombination


namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section
namespace HarmonicTransfer.Wall.Inertia

/-- The rules used in the exterior quotient calculation.
Here `Deep k` means bounded by the k-th power of a small parameter;
this finite filtration suffices for all absorptions.
Operators: angular mean, time and angle derivatives, absolute frequency. -/
class Algebraic (R : Type*) [CommRing R] where
  Deep : ℕ → R → Prop
  half : R
  Mean : R →+* R
  Dt : R →+ R
  Da : R →+ R
  Freq : R →+ R

  half_spec : 2 * half = 1
  dt_mul (x y) : Dt (x * y) = Dt x * y + x * Dt y
  dt_da (x) : Dt (Da x) = Da (Dt x)
  mean_dt (x) : Mean (Dt x) = Dt (Mean x)
  freq_dt (x) : Freq (Dt x) = Dt (Freq x)
  freq_mean (x) : Freq (Mean x) = 0
  mean_idem (x) : Mean (Mean x) = Mean x
  mean_da (x) : Mean (Da x) = 0
  da_sq (x) : Da (Da x) = -Freq (Freq x)
  da_mul_ang (x) {y} (hy : Mean y = 0) : Da (x * y) = x * Da y
  freq_mul_ang (x) {y} (hy : Mean y = 0) : Freq (x * y) = x * Freq y
  ang_mul_ang {x y} : Mean x = 0 → Mean y = 0 → x * y = 0
  unique {x} : Mean x = 0 → Freq x = 0 → x = 0

  deep_trivial (x) : Deep 0 x
  deep_eq_zero {x} : (∀ k, Deep k x) → x = 0
  deep_add {x y k} : Deep k x → Deep k y → Deep k (x + y)
  deep_mul {x y k l} : Deep k x → Deep l y → Deep (k + l) (x * y)
  deep_mean {x k} : Deep k x → Deep k (Mean x)
  deep_freq {x k} : Deep k x → Deep k (Freq x)

export Algebraic (Deep half Mean Dt Da Freq)
open Algebraic

variable {R S : Type*} [CommRing R] [CommRing S] [Algebraic R] [Algebraic S]

section
variable {x y : R} {k : ℕ}

lemma deep_right (h : Deep k x) (y) : Deep k (x * y) := deep_mul h (deep_trivial _)
lemma deep_left (h : Deep k x) (y) : Deep k (y * x) := mul_comm x y ▸ deep_right h y

lemma deep_neg (h : Deep k x) : Deep k (-x) := by
  simpa only [neg_one_mul] using deep_left h (-1)

lemma absorb (h : ∀ n, Deep n x → Deep (n + 1) x) : x = 0 :=
  deep_eq_zero (Nat.rec (deep_trivial _) h)

lemma absorb_mul (h : Deep 1 (x - 1)) (h' : x * y = 0) : y = 0 := by
  apply absorb
  intro m hy
  rw [show y = -(y * (x - 1)) by linear_combination h']
  exact deep_neg (deep_mul hy h)

lemma cancel_two (h : 2 * x = 2 * y) : x = y := by
  linear_combination half * h - (x - y) * (half_spec (R := R))

lemma mean_half : Mean (half : R) = half := by
  have h := congrArg Mean (half_spec (R := R))
  rw [map_mul, map_one, map_ofNat] at h
  exact cancel_two (h.trans half_spec.symm)

lemma dt_one : Dt (1 : R) = 0 := by
  have h := dt_mul (1 : R) 1
  rw [one_mul] at h
  linear_combination -h

lemma dt_two_mul (x : R) : Dt (2 * x) = 2 * Dt x := by rw [two_mul, map_add, ← two_mul]

lemma dt_half : Dt (half : R) = 0 := by
  apply cancel_two
  rw [← dt_two_mul, half_spec, dt_one, mul_zero]

end

/-- Required laws of the vertical linear maps. -/
structure Commutes (f : R →+ S) : Prop where
  mean (x) : Mean (f x) = f (Mean x)
  dt (x) : Dt (f x) = f (Dt x)
  freq (x) : Freq (f x) = f (Freq x)
  deep {k x} : Deep k x → Deep k (f x)

/-- Vertical operators: lift, total and prefix. -/
structure Vertical (R S : Type*) [CommRing R] [CommRing S] [Algebraic R] [Algebraic S] where
  up : R →+ S
  all : S →+ R
  pre : S →+ S
  up_law : Commutes up
  all_law : Commutes all
  pre_law : Commutes pre
  all_mul_up (x y) : all (x * up y) = all x * y

/-- Variables and conservation laws in one compact layer.
`n₀` background mass, `n` total mass, `j` **change** in axial flux,
`v` angular flux. `r` radial pressure increment per unit label. -/
structure Layer (S : Type*) [CommRing S] [Algebraic S] where
  n₀ : S
  n : S
  j : S
  v : S
  y : S
  z : S
  p : S
  r : S

  area : Deep 1 (2 * y - 1)
  density : Deep 1 n
  density₀ : Deep 1 n₀
  /-- Angular flux vanishes in the dry world locally; annihilates angular fields. -/
  vel {a} (ha : Mean a = 0) : v * a = 0
  area_dt : Dt y = Dt z
  mean₀ : Mean n₀ = n₀
  dt₀ : Dt n₀ = 0
  mass : Dt n + Da v = 0
  axial : ∃ d, Dt j + Da d + n * Mean p = 0
  angle : Dt (2 * y * v) + n * Da p - r * Da z = 0
  /-- Here f, g are moments of material displacement velocity
  and its product with angular velocity, respectively. -/
  radial :
    let f := n * Dt z + v * Da z
    let g := v * Dt z;
    -(2 * y) ^ 2 * r = 2 * y * (Dt f + Da g) - (f * Dt z + g * Da z)

namespace Layer

variable (l : Layer S)

def b : S := l.n - l.n₀

lemma dt_b : Dt l.b = -Da l.v := by
  rw [b, map_sub, l.dt₀, sub_zero]
  linear_combination l.mass

lemma mean_dt_b : Mean (Dt l.b) = 0 := by
  rw [l.dt_b, map_neg, mean_da, neg_zero]

lemma axial_mean : Mean (Dt l.j) + Mean l.n * Mean l.p = 0 := by
  obtain ⟨_, h⟩ := l.axial
  have g := congrArg Mean h
  rw [map_add, map_add, map_mul, map_zero, mean_da, mean_idem, add_zero] at g
  exact g

section
variable (hz : Mean (Dt l.z) = 0)
include hz

lemma reduced_radial : 2 * l.y * l.r + l.n * Dt (Dt l.z) = 0 := by
  have h := l.radial
  dsimp only at h
  rw [l.vel (mean_da _), add_zero, l.vel hz, map_zero, add_zero, zero_mul, add_zero] at h
  have hn : Mean (Dt l.n) = 0 := by
    have g := l.mean_dt_b
    rwa [b, map_sub, l.dt₀, sub_zero] at g
  rw [dt_mul, ang_mul_ang hn hz, zero_add, mul_assoc l.n (Dt l.z), ang_mul_ang hz hz,
    mul_zero, sub_zero] at h
  apply absorb_mul l.area
  linear_combination -h

lemma mean_acc : Mean (Dt (Dt l.z)) = 0 := by rw [mean_dt, hz, map_zero]

omit hz in
lemma mean_zero {g h : S} (e : 2 * l.y * g + l.n * h = 0) (hh : Mean h = 0) : Mean g = 0 := by
  have hs := deep_mean l.area
  rw [map_sub, map_one] at hs
  apply absorb_mul hs
  have e' := congrArg Mean e
  rw [map_add, map_mul _ (2 * l.y), map_mul _ l.n, map_zero, hh, mul_zero, add_zero] at e'
  exact e'

lemma mean_r : Mean l.r = 0 := l.mean_zero (l.reduced_radial hz) (l.mean_acc hz)

lemma density_acceleration :
    2 * l.y * Dt (Dt l.b) = -l.n * Freq (Freq l.p) := by
  have h := l.angle
  rw [dt_mul, dt_two_mul, l.area_dt, mul_assoc 2 _ l.v, mul_comm (Dt l.z), l.vel hz,
    mul_zero, zero_add, ang_mul_ang (l.mean_r hz) (mean_da _), sub_zero] at h
  have hv := l.mean_zero h (mean_da _)
  have g := congrArg Da h
  rw [map_add, da_mul_ang _ hv, da_mul_ang _ (mean_da _), da_sq, map_zero] at g
  rw [l.dt_b, map_neg, dt_da]
  linear_combination -g

end

/-- Homogeneous transport combination for angular modes. -/
def discrepancy : S := Freq l.p + Dt (Dt l.z)

/-- Vertical derivative of the discrepancy (once we've reduced r). -/
def source : S := Freq l.r + Dt (Dt l.b)

lemma transport (hz : Mean (Dt l.z) = 0) :
    2 * l.y * l.source + l.n * Freq l.discrepancy = 0 := by
  have g := congrArg Freq (l.reduced_radial hz)
  rw [map_add, freq_mul_ang _ (l.mean_r hz), freq_mul_ang _ (l.mean_acc hz), map_zero] at g
  rw [source, discrepancy, map_add]
  linear_combination g + l.density_acceleration hz

/-- Homogeneous propagation: transport the discrepancy upwards by taking
`f = source`, or pressure downwards by taking `f = r`. -/
lemma contract {f g} (h : 2 * l.y * f + l.n * g = 0)
    (hg : ∀ {k}, Deep k f → Deep k g) : f = 0 := by
  apply absorb
  intro k hf
  rw [show f = -(f * (2 * l.y - 1) + g * l.n) by linear_combination h]
  exact deep_neg (deep_add (deep_mul hf l.area) (deep_mul (hg hf) l.density))

/-- Pressure increment in reduced variables. -/
def g : S := l.r - Mean l.r

/-- Aligned at layer bottom (here `y` is a displacement). -/
structure From (V : Vertical R S) (y p : R) : Prop where
  area : l.z = V.up y + V.pre l.b
  pressure : l.p = V.up p + V.pre l.g
  static : Mean (Dt y) = 0
  agree : Freq p + Dt (Dt y) = 0

namespace From

variable {l} {V : Vertical R S} {y p : R} (h : l.From V y p)
include h

lemma st : Mean (Dt l.z) = 0 := by
  rw [h.area, map_add, map_add, V.up_law.dt, V.pre_law.dt, V.up_law.mean, V.pre_law.mean, h.static,
    l.mean_dt_b, map_zero, map_zero, add_zero]

lemma reduced : l.g = l.r := by rw [g, l.mean_r h.st, sub_zero]

lemma discrepancy_eq : l.discrepancy = V.pre l.source := by
  rw [discrepancy, h.area, h.pressure, h.reduced, map_add, map_add, map_add, V.up_law.freq,
    V.pre_law.freq, V.up_law.dt, V.up_law.dt, V.pre_law.dt, V.pre_law.dt, add_add_add_comm,
    ← map_add, ← map_add, h.agree, map_zero, zero_add]
  rfl

lemma source_zero : l.source = 0 :=
  l.contract (l.transport h.st) fun hs => deep_freq (h.discrepancy_eq.symm ▸ V.pre_law.deep hs)

lemma discrepancy_zero : l.discrepancy = 0 := by rw [h.discrepancy_eq, h.source_zero, map_zero]

lemma top_agree : Freq (p + V.all l.g) + Dt (Dt (y + V.all l.b)) = 0 := by
  rw [map_add, map_add, map_add, h.reduced, V.all_law.freq, V.all_law.dt, V.all_law.dt,
    add_add_add_comm, h.agree, ← map_add, ← source, h.source_zero, map_zero, zero_add]

lemma top_static : Mean (Dt (y + V.all l.b)) = 0 := by
  rw [map_add, map_add, h.static, V.all_law.dt, V.all_law.mean, l.mean_dt_b, map_zero, add_zero]

lemma mean_top_p : Mean (p + V.all l.g) = Mean p := by
  rw [map_add, V.all_law.mean, h.reduced, l.mean_r h.st, map_zero, add_zero]

lemma mean_current :
    Dt (Mean (V.all l.j)) = -(Mean (V.all l.b) + V.all l.n₀) * Mean p := by
  have e := congrArg V.all l.axial_mean
  rw [map_add, h.pressure, map_add, V.up_law.mean, V.pre_law.mean, h.reduced, l.mean_r h.st,
    map_zero, add_zero, V.all_mul_up, map_zero] at e
  rw [← mean_dt, V.all_law.dt, V.all_law.mean, V.all_law.mean, b, map_sub, l.mean₀, map_sub]
  linear_combination e

/-- Run backwards if pressure vanishes above the layer. -/
lemma zero_of_top (ht : p + V.all l.g = 0) : l.p = 0 ∧ p = 0 := by
  have hp : p = -V.all l.r := by
    rw [h.reduced] at ht
    linear_combination ht
  have hr : l.r = 0 := by
    apply l.contract (l.reduced_radial h.st)
    intro k hr
    have hd := h.discrepancy_zero
    unfold discrepancy at hd
    rw [show Dt (Dt l.z) = -Freq l.p by linear_combination hd, h.pressure, h.reduced, hp]
    exact deep_neg (deep_freq
      (deep_add (V.up_law.deep (deep_neg (V.all_law.deep hr))) (V.pre_law.deep hr)))
  rw [h.pressure, h.reduced, hp, hr, map_zero, map_zero, neg_zero, map_zero, zero_add]
  exact ⟨rfl, rfl⟩

end From
end Layer

def Ang (x : R) := x - Mean x

lemma mean_ang (x : R) : Mean (Ang x) = 0 := by rw [Ang, map_sub, mean_idem, sub_self]

lemma dt_ang (x : R) : Dt (Ang x) = Ang (Dt x) := by rw [Ang, map_sub, ← mean_dt]; rfl

/-- Compact layers, wall potential and vacuum pressures. -/
structure Column (R S : Type*) [CommRing R] [CommRing S] [Algebraic R] [Algebraic S] where
  V : Vertical R S
  core : Layer S
  spin : Layer S
  X : R
  bore : R
  roof : R
  u : R

namespace Column

variable (c : Column R S)

def area : R := half + (c.V.all c.core.n₀ + c.V.all c.spin.n₀)
def mass : R := c.V.all c.core.b + c.V.all c.spin.b
def current : R := c.V.all c.core.j + c.V.all c.spin.j
def top : R := c.bore + c.V.all c.core.g + c.V.all c.spin.g
def gap : R := c.top - c.roof
/-- Displacement at the bottom of core. -/
def y : R := Ang c.X - c.mass
/-- Flux primitive there. -/
def flux : R := Dt c.X + Mean (c.current - c.u * c.mass) - Ang (Dt c.mass)

/-- Vertical integration and vacuum laws, at column level. -/
structure Aligned : Prop where
  steady : Dt c.u = 0
  area₁ : c.core.z = c.V.up c.y + c.V.pre c.core.b
  area₂ : c.spin.z = c.V.up (c.y + c.V.all c.core.b) + c.V.pre c.spin.b
  press₁ : c.core.p = c.V.up c.bore + c.V.pre c.core.g
  press₂ : c.spin.p = c.V.up (c.bore + c.V.all c.core.g) + c.V.pre c.spin.g
  inner_mean : Mean (half + c.y) * Mean c.bore = Dt (Mean c.flux)
  inner_ang : Freq c.bore = -Dt (Ang c.flux)
  outer_mean : Mean c.roof = 0
  outer_ang : Freq c.roof = Ang (Dt (Dt c.X))

lemma mass_static : Mean (Dt c.mass) = 0 := by
  rw [mass, map_add, map_add, c.V.all_law.dt, c.V.all_law.dt, c.V.all_law.mean, c.V.all_law.mean,
    c.core.mean_dt_b, c.spin.mean_dt_b, map_zero, zero_add]

lemma static : Mean (Dt c.y) = 0 := by
  rw [y, map_sub, map_sub, dt_ang, mean_ang, c.mass_static, sub_zero]

lemma ang_flux : Ang c.flux = Dt c.y := by
  rw [y, map_sub, Ang, flux, map_sub _ (_ + _), map_add, mean_idem, mean_ang, dt_ang, Ang,
    c.mass_static, Ang]
  linear_combination

namespace Aligned

variable {c} (h : c.Aligned)
include h

lemma core : c.core.From c.V c.y c.bore where
  area := h.area₁
  pressure := h.press₁
  static := c.static
  agree := by rw [h.inner_ang, c.ang_flux, neg_add_cancel]

lemma spin : c.spin.From c.V (c.y + c.V.all c.core.b) (c.bore + c.V.all c.core.g) where
  area := h.area₂
  pressure := h.press₂
  static := h.core.top_static
  agree := h.core.top_agree

lemma angular : Freq c.top = -Ang (Dt (Dt c.X)) := by
  have t := h.spin.top_agree
  rw [add_assoc c.y, ← mass, y, sub_add_cancel, dt_ang, dt_ang] at t
  unfold top
  linear_combination t

lemma mean_top : Mean c.top = Mean c.bore := by
  rw [top, h.spin.mean_top_p, h.core.mean_top_p]

lemma mean_flux :
    Dt (Mean c.flux) = Mean (Dt (Dt c.X)) + Dt (Mean c.current) := by
  rw [flux, map_sub, map_add, mean_idem, mean_ang, sub_zero, map_add, ← mean_dt,
    map_sub, map_sub, ← mean_dt (c.u * c.mass), dt_mul, h.steady, zero_mul, zero_add,
    map_mul, c.mass_static, mul_zero, sub_zero]

lemma inertia_mean : c.area * Mean c.bore = Mean (Dt (Dt c.X)) := by
  have e := h.inner_mean
  rw [map_add, mean_half, y, map_sub, mean_ang, h.mean_flux, current, map_add, map_add,
    h.core.mean_current, h.spin.mean_current, h.core.mean_top_p, mass, map_add] at e
  rw [area]
  linear_combination e

/-- Exterior inertia identity. -/
lemma inertia : c.area * Mean c.gap - half * Freq c.gap = Dt (Dt c.X) := by
  rw [gap, map_sub, map_sub, h.mean_top, h.outer_mean, sub_zero, h.inertia_mean,
    h.angular, h.outer_ang, Ang]
  linear_combination (Dt (Dt c.X) - Mean (Dt (Dt c.X))) * (half_spec (R := R))

lemma zero (hz : Dt (Dt c.X) = 0) : c.bore = 0 ∧ c.roof = 0 ∧ c.core.p = 0 ∧ c.spin.p = 0 := by
  have ha : Deep 1 (2 * c.area - 1) := by
    rw [area, mul_add, half_spec, add_sub_cancel_left]
    exact deep_left
      (deep_add (c.V.all_law.deep c.core.density₀) (c.V.all_law.deep c.spin.density₀)) _
  have ht : Mean c.top = 0 := by
    rw [h.mean_top]
    apply absorb_mul ha
    rw [mul_assoc, h.inertia_mean, hz, map_zero, mul_zero]
  have az : Ang (Dt (Dt c.X)) = 0 := by rw [hz, Ang, map_zero, sub_zero]
  have ht' : c.top = 0 := unique ht (by rw [h.angular, az, neg_zero])
  obtain ⟨hs, hg⟩ := h.spin.zero_of_top ht'
  obtain ⟨hc, hb⟩ := h.core.zero_of_top hg
  exact ⟨hb, unique h.outer_mean (h.outer_ang.trans az), hc, hs⟩

end Aligned
end Column

end HarmonicTransfer.Wall.Inertia

end

end OAI.MathematicalPhysics.NavierStokes
