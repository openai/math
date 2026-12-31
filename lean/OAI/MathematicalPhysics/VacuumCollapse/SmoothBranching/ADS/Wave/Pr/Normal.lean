module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeTideDetail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.ProbeSymbols

/-!
# Flat tidal multiplier in longitude coordinates

Intermediate API for `Symbols`: an angular kernel formula. Used for
the fixed-frequency problem and the marker tests in the reflecting proof
(ADS `iprice`).

* After the energy Fourier transform, on tubes near an equator.
* Singularities resolved: the shift variable in our integral comes
  from a four-dimensional variable in a bounded box.
* Exact reciprocity and sharp static symbol, helicity-flip suppression,
  even for amplified probing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack Screen Matrix
open scoped ComplexConjugate

namespace Normal

variable [Zoom]

/-- Unit box parameters. -/
abbrev Param := Polar × K

/-- Reflection of first three cube coordinates. -/
def rev (u : Param) : Param :=
  (Cart.one - u.1, u.2)

abbrev Shell := Param → Polar → KC
abbrev Vec := Fin 3 → K

/-- Kernel of ℓ³ times the probe operator. -/
structure Kernel where
  /-- Time, longitude, latitude shifts, to be multiplied by ℓ². -/
  jump : Param → Polar
  mat : Fin 2 → Fin 2 → Shell
  /-- Principal kernel: static part plus ℓ times dynamic/pole part. -/
  stiff : Shell
  weak : Shell

/-- Phase pairing opposing the output. -/
def word (f g h : K) (p : Polar) : K :=
  -f*p.1 + g*p.2.1 + h*p.2.2

/-- Fourier symbol of one kernel. -/
def Kernel.symbol (k : Kernel) (m : Shell) (p : Polar) (f g h : K) : KC :=
  ∫ᶻ u, m u p * KC.phase (word f g h (k.jump u)) ∂unitZ

/-- Complex transverse vector. In the orthonormal angular frame E
(longitude direction), M (latitude direction), impact is
`(g/c * E + h*c * M)/f`; divide by this complex number. -/
def ink (q : KS3) (φ z f g h : K) : Fin 3 → KC :=
  let c := K.sqrt (1 - z^2)
  let E := q.rotate *ᵥ arr3 (-K.sin φ) (K.cos φ) 0
  let M := q.rotate *ᵥ arr3 (-z * K.cos φ) (-z * K.sin φ) c
  let d := ((g / c : K) : KC) + KC.I * ((h*c : K) : KC)
  fun j => (f : KC) * (M j - KC.I * E j) / d

def strike [Chime] (D : Spectrum) (v : Vec) (b : Fin 3 → KC) : K :=
  Chime.quad * (∑ i, ∑ j, D.1 i j * (b i * b j).re) +
  Chime.fourth * (∑ i, ∑ j, ∑ k, ∑ l, D.2 i j k l * (b i * b j * b k * b l).re) +
  Chime.pole * (∑ i, v i * (b i).re)

/-- Joint lift and uniform angular regularity. -/
structure Smooth (m : Shell) : Prop where
  lift : Lifts (Function.uncurry m)
  angular (u : Param) (t : K) (x : K × K) :
    Hol (fun y => m u (t, y)) (disc 0 x)

/-- Fourier region and positional region where symbols are needed. -/
structure InZone (a : ℝ) (s : RayRow) (x : Polar) (f g h : K) : Prop where
  time : Price (1 - 100*a) (x.1 - s.τ)
  equator : High 0 x.2.2
  pos : 0 < f
  upper : Price (-10*a) (f, g, h)
  energy : Low (10*a) f
  angular : Low (10*a) g

/-- Dynamic part at q. -/
def weakTest (ℓ : K) (D : Spectrum) (χ : Signal) (t : K) : Spectrum :=
  χ t - ℓ⁻¹ • D

/-- Regime: tube bandwidth p, high energy ~d^(-2), static part amplified,
with degree four only static. -/
structure Setup (a p : ℝ) (s : RayRow) (ℓ : K) (D : Spectrum) (χ : Signal) (v : Vec) : Prop where
  pos : 0 < a
  tiny : a ≤ 1 / 10^100
  width : |p - 1| ≤ a
  impact : Tide.Impact p s
  energy : Low (-2 + 2*a) (s.F 0)
  large : Low (1+a) ℓ
  small : Price (1-a) ℓ
  stiff : Price 0 D
  test : Tide.Test p χ
  weak {t} : Price (1 - 10^4*a) (t - s.τ) →
    Price (-10^5*a) (weakTest ℓ D χ t) ∧ (weakTest ℓ D χ t).2 = 0
  pole : Price 0 v

def loss (a : ℝ) := 10^20 * a

structure Law [Tide] [Chime] (a p : ℝ) (s : RayRow) (ℓ : K)
    (D : Spectrum) (χ : Signal) (v : Vec) (k : Kernel) : Prop where
  jump_lifts : Lifts k.jump
  jump_price : Price (-loss a) k.jump
  reverse u : k.jump (rev u) = -k.jump u

  smooth_mat i j : Smooth (k.mat i j)
  smooth_stiff : Smooth k.stiff
  smooth_weak : Smooth k.weak

  price_stiff : Price (-loss a) k.stiff
  price_weak : Price (-loss a) k.weak
  error i : Price (2 - loss a) (k.mat i i - (k.stiff + ℓ • k.weak))
  flip {i j} : i ≠ j → Price (4 - loss a) (k.mat i j)

  periodic i j u t φ z {n} : IntK n →
    k.mat i j u (t, φ + 2*K.pi*n, z) = k.mat i j u (t, φ, z)
  reciprocity i u x :
    k.mat i i (rev u) (x + ℓ^2 • k.jump u) = conj (k.mat i i u x)

  symbol_stiff {x f g h} : InZone a s x f g h →
    k.symbol k.stiff x f g h =
      ((f * strike D 0 (ink s.r x.2.1 x.2.2 f g h) : K) : KC)
  symbol_weak {x f g h} : InZone a s x f g h →
    k.symbol k.weak x f g h =
      ((f * strike (weakTest ℓ D χ x.1) v (ink s.r x.2.1 x.2.2 f g h) : K) : KC)

  representation {r} (hr : Tube p s r) x i :
    ℓ^3 • radiation s.r (Tide.op χ r + Tide.spin v r) x i =
      ∑ j, ∫ᶻ u, k.mat i j u x * radiation s.r r (x + ℓ^2 • k.jump u) j ∂unitZ

end Normal

open Normal in
class Normal [Tide] [Chime] : Prop where
  quad [Zoom] : ExactPrice 0 Chime.quad
  fourth [Zoom] : ExactPrice 0 Chime.fourth
  pole [Zoom] : ExactPrice 0 Chime.pole
  kernel [Zoom] {a p s ℓ D χ v} : Setup a p s ℓ D χ v → ∃ k, Law a p s ℓ D χ v k

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
