module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn

/-!
# The last opening band

In subtracting the opening shoulder residual, use a short-chamber
solve up to the screen. Compare ADS `rattach`.

The solve goes down to just below the screen. Thickness is very
small off the polar caps; the cap solve can be longer by using
cheaper tangential rates. The `polar` distinction isn't used in the
patterns, just in proving the bounds; it's halo-stable on the
required travel probes.

* `Band`: inputs (screen and cap parameter).
* `BandTheory`: chamber geometry, for both the solve and a local
  comparison from its inlet.
* `Band.cut`: for the subsequent elliptic surgery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open Radial hiding Loc radius ray
open AxK
open scoped Matrix

section
variable [Request] [Design] [Block]

structure Band where
  height : KV 3 → K
  p : K

namespace Band

def shell (x : Point) : Prop := |srad x - 3| ≤ 0.2

abbrev σ : K := T.sZ
abbrev B : K := mon (s 268)
abbrev fee : ℝ := s 255
abbrev cost : ℝ := s 401

variable (b : Band)

structure OK : Prop where
  pos : 0 < b.p
  low : Low (s 294) b.p
  crown : ∃ r, Harbor.CrownHeight r b.height

def z (x : Point) : K := (srad x - 3 - b.height (sdir x)) / σ

def u (x : Point) : K := (1 - (sdir x 2)^2) / b.p^2

def polar (x : Point) : Prop := capped (b.u x) (0.615^2)

def rho (x : Point) : K := B + K.smoothTransition ((0.605^2 - b.u x)*500) / 2

open scoped Classical in
def rate (x : Point) : ℝ :=
  if b.polar x then (s 295 : ℝ) else T.sVal + s 267

open scoped Classical in
def len (x : Point) : ℝ :=
  if b.polar x then T.sVal else T.sVal + s 268

def frame (x : Point) : Frame := ⟨σ, b.rate x⟩

def layer (t : ℝ) : Set Point :=
  {x | shell x ∧ capped (-(b.z x / B)) (5-t) ∧ capped (b.z x / b.rho x) 5}

def zone (t : ℝ) : Set Pin := {x | x.2 ∈ b.layer t}

/-- Global cold set. -/
def cold (t : ℝ) : Set Pin :=
  {x | ¬ shell x.2 ∨ capped (b.z x.2 / B) (-6) ∨
    capped (-(b.z x.2 / b.rho x.2)) (-1-t)}

def probes (t : ℝ) : Roger :=
  travels (b.zone t) (fun x => (b.frame x.2).pace x)

def stage (t : ℝ) : Stage where
  zone := b.zone t
  cold := b.cold t
  probes := b.probes t

def cone (x y : Point) : Prop :=
  High (b.rate x) (ray y - ray x) ∧ High (b.rate x) (y 0 - x 0) ∧
    (srad x ≤ srad y ∨ High (b.rate x) ((srad y - srad x) / σ))

def above (t : ℝ) (x : Point) : Set Point :=
  b.layer t ∩ {y | b.cone x y}

def strip (t width : ℝ) (x : Point) : Strip where
  zone := b.above t x
  inlet := b.above t x ∩ {y | capped (-(b.z y / b.rho y)) (-4)}
  n := ray
  c := ray
  len := b.len x
  fee := fee
  rate _ := b.rate x
  base := b.rate x
  boxes := (fun y => {z | (b.frame x).pace (0,y) (0,z)}) '' b.above t x
  width := width

def sleeve (t t' width : ℝ) : Sleeve where
  hot := b.zone t
  paths := b.probes t
  strips _ := b.strip t' width '' b.layer t'

def up (t t' : ℝ) (y : K) : K :=
  K.smoothTransition (2*((y - K.real t) / (K.real t' - K.real t)) - 1/2)

def pattern (t t' : ℝ) : Pattern K Pin where
  take x := shutter x.2 *
    up t t' (b.z x.2 / B + 5) *
    (1 - up t t' (b.z x.2 / b.rho x.2 - 1))
  put x := shutter x.2 * K.smoothTransition (2*(b.z x.2 / B + 6) - 1/2)
  conormal x := ray x.2

def cut (x : Point) : K :=
  K.smoothTransition ((srad x - 2.63)*100) *
  K.smoothTransition ((3.35 - srad x)*100) *
  K.smoothTransition (2*(b.z x / B + 2))

def axial (O : KMat 4 4) : Prop := O = 1 ∨ O = revM ∨ ∃ z, O = rotM z

structure Turns (t t' : ℝ) (h : Turn) (x : Pin) : Prop where
  take : (b.pattern t t').take (h.act x) = (b.pattern t t').take x
  put : (b.pattern t t').put (h.act x) = (b.pattern t t').put x
  conormal : (b.pattern t t').conormal (h.act x) = h.O *ᵥ (b.pattern t t').conormal x
  z : b.z (h.act x).2 = b.z x.2
  rho : b.rho (h.act x).2 = b.rho x.2
  cut : b.cut (h.act x).2 = b.cut x.2

structure Cutting : Prop where
  broad : UniformZ cost b.cut
  price : ∀ x, Price 0 (b.cut x)
  support : ∀ x, b.cut x ≠ 0 → 2.63 ≤ srad x ∧ srad x ≤ 3.35 ∧ -2 * B ≤ b.z x
  one : ∀ x, 2.65 ≤ srad x → srad x ≤ 3.34 → -1.5 * B ≤ b.z x → b.cut x = 1
  rev : ∀ x, b.cut (AxK.rev x) = b.cut x
  rot : ∀ z x, b.cut (AxK.rot z x) = b.cut x
  stationary : ∀ x, AxK.StationaryAt b.cut x

structure Valid (t : ℝ) : Prop where
  zone : ∀ x ∈ b.zone t, disc cost x ⊆ b.zone t
  cold : ∀ x ∈ b.cold t, disc cost x ⊆ b.cold t
  test : Test (b.probes t)
  stays : ∀ a ∈ b.probes t, Set.MapsTo a delta (b.zone t)
  outer : ∀ x ∈ b.zone t ∩ b.cold t, capped (-(b.z x.2 / b.rho x.2)) (-1-t)
  split : ∀ x : Pin, shell x.2 → capped (-(b.z x.2 / B)) 4 →
    x ∈ b.zone t ∪ b.cold t
  strip {width : ℝ} : cost ≤ width → ∀ x ∈ b.layer t, ∀ v,
    ForStrip (b.probes t) v (b.strip t width x)
  inlet : ∀ width, ∀ x ∈ b.layer t, ∀ y ∈ (b.strip t width x).inlet,
    ∀ v, (v,y) ∈ b.cold t

theorem center {t : ℝ} {x} (hx : x ∈ b.layer t) (width) :
    x ∈ (b.strip t width x).zone :=
  ⟨hx, by rw [sub_self]; exact High.zero, by rw [sub_self]; exact High.zero, .inl le_rfl⟩

theorem zone_anti : Antitone b.zone :=
  fun _ _ hij _ hx => ⟨hx.1, hx.2.1.mono (sub_le_sub_left hij _), hx.2.2⟩

theorem cold_anti : Antitone b.cold :=
  fun _ _ hij _ hx => hx.imp_right fun h => h.imp_right fun h =>
    h.mono (sub_le_sub_left hij _)

theorem probes_anti : Antitone b.probes :=
  fun _ _ hij _ hx => ⟨hx.1, b.zone_anti hij hx.2.1, hx.2.2⟩

end Band

end

class BandTheory : Prop where
  rho : ∀ [Request] [Design] [Block] (b : Band) x, b.rho x ∈ Set.Icc Band.B 0.6
  rho_off : ∀ [Request] [Design] [Block] (b : Band) x, ¬ b.polar x → b.rho x = Band.B
  cut : ∀ [Request] [Design] [Block] {b : Band}, b.OK → b.Cutting
  valid : ∀ [Request] [Design] [Block] {b : Band}, b.OK → ∀ t ∈ Set.Icc 0 1, b.Valid t
  turns : ∀ [Request] [Design] [Block] {b : Band}, b.OK →
    ∀ t t' {h : Turn}, Band.axial h.O → ∀ x, b.Turns t t' h x
  layout : ∀ [Request] [Design] [Block] {b : Band} {s : Scale} {t t' : ℝ},
    b.OK → 0 ≤ t → t < t' → t' ≤ 1 → Band.cost ≤ s.width → s.fee = Band.fee →
    Layout s (b.stage t) (b.stage t') (b.sleeve t t' s.width) true (b.pattern t t')

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
