module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Radial.Pavilion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Shoulder zones

In a sweep one more group of waves is going to be allowed to start
leaking out. Use the depth of that shoulder to set widths through
the sweep. Roughly: the new waves begin very close to the face
(positive score, of order one). We correct over a short strip
covering the new part. In some places this strip can be *much*
longer than the width of the leading shoulder. See ADS `rattach`.

The orientation and masks:

* Zone: where we want the equation; can retreat in an auxiliary
  parameter `a`.
* Pouch: part of it where we will need probes. Pocket: zone and pouch.
* Score increases as we go into the side where we have to solve.
  Cold: in the zone but before a certain score threshold `t`.
* Take the impulse where the score is getting high; have a zone
  cutoff also, but inactive in the next zone.

`Face` is a moving-zone specification, `Face.OK` its geometric
conditions. `FaceTheory` turns these into the chamber conditions for
`Radial`. A key is to keep track of how motion can be lifted from
the hot zone to an inlet chord when the normal width is varying.

We also specify a simpler `Skein`: a strip where no special care is
needed with the motion.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

open Radial hiding Loc radius ray

/-- A moment in a sweep. Both parameters will decrease. -/
structure Tick where
  a : ℝ
  t : ℝ

def levels : Set ℝ := Set.Icc (-9) 10
def thresholds : Set ℝ := Set.Icc 0.15 0.8

structure Step (i j : Tick) : Prop where
  old : i.a ∈ levels
  new : j.a ∈ levels
  level : j.a < i.a
  lo : 0.2 ≤ j.t
  retreat : j.t < i.t
  hi : i.t ≤ 0.8

/-- Score and conormal, for rendering the masks and solver. -/
structure Stencil (A : Type) where
  score : Loc A → A
  normal : Loc A → Loc A

def shutterR (x : Loc ℝ) : ℝ :=
  let y := fun i : Fin 3 => x i.succ
  let r := (y ⬝ᵥ y).sqrt
  Real.smoothTransition (20 * (r - 2.64)) * Real.smoothTransition (20 * (3.36 - r))

def Stencil.pattern (s : Stencil ℝ) (i j : Tick) (muffle : Loc ℝ → ℝ) :
    Pattern ℝ (Loc ℝ) where
  take x := muffle x *
    Real.smoothTransition (2 * ((s.score x - j.t) / (i.t - j.t)) - 1/2)
  put := shutterR
  conormal := s.normal

section
variable [Zoom]

def shutter (x : Loc K) : K :=
  K.smoothTransition (20 * (radius x - 2.64)) *
    K.smoothTransition (20 * (3.36 - radius x))

def ramp (i j : Tick) (z : K) : K :=
  K.smoothTransition (2 * ((z - K.real j.t) / (K.real i.t - K.real j.t)) - 1/2)

/-- Halo less than or equal to a real. -/
def capped (x : K) (t : ℝ) : Prop :=
  ∀ s : ℝ, t < s → x ≤ K.real s

/-- A face to sweep. -/
structure Face where
  frame : Frame
  /-- Price of `frame.σ`. -/
  sp : ℝ
  width : ℝ
  len : ℝ
  upper : Bool
  zone : ℝ → Set Pin
  pouch : Set Pin
  /-- Patch with depth coordinate. -/
  exposure : Set Pin
  depth : Pin → K
  retreat : Pin → K
  score : Pin → K
  normal : Pin → Loc K
  /-- Optional second motion, e.g. at the equator. -/
  breeze : Breeze
  /-- Where to allow that motion. -/
  roost : Set Pin

namespace Face
variable (F : Face)

def pocket (a : ℝ) : Set Pin := F.zone a ∩ F.pouch

def cold (a t : ℝ) : Set Pin :=
  F.zone a ∩ {x | capped (F.score x) t}

/-- Outside the first cold part; strictly defined by a halo condition. -/
def hot (a : ℝ) : Set Pin :=
  F.zone a ∩ {x | ¬ capped (F.score x) 0.10}

def relative (x y : Pin) : Prop :=
  High 0 ((F.depth y - F.depth x) / (|F.depth x| + F.retreat x))

def near (x y : Pin) : Prop :=
  F.frame.pace x y ∧ (x ∈ F.exposure → F.relative x y)

def palm (x y : Pin) : Prop :=
  F.breeze.wind F.frame x y ∧ (x ∈ F.exposure → F.relative x y)

def baseProbes (a : ℝ) : Roger :=
  travels (F.pocket a) F.near

def probes (a : ℝ) : Roger :=
  F.baseProbes a ∪ travels (F.pocket a ∩ F.roost) F.palm

def strip (a fee : ℝ) (v : K) : Strip where
  zone := {x | (v,x) ∈ F.hot a}
  inlet := {x | (v,x) ∈ F.hot a ∩ F.cold a 0.15}
  n := ray
  c x := F.normal (v,x)
  len := F.len
  fee := fee
  rate _ := F.frame.T
  base := F.frame.T
  boxes := (fun x : Point => {y | F.near (v,x) (v,y)}) '' {x | (v,x) ∈ F.hot a}
  width := F.width

def pattern (i j : Tick) (muffle : Pin → K) : Pattern K Pin where
  take x := muffle x * ramp i j (F.score x)
  put x := shutter x.2
  conormal := F.normal

def stage (i : Tick) (target : Set Pin) : Stage where
  zone := F.zone i.a ∩ target
  cold := F.cold i.a i.t
  probes := F.probes i.a

def sleeve (i j : Tick) (fee : ℝ) : Sleeve where
  hot := F.hot i.a
  paths := F.probes i.a ∩ {c | c 0 ∈ F.hot i.a}
  strips v := {F.strip j.a fee v}

/-- Render at a spectator value. -/
structure Link (v : K) (s : Hy (Stencil ℝ)) : Prop where
  score : ModelsOn (slice F.score v) s.score Set.univ
  normal : ModelsOn (slice F.normal v) s.normal {x | (v,x) ∈ F.hot 10}

def d (x : Pin) (v : Point) : K :=
  difZ (slice F.depth x.1) x.2 v

/-- Depth regularity through a motion chart. We require this through
the broader motion, *not* assuming the relative-depth restriction or
eligibility in the zone. -/
structure Patch (x : Pin) (S : Set Pin) (T : ℝ) : Prop where
  depth : Hol F.depth S
  retreat : Hol F.retreat S
  high : ∀ y ∈ S, High T (F.depth y - F.depth x)
  slow : ∀ y ∈ S, High 0 ((F.retreat y - F.retreat x) / F.retreat x)

structure Depth (x : Pin) : Prop where
  retreat_pos : 0 < F.retreat x
  score : F.score x = F.depth x / F.retreat x
  transv : Low 0 (F.frame.σ * F.d x (ray x.2))
  sign : side F.upper * F.d x (ray x.2) < 0
  pace : F.Patch x {y | F.frame.pace x y} F.frame.T
  wind : x ∈ F.roost →
    F.Patch x {y | F.breeze.wind F.frame x y} (max F.frame.T F.breeze.J)

/-- Chord to an inlet, at the fixed level. -/
def chord (a : ℝ) (x : Pin) : Prop :=
  ∃ r : K, Price F.len r ∧ 0 ≤ side F.upper * r ∧
    shifted x r ∈ F.cold a 0.15 ∧
    ∀ t ∈ Set.Icc (0 : K) 1, shifted x (t*r) ∈ F.hot a ∧
      (x ∈ F.roost → shifted x (t*r) ∈ F.roost)

structure OK : Prop where
  sigma : 0 < F.frame.σ
  sp : 0 ≤ F.sp
  sigma_price : ExactPrice F.sp F.frame.σ
  pace : F.sp ≤ F.frame.T
  length : F.frame.T < F.len
  width : F.frame.T + F.sp ≤ F.width
  μ : Price 0 F.breeze.μ
  J : 0 ≤ F.breeze.J
  J_width : F.breeze.J + F.sp ≤ F.width

  mono : MonotoneOn F.zone levels
  stable : ∀ a ∈ levels, ∀ x ∈ F.zone a, disc F.width x ⊆ F.zone a
  pocket_small : ∀ x ∈ F.pocket 10, |radius x.2 - 3| ≤ 0.30
  fine : ∀ x ∈ F.pocket 10, ∀ y ∈ disc F.width x, F.near x y

  contains_hot : F.hot 10 ⊆ F.pouch ∩ F.exposure
  keep : ∀ a ∈ levels, ∀ x ∈ F.pocket a, ∀ y, F.near x y →
    y ∈ F.pocket a ∧ (x ∈ F.exposure ↔ y ∈ F.exposure)
  keepPalm : ∀ a ∈ levels, ∀ x ∈ F.pocket a ∩ F.roost, ∀ y, F.palm x y →
    y ∈ F.pocket a ∩ F.roost ∧ (x ∈ F.exposure ↔ y ∈ F.exposure)

  score_lifts : Lifts F.score
  depth_lifts : Lifts F.depth
  normal_lifts : LiftsOn F.normal (F.hot 10)
  depth : ∀ x ∈ F.pocket 10 ∩ F.exposure, F.Depth x
  conormal : ∀ x ∈ F.hot 10, ∀ i,
    F.normal x i = F.d x (Pi.single i 1) / F.d x (ray x.2)

  chord : ∀ a ∈ levels, ∀ x ∈ F.hot a, F.chord a x
  clear : ∀ t ∈ thresholds, ∀ x ∈ F.cold 10 t, Belt x →
    ∀ u ∈ Set.Icc (0 : K) 1, shifted x (side F.upper * u) ∈ F.zone 10 →
      shifted x (side F.upper * u) ∈ F.cold 10 t

/-- Admissible chamber fee. -/
def pays (fee : ℝ) : Prop :=
  0 < fee ∧ F.frame.T + 100000 * fee ≤ F.len

/-- Zone cutoff valid between two levels. -/
structure Muffles (a b : ℝ) (f : Pin → K) : Prop where
  broad : UniformZ F.width f
  price : ∀ x, Price 0 (f x)
  support : ∀ x, f x ≠ 0 → x ∈ F.zone a
  one : ∀ x ∈ F.zone b, f x = 1

end Face

/-- Simpler option for a narrow comparison strip, using the same
frame as a face but not necessarily the same inlet. -/
structure Skein where
  core : Set Pin
  inlet : Set Pin
  len : ℝ

namespace Skein
variable (s : Skein) (F : Face)

def strip (fee : ℝ) (v : K) : Strip where
  zone := {x | (v,x) ∈ s.core}
  inlet := {x | (v,x) ∈ s.core ∩ s.inlet}
  n := ray
  c := ray
  len := s.len
  fee := fee
  rate _ := F.frame.T
  base := F.frame.T
  boxes := (fun x : Point => {y | F.frame.pace (v,x) (v,y)}) '' {x | (v,x) ∈ s.core}
  width := F.width

structure Fits (a fee : ℝ) : Prop where
  pos : 0 < fee
  length : F.frame.T + 100000 * fee ≤ s.len
  pocket : s.core ⊆ F.pocket a
  thick : ∀ x ∈ s.core ∩ F.exposure, Low F.frame.T (F.retreat x)
  stable : ∀ x ∈ s.core, ∀ y, F.frame.pace x y → y ∈ s.core
  chord : ∀ x ∈ s.core,
    ∃ r : K, Price s.len r ∧ shifted x r ∈ s.inlet ∧
      ∀ t ∈ Set.Icc (0 : K) 1, shifted x (t*r) ∈ s.core

end Skein

/-- Probe and zone API at a fixed level. -/
structure Face.Valid (F : Face) (a : ℝ) : Prop where
  pocket : F.hot a ⊆ F.pocket a ∩ F.exposure
  test : Test (F.probes a)
  testBase : Test (F.baseProbes a)
  stays : ∀ b ∈ F.probes a, Set.MapsTo b delta (F.pocket a)
  pocketDisc : ∀ x ∈ F.pocket a, disc F.width x ⊆ F.pocket a
  hotDisc : ∀ x ∈ F.hot a, disc F.width x ⊆ F.hot a
  coldDisc : ∀ t ∈ thresholds, ∀ x ∈ F.cold a t, disc F.width x ⊆ F.cold a t
  split : ∀ t ∈ thresholds, F.zone a ⊆ F.cold a t ∪ F.hot a
  normal : ∀ x ∈ F.hot a, Price F.sp (F.normal x - ray x.2)
  discProbe : ∀ x ∈ F.pocket a, ∀ b, Arc b → Set.MapsTo b delta (disc F.width x) →
    b ∈ F.baseProbes a

/-- Strip tests for comparison. -/
structure ForStrip (p : Roger) (v : K) (s : Strip) : Prop where
  short : s.Short
  paths : ∀ U ∈ s.boxes, ∀ b : K → Point, Arc b → Set.MapsTo b delta U →
    (fun t => (v,b t)) ∈ p

theorem Face.base_subset (F : Face) (a : ℝ) : F.baseProbes a ⊆ F.probes a :=
  Set.subset_union_left

theorem Face.probes_mono {F : Face} (h : F.OK) : MonotoneOn F.probes levels := by
  rintro a ha b hb hab _ (⟨hp, ⟨hz, hl⟩, hq⟩ | ⟨hp, ⟨⟨hz, hl⟩, hr⟩, hq⟩)
  · exact .inl ⟨hp, ⟨h.mono ha hb hab hz, hl⟩, hq⟩
  · exact .inr ⟨hp, ⟨⟨h.mono ha hb hab hz, hl⟩, hr⟩, hq⟩

theorem capped.mono {x} {s t : ℝ} (h : capped x s) (le : s ≤ t) : capped x t :=
  fun _ hr => h _ (le.trans_lt hr)

theorem Face.cold_mono (F : Face) (a : ℝ) : Monotone (F.cold a) :=
  fun _ _ h _ hx => ⟨hx.1, capped.mono hx.2 h⟩

end

/-- Geometry of the sweep zones. -/
class FaceTheory : Prop where
  valid : ∀ [Zoom] {F : Face}, F.OK → ∀ a ∈ levels, F.Valid a
  strip : ∀ [Zoom] {F : Face}, F.OK → ∀ a ∈ levels, ∀ {fee}, F.pays fee → ∀ v,
    ForStrip (F.baseProbes a) v (F.strip a fee v)
  skein : ∀ [Zoom] {F : Face}, F.OK → ∀ a ∈ levels, ∀ {fee s}, Skein.Fits s F a fee → ∀ v,
    ForStrip (F.baseProbes a) v (s.strip F fee v)
  layout : ∀ [Zoom] {F : Face} {i j : Tick} {m} {σ : Scale} {target},
    F.OK → Step i j → F.Muffles i.a j.a m →
    σ.width = F.width → F.pays σ.fee → F.pocket i.a ⊆ target →
    Layout σ (F.stage i target) (F.stage j target) (F.sleeve i j σ.fee)
      F.upper (F.pattern i j m)
  prints : ∀ [Zoom] {F : Face} {v : K} {s : Hy (Stencil ℝ)} {i j : Tick}
    {m : Pin → K} {r : Hy (Loc ℝ → ℝ)},
    F.OK → F.Link v s → Step i j → ModelsOn (slice m v) r Set.univ →
    ModelsOn (slice (F.pattern i j m).take v) (s.pattern i j r).take Set.univ ∧
    ModelsOn (slice (F.pattern i j m).put v) (s.pattern i j r).put Set.univ ∧
    ModelsOn (slice (F.pattern i j m).conormal v) (s.pattern i j r).conormal
      {x | (v,x) ∈ F.hot i.a}
  put : ∀ [Zoom] (F : Face) (i j : Tick) m x,
    0.38 ≤ |radius x.2 - 3| → (F.pattern i j m).put x = 0
  put_time : ∀ [Zoom] (F : Face) (i j : Tick) m x (h : Turn), h.O = 1 →
    (F.pattern i j m).put (h.act x) = (F.pattern i j m).put x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones
