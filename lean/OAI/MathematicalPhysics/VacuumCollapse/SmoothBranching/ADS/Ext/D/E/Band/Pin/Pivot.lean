module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin.Fulcrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Smear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesWatch

/-!
# Setting up the soft radial edit for axial acquisition

ADS dann; F.D9–10. We place our wedge on a chamber-width corridor.
Our gauge uses normal components of *second* derivatives. For
a given change in effective density the integrated response will
impose the evolution equation with those components zero.

The soft operator `pull` uses a corridor with some extra overlap
at the ends, and masks *after* integration; thus it doesn't need
support hypotheses even for the gauge prescription or contraction
arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place Campaign.Smear

variable [Request] [Design] [Forecast] [Zoom]
variable {b : Book} (a : Atlas b)

/-- Corridor (widths for the day specified by T, B). -/
def window (T B : ℝ) : Window where
  b := b.ann
  l := K.real 1e-36 * b.δ^2
  u := a.depth (-3)
  dl := 2 * b.d
  du := 2 * b.d
  fee := 10000 * b.w
  width := 2.01 * b.d
  mv := T
  mt _ := T
  mx _ := b.d + B + b.d
  my _ := b.d + B

abbrev home := window a b.blank b.blank

/-- Wedge with room left for sectors and width tests. -/
def spindle (U : Set K4) (boxes : Set (Set K4)) : Wedge where
  n := (home a).n
  c := (home a).conormal
  d := 2 * b.d
  U := U
  boxes := boxes

/-- Default on fields; pointwise calculations independent of zones. -/
abbrev frame : Wedge := spindle a (home a).zone ∅

/-- Primitive of a complex matrix field. As for the real primitive in
`Smear.Corridor`, the warp follows a pocket radial coordinate line. -/
def along (f : MF) : MF :=
  fun x =>
    let p := Classical.epsilon fun p =>
      p ∈ b.ann.pocketBand ∧ b.ann.pocketChart p = x
    ∫ᶻ s in (home a).u..b.ann.level x,
      f (b.ann.pocketChart fun i => if i = 2 then s else p i)

/-- Background for our soft operator. -/
def backdrop (b : Book) : MF :=
  fun x i j => (b.ann.gCart x i j : K)

/-- Exact radial cutoff criterion. -/
structure Visor (χ : K4 → K) : Prop where
  wx (T B : ℝ) : b.blank ≤ B → G.Wx.Test b.ann (G.Wx.day b.yr T B) (fun _ => χ)
  wide : UniformZ (2.08 * b.d) χ
  period (t z x) : χ (AxK.shiftT t (AxK.rot z x)) = χ x
  price : Price 0 χ
  one (x) : x ∈ fund a → χ x = 1
  support (x) : χ x ≠ 0 →
    Fuzzy (rear b) (b.ann.level x) ∧ Fuzzy (b.ann.level x) (a.depth (-2))

def cover : K4 → K := Classical.epsilon (Visor a)

def pull (d f : MF) : MF :=
  fun x => cover a x • along a (along a ((frame a).kernel (backdrop b) d f)) x

/-- Homogeneous gauge at a point. -/
def Normal (d : MF) (x : K4) : Prop :=
  SW.Slice ((frame a).ful x).n ((frame a).N ((frame a).N d) x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pin
