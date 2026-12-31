module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftDock

/-!
# Pure-pulse inverse

Sector of the axial reduction supported at pure pulse harmonics. All
nonzero frequencies virtual, with WKB windows fitting the common formalism
even for this comparatively slow carrier. The inverses are local,
meromorphic-symbol in pulse frequency, with the small-denominator region cut
out. Here we record the required properties, including preserved widths on
the through-boxes and the localized calibration domains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Place
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open Axis G.Lyre
variable {b : Book} (a : Atlas b)

/-- Geometric preamble common to all the weather tests. -/
structure Dawn : Prop where
  width : b.w = Book.fare b.yr
  regular : b.ann.Regular b.w
  lam : Price (-b.w) b.lam
  field : a.FieldOK
  eye (y) : y ∈ Glass.eyes b.ann →
    (a.lens y).y = y ∧
    (a.lens y).Lit b.ann b.w b.d a.lamp ∧
    LiftsOn (a.lens y).port Glass.patch

/-- Test metrics around the Cartesian background. -/
def Guest (b : Book) (g : MF) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ X, lit b X →
    Hol g (disc r X) ∧ Price (3*r + 10000*b.d) (g X - Matrix.of fun i j => (b.ann.gCart X i j : KC))

variable [Size]

abbrev Reed (b : Book) := Fin (G.dim b.page)

def hail (b : Book) (η : K) : Clock (Reed b) :=
  Pi.single (G.dial b.page (.inr none)) η

/-- Conditions on C and T as local matrix multipliers. -/
structure Crystal (u : Kernel (Reed b)) : Prop where
  point (k X) (f g : MF) : f X = g X → u k f X = u k g X
  still (η) : Snow b η → ∀ A i j,
    Still b (fun _ X => u (hail b η) (fun _ => A) X i j)
  rotate (X) : lit b X → ∀ η, Snow b η →
    ∀ (φ : Rotate.Map) (t z), φ.iso = .az t z →
      ∀ η', η' = η ∨ η' = -η → ∀ A,
        u (hail b η') (fun _ => φ.mat A) (φ.iso.pos X) =
          φ.mat (u (hail b η) (fun _ => A) X)

/-- Properties inside a window. -/
structure Flake (η : K) (w : Window) : Prop where
  secular : w.secular = false
  taper (z) : w.taper z = 1
  fee : w.fee = b.band
  rate : w.rate = 2*b.band
  face (z) : z ∈ w.S → lit b (w.chart z)
  fits (g) : Guest b g → w.Fits b.lam g
  soft (Y) : Fresh a η Y → w.Soft Y

/-- Dock for pure pulse harmonics. -/
structure Ice (d : Dock (Reed b)) : Prop where
  safe : d.Safe
  lambda : d.plan.Λ = {(b.lam : KC)}
  has (k) : d.plan.Has k ↔ ∃ η, Snow b η ∧ k = hail b η
  face (k) : d.plan.face k = {X | lit b X}
  extra (f) : d.plan.extra f
  window (η) : Snow b η → ∀ w ∈ d.plan.windows (hail b η), Flake a η w
  C : Crystal d.horn.C
  T : Crystal d.horn.T
  wall : d.buzz .wall = 0
  mac (date k f) : d.buzz (.mac date) k f = f
  twin (k) : d.plan.Has k → ∀ w ∈ d.plan.windows (-k),
    ∃ v ∈ d.plan.windows k, w.S = v.S ∧ w.chart = v.chart ∧
      ∀ z ∈ w.S, w.v z = star (v.v z)
  solid (U) : Windows b U → d.Solid U (10000*b.d) b.band

/-- Entropy of the pure pulse band. -/
theorem hail_weight [ClockTheory] {s : Set (Clock (Reed b))}
    (h : ∀ k ∈ s, CartInt k → ∃ η, Snow b η ∧ k = hail b η) :
    Clock.Weight s b.band := by
  let i : Reed b := G.dial b.page (.inr none)
  let u := Pi.single (M := fun _ => ℝ) i b.band
  have w : ∑ j, max (u j) 0 = b.band := by
    rw [Finset.sum_eq_single i]
    · have e : 0 ≤ b.band := by
        unfold Book.band Book.f Slip.f Menu.ratio Rung.band
        have := b.yr.pos; positivity
      simp [u,e]
    · intro j _ n; simp [u,n]
    · simp
  intro v hv
  obtain ⟨f,a,d,e,g⟩ := ClockTheory.weight_box 0 u v (by rwa [w])
  refine ⟨f,a,d,?_,g⟩
  intro k hk z
  refine e k ?_ z
  obtain ⟨η,p,rfl⟩ := h k hk z
  intro j
  rw [Pi.zero_apply,sub_zero]
  change Price (-u j) (Pi.single (M := fun _ => K) i η j)
  by_cases n : j = i
  · subst j; simp only [u,Pi.single_eq_same]; exact p.2.2
  · rw [Pi.single_eq_of_ne n]; exact .zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather
