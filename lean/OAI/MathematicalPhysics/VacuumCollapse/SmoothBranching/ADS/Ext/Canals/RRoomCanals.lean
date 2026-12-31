module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Basin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Canals to the terminus

The exterior construction calls for solutions of a divergence equation,
with some waste regions for discharging errors. For quantitative control
of support we use regions with explicit routing (`Basin`, ADS rgeo, rell).
This file gives path criteria for building such regions.

* `Trail`: finite concatenation of lifting Lipschitz paths (at the zoom).
* For dawn: identify points with trails to the equator within a permitted
  region. Capture these in a basin made from grid cells.
* For renewal: basin clearance has to **persist** through years with
  ever finer scales. Instead of using a grid, use a cone condition and
  a small thickening. At a fine scale some of the lengths, speeds, etc.
  may even be standard.

No smoothness is required for the paths, nor precise realization of
their boundary reservoirs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Ultra ZoomCalc Ell

variable [Zoom]

/-- Sup ball (closed). -/
def cube (x : KV 4) (a : K) : Set (KV 4) :=
  {y | Cart.size (y - x) ≤ a}

/-- Outer shadow: possible readings. -/
def hull (S : Hy (Set (V 4))) : Set (KV 4) :=
  {x | ∃ y : Hy (V 4), Reads x y ∧ Ev (y ∈ S)}

/-- Inner shadow: certain membership. -/
def kernel (S : Hy (Set (V 4))) : Set (KV 4) :=
  {x | ∀ ⦃y : Hy (V 4)⦄, Reads x y → Ev (y ∈ S)}

section
variable {S T : Hy (Set (V 4))}

theorem kernel_subset_hull : kernel S ⊆ hull S :=
  fun x hx => ⟨_, .rep x, hx (.rep x)⟩

theorem kernel_mono (h : Ev (S ⊆ T)) : kernel S ⊆ kernel T :=
  fun _ hx _ r => (h.and (hx r)).mono fun g => g.1 g.2

theorem hull_mono (h : Ev (S ⊆ T)) : hull S ⊆ hull T := by
  rintro x ⟨y, r, hy⟩
  exact ⟨y, r, (h.and hy).mono fun g => g.1 g.2⟩

theorem kernel_compl : kernel Sᶜ = (hull S)ᶜ := by
  ext x
  constructor
  · rintro hx ⟨_, r, hy⟩
    exact ev_not.mp (hx r) hy
  · exact fun hx _ r => ev_not.mpr fun hy => hx ⟨_, r, hy⟩

theorem hull_compl : hull Sᶜ = (kernel S)ᶜ := by
  ext x
  constructor
  · rintro ⟨_, r, hy⟩ hx
    exact ev_not.mp hy (hx r)
  · intro hx
    by_contra hn
    exact hx fun _ r => by
      by_contra hy
      exact hn ⟨_, r, ev_not.mpr hy⟩

end

/-- Symmetries without a size restriction. -/
structure Symm (W : Set (V 4)) : Prop where
  time : ∀ t, Set.MapsTo (Ax.shiftT t) W W
  axial : ∀ z, Set.MapsTo (Ax.rot z) W W
  rev : Set.MapsTo Ax.rev W W

/-- Vertical toward equator. -/
def stack (x : KV 4) : Set (KV 4) :=
  {y | AxK.srad y = AxK.srad x ∧ |y 3| ≤ |x 3|}

/-- Vertically filled portion of a waste region. -/
def terminus (W : Set (V 4)) : Set (V 4) :=
  {x | |x 3| ≤ 1 / 2 ∧ ∀ y : V 4, Ax.srad y = Ax.srad x → |y 3| ≤ |x 3| → y ∈ W}

/-! ## Trails -/

/-- Near the high curvature circle. -/
def Hot (h : K) (x : KV 4) : Prop :=
  |AxK.srad x - 3| + |x 3| ≤ 2 * K.sqrt h

/-- Joining two points by one leg in the region, with specified
cost (bound on speed). We slow down near the circle. -/
def Leg (h : K) (U : Set (KV 4)) (x y : KV 4) (C : ℝ) : Prop :=
  0 < C ∧ ∃ f : K → KV 4,
    f 0 = x ∧ f 1 = y ∧ Set.MapsTo f (Set.Icc 0 1) U ∧
    LiftsOn f (Set.Icc 0 1) ∧
    ∀ s ∈ Set.Icc 0 1, ∀ t ∈ Set.Icc 0 1,
      Cart.size (f t - f s) ≤ K.real C * |t - s| ∧
      (Hot h (f s) → |t - s| ≤ h →
        Cart.size (f t - f s) ≤ K.real C * |t - s| * K.sqrt (K.sqrt h))

/-- Finite concatenation. -/
inductive Trail (h : K) (U : Set (KV 4)) : KV 4 → KV 4 → ℝ → Prop
  | single {x y C} : Leg h U x y C → Trail h U x y C
  | trans {x y z C D} : Trail h U x y C → Trail h U y z D → Trail h U x z (C + D)

variable {h : K} {x y : KV 4} {C : ℝ} {U U' : Set (KV 4)}

theorem Leg.mono (l : Leg h U x y C) (hU : U ⊆ U') : Leg h U' x y C :=
  let ⟨p, f, a, b, m, q⟩ := l
  ⟨p, f, a, b, m.mono_right hU, q⟩

theorem Trail.mono (t : Trail h U x y C) (hU : U ⊆ U') : Trail h U' x y C := by
  induction t with
  | single l => exact .single (l.mono hU)
  | trans _ _ a b => exact a.trans b

theorem Trail.pos (t : Trail h U x y C) : 0 < C := by
  induction t with
  | single l => exact l.1
  | trans _ _ a b => exact add_pos a b

/-! ## Criteria -/

/-- At dawn, this suffices for basin coverage: the point has a trail
to the equator with clearance in `S`, and end clearance also in `B`. -/
def RouteOK (h θ : K) (S B : Hy (Set (V 4))) (x : KV 4) : Prop :=
  ∃ z : KV 4, z 3 = 0 ∧ cube z (K.sqrt θ) ⊆ kernel B ∧
    ∃ C, Trail h {y | cube y (K.sqrt θ) ⊆ kernel S} x z C

theorem RouteOK.mono {θ : K} {S T B : Hy (Set (V 4))}
    (p : RouteOK h θ S B x) (g : Ev (S ⊆ T)) : RouteOK h θ T B x :=
  let ⟨z, h₀, h₁, C, t⟩ := p
  ⟨z, h₀, h₁, C, t.mono (fun _ hx _ hy => kernel_mono g (hx hy))⟩

/-- Start with a cone of safe directions; after that navigate in the
interior. The bounds here are world-scale even on renewal at much finer
scales. Note we use the outer shadow of the region throughout. -/
def ConeAt (h θ : K) (S B : Hy (Set (V 4))) (x : KV 4) : Prop :=
  let ρ := K.sqrt (K.sqrt (K.sqrt θ))
  ∃ d : KV 4, Cart.size d ≤ ρ ∧
    (∀ y ∈ hull S, Cart.size (y - x) ≤ ρ →
      ∀ t ∈ Set.Ioc (0 : K) 1, cube (y + t • d) (t * ρ ^ 2) ⊆ hull S) ∧
    ∃ z : KV 4, z 3 = 0 ∧ cube z (K.sqrt θ) ⊆ kernel B ∧
      ∃ C ≤ 10^8, Trail h {y | cube y (K.sqrt θ) ⊆ hull S} (x + d) z C

def Cone (h θ : K) (S B : Hy (Set (V 4))) : Prop :=
  ∀ x ∈ hull S, ConeAt h θ S B x

/-- Shared size assumptions. -/
structure Scales (h θ : K) (hr θr : Hy ℝ) : Prop where
  h_pos : 0 < h
  θ_pos : 0 < θ
  reads_h : Reads h hr
  reads_θ : Reads θ θr
  small : Ev (θr ≤ hr ^ 10)
  tiny : Ev (10^200 ≤ -Real.log hr)

/-- API used also before the main dawn construction. -/
class Theory : Prop where
  /-- Navigation by voxels. The terminal set is the vertically
  filled part in the selected terminal reservoir. -/
  voxel [Zoom] {h θ : K} {hr θr : Hy ℝ} {S B : Hy (Set (V 4))} :
    Scales h θ hr θr → (∀ r : ℝ, 0 < r → h < K.real r) →
    Ev (Region S) → Ev (Symm B) →
    ∃ W : Hy (Set (V 4)),
      Ev (Basin hr θr W (terminus (W ∩ B))) ∧ Ev (W ⊆ S) ∧
      ∀ x, RouteOK h θ S B x →
        cube x (K.sqrt θ * K.sqrt (K.sqrt θ)) ⊆ kernel W

  /-- Turning endpoint information on a shadow disk into actual
  containment at the terminus. -/
  at_terminus [Zoom] {S W : Hy (Set (V 4))} :
    Ev (Region S) → Ev (Symm W) →
    (∀ x ∈ hull S, |x 3| < 1/2 ∧ stack x ⊆ kernel W) →
    Ev (S ⊆ terminus W)

export Theory (voxel at_terminus)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
