module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Mono.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI

/-!
# Wall wave at a soft stage and background linearization

Reflecting proof. The regular reduction near the conformal boundary
leads to a nonlinear system of wave equations in a collar of the
boundary. Here we state:

* A tool for getting the exact-equation background fields of
  `Day`, from fields with small residual.
* Control of the linearization of the reduced wave at those
  background fields (including prices for the lower-order coefficients).
* Some covariance under time periods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Filter Drums
open scoped Matrix

variable [Zoom]

abbrev potKit (s : Stage) (y : KV 4 → Paint K) : Kit :=
  ⟨s.seed.drum, s.seed.ink, y⟩

/-- Working collar for the soft equations. -/
def cove : Set (KV 4) := YardAt (σG/400)

def coveMesh : Mesh (KV 4) := Mesh.cord (σG/1000) (σG/400) cove

structure Unfired (s : Stage) (w : Cache K KC) : Prop where
  stored : Stored (Check.softPrice false 1) (Check.rate false 1) s.seed.spacePer w.soft
  wall (x : KV 4) (hx : z x = 0) :
    Price (1.86 * s.k)
      (Cache.traceZ w.base x - (0,s.seed.drum.initial s.seed.charge s.seed.pot x))

structure Primed (s : Stage) (y : KV 4 → Paint K) : Prop where
  fringe : Fringe coveMesh.pad 0 y
  high (x) (hx : x ∈ cove) : High 0 (y x)
  sound (x) (hx : x ∈ cove) : (potKit s y).SoundAt x
  exact (x) (hx : x ∈ cove) : ExactPrice 0 ((potKit s y).g x).det

structure Fired (s : Stage) (w : Cache K KC) (y : KV 4 → Paint K) : Prop
    extends Primed s y where
  diff (x) (hx : x ∈ cove) : Price (1.85 * s.k) (y x - w.base x)
  tiles : TilesOn s.seed.trueSpace cove y
  skew (x) (hx : x ∈ cove) : Drum.skew (y x) = y x
  wave (x) (hx : x ∈ cove) : s.seed.drum.wave s.seed.ink y x = 0
  cauchy (x) (hx : z x = 0) : s.seed.drum.CauchyAt s.seed.charge s.seed.pot y x
  ein (x) (hx : x ∈ cove) : WAction.B omega (s.seed.drum.fabric y) x = 0

structure Toll (d : Day) (l : Mono.Coeff (Paint KC)) : Prop where
  g : l.g = fun x => (d.g x)⁻¹
  bounds {I I₀ : Type} [Reps I I₀] (D : Mono.Desk I (KV 4)) {r} (hr : r ∈ Set.Icc σG (3*σG))
    (mesh : D.M = Mesh.wall r Yard) :
    Mono.CollarBound D (3*σG) (fun _ => l) ∧ Mono.Normal D (fun _ => l.g)
  lin {x} (hx : x ∈ Yard) {v} (h : HolAt v x)
    (hs : ∀ᶠ y in nhdsZ x, Drum.skew (v y) = v y) :
    Tint.wash (difZ (fun A => d.seed.drum.wave d.seed.ink A x) d.y v) =
      l.yy (Tint.wash v) x
  lin_c {x} (hx : x ∈ Yard) {v} (h : HolAt v x)
    (hs : ∀ᶠ y in nhdsZ x, Drum.skew (v y) = v y) :
    var1 (fun A => d.seed.drum.wave d.seed.ink A x) d.y v =
      l.yy v x

class SurfPool : Prop where
  forge_base [Zoom] {s : Stage} (g : s.Good) {w} (h : Unfired s w) (hk : 10^200 ≤ (s.k : ℝ)) :
    Primed s w.base
  forge [Zoom] {s : Stage} (g : s.Good) {w} (h : Unfired s w) (hk : 10^200 ≤ (s.k : ℝ))
    (cost : ∀ x ∈ cove, Price (1.86 * s.k) (s.seed.drum.wave s.seed.ink w.base x)) :
    ∃ y, Fired s w y
  toll [Zoom] {d : Day} (h : d.Sound) : ∃ l, Toll d l

  wave_shift [Zoom] {s : Stage} (g : s.Good) {v} (hv : Slides s.seed.trueSpace v) {x A A'}
    (h : (potKit s A).SoundAt (x+v)) (e : ∀ᶠ t in nhdsZ x, A' t = A (t+v)) :
    s.seed.drum.wave s.seed.ink A' x =
      s.seed.drum.wave s.seed.ink A (x+v)
  cauchy_shift [Zoom] {s : Stage} (g : s.Good) {v} (hv : Slides s.seed.trueSpace v)
    {x : KV 4} (hx : z x = 0) {A A' μ μ'} (e : ∀ᶠ t in nhdsZ x, A' t = A (t+v))
    (hμ : HolAt μ (x+v)) (hμ' : HolAt μ' x)
    (m : ∀ᶠ t in nhdsZ x, z t = 0 → μ' t = μ (t+v))
    (h : s.seed.drum.CauchyAt s.seed.charge (s.seed.pot + μ) A (x+v)) :
    s.seed.drum.CauchyAt s.seed.charge (s.seed.pot + μ') A' x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Respond
