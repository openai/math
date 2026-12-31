module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.NS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.Front

/-!
# What the null graph construction produces

We obtain horizons in an eventually-good family indexed by i. (The `atTop` on i
is a way to manage margins and deck tolerances, not a differentiation or
continuity assertion in any launch parameter.) Each horizon is ancient in
expansion time. There are two kinds of convergence to the limiting model
on blocks:

* i→∞ uniformly in block number
* for fixed sufficiently large i, as block number →∞ into the past

Time t in convergence assertions is the time relative to a block seam,
an arbitrary fixed real (subject only to the chamber's time margin).
In particular t=0 means a seam itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set World
open scoped Matrix.Norms.Elementwise ContDiff NNReal
open SphereField (φ)
open HJ (shift seam)

/-- North-south model at period T (chosen sufficiently long). -/
structure NSModel.Good (m : NSModel) (T : ℝ) : Prop where
  T_pos : 0 < T
  field : SphereField.Good m.B 1 univ
  model : NS.Model {x | rad x = 1} m.src m.sink m.radius (fun x => φ m.B (T, x))

namespace Horizon

variable (h : Horizon)

/-- Additional dynamics output. In particular the marked generator has
sink asymptotics in the past and all the others have source asymptotics. -/
structure Along (o T : ℝ) (model : NSModel)
    (v : ℝ × V 3 → V 3) (depth : V 3 → ℕ∞) : Prop where
  field : SphereField.Good v 1 (Iio o)
  tends (t) {x} : rad x = 1 →
    TendsCAt 1 atTop (fun j => shift (seam T j) v) model.B (t, x)
  stats : NS.Stats {x | rad x = 1} model.src model.sink model.radius
    (fun j x => φ v (seam T j, x)) depth h.star
  flow : h.flow = φ v
  label : h.label = SphereField.label v

/-- Output at a particular launch. The auxiliary metric `g` is given. -/
structure Valid (k : ℕ) (o T lo : ℝ) (L : ℝ≥0) (gate cap : RadGraph)
    (model : NSModel) (g : V 4 → Mat 4 4) : Prop where
  basic : h.Basic k (Iio o)
  null : h.Null g (Iio o)
  turn : h.Turn gate (Iio o)
  brief : h.BriefPast g (Iio o)
  front {t} : t < o → Repair.Front lo L (fun x => h.r (t, x))
  le_cap {t x} : t < o → rad x = 1 → h.r (t, x) ≤ cap.r (t, x)
  tends (t) {x} : rad x = 1 →
    TendsCAt k atTop (fun j => shift (seam T j) h.r) model.r.r (t, x)
  full : ∃ v depth, h.Along o T model v depth ∧ SphereField.Good v k (Iio o) ∧
    ∀ t x, rad x = 1 → TendsCAt k atTop (fun j => shift (seam T j) v) model.B (t, x)
  /-- To be applied after smoothness of the auxiliary vacuum solution
  has itself been propagated along nongamma generators. -/
  smooth : (∀ {t x}, t < o → rad x = 1 → x ≠ h.star →
    ContDiffAt ℝ ∞ g (h.cyl (t, x))) → h.Smooth (Iio o)

lemma Valid.along {h : Horizon} {k : ℕ} {o T lo : ℝ} {L : ℝ≥0} {gate cap : RadGraph}
    {model : NSModel} {g : V 4 → Mat 4 4} (p : h.Valid k o T lo L gate cap model g) :
    ∃ v depth, h.Along o T model v depth :=
  let ⟨_,_,a,_⟩ := p.full
  ⟨_,_,a⟩

end Horizon

structure Output (k : ℕ) (o T lo : ℝ) (L : ℝ≥0) (gate cap : RadGraph)
    (model : NSModel) (g : ℕ → V 4 → Mat 4 4) (h : ℕ → Horizon) : Prop where
  model_good : model.Good T
  valid : ∀ᶠ i in atTop, (h i).Valid k o T lo L gate cap model (g i)
  tends {t x} : t < o → rad x = 1 →
    TendsCAt k (comap Prod.fst atTop)
      (fun ij : ℕ × ℕ => shift (seam T ij.2) (h ij.1).r) model.r.r (t, x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph
