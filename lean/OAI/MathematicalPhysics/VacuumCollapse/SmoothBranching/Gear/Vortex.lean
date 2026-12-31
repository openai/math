module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Climate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Sky

/-!
# The bridge network for renewal (Hb5, He)

Abstract contract to recharge the renewal chart mechanism:

* `Spiral` records transfer of discrete dynamics (trapping and excursions)
  from the torus to the reference chamber.
* `Gust` records **exact** agreement of actual hops near a bridge with those
  of a metric. No bounds required off the bridge rack.
* Then `VortexAPI` supplies the bridge chart network for renewal with a
  given amplitude, given adequate rates on the periodic rays.

This isolates the dynamical part, particularly use of DAG geometry, from
the wave transport bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Filter Set Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open He Ultra

local notation "Ham" => ℝ → Phase → ℝ

/-- Agreement on trapped dynamics and connecting segments. -/
structure Spiral (P : ℝ) (p : Ham) (g : Met) (r : Rack)
    (src sink : Phase) : Prop where
  lands {z : Phase} (h : Trapped P p (inflate disk) z) :
    ∃ y, (y = src ∨ y = sink ∨ y ∈ r.bridges g) ∧ Lands P p z y
  lift {z : Phase} {n : ℕ} (hs : sky z ∈ inflate disk)
      (ht : sky ((hop P p)^[n] z) ∈ inflate disk) :
    ∃ e, Through g (sp ⁻¹' disk) 0 e (n * P) ∧
      ∀ i ≤ n, sky ((hop P p)^[i] z) = sky (pRay g 0 e (i * P))

/-- Actual torus steps near a bridge match actual chamber steps.
Sky-coordinate equalities (not equalities of magnitude) suffice. -/
structure Gust (P : ℝ) (p : Ham) (q : Hy (Ham)) (g' : Hy Met)
    (z : Phase) : Prop where
  fixed : hop P p z = z
  ham {y : Phase} (hn : y.2 ≠ 0) (hy : sky y = sky z)
      {t} (ht : t ∈ Icc 0 P) :
    TendsCAt 100000 uf (fun i => Function.uncurry (@q i)) (Function.uncurry p)
      (t, Micro.ray p 0 y t)
  lift {y : Phase} (hn : y.2 ≠ 0) (hy : sky y = sky z)
      {x : Hy Phase} (hx : Near (𝓝 y) x) :
    ∃ e : Hy Phase, Near (𝓝 z) e ∧ Near (𝓝 z) (ray g' 0 e P) ∧
      Ev (sky x = sky e ∧ sky (hop P q x) = sky (ray g' 0 e P))

local notation "Pay " I:arg => ℝ → Phase → Matrix I I ℂ

/-- Availability of aligned charts, with allowance for detuning. -/
def Vortex {I : Type} [Fintype I] [DecidableEq I] (θ : Turf) (P : ℝ)
    (p : Ham) (f : Pay I) (B : Set Phase) (α : ℝ)
    (k : Hy ℝ) (q : Hy (Ham)) : Prop :=
  ∃ (R : Set Sky) (c : Vanes) (D : Hy ℝ) (a : Hy Vanes),
    Channel P p f (inflate disk) R B c α ∧
    Aligned P p B c θ.Λ D q a ∧
    Ev ((k = 0 → D = 0) ∧ D * Real.log (max k 2) ≤ θ.Λ * P / 10^5)

class VortexAPI [Climate] : Prop where
  build {I : Type} [Fintype I] [DecidableEq I] {θ : Turf} {P κ : ℝ} {src : Phase}
      {g : Met} {r : Rack} {k : Hy ℝ} {g' : Hy Met}
      (hw : Weather θ P κ src g r k g')
      {e : Enclosure} (he : e.OK θ P κ src g r)
      {p : Ham} {q : Hy (Ham)}
      (hs : Spiral P p g r src e.sink)
      (hp : ∀ z ∈ r.bridges g, Gust P p q g' z)
      {f : Pay I} {α : ℝ}
      (hi : Rate P p f α src)
      (hj : Rate P p f α e.sink)
      (hb : ∀ z ∈ r.bridges g, Rate P p f (3/2) z) :
    Vortex θ P p f (r.bridges g) α k q
  single {I : Type} [Fintype I] [DecidableEq I] {θ : Turf} {P κ : ℝ} {src z : Phase}
      {g : Met} {r : Rack}
      (hw : Warm θ P κ src g r) (hz : z ∈ r.bridges g) {g' : Hy Met}
      (ht : ∀ x ∈ r.keep, TendsCAt 200000 uf (@g') g x)
      (hr : ∀ x ∈ r.keep, ∀ᶠ y in uf ×ˢ 𝓝 x, Regular (@g' y.1) y.2)
      {p : Ham} {q : Hy (Ham)} (hp : Gust P p q g' z)
      {f : Pay I} (hb : Rate P p f (3/2) z) (α : ℝ) :
    ∃ c a, Channel P p f {sky z} ∅ {z} c α ∧ Aligned P p {z} c θ.Λ 0 q a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear
