module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVRenderCut
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.HaCure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Through full chambers

This contract isolates passage between physical and chamber variables.
Compare Ha5, Af1.2.

* Physical regular ⇒ chamber solvability (with finite derivative losses).
* Chamber density at baseline ⇒ physical regular.

Preservation of overlap under extension to global controls is arranged
by two-sided gluing, as in the `Mantle` and `Cuff` modules. We also include
the basic restriction and vacuum relations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open SmoothBranching

open SmoothBranching.Cyl SmoothBranching.Render SmoothBranching.Damping Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Set
open scoped SmoothBranching.FastInstances

local notation "U" => Ground (Ten ℝ)

structure ChamberCopies (r : ℝ) (p m : ℕ) (u v : U) : Prop where
  time_i : Function.Periodic u (shift p)
  time_e : Function.Periodic v (shift p)
  per_i : u.Per univ
  per_e : v.Per univ
  iso_i : (Iso m univ).mem u
  iso_e : (Iso m univ).mem v
  canon_i : CanonI u
  canon_e : CanonE r v

class CureAPI : Prop where
  make {r : ℝ} {p k m : ℕ} {g : Fabric}
    (hr : r ∈ Icc 0.193 0.202) (hp : 0 < p) (h : m + 20 ≤ k)
    (hb : Base g)
    (he : Echo p g)
    (hc : IsCd k g) :
    ∃ u v, Mantle r g u v ∧ ChamberCopies r p m u v

  makeD {r : ℝ} {p k m : ℕ} {dg : Fabric} {u v : U}
    (hr : r ∈ Icc 0.193 0.202) (hp : 0 < p) (h : m + 20 ≤ k)
    (he : Echo p dg)
    (hc : IsCd k dg)
    (tu : Function.Periodic u (shift p))
    (tv : Function.Periodic v (shift p))
    (hu : ContDiff ℝ k u.uncurry)
    (hv : ContDiff ℝ k v.uncurry)
    (gu : ∀ z, sp z ∈ ki → Reduced.Good (u.uncurry z))
    (gv : ∀ z, sp z ∈ ke r → Reduced.Good (v.uncurry z)) :
    ∃ du dv, DMantle r u v dg du dv ∧ ChamberCopies r p m du dv

  vac_iff {r : ℝ} {g : Fabric} {u v : U}
    (hr : r ∈ Icc 0.193 0.202)
    (h : Mantle r g u v)
    (hb : Base g)
    (hc : IsCd 2 g)
    (hu : ContDiff ℝ 2 u.uncurry)
    (hv : ContDiff ℝ 2 v.uncurry) :
    Vac (cutAll r) g ↔ VacPair r u v

  var_iff {r : ℝ} {g dg : Fabric} {u v du dv : U}
    (hr : r ∈ Icc 0.193 0.202)
    (h : Mantle r g u v)
    (hb : Base g)
    (hc : IsCd 2 g)
    (hu : ContDiff ℝ 2 u.uncurry)
    (hv : ContDiff ℝ 2 v.uncurry)
    (hd : DMantle r u v dg du dv)
    (hdg : IsCd 2 dg)
    (hdu : ContDiff ℝ 2 du.uncurry)
    (hdv : ContDiff ℝ 2 dv.uncurry) :
    Cap (cutAll r) (gravLin g dg) ↔ VacVariation r u v du dv

  cured {r : ℝ} {p k m : ℕ} {g : Fabric} {u v : U}
    (hr : r ∈ Icc 0.193 0.202)
    (hk : coreLevel < k) (hm : 2 ≤ m) (hkm : m + 10001 ≤ k)
    (h : Mantle r g u v)
    (hb : Base g)
    (hreg : Render.Reg (cutAll r) p g)
    (hc : IsCd k g)
    (hd : Damped k g)
    (tu : Function.Periodic u (shift p))
    (tv : Function.Periodic v (shift p))
    (hu : ContDiff ℝ m u.uncurry)
    (hv : ContDiff ℝ m v.uncurry) :
    Cured r u v (shift p) k m

  reg {r : ℝ} {p k m : ℕ} {g : Fabric} {u v : U}
    (hr : r ∈ Icc 0.193 0.202) (hp : 0 < p)
    (hk : k ≤ baseLevel + 1000000)
    (hm : baseLevel + 901 ≤ m)
    (h : Mantle r g u v)
    (hb : Base g)
    (he : Echo p g)
    (hc : IsCd coreLevel g)
    (hd : Damped coreLevel g)
    (tu : Function.Periodic u (shift p))
    (tv : Function.Periodic v (shift p))
    (hu : ContDiff ℝ coreLevel u.uncurry)
    (hv : ContDiff ℝ coreLevel v.uncurry)
    (hvac : VacPair r u v)
    (hf : FaintCured r u v (shift p) k m) :
    Render.Reg (cutAll r) p g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha
