module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.AlgebraicRaw

/-!
# Interface for vertical differential calculus

Only a few features of the calculus on the analytic manifolds are
needed at the core of the algebraic and logarithmic construction. This
file describes that piece of data.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter Topology
open BSD.Common

namespace BSD.Plate

open scoped BSD.Common.Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y Z : QP R}


namespace QP

variable (X)

/-- Neighborhood filter on the analytic fiber. -/
@[instance_reducible]
def thread (x : X.space.All) : Filter X.space.All :=
  Filter.map (Sch.All.mk x.r) (𝓝 x.pt)

lemma thread_self {x : X.space.All} {P : X.space.All → Prop} (h : ∀ᶠ z in X.thread x, P z) :
    P x := (eventually_map.mp h).self_of_nhds

lemma thread_persist {x : X.space.All} {P : X.space.All → Prop} (h : ∀ᶠ z in X.thread x, P z) :
    ∀ᶠ y in X.thread x, ∀ᶠ z in X.thread y, P z :=
  (eventually_map.mp h).eventually_nhds

lemma thread_le (v : View R) (x : v.site X) : X.thread (v.atPt x) ≤ v.nh x := v.fiber_nh x

/-- Local properties needed of the differential and regularity predicates. -/
structure VerticalData where
  d : X.Raw →ₗ[ℂ] X.Raw
  FiberReg : (X.space.All → ℂ) → X.space.All → Prop
  Fresh : X.Raw → X.space.All → Prop
  d_part (n : ℤ) (α : X.Raw) : d (X.part n α) = X.part (n+1) (d α)
  d_one : d 1 = 0
  d_congr {x α β} : X.Match (X.thread x) α β → d α x = d β x
  d_d {x α} : Fresh α x → d (d α) x = 0
  d_mul {x α β} : Fresh α x → Fresh β x →
    d (α * β) x = d α x * β x + Blade.odd (α x) * d β x
  fresh_congr {x α β} : Fresh α x → X.Match (X.thread x) β α → Fresh β x
  fresh_zero (x) : Fresh 0 x
  fresh_add {x α β} : Fresh α x → Fresh β x → Fresh (α+β) x
  fresh_mul {x α β} : Fresh α x → Fresh β x → Fresh (α*β) x
  fresh_d {x α} : Fresh α x → Fresh (d α) x
  fresh_fn {x f} : FiberReg f x → Fresh (X.fn f) x
  reg_congr {x f g} : FiberReg f x → g =ᶠ[X.thread x] f → FiberReg g x
  reg_eventually {x f} : FiberReg f x → ∀ᶠ y in X.thread x, FiberReg f y
  reg_ne {x f} : FiberReg f x → f x ≠ 0 → ∀ᶠ y in X.thread x, f y ≠ 0
  reg_algAt {x f} : Sch.AlgAt f x → FiberReg f x
  reg_const (a : ℂ) (x) : FiberReg (fun _ => a) x
  reg_add {x f g} : FiberReg f x → FiberReg g x → FiberReg (f+g) x
  reg_mul {x f g} : FiberReg f x → FiberReg g x → FiberReg (f*g) x
  reg_neg {x f} : FiberReg f x → FiberReg (-f) x
  reg_inv {x f} : FiberReg f x → f x ≠ 0 → FiberReg f⁻¹ x

end QP
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
