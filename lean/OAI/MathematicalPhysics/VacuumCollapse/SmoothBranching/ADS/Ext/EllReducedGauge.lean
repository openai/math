module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Poly
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field

/-!
# Reduced equations: local identities

We state the bridges between state formulas and gauge operations, and naturality of
the operators, at the generality of the `Cal` calculus, for use both over the reals
(including complex fields on real coordinate domains) and over the asymptotic field.
See `ADS.Ext.Ell.GaugeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Cal
open EE (half)
open EE.Spot
open DeT
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Spots F E]
variable [Algebra ℚ E]

namespace Ell.Reduced

section

variable (g h : Vec ι F → Mx ι E) (v : Vec ι F → Vec ι E) (x : Vec ι F)

/-- Matrix state. -/
def ms : MS ι E :=
  (g x, dm g x, ddm g x)

/-- Vector state. -/
def vs : VS ι E :=
  (v x, dv v x, fun i j => dv (fun y => dv v y j) x i)

/-- Linearized operator, normalized with leading Laplace. -/
def Lich : Mx ι E :=
  waveForm (ms g x) (ms h x)

/-- Gauge wave operator on one-forms. -/
def Vect : Vec ι E :=
  vecForm (ms g x) (vs v x)

def pullOne (f : Vec ι F → Vec ι F) (v : Vec ι F → Vec ι E) (x : Vec ι F) : Vec ι E :=
  (jac E f x)ᵀ *ᵥ v (f x)

end

/-- Identities of the operators on fields. -/
structure Facts (g : Vec ι F → Mx ι E) (x : Vec ι F) : Prop where
  w_nice {b} (hb : IsMetricAt b x) : niceV (w g b) x
  w_eq {b} (hb : IsMetricAt b x) :
    w g b x = wForm (ms g x) (ms b x)
  bGauge_eq {h} (hh : IsSymmAt h x) :
    bGauge g h x = bForm (ms g x) (ms h x)
  symD_nice {v} (hv : niceV v x) : IsSymmAt (symD g v) x

  red_nice {b v} (hb : IsMetricAt b x) (hv : niceV v x) : IsSymmAt (red g b v) x
  red_eq {b v} (hb : IsMetricAt b x) (hv : niceV v x) :
    red g b v x = redForm (ms g x) (ms b x) + symForm (ms g x) (vs v x)

  redDen_nice (Λ : E) {μ b v} (hμ : nice μ x) (hb : IsMetricAt b x) (hv : niceV v x) :
    IsSymmAt (redDen Λ μ g b v) x
  redDen_eq (Λ μ b v) :
    redDen Λ μ g b v x = (2 * μ x) •
      EE.raise (g x)⁻¹ (EE.rev (g x) (g x)⁻¹ (red g b v x) + Λ • g x)

  Vect_nice {v} (hv : niceV v x) : niceV (Vect g v) x
  Vect_eq {v} (hv : niceV v x) :
    Vect g v x = (2 : E) • bGauge g (symD g v) x
  Vect_wave {v} (hv : niceV v x) :
    Vect g v x = waveCov g v x + ricci g x *ᵥ ((g x)⁻¹ *ᵥ v x)
  gauge_div {μ v} (hμ : IsVolumeAt g μ x) (hv : niceV v x) :
    divDen g (gaugeDen μ g v) x = μ x • ((g x)⁻¹ *ᵥ Vect g v x)

  Lich_nice {h} (hh : IsSymmAt h x) : IsSymmAt (Lich g h) x
  Lich_eq {h} (hh : IsSymmAt h x) :
    Lich g h x = (-2 : E) • (linRicci g h x - symD g (bGauge g h) x)
  app_eq {h} (hh : IsSymmAt h x) (h0 : ricci g x = 0) :
    linEinstein 0 g h x - EE.rev (g x) (g x)⁻¹ (symD g (bGauge g h) x) =
      (-half : E) • EE.rev (g x) (g x)⁻¹ (Lich g h x)
  constraint {h} (hh : IsSymmAt h x) (h0 : ricci g =ᶠ[hood x] 0) :
    Vect g (bGauge g h) x = bGauge g (Lich g h) x

/-- Natural transformations of the field operators. Here `g'` agrees as a germ with
the chart pullback of `g`. -/
structure Cov (f : Vec ι F → Vec ι F) (x : Vec ι F)
    (g g' : Vec ι F → Mx ι E) : Prop where
  w_pull {b b'} (hb : IsMetricAt b (f x))
    (eb : b' =ᶠ[hood x] pull f b) :
    w g' b' x = pullOne f (w g b) x
  bGauge_pull {h h'} (hh : IsSymmAt h (f x))
    (eh : h' =ᶠ[hood x] pull f h) :
    bGauge g' h' x = pullOne f (bGauge g h) x
  symD_pull {v v'} (hv : niceV v (f x))
    (ev : v' =ᶠ[hood x] pullOne f v) :
    symD g' v' x = pull f (symD g v) x

  red_pull {b v b' v'} (hb : IsMetricAt b (f x)) (hv : niceV v (f x))
    (eb : b' =ᶠ[hood x] pull f b) (ev : v' =ᶠ[hood x] pullOne f v) :
    red g' b' v' x = pull f (red g b v) x
  redDen_push {b v b' v'} (hb : IsMetricAt b (f x)) (hv : niceV v (f x))
    (eb : b' =ᶠ[hood x] pull f b) (ev : v' =ᶠ[hood x] pullOne f v)
    (Λ μ r) {μ' : Vec ι F → E} (hμ : μ' x = r * μ (f x)) :
    jac E f x * redDen Λ μ' g' b' v' x * (jac E f x)ᵀ =
      r • redDen Λ μ g b v (f x)

  Lich_pull {h h'} (hh : IsSymmAt h (f x))
    (eh : h' =ᶠ[hood x] pull f h) :
    Lich g' h' x = pull f (Lich g h) x
  Vect_pull {v v'} (hv : niceV v (f x))
    (ev : v' =ᶠ[hood x] pullOne f v) :
    Vect g' v' x = pullOne f (Vect g v) x

end Ell.Reduced

open Ell.Reduced

/-- Gauge identities in smooth coordinates. See `IsMetricAt.reduced` and
`IsChartAt.reduced`. -/
class Ell.GaugeTheory : Prop where
  facts {ι F E : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Spots F E]
    [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F]
    [City F] [Laws F F] [Laws F E]
    {g : Vec ι F → Mx ι E} {x}
    (hg : IsMetricAt g x) : Facts g x
  cov {ι F E : Type} [Fintype ι] [DecidableEq ι]
    [Field F] [Field E] [Algebra F E] [Streets F] [Spots F F] [Spots F E]
    [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F]
    [City F] [Laws F F] [Laws F E]
    {f x} (hf : IsChartAt f x)
    {g g' : Vec ι F → Mx ι E} (hg : IsMetricAt g (f x)) (eg : g' =ᶠ[hood x] pull f g) :
    Cov f x g g'

variable [LinearOrder F] [IsStrictOrderedRing F] [City F] [Laws F F] [Laws F E]
variable [Ell.GaugeTheory]

theorem EE.Spot.IsMetricAt.reduced {g : Vec ι F → Mx ι E} {x}
    (hg : IsMetricAt g x) : Facts g x :=
  Ell.GaugeTheory.facts hg

theorem EE.Spot.IsChartAt.reduced {f x} (hf : IsChartAt f x)
    {g g' : Vec ι F → Mx ι E} (hg : IsMetricAt g (f x)) (eg : g' =ᶠ[hood x] pull f g) :
    Cov f x g g' :=
  Ell.GaugeTheory.cov hf hg eg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
