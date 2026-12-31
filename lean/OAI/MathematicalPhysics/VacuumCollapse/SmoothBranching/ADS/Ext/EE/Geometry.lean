module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PlainSimp

/-!
# Geometry of fields

* Bianchi, action first variation, Lie covariance, and wave formulas for fields.
  These are transfers of the results with derivations (see `Theory`) via germs;
  for example `IsMetricAt.first_variation`.
* Volume compatibility.
* Pullback of divergence.
* Conformal formulas.
* Pullback of covariant Hessians.

See also the pointwise results, e.g. coordinate-change formulas in `Field`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE

set_option autoImplicit false

noncomputable section

section
namespace Spot

open Filter Cal Fiber
open scoped Matrix

variable {ι F E : Type} [Fintype ι] [DecidableEq ι]
variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Streets F] [Spots F F] [City F]
variable [Field E] [Algebra ℚ E] [Algebra F E] [Spots F E] [Laws F E]
variable {x : ι → F} {g h t : (ι → F) → Matrix ι ι E}
variable {v X : (ι → F) → ι → E} {μ z : (ι → F) → E}

/-! ## Regularity -/

theorem nice_lieCov (hv : niceV v x) (hh : niceM h x) :
    niceM (lieCov v h) x :=
  ((repV hv).lieCov (repM hh)).nice

theorem nice_lieDen (hv : niceV v x) (hh : niceM h x) :
    niceM (lieDen v h) x :=
  ((repV hv).lieDen (repM hh)).nice

namespace IsMetricAt

variable (hg : IsMetricAt g x)
include hg

theorem nice_christ (i j k : ι) :
    Cal.nice (fun y => christ g y i j k) x :=
  (hg.frame.christ i j k).nice

theorem nice_dChrist (i j k l : ι) :
    Cal.nice (fun y => dChrist g y i j k l) x :=
  (hg.frame.dChrist i j k l).nice

theorem nice_riemannUp (i j k l : ι) :
    Cal.nice (fun y => riemannUp g y i j k l) x :=
  (hg.frame.riemannUp i j k l).nice

theorem nice_riemann (i j k l : ι) :
    Cal.nice (fun y => riemann g y i j k l) x :=
  (hg.frame.riemann i j k l).nice

theorem nice_ricci :
    niceM (ricci g) x :=
  (hg.frame.ricci).nice

theorem nice_scalar :
    Cal.nice (scalar g) x :=
  (hg.frame.scalar).nice

theorem nice_einstein (Λ : E) :
    niceM (einstein Λ g) x :=
  (hg.frame.einstein Λ).nice

theorem nice_density (Λ : E) (hμ : Cal.nice μ x) :
    niceM (density Λ μ g) x :=
  (hg.frame.density Λ (rep hμ)).nice

theorem nice_lagr (Λ : E) (hμ : Cal.nice μ x) :
    Cal.nice (lagr Λ μ g) x :=
  (hg.frame.lagr Λ (rep hμ)).nice

theorem nice_linChrist (hh : niceM h x) (i j k : ι) :
    Cal.nice (fun y => linChrist g h y i j k) x :=
  (hg.frame.linChrist (repM hh) i j k).nice

theorem nice_linDChrist (hh : niceM h x) (i j k l : ι) :
    Cal.nice (fun y => linDChrist g h y i j k l) x :=
  (hg.frame.linDChrist (repM hh) i j k l).nice

theorem nice_linRiemannUp (hh : niceM h x) (i j k l : ι) :
    Cal.nice (fun y => linRiemannUp g h y i j k l) x :=
  (hg.frame.linRiemannUp (repM hh) i j k l).nice

theorem nice_linRicci (hh : niceM h x) :
    niceM (linRicci g h) x :=
  (hg.frame.linRicci (repM hh)).nice

theorem nice_linScalar (hh : niceM h x) :
    Cal.nice (linScalar g h) x :=
  (hg.frame.linScalar (repM hh)).nice

theorem nice_linEinstein (Λ : E) (hh : niceM h x) :
    niceM (linEinstein Λ g h) x :=
  (hg.frame.linEinstein Λ (repM hh)).nice

theorem nice_linDensity (Λ : E) (hμ : Cal.nice μ x) (hh : niceM h x) :
    niceM (linDensity Λ μ g h) x :=
  (hg.frame.linDensity Λ (rep hμ) (repM hh)).nice

theorem nice_linLagr (Λ : E) (hμ : Cal.nice μ x) (hh : niceM h x) :
    Cal.nice (linLagr Λ μ g h) x :=
  (hg.frame.linLagr Λ (rep hμ) (repM hh)).nice

theorem nice_boundary (hμ : Cal.nice μ x) (hh : niceM h x) :
    niceV (boundary μ g h) x :=
  (hg.frame.boundary (rep hμ) (repM hh)).nice

theorem nice_nabla (hh : niceM h x) (i : ι) :
    niceM (fun y => nabla g h y i) x :=
  (hg.frame.nabla (repM hh) i).nice

theorem nice_nablaCov (hv : niceV v x) (i j : ι) :
    Cal.nice (fun y => nablaCov g v y i j) x :=
  (hg.frame.nablaCov (repV hv) i j).nice

theorem nice_nablaVec (hv : niceV v x) (i j : ι) :
    Cal.nice (fun y => nablaVec g v y i j) x :=
  (hg.frame.nablaVec (repV hv) i j).nice

theorem nice_divCov (hh : niceM h x) :
    niceV (divCov g h) x :=
  (hg.frame.divCov (repM hh)).nice

theorem nice_divDen (hh : niceM h x) :
    niceV (divDen g h) x :=
  (hg.frame.divDen (repM hh)).nice

theorem nice_linRiemann (hh : niceM h x) (i j k l : ι) :
    Cal.nice (fun y => linRiemann g h y i j k l) x :=
  (hg.frame.linRiemann (repM hh) i j k l).nice

theorem nice_schouten :
    niceM (schouten g) x :=
  (hg.frame.schouten).nice

theorem nice_linSchouten (hh : niceM h x) :
    niceM (linSchouten g h) x :=
  (hg.frame.linSchouten (repM hh)).nice

theorem nice_weyl (i j k l : ι) :
    Cal.nice (fun y => weyl g y i j k l) x :=
  (hg.frame.weyl i j k l).nice

theorem nice_linWeyl (hh : niceM h x) (i j k l : ι) :
    Cal.nice (fun y => linWeyl g h y i j k l) x :=
  (hg.frame.linWeyl (repM hh) i j k l).nice

theorem nice_komar (hμ : Cal.nice μ x) (hv : niceV v x) :
    niceM (komar μ g v) x :=
  (hg.frame.komar (rep hμ) (repV hv)).nice

theorem nice_second (hh : niceM h x) (i j : ι) :
    niceM (fun y => second g h y i j) x :=
  (hg.frame.second (repM hh) i j).nice

theorem nice_secondCov (hv : niceV v x) (i j k : ι) :
    Cal.nice (fun y => secondCov g v y i j k) x :=
  (hg.frame.secondCov (repV hv) i j k).nice

theorem nice_wave (hh : niceM h x) :
    niceM (wave g h) x :=
  (hg.frame.wave (repM hh)).nice

theorem nice_waveCov (hv : niceV v x) :
    niceV (waveCov g v) x :=
  (hg.frame.waveCov (repV hv)).nice

theorem nice_hess (hz : Cal.nice z x) :
    niceM (hess g z) x :=
  (hg.frame.hess (rep hz)).nice

theorem nice_bGauge (hh : niceM h x) :
    niceV (bGauge g h) x :=
  (hg.frame.bGauge (repM hh)).nice

theorem nice_deform (hv : niceV v x) :
    niceM (deform g v) x :=
  (hg.frame.deform (repV hv)).nice

theorem nice_varDivCov (hh : niceM h x) (ht : niceM t x) :
    niceV (varDivCov g h t) x :=
  (hg.frame.varDivCov (repM hh) (repM ht)).nice

theorem nice_varDivDen (hh : niceM h x) (ht : niceM t x) :
    niceV (varDivDen g h t) x :=
  (hg.frame.varDivDen (repM hh) (repM ht)).nice

/-! ## Derivative of the connection -/

theorem D_christ (p i j k : ι) :
    D p (fun y => christ g y i j k) x = dChrist g x p i j k :=
  ((hg.frame.christ i j k).deriv p).eq (hg.frame.dChrist p i j k)
    ((coord x).deriv_christ hg.frame.isUnit_det p i j k)

theorem D_linChrist (hh : niceM h x) (p i j k : ι) :
    D p (fun y => linChrist g h y i j k) x = linDChrist g h x p i j k :=
  ((hg.frame.linChrist (repM hh) i j k).deriv p).eq (hg.frame.linDChrist (repM hh) p i j k)
    ((coord x).deriv_linChrist hg.frame.isUnit_det _ p i j k)

/-! ## Volumes -/

theorem isVolumeAt_of_sq (hμ : Cal.nice μ x)
    (he : ∀ᶠ y in hood x, μ y ^ 2 = (g y).det) :
    IsVolumeAt g μ x :=
  (hg.frame.isVolume_iff (rep hμ)).mp
    ((coord x).isVolume_of_sq hg.germMetric
      ((((rep hμ).pow 2).iff hg.frame.rep.det).mpr he))

theorem isVolumeAt_of_sq_neg (hμ : Cal.nice μ x)
    (he : ∀ᶠ y in hood x, μ y ^ 2 = -(g y).det) :
    IsVolumeAt g μ x :=
  (hg.frame.isVolume_iff (rep hμ)).mp
    ((coord x).isVolume_of_sq_neg hg.germMetric
      ((((rep hμ).pow 2).iff hg.frame.rep.det.neg).mpr he))

end IsMetricAt

section

variable [Algebra ℚ F] [Laws F F] {g : (ι → F) → Matrix ι ι F}

theorem IsMetricAt.isVolumeAt (hg : IsMetricAt g x) :
    IsVolumeAt g (vol g) x := by
  rcases lt_or_gt_of_ne hg.det_ne with h|h
  · refine hg.isVolumeAt_of_sq_neg hg.nice_vol ?_
    filter_upwards [hg.nice.det.neg.eventually_pos (neg_pos.mpr h)] with y hy
    rw [vol_sq, abs_of_neg (neg_pos.mp hy)]
  · refine hg.isVolumeAt_of_sq hg.nice_vol ?_
    filter_upwards [hg.nice.det.eventually_pos h] with y hy
    rw [vol_sq, abs_of_pos hy]

theorem IsMetricAt.D_vol (hg : IsMetricAt g x) (i : ι) :
    D i (vol g) x = linVol (vol g x) (g x)⁻¹ (dm g x i) :=
  hg.isVolumeAt.D_eq i

end

namespace Fiber

omit [LinearOrder F] [IsStrictOrderedRing F] [City F] [Algebra ℚ E]

theorem repSum {α : Type} [Fintype α] {a : α → Fiber x E} {f : α → (ι → F) → E}
    (h : ∀ i, Rep (a i) (f i)) :
    Rep (∑ i, a i) (fun y => ∑ i, f i y) :=
  Rep.sum h

end Fiber

namespace IsMetricAt

variable [Theory] (hg : IsMetricAt g x)
include hg

theorem germFacts : (coord x).Facts (germM x g) :=
  (coord x).facts hg.germMetric

/-! ## Bianchi identities -/

theorem bianchi (a i j k l : ι) :
    nablaFour g (riemann g) x a i j k l +
    nablaFour g (riemann g) x k i j l a +
    nablaFour g (riemann g) x l i j a k = 0 := by
  have r := hg.frame.nablaFour hg.frame.riemann
  exact (((r a i j k l).add (r k i j l a)).add (r l i j a k)).eq Rep.zero
    (hg.germFacts.bianchi ..)

theorem contracted_bianchi (j k l : ι) :
    ∑ a, ∑ b, (g x)⁻¹ a b * nablaFour g (riemann g) x a b j k l =
      nabla g (ricci g) x k j l - nabla g (ricci g) x l j k := by
  have r := hg.frame.nablaFour hg.frame.riemann
  have t := hg.frame.nabla hg.frame.ricci
  exact (repSum fun a => repSum fun b => (hg.frame.inv a b).mul (r a b j k l)).eq
    ((t k j l).sub (t l j k)) (hg.germFacts.contracted_bianchi ..)

theorem bGauge_ricci : bGauge g (ricci g) x = 0 :=
  (hg.frame.bGauge hg.frame.ricci).eq RepV.zero hg.germFacts.bGauge_ricci

variable (Λ : E)

theorem divCov_einstein :
    divCov g (einstein Λ g) x = 0 :=
  (hg.frame.divCov (hg.frame.einstein Λ)).eq RepV.zero
    (hg.germFacts.divCov_einstein (isConst_C x Λ))

theorem divDen_density (hμ : IsVolumeAt g μ x) :
    divDen g (density Λ μ g) x = 0 :=
  (hg.frame.divDen (hg.frame.density Λ hμ.rep)).eq RepV.zero
    (hg.germFacts.divDen_density (isConst_C x Λ) (hμ.germVolume hg))

theorem divCov_linEinstein (hh : IsSymmAt h x) :
    divCov g (linEinstein Λ g h) x = -varDivCov g h (einstein Λ g) x :=
  (hg.frame.divCov (hg.frame.linEinstein Λ hh.rep)).eq
    (hg.frame.varDivCov hh.rep (hg.frame.einstein Λ)).neg
    (hg.germFacts.divCov_linEinstein (isConst_C x Λ) hh.germSymm)

theorem divDen_linDensity (hμ : IsVolumeAt g μ x) (hh : IsSymmAt h x) :
    divDen g (linDensity Λ μ g h) x = -varDivDen g h (density Λ μ g) x :=
  (hg.frame.divDen (hg.frame.linDensity Λ hμ.rep hh.rep)).eq
    (hg.frame.varDivDen hh.rep (hg.frame.density Λ hμ.rep)).neg
    (hg.germFacts.divDen_linDensity (isConst_C x Λ) (hμ.germVolume hg) hh.germSymm)

/-! ## Divergence formulas -/

theorem divDen_raise (hμ : IsVolumeAt g μ x) (ht : niceM t x) :
    divDen g (fun y => μ y • raise (g y)⁻¹ (t y)) x =
      μ x • ((g x)⁻¹ *ᵥ divCov g t x) :=
  (hg.frame.divDen ((hg.frame.inv.raise (repM ht)).smul hμ.rep)).eq
    ((hg.frame.inv.mulVec (hg.frame.divCov (repM ht))).smul hμ.rep)
    (hg.germFacts.divDen_raise (hμ.germVolume hg) _)

theorem pair_lieCov (ht : IsSymmAt t x) (hX : niceV X x) :
    pair (t x) (lieCov X g x) =
      2 * (div (fun y => t y *ᵥ (g y *ᵥ X y)) x - divDen g t x ⬝ᵥ (g x *ᵥ X x)) := by
  have m := hg.frame.rep.mulVec (repV hX)
  exact (ht.rep.pair ((repV hX).lieCov hg.frame.rep)).eq
    (Rep.two.mul ((ht.rep.mulVec m).div.sub ((hg.frame.divDen ht.rep).dot m)))
    (hg.germFacts.pair_lieCov ht.germSymm _)

theorem torque (hμ : IsVolumeAt g μ x) (hX : niceV X x) :
    pair (density Λ μ g x) (lieCov X g x) =
      2 * div (fun y => density Λ μ g y *ᵥ (g y *ᵥ X y)) x := by
  have t := hg.frame.density Λ hμ.rep
  exact (t.pair ((repV hX).lieCov hg.frame.rep)).eq
    (Rep.two.mul (t.mulVec (hg.frame.rep.mulVec (repV hX))).div)
    (hg.germFacts.torque (isConst_C x Λ) (hμ.germVolume hg) _)

/-! ## Action -/

theorem first_variation (hμ : IsVolumeAt g μ x) (hh : IsSymmAt h x) :
    linLagr Λ μ g h x = pair (density Λ μ g x) (h x) + div (boundary μ g h) x :=
  (hg.frame.linLagr Λ hμ.rep hh.rep).eq
    (((hg.frame.density Λ hμ.rep).pair hh.rep).add (hg.frame.boundary hμ.rep hh.rep).div)
    (hg.germFacts.first_variation _ (hμ.germVolume hg) hh.germSymm)

/-! ## Lie variation -/

theorem linVol_lie (hμ : IsVolumeAt g μ x) (hX : niceV X x) :
    linVol (μ x) (g x)⁻¹ (lieCov X g x) = div (fun y => μ y • X y) x :=
  (hμ.rep.linVol hg.frame.inv ((repV hX).lieCov hg.frame.rep)).eq
    ((repV hX).smul hμ.rep).div (hg.germFacts.linVol_lie (hμ.germVolume hg) _)

theorem linRicci_lie (hX : niceV X x) :
    linRicci g (lieCov X g) x = lieCov X (ricci g) x :=
  (hg.frame.linRicci ((repV hX).lieCov hg.frame.rep)).eq
    ((repV hX).lieCov hg.frame.ricci) (hg.germFacts.linRicci_lie _)

theorem linScalar_lie (hX : niceV X x) :
    linScalar g (lieCov X g) x = X x ⬝ᵥ ds (scalar g) x :=
  (hg.frame.linScalar ((repV hX).lieCov hg.frame.rep)).eq
    ((repV hX).dot hg.frame.scalar.ds) (hg.germFacts.linScalar_lie _)

theorem linRiemann_lie (hX : niceV X x) :
    linRiemann g (lieCov X g) x = lieFour X (riemann g) x := by
  funext i j k l
  exact (hg.frame.linRiemann ((repV hX).lieCov hg.frame.rep) i j k l).eq
    ((repV hX).lieFour hg.frame.riemann i j k l)
    (congrArg (fun w => w i j k l) (hg.germFacts.linRiemann_lie _))

theorem linWeyl_lie (hX : niceV X x) :
    linWeyl g (lieCov X g) x = lieFour X (weyl g) x := by
  funext i j k l
  exact (hg.frame.linWeyl ((repV hX).lieCov hg.frame.rep) i j k l).eq
    ((repV hX).lieFour hg.frame.weyl i j k l)
    (congrArg (fun w => w i j k l) (hg.germFacts.linWeyl_lie _))

theorem linEinstein_lie (hX : niceV X x) :
    linEinstein Λ g (lieCov X g) x = lieCov X (einstein Λ g) x :=
  (hg.frame.linEinstein Λ ((repV hX).lieCov hg.frame.rep)).eq
    ((repV hX).lieCov (hg.frame.einstein Λ))
    (hg.germFacts.linEinstein_lie (isConst_C x Λ) _)

theorem linDensity_lie (hμ : IsVolumeAt g μ x) (hX : niceV X x) :
    linDensity Λ μ g (lieCov X g) x = lieDen X (density Λ μ g) x :=
  (hg.frame.linDensity Λ hμ.rep ((repV hX).lieCov hg.frame.rep)).eq
    ((repV hX).lieDen (hg.frame.density Λ hμ.rep))
    (hg.germFacts.linDensity_lie (isConst_C x Λ) (hμ.germVolume hg) _)

theorem linLagr_lie (hμ : IsVolumeAt g μ x) (hX : niceV X x) :
    linLagr Λ μ g (lieCov X g) x = div (fun y => lagr Λ μ g y • X y) x :=
  (hg.frame.linLagr Λ hμ.rep ((repV hX).lieCov hg.frame.rep)).eq
    ((repV hX).smul (hg.frame.lagr Λ hμ.rep)).div
    (hg.germFacts.linLagr_lie (isConst_C x Λ) (hμ.germVolume hg) _)

theorem boundary_lie (hμ : IsVolumeAt g μ x) (hX : niceV X x) (i : ι) :
    boundary μ g (lieCov X g) x i =
      lagr Λ μ g x * X x i - 2 * (density Λ μ g x *ᵥ (g x *ᵥ X x)) i +
        ∑ a, dm (komar μ g X) x a a i := by
  have v := repV hX
  have l := (hg.frame.lagr Λ hμ.rep).mul (v i)
  have t := (hg.frame.density Λ hμ.rep).mulVec (hg.frame.rep.mulVec v)
  have d := repSum fun a => (hg.frame.komar hμ.rep v).dm a a i
  exact (hg.frame.boundary hμ.rep (v.lieCov hg.frame.rep) i).eq
    ((l.sub (Rep.two.mul (t i))).add d) (hg.germFacts.boundary_lie _ (hμ.germVolume hg) _ i)

/-! ## Commutators and wave formulas -/

theorem secondCov_comm (hv : niceV v x) (i j k : ι) :
    secondCov g v x i j k - secondCov g v x j i k =
      -∑ a, riemannUp g x a k i j * v x a := by
  have s := hg.frame.secondCov (repV hv)
  exact ((s i j k).sub (s j i k)).eq
    (repSum fun a => (hg.frame.riemannUp a k i j).mul (repV hv a)).neg
    (hg.germFacts.secondCov_comm _ i j k)

theorem second_comm (hh : niceM h x) (i j k l : ι) :
    second g h x i j k l - second g h x j i k l =
      -∑ a, (riemannUp g x a k i j * h x a l + riemannUp g x a l i j * h x k a) := by
  have s := hg.frame.second (repM hh)
  have r := hg.frame.riemannUp
  exact ((s i j k l).sub (s j i k l)).eq
    (repSum fun a =>
      ((r a k i j).mul (repM hh a l)).add ((r a l i j).mul (repM hh k a))).neg
    (hg.germFacts.second_comm _ i j k l)

theorem bGauge_eq (hh : niceM h x) :
    bGauge g h x = divCov g h x - (half : E) • ds (fun y => pair (g y)⁻¹ (h y)) x :=
  (hg.frame.bGauge (repM hh)).eq
    ((hg.frame.divCov (repM hh)).sub ((hg.frame.inv.pair (repM hh)).ds.smul Rep.half))
    (hg.germFacts.bGauge_eq _)

theorem lieCov_eq (hX : niceV X x) :
    lieCov X g x = deform g (fun y => g y *ᵥ X y) x :=
  ((repV hX).lieCov hg.frame.rep).eq
    (hg.frame.deform (hg.frame.rep.mulVec (repV hX)))
    (hg.germFacts.lieCov_eq _)

theorem bGauge_deform (hv : niceV v x) :
    bGauge g (deform g v) x = waveCov g v x + ricci g x *ᵥ ((g x)⁻¹ *ᵥ v x) :=
  (hg.frame.bGauge (hg.frame.deform (repV hv))).eq
    ((hg.frame.waveCov (repV hv)).add (hg.frame.ricci.mulVec (hg.frame.inv.mulVec (repV hv))))
    (hg.germFacts.bGauge_deform _)

end IsMetricAt

namespace Fiber.Frame

variable {G H : Matrix ι ι (Fiber x E)}

theorem christ_nabla (hg : Frame G g) (hh : RepM H h) (i j k : ι) :
    Rep (EE.christ G⁻¹ ((coord x).nabla G H) i j k)
      (fun y => EE.christ (g y)⁻¹ (Spot.nabla g h y) i j k) :=
  (rel x).christ_pi (p := 0) hg.inv (hg.nabla hh) i j k

theorem ricciAct (hg : Frame G g) (hh : RepM H h) :
    RepM (ricciAct G⁻¹ ((coord x).ricci G) H)
      (fun y => ricciAct (g y)⁻¹ (Spot.ricci g y) (h y)) :=
  ((hg.ricci.mul hg.inv).mul hh).add ((hh.mul hg.inv).mul hg.ricci)

theorem riemannAct (hg : Frame G g) (hh : RepM H h) :
    RepM (riemannAct G⁻¹ ((coord x).riemann G) H)
      (fun y => riemannAct (g y)⁻¹ (Spot.riemann g y) (h y)) :=
  fun i j =>
    repSum fun a => repSum fun b => (hg.riemann i a j b).mul (hg.inv.raise hh a b)

end Fiber.Frame

namespace IsMetricAt

variable [Theory] (hg : IsMetricAt g x) (hh : IsSymmAt h x)
include hg hh

theorem linChrist_eq : linChrist g h x = EE.christ (g x)⁻¹ (nabla g h x) := by
  funext i j k
  exact (hg.frame.linChrist hh.rep i j k).eq (hg.frame.christ_nabla hh.rep i j k)
    (congrArg (fun w => w i j k) (hg.germFacts.linChrist_eq hh.germSymm))

theorem linRicci_wave :
    (2 : E) • linRicci g h x =
      -wave g h x + deform g (bGauge g h) x +
        ricciAct (g x)⁻¹ (ricci g x) (h x) -
          (2 : E) • riemannAct (g x)⁻¹ (riemann g x) (h x) := by
  have a := (hg.frame.wave hh.rep).neg.add (hg.frame.deform (hg.frame.bGauge hh.rep))
  exact ((hg.frame.linRicci hh.rep).smul Rep.two).eq
    ((a.add (hg.frame.ricciAct hh.rep)).sub ((hg.frame.riemannAct hh.rep).smul Rep.two))
    (hg.germFacts.linRicci_wave hh.germSymm)

end IsMetricAt

/-! ## Densities under change of coordinates

As in `Field`, we transform with determinant (not absolute value).
-/

section

variable [Laws F F] {f : (ι → F) → ι → F}

omit [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F] [City F] in
theorem IsChartAt.frame (hf : IsChartAt f x) :
    Frame (germM x (jac E f)) (jac E f) :=
  Fiber.frame (nice_jac E hf.nice) (hf.det_jac_ne E)

theorem IsChartAt.germJac (hf : IsChartAt f x) :
    (coord (f x)).Jac (coord x) (Fiber.comp hf.nice) (germM x (jac E f)) :=
  hf.frame.rep.isJac hf

namespace Fiber

variable {G : Matrix ι ι (Fiber (f x) E)}

omit [Algebra ℚ E] in
theorem RepM.pull (hg : RepM G g) (hf : IsChartAt f x) :
    RepM (EE.pull (germM x (jac E f)) (G.map (Fiber.comp hf.nice))) (pull f g) :=
  (hf.frame.rep.transpose.mul (hg.comp hf.nice)).mul hf.frame.rep

theorem RepM.pullDen (hg : RepM G g) (hf : IsChartAt f x) :
    let J := germM x (jac E f)
    RepM (J.det • (J⁻¹ * G.map (Fiber.comp hf.nice) * (J⁻¹)ᵀ)) (pullDen f g) :=
  ((hf.frame.inv.mul (hg.comp hf.nice)).mul hf.frame.inv.transpose).smul hf.frame.rep.det

omit [Algebra ℚ E] [Laws F F] in
theorem RepV.comp {V : ι → Fiber (f x) E} (hv : RepV V v) (hf : niceV f x) :
    RepV (fun i => Fiber.comp hf (V i)) (fun y => v (f y)) :=
  fun i => (hv i).comp hf

omit [Algebra ℚ E] in
theorem Frame.pull (hg : Frame G g) (hf : IsChartAt f x) :
    Frame (EE.pull (germM x (jac E f)) (G.map (Fiber.comp hf.nice))) (pull f g) := by
  refine ⟨hg.rep.pull hf, ?_⟩
  rw [pull_det]
  exact mul_ne_zero (pow_ne_zero _ (hf.det_jac_ne E)) hg.det_ne

end Fiber

variable [Theory]

theorem IsVolumeAt.pull (hμ : IsVolumeAt g μ (f x))
    (hg : IsMetricAt g (f x)) (hf : IsChartAt f x) :
    IsVolumeAt (pull f g) (fun y => (jac E f y).det * μ (f y)) x :=
  ((hg.frame.pull hf).isVolume_iff (hf.frame.rep.det.mul (hμ.rep.comp hf.nice))).mp
    ((hf.germJac.jacFacts hg.germMetric).isVolume (hμ.germVolume hg))

namespace IsChartAt

variable (hf : IsChartAt f x) (hg : IsMetricAt g (f x)) (ht : niceM t (f x))
include hf hg ht

theorem divDen_push :
    jac E f x *ᵥ divDen (pull f g) (pullDen f t) x =
      (jac E f x).det • divDen g t (f x) := by
  have s := repM ht
  exact (hf.frame.rep.mulVec ((hg.frame.pull hf).divDen (s.pullDen hf))).eq
    (((hg.frame.divDen s).comp hf.nice).smul hf.frame.rep.det)
    ((hf.germJac.jacFacts hg.germMetric).divDen_pull _)

theorem divDen_pull :
    divDen (pull f g) (pullDen f t) x =
      (jac E f x).det • ((jac E f x)⁻¹ *ᵥ divDen g t (f x)) :=
  vec_eq_of_push (hf.det_jac_ne E).isUnit (hf.divDen_push hg ht)

end IsChartAt

end

/-! ## Conformal change

See also the pointwise formulas `WeightFacts`.
-/

/-- Conformal scaling by $z^{-2}$. -/
def scale (z : (ι → F) → E) (g : (ι → F) → Matrix ι ι E) (x : ι → F) : Matrix ι ι E :=
  (z x)⁻¹ ^ 2 • g x

namespace Fiber

omit [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem germ_inv (hz : Cal.nice z x) (hn : z x ≠ 0) :
    germ x z * germ x (fun y => (z y)⁻¹) = 1 :=
  (((rep hz).mul (rep (hz.inv hn))).iff Rep.one).mpr
    ((hz.eventually_ne hn).mono fun _ h => mul_inv_cancel₀ h)

theorem RepM.scale {G : Matrix ι ι (Fiber x E)}
    (hg : RepM G g) (hz : Cal.nice z x) (hn : z x ≠ 0) :
    RepM (germ x (fun y => (z y)⁻¹) ^ 2 • G) (scale z g) :=
  hg.smul ((rep (hz.inv hn)).pow 2)

end Fiber

section

omit [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F] [City F]
variable (hz : Cal.nice z x) (hn : z x ≠ 0)
include hz hn

theorem IsMetricAt.scale (hg : IsMetricAt g x) :
    IsMetricAt (scale z g) x :=
  hg.smul ((hz.inv hn).pow _) (pow_ne_zero _ (inv_ne_zero hn))

theorem Fiber.Frame.scale {G : Matrix ι ι (Fiber x E)}
    (hg : Frame G g) :
    Frame (germ x (fun y => (z y)⁻¹) ^ 2 • G) (scale z g) := by
  refine ⟨hg.rep.scale hz hn, ?_⟩
  rw [Spot.scale, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero hn))) hg.det_ne

omit hz [Field F] [Algebra F E] [Streets F] [Spots F F] [Spots F E] [Laws F E] in
theorem inv_scale (g : (ι → F) → Matrix ι ι E) :
    (scale z g x)⁻¹ = z x ^ 2 • (g x)⁻¹ := by
  rw [scale, inv_smul (pow_ne_zero _ (inv_ne_zero hn)), inv_pow, inv_inv]

end

section

variable (hz : Cal.nice z x) (hn : z x ≠ 0) (hg : niceM g x)
include hz hn hg

theorem dm_scale :
    dm (scale z g) x = (z x)⁻¹ ^ 3 • weightOne z g x := by
  funext i
  have r := repM hg
  exact ((r.scale hz hn).dm i).eq
    (((rep hz).weightOne r i).smul ((rep (hz.inv hn)).pow 3))
    (congrFun ((coord x).dm_scale (germ_inv hz hn) _) i)

theorem ddm_scale :
    ddm (scale z g) x = (z x)⁻¹ ^ 4 • weightTwo z g x := by
  funext i j
  have r := repM hg
  exact ((r.scale hz hn).ddm i j).eq
    (((rep hz).weightTwo r i j).smul ((rep (hz.inv hn)).pow 4))
    (congrFun (congrFun ((coord x).ddm_scale (germ_inv hz hn) _) i) j)

section

omit hz hn hg [Fintype ι] [DecidableEq ι] [Field F] [LinearOrder F]
  [IsStrictOrderedRing F] [Streets F] [City F] [Spots F F]
  [Spots F E] [Algebra ℚ E] [Algebra F E] [Laws F E]

private theorem invSq {a : E} (ha : a ≠ 0) :
    a⁻¹ ^ 2 * a ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ ha, one_pow]

private theorem invSq' {a : E} (ha : a ≠ 0) :
    a ^ 2 * a⁻¹ ^ 2 = 1 := by rw [mul_comm, invSq ha]

private theorem cube (a : E) : a ^ 3 = a ^ 2 * a := pow_succ _ _
private theorem fourth (a : E) : a ^ 4 = a ^ 2 * a ^ 2 := pow_add a 2 2

end

theorem christ_scale :
    christ (scale z g) x = (z x)⁻¹ • EE.christ (g x)⁻¹ (weightOne z g x) := by
  rw [christ, inv_scale hn, dm_scale hz hn hg, cube, christ_rescale (invSq hn)]

theorem riemann_scale :
    riemann (scale z g) x =
      (z x)⁻¹ ^ 4 • EE.riemann (g x) (g x)⁻¹ (weightOne z g x) (weightTwo z g x) := by
  rw [riemann, inv_scale hn, dm_scale hz hn hg, ddm_scale hz hn hg, scale, cube, fourth,
    riemann_rescale (invSq hn)]

theorem ricci_scale :
    ricci (scale z g) x =
      (z x)⁻¹ ^ 2 • EE.ricci (g x)⁻¹ (weightOne z g x) (weightTwo z g x) := by
  rw [ricci, inv_scale hn, dm_scale hz hn hg, ddm_scale hz hn hg, cube, fourth,
    ricci_rescale (invSq hn)]

theorem scalar_scale :
    scalar (scale z g) x = EE.scalar (g x)⁻¹ (weightOne z g x) (weightTwo z g x) := by
  rw [scalar, inv_scale hn, dm_scale hz hn hg, ddm_scale hz hn hg, cube, fourth,
    scalar_rescale (invSq hn), invSq' hn, one_mul]

theorem einstein_scale (Λ : E) :
    einstein Λ (scale z g) x =
      (z x)⁻¹ ^ 2 • EE.einstein Λ (g x) (g x)⁻¹ (weightOne z g x) (weightTwo z g x) := by
  rw [einstein, inv_scale hn, dm_scale hz hn hg, ddm_scale hz hn hg, scale, cube, fourth,
    ← einstein_rescale (invSq hn), invSq' hn, one_mul]

theorem density_scale (Λ : E) (μ : (ι → F) → E) :
    density Λ μ (scale z g) x =
      z x ^ 2 • EE.density Λ (μ x) (g x) (g x)⁻¹ (weightOne z g x) (weightTwo z g x) := by
  rw [density, inv_scale hn, dm_scale hz hn hg, ddm_scale hz hn hg, scale, cube, fourth]
  have e := density_rescale (invSq hn) (z x)⁻¹ 1 Λ (μ x) (g x) (g x)⁻¹
    (weightOne z g x) (weightTwo z g x)
  rwa [invSq' hn, one_mul, one_mul, one_mul, sq (z x ^ 2), mul_assoc, invSq' hn, mul_one] at e

variable (hh : niceM h x)
include hh

theorem linChrist_scale :
    linChrist (scale z g) (scale z h) x =
      (z x)⁻¹ • EE.linChrist (g x)⁻¹ (weightOne z g x) (h x) (weightOne z h x) := by
  rw [linChrist, inv_scale hn, dm_scale hz hn hg, dm_scale hz hn hh, scale, cube,
    linChrist_rescale (invSq hn)]

theorem linRicci_scale :
    linRicci (scale z g) (scale z h) x =
      (z x)⁻¹ ^ 2 • EE.linRicci (g x)⁻¹ (weightOne z g x) (weightTwo z g x)
        (h x) (weightOne z h x) (weightTwo z h x) := by
  rw [linRicci, inv_scale hn, dm_scale hz hn hg, ddm_scale hz hn hg, dm_scale hz hn hh,
    ddm_scale hz hn hh, scale, cube, fourth, linRicci_rescale (invSq hn)]

theorem boundary_scale (μ : (ι → F) → E) :
    boundary μ (scale z g) (scale z h) x =
      z x • EE.boundary (μ x) (g x)⁻¹ (weightOne z g x) (h x) (weightOne z h x) := by
  rw [boundary, inv_scale hn, dm_scale hz hn hg, dm_scale hz hn hh, scale, cube]
  have e := boundary_rescale (invSq hn) (z x)⁻¹ 1 (μ x) (g x)⁻¹ (weightOne z g x)
    (h x) (weightOne z h x)
  have p : z x ^ 2 * (z x)⁻¹ = z x := by rw [sq, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rwa [one_mul, one_mul, p] at e

end

def conformalTerm (z : (ι → F) → E) (g : (ι → F) → Matrix ι ι E) (x : ι → F) :
    Matrix ι ι E :=
  z x • hess g z x - (half * (ds z x ⬝ᵥ ((g x)⁻¹ *ᵥ ds z x))) • g x

section

variable [Theory] (hz : Cal.nice z x) (hn : z x ≠ 0) (hg : IsMetricAt g x)
include hz hg

theorem weightFacts :
    WeightFacts (z x) (ds z x) (dds z x) (g x) (dm g x) (ddm g x)
      (weightOne z g x) (weightTwo z g x) :=
  hg.jet.weightFacts _ _ (dds_isSymm hz)

include hn

theorem christ_conformal (i j k : ι) :
    z x * christ (scale z g) x i j k =
      z x * christ g x i j k -
        (1 : Matrix ι ι E) i j * ds z x k - (1 : Matrix ι ι E) i k * ds z x j +
        g x j k * ((g x)⁻¹ *ᵥ ds z x) i := by
  simp only [christ_scale hz hn hg.nice, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hn]
  exact (weightFacts hz hg).christ_weight i j k

theorem riemann_conformal :
    z x ^ 4 • riemann (scale z g) x =
      z x ^ 2 • riemann g x + kul (g x) (conformalTerm z g x) := by
  rw [riemann_scale hz hn hg.nice, smul_smul, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_smul]
  exact (weightFacts hz hg).riemann_weight

theorem ricci_conformal :
    z x ^ 2 • ricci (scale z g) x =
      z x ^ 2 • ricci g x + ((Fintype.card ι : E) - 2) • conformalTerm z g x +
        pair (g x)⁻¹ (conformalTerm z g x) • g x := by
  rw [ricci_scale hz hn hg.nice, smul_smul, invSq' hn, one_smul]
  exact (weightFacts hz hg).ricci_weight

theorem einstein_conformal (hd : Fintype.card ι = 4) (Λ : E) :
    z x ^ 2 • einstein Λ (scale z g) x =
      z x ^ 2 • einstein 0 g x + (2 : E) • conformalTerm z g x +
        (Λ - 2 * pair (g x)⁻¹ (conformalTerm z g x)) • g x := by
  rw [einstein_scale hz hn hg.nice, smul_smul, invSq' hn, one_smul]
  exact (weightFacts hz hg).einstein_weight hd Λ

theorem isVolumeAt_scale (hμ : IsVolumeAt g μ x) :
    IsVolumeAt (scale z g) (fun y => (z y)⁻¹ ^ Fintype.card ι * μ y) x :=
  ((hg.frame.scale hz hn).isVolume_iff (((rep (hz.inv hn)).pow _).mul hμ.rep)).mp
    (((coord x).scaleFacts hg.germMetric (germ_inv hz hn)).isVolume (hμ.germVolume hg))

theorem weyl_scale (hd : Fintype.card ι = 4) :
    weyl (scale z g) x = (z x)⁻¹ ^ 2 • weyl g x := by
  have e := ((coord x).scaleFacts hg.germMetric (germ_inv hz hn)).weyl_scale hd
  funext i j k l
  exact ((hg.frame.scale hz hn).weyl i j k l).eq
    (((rep (hz.inv hn)).pow 2).mul (hg.frame.weyl i j k l))
    (congrArg (fun r => r i j k l) e)

theorem linWeyl_scale (hd : Fintype.card ι = 4) (hh : IsSymmAt h x) :
    linWeyl (scale z g) (scale z h) x = (z x)⁻¹ ^ 2 • linWeyl g h x := by
  have e := ((coord x).scaleFacts hg.germMetric (germ_inv hz hn)).linWeyl_scale hd hh.germSymm
  funext i j k l
  exact ((hg.frame.scale hz hn).linWeyl (hh.rep.scale hz hn) i j k l).eq
    (((rep (hz.inv hn)).pow 2).mul (hg.frame.linWeyl hh.rep i j k l))
    (congrArg (fun r => r i j k l) e)

end

end Spot
end

/-! ## Hessian of a curvature-like tensor -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
open scoped PlainSimp TensorRing.Gen

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

section

omit [DecidableEq ι]

variable (J : Matrix ι ι R)

theorem kul_pull (g h : Matrix ι ι R) :
    kul (pull J g) (pull J h) = pullFour J (kul g h) := by
  funext i j k l
  plain simp only [pullFour, kul, pull, Matrix.mul_apply, Matrix.transpose_apply]
  tensor_ring over ℚ

omit [Algebra ℚ R]

variable (W X : ι → ι → ι → ι → R)

theorem pullFour_add :
    pullFour J (W + X) = pullFour J W + pullFour J X := by
  funext i j k l
  plain simp only [pullFour, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pullFour_smul (r : R) :
    pullFour J (r • W) = r • pullFour J W := by
  funext i j k l
  plain simp only [pullFour, Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, Finset.mul_sum]

theorem pullFive_apply (V : ι → ι → ι → ι → ι → R) (i j k l m : ι) :
    pullFive J V i j k l m =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, J a i * J b j * J c k * J d l * J e m * V a b c d e := by
  plain simp only [pullFive, pullFour, Finset.mul_sum, mul_assoc]

theorem pullSix_apply (V : ι → ι → ι → ι → ι → ι → R) (i j k l m n : ι) :
    pullSix J V i j k l m n =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        J a i * J b j * J c k * J d l * J e m * J f n * V a b c d e f := by
  plain simp only [pullSix, pullFive_apply, Finset.mul_sum, mul_assoc]

end

namespace CoordD

section

variable (D : CoordD ι R) (g : Matrix ι ι R)

def nablaFive (V : ι → ι → ι → ι → ι → R) (a b i j k l : ι) : R :=
  D.nablaFour g (V b) a i j k l - ∑ c, D.christ g c a b * V c i j k l

def secondFour (W : ι → ι → ι → ι → R) : ι → ι → ι → ι → ι → ι → R :=
  D.nablaFive g (D.nablaFour g W)

end

namespace Jac

variable [Theory]
variable {D : CoordD ι R} {D' : CoordD ι S} {φ : R →+* S}
variable {J : Matrix ι ι S} {g : Matrix ι ι R}
variable (hJ : D.Jac D' φ J) (hg : IsMetric g)
include hJ hg

theorem deriv_J (j i k : ι) :
    D' j (J i k) =
      (∑ a, J i a * D'.christ (pull J (g.map φ)) a j k) -
        ∑ b, ∑ c, J b j * J c k * φ (D.christ g i b c) := by
  rw [(hJ.jacFacts hg).christ_pull, add_sub_cancel_left]
  rfl

theorem nablaFour_pull (W : ι → ι → ι → ι → R) :
    D'.nablaFour (pull J (g.map φ)) (pullFour J (fun i j k l => φ (W i j k l))) =
      pullFive J (fun a i j k l => φ (D.nablaFour g W a i j k l)) := by
  funext a i j k l
  plain simp only [pullFive, pullFour, nablaFour, EE.nablaFour, dFour, map_sum, map_sub,
    map_add, map_mul, Derivation.leibniz, hJ.deriv_J hg, hJ.chain]
  tensor_ring over ℚ

theorem nablaFive_pull (V : ι → ι → ι → ι → ι → R) :
    D'.nablaFive (pull J (g.map φ)) (pullFive J (fun b i j k l => φ (V b i j k l))) =
      pullSix J (fun a b i j k l => φ (D.nablaFive g V a b i j k l)) := by
  funext a b i j k l
  plain simp only [pullSix, pullFive, pullFour, nablaFive, nablaFour, EE.nablaFour, dFour, map_sum,
    map_sub, map_add, map_mul, Derivation.leibniz, hJ.deriv_J hg, hJ.chain]
  tensor_ring over ℚ

theorem secondFour_pull (W : ι → ι → ι → ι → R) :
    D'.secondFour (pull J (g.map φ)) (pullFour J (fun i j k l => φ (W i j k l))) =
      pullSix J (fun a b i j k l => φ (D.secondFour g W a b i j k l)) := by
  rw [secondFour, hJ.nablaFour_pull hg, hJ.nablaFive_pull hg]
  rfl

end Jac
end CoordD

end

namespace Spot

open Filter Cal Fiber

variable {F E : Type}
variable [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable [Streets F] [Spots F F] [City F]
variable [Field E] [Algebra ℚ E] [Algebra F E] [Spots F E] [Laws F E]
variable {x : ι → F} {g : (ι → F) → Matrix ι ι E}
variable {w : (ι → F) → ι → ι → ι → ι → E}

abbrev niceFour (w : (ι → F) → ι → ι → ι → ι → E) (x : ι → F) :=
  ∀ i j k l, nice (fun y => w y i j k l) x

namespace Fiber

abbrev RepFour (W : ι → ι → ι → ι → Fiber x E) (w : (ι → F) → ι → ι → ι → ι → E) :=
  ∀ i j k l, Rep (W i j k l) (fun y => w y i j k l)

abbrev RepFive (V : ι → ι → ι → ι → ι → Fiber x E) (v : (ι → F) → ι → ι → ι → ι → ι → E) :=
  ∀ a, RepFour (V a) (fun y => v y a)

abbrev RepSix (U : ι → ι → ι → ι → ι → ι → Fiber x E)
    (u : (ι → F) → ι → ι → ι → ι → ι → ι → E) :=
  ∀ a, RepFive (U a) (fun y => u y a)

def germFour (x : ι → F) (w : (ι → F) → ι → ι → ι → ι → E)
    (i j k l : ι) : Fiber x E :=
  germ x (fun y => w y i j k l)

section

variable {W : ι → ι → ι → ι → Fiber x E}

section

omit [Algebra ℚ E] [LinearOrder F] [IsStrictOrderedRing F] [City F]

theorem repFour (hw : niceFour w x) : RepFour (germFour x w) w :=
  fun i j k l => rep (hw i j k l)

theorem RepFour.nice (hw : RepFour W w) : niceFour w x :=
  fun i j k l => (hw i j k l).nice

theorem RepFour.congr {w' : (ι → F) → ι → ι → ι → ι → E}
    (hw : RepFour W w) (e : w =ᶠ[hood x] w') : RepFour W w' :=
  fun i j k l => (hw i j k l).congr (e.mono fun _ h => congrArg (fun r => r i j k l) h)

end

namespace Frame

variable {G : Matrix ι ι (Fiber x E)}

omit [Algebra ℚ E] in
theorem congr {g' : (ι → F) → Matrix ι ι E}
    (hg : Frame G g) (e : g =ᶠ[hood x] g') : Frame G g' :=
  ⟨hg.rep.congr e, by rw [← hood_self e]; exact hg.det_ne⟩

theorem nablaFive {V : ι → ι → ι → ι → ι → Fiber x E}
    {v : (ι → F) → ι → ι → ι → ι → ι → E}
    (hg : Frame G g) (hv : RepFive V v) :
    RepSix ((coord x).nablaFive G V) (nablaFive g v) := by
  intro a b i j k l
  exact (hg.nablaFour (hv b) a i j k l).sub
    (repSum fun c => (hg.christ c a b).mul (hv c i j k l))

theorem secondFour (hg : Frame G g) (hw : RepFour W w) :
    RepSix ((coord x).secondFour G W) (secondFour g w) :=
  hg.nablaFive (hg.nablaFour hw)

end Frame

end

section

variable [Laws F F] {f : (ι → F) → ι → F}
omit [Algebra ℚ E]

theorem repPullFour (hf : IsChartAt f x)
    {W : ι → ι → ι → ι → Fiber (f x) E} {w : (ι → F) → ι → ι → ι → ι → E}
    (hw : RepFour W w) :
    RepFour (pullFour (germM x (jac E f))
        (fun i j k l => Fiber.comp hf.nice (W i j k l)))
      (fun y => pullFour (jac E f y) (w (f y))) := by
  intro i j k l
  have h := (hf.frame (E := E)).rep
  exact repSum fun a => repSum fun b => repSum fun c => repSum fun d =>
    ((((h a i).mul (h b j)).mul (h c k)).mul (h d l)).mul ((hw a b c d).comp hf.nice)

theorem repPullFive (hf : IsChartAt f x)
    {W : ι → ι → ι → ι → ι → Fiber (f x) E} {w : (ι → F) → ι → ι → ι → ι → ι → E}
    (hw : RepFive W w) :
    RepFive (pullFive (germM x (jac E f))
        (fun a i j k l => Fiber.comp hf.nice (W a i j k l)))
      (fun y => pullFive (jac E f y) (w (f y))) := by
  intro a i j k l
  have h := (hf.frame (E := E)).rep
  exact repSum fun c => (h c a).mul (repPullFour hf (hw c) i j k l)

theorem repPullSix (hf : IsChartAt f x)
    {W : ι → ι → ι → ι → ι → ι → Fiber (f x) E} {w : (ι → F) → ι → ι → ι → ι → ι → ι → E}
    (hw : RepSix W w) :
    RepSix (pullSix (germM x (jac E f))
        (fun b a i j k l => Fiber.comp hf.nice (W b a i j k l)))
      (fun y => pullSix (jac E f y) (w (f y))) := by
  intro b a i j k l
  have h := (hf.frame (E := E)).rep
  exact repSum fun c => (h c b).mul (repPullFive hf (hw c) a i j k l)

end

end Fiber

theorem IsMetricAt.nice_nablaFour (hg : IsMetricAt g x) (hw : niceFour w x) (a : ι) :
    niceFour (fun y => nablaFour g w y a) x :=
  fun i j k l => (hg.frame.nablaFour (repFour hw) a i j k l).nice

theorem IsMetricAt.nice_secondFour (hg : IsMetricAt g x) (hw : niceFour w x) (a b : ι) :
    niceFour (fun y => secondFour g w y a b) x :=
  (hg.frame.secondFour (repFour hw) a b).nice

namespace IsChartAt

variable [Laws F F] {f : (ι → F) → ι → F}
variable (hf : IsChartAt f x)
include hf

omit [Algebra ℚ E] in
theorem nice_pullFour (hw : niceFour w (f x)) :
    niceFour (fun y => pullFour (jac E f y) (w (f y))) x :=
  (repPullFour hf (repFour hw)).nice

variable [Theory] {g' : (ι → F) → Matrix ι ι E} {w' : (ι → F) → ι → ι → ι → ι → E}
variable (hg : IsMetricAt g (f x)) (hw : niceFour w (f x))
variable (eg : g' =ᶠ[hood x] pull f g)
variable (ew : w' =ᶠ[hood x] (fun y => pullFour (jac E f y) (w (f y))))
include hg hw eg ew

theorem nablaFour_pull :
    nablaFour g' w' x = pullFive (jac E f x) (nablaFour g w (f x)) := by
  funext a i j k l
  have h := repFour hw
  have g₂ := (hg.frame.pull hf).congr eg.symm
  have w₂ := (repPullFour hf h).congr ew.symm
  exact (g₂.nablaFour w₂ a i j k l).eq
    (repPullFive hf (hg.frame.nablaFour h) a i j k l)
    (congrArg (fun r => r a i j k l) (hf.germJac.nablaFour_pull hg.germMetric _))

theorem secondFour_pull :
    secondFour g' w' x = pullSix (jac E f x) (secondFour g w (f x)) := by
  funext a b i j k l
  have h := repFour hw
  have g₂ := (hg.frame.pull hf).congr eg.symm
  have w₂ := (repPullFour hf h).congr ew.symm
  exact (g₂.secondFour w₂ a b i j k l).eq
    (repPullSix hf (hg.frame.secondFour h) a b i j k l)
    (congrArg (fun r => r a b i j k l) (hf.germJac.secondFour_pull hg.germMetric _))

end IsChartAt

end Spot

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE
