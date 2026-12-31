module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverTension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.LinTheorems

/-!
# Constraint wave

This file contributes:

* `Spot.c_src`: sharp bound on the source of the paraxial solve in this channel
  (oscillatory part of wave residual after subtracting the diagonal
  action on the constraint carrier field, up to sign);
* `Charge.cop_gap`: constraint wave operator comparison, parametrized
  by the size of tension (used here and also for auxiliary surgery).

Main ideas:

* The metric gradient changes in two tiers: differentiating a mean
  change costs W; differentiating the (smaller) carrier costs W².
  The same applies to the term under the divergence.
* Crucially, in the constraint operator drift this price is replaced
  by the much smaller price for **tension**, further improved at a fixed
  point. In the potential the cost in metric gradients is only linear.
  For these arguments we compare two settings (e.g. perturbed metric
  and background), using relative-price pairs `Match`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open scoped Dominance Est Price

open ER Filter Topology

open Phase

variable {P ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

variable {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {q : ℋ (P → State)} {x : ℋ (X 4)} {j : ℕ}

local notation "A" => (Fuse T p x)
local notation "ℓ" => (T.s.ℓ)
local notation "R" => (T.R)
local notation "d" => (T.s.dep x)
local notation "W" => (T.s.W R x)
local notation "F" => (fee T)

local notation "D" => (purse T x j)
local notation "Pu" => (pRad T x j)
local notation "B₀" => (hRad T x j)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a c r u : ℋ ℝ}

/-! ## Jet pair at a spot -/

variable (T p x) in
/-- Fused estimates of a pair at size a with their difference at `a * r`. -/
def Match (r : ℋ ℝ) (f : ℋ (Bool → P → CirclePt → E)) (a : ℋ ℝ) :=
  ∀ t : ℋ ℝ, ((A).atAngle t).Duo r (fun i z => f i z.1 z.2) a

local notation "M" => (Match T p x)

namespace Match

variable {f : ℋ (Bool → P → CirclePt → E)}

lemma one (h : M r f a) (i) : (A).J (f i) a := fun t => (h t).single i

lemma gap (h : M r f a) :
    (A).J (fun v z => f false v z - f true v z) (a * r) := fun t => (h t).gap

lemma intro (h : ∀ i, (A).J (f i) a)
    (hd : (A).J (fun v z => f false v z - f true v z) (a * r)) : M r f a :=
  fun t => .intro (fun i => h i t) (hd t)

lemma build (i) (h : (A).J (f i) a)
    (hd : (A).J (fun v z => f false v z - f true v z) (a * r))
    (small : T.K.g.Dom r 1) : M r f a := by
  refine intro ?_ hd
  have he := hd.mono (show T.K.g.Dom (a*r) a by dominance only [small])
  cases i
  · exact Bool.rec h ((h.sub he).equal (Ev.all fun _ _ => (sub_sub_cancel ..).symm))
  · exact Bool.rec ((he.add h).equal (Ev.all fun _ _ => (sub_add_cancel ..).symm)) h

lemma cast (h : M r f a) (ha : T.K.g.Dom a c) (hb : T.K.g.Dom (a*r) (c*u)) :
    M u f c := fun t => (h t).cast ha hb

lemma rel (h : M r f a) (hr : T.K.g.Dom r u) : M u f a :=
  h.cast .refl (hr.mul_left _)

end Match

/-- Perturbation and background (zero perturbation). -/
abbrev pairZero {E : Type} [Zero E] (f : ℋ E) : ℋ (Bool → E) := fork f 0

variable (q) in
abbrev alternatives : ℋ (Bool → P → CirclePt → Ten ℝ) :=
  pairZero (fun v => (q v).total)

local notation "Q" => (alternatives q)

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

lemma compare_bg (t : ℋ ℝ) :
    S.Compare (S.sky t) (fun i z => Q i z.1 z.2) Pu :=
  ⟨Bool.rec (S.total_zero.left t) .zero, (S.total_zero.pair t).gap⟩

lemma G_alt :
    M Pu (fun i v z => (g v).G' z.1 (Q i v z)) (F^2) :=
  fun t => (S.compare_bg t).G'

lemma U_alt :
    M Pu (fun i v z => (g v).U' z.1 (Q i v z)) (F^2) :=
  fun t => (S.compare_bg t).U'

lemma frozen_alt :
    M (Pu/d) (fun i v z => (g v).p' z.1 (Q i v z)) (F^3) :=
  fun t => (S.compare_bg t).p'

end Spot

namespace Site
variable (S : Site T p g x)
include S

/-- Differentiate with costs W (static term) and W² respectively. -/
lemma tier {u : ℋ (P → X 4 → E)} {h : ℋ (P → CirclePt → E)}
    (hu : (A).Base u a) (hh : (A).J h c)
    (hf : T.K.g.Dom (a*R*W) r) (hc : T.K.g.Dom (c*R*W^2) r) :
    (A).J (fun v => (g v).dD T.s (fun z => u v z.1 + h v z)) r := by
  refine (((S.dD_base hu).mono hf).add ((S.dD_bound hh).mono hc)).congr ?_
  evt [hu.lift.cat 1, hh.cat 1] with hu hh
  filter_upwards [hu, hh] with z hu hh
  exact dD_add _ _ hu hh

end Site

/-! ## Change in metric gradients

Gradient bill gp accounts for the two tiers, in units of depth-scaled
gradients. Need not be small. We want e.g. a connection change bound
at gp. Note raw scaled connection may grow like (1+gp), so take relative
price gp/(1+gp).
-/

variable (T x j) in
@[price_unfold] def gradientBill : ℋ ℝ :=
  Pu * W + B₀ * W^2

local notation "gp" => (gradientBill T x j)
local notation "rel" => (gp / (1+gp))

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

lemma dD_total :
    (A).J (fun v => (g v).dD T.s (q v).total) (R * gp) := by
  refine S.tier S.mean_metric S.h ?_ ?_ <;> dominance only [S.budget]

omit fι in
lemma gradient_rates : Ev (0 < gp) ∧ T.K.g.Dom Pu rel ∧ T.K.g.Dom rel 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> dominance only [S.budget]

lemma dD_alt :
    M rel (fun i v => (g v).dD T.s (Q i v)) (R * (1+gp)) := by
  refine .build true (Phase.J.zero.equal ?_) ((S.dD_total.mono ?_).equal ?_) S.gradient_rates.2.2
  · exact Ev.all fun _ _ => Tube.dD_const ..
  · dominance only [S.gradient_rates]
  · evt []
    intro v z
    change _ - (g v).dD T.s (fun _ => 0) z = _
    rw [Tube.dD_const, sub_zero]
    rfl

lemma slope_alt :
    M rel (fun i v => (g v).slope T.s (Q i v)) (R^5 * (1+gp) / d) := by
  have hf := S.frozen_alt.cast (c := F^3 * (1+gp) / d) (u := rel)
    (by dominance only [S.budget]) (by dominance only [S.budget])
  intro t
  unfold Tube.slope Tube.dp Box.Duo
  est_core [hf t, S.idep (S.sky t), S.put (S.sky t), S.dD_alt t]
  dominance only [S.budget]

lemma G_rel : M rel (fun i v z => (g v).G' z.1 (Q i v z)) (F^2) :=
  S.G_alt.rel S.gradient_rates.2.1

lemma U_rel : M rel (fun i v z => (g v).U' z.1 (Q i v z)) (F^2) :=
  S.U_alt.rel S.gradient_rates.2.1

lemma connection_alt :
    M rel (fun i v => (g v).connection T.s (Q i v)) (R^10 * (1+gp)) := by
  intro t
  unfold Tube.connection Box.Duo
  est_core [S.slope_alt t, S.G_rel t, S.U_rel t, S.dep (S.sky t), S.aux (S.sky t)]
  dominance only [S.budget]

lemma pot_alt {f : ℋ (P → CirclePt → X 4)} (hf : (A).J f a) :
    M rel (fun i v z => T.s.dep z.1 • (g v).potC T.s (Q i v) z (f v z))
      (a * (R^20 * (1+gp))) := by
  intro t
  unfold Tube.potC Box.Duo
  est_core [S.slope_alt t, S.G_rel t, S.U_rel t, S.dep (S.sky t),
    S.aux (S.sky t), S.daux (S.sky t), hf t]
  dominance only [S.budget]

end Spot

/-! ## Sensitivity of the constraint drift to the tension -/

/-- Price for tension change (unscaled); at least the metric cost. -/
structure Charge (_S : Spot T p g b q x j) (z : ℋ ℝ) : Prop where
  min : T.K.g.Dom Pu z
  max : T.K.g.Dom z 1
  tension : (A).J (fun v => (g v).tension T.s (q v).toFields) z

namespace Charge

variable [fι : Fintype ι] {S : Spot T p g b q x j} {e : ℋ ℝ} (h : Charge S e)
include fι h

lemma actual_alt :
    M e (fun i v => (g v).actual T.s (Q i v)) (F^5) := by
  refine .build true ?_ ((h.tension.mono ?_).congr ?_) h.max
  · refine (show (A).J (fun v z => (g v).background ((g v).emb z.1)) _
      from fun t => S.background (S.sky t)).equal ?_
    exact Ev.all fun _ _ => Tube.actual_zero ..
  · dominance only [S.budget]
  · evt [S.regular_around, S.total.cat 1] with hr ht
    filter_upwards [hr, ht] with z hr ht
    rw [hr.tension_eq ht]
    change _ - (g _).actual T.s 0 z.2 = _
    rw [Tube.actual_zero]
    rfl

lemma drift_alt {f : ℋ (P → CirclePt → Four (X 4))} (hf : (A).J f a) :
    M e (fun i v z => (g v).driftC T.s (Q i v) z (f v z)) (a * F^15) := by
  intro t
  unfold Tube.driftC Box.Duo
  est_core [h.actual_alt t, S.G_alt.rel h.min t, S.U_alt.rel h.min t, S.aux (S.sky t), hf t]
  dominance only [S.budget]

/-- Change of the wave operator: price Pu * W² (besides depth and small
losses), plus a **drift** change controlled by tension (multiplied by
a first derivative of the input). -/
lemma cop_gap {f : ℋ (P → CirclePt → X 4)} (hf : (A).J f a)
    (hd : (A).J (fun v => (g v).dD T.s (f v)) c)
    (ha : T.K.g.Dom (a * (Pu * W^2 / d^2) * R^20) r)
    (hb : T.K.g.Dom (c * e * R^20) r) :
    (A).J (fun v z => (g v).cop T.s (q v).total (f v) z - (g v).cop T.s 0 (f v) z) r := by
  unfold Tube.cop
  simp only [add_sub_add_comm]
  apply Phase.J.add _ ((S.pot_alt hf).gap.mono (by dominance only [S.budget, ha]))
  apply Phase.J.add _ ((h.drift_alt hd).gap.mono (by dominance only [S.budget, hb]))
  apply Phase.J.add
  · simp only [← Finset.sum_sub_distrib, ← sub_smul, Pi.zero_apply, Tube.A'_zero]
    refine (S.principal_err hf S.boost_total_zero.frame_gap).mono ?_
    dominance only [S.budget, ha]
  · simp only [← Finset.sum_sub_distrib, ← sub_smul]
    intro t
    refine Box.J.total _ fun i _ => ?_
    apply (((S.compare_bg t).wb'.gap.proj i).smul (S.cov_bound hf i t)).mono
    dominance only [S.budget, S.speed_price i, S.par_cost i, ha]

end Charge

variable {f : ℋ (P → CirclePt → X 4)}

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

lemma charge :
    Charge S (D * ℓ ^ (0.5 : ℝ) * R ^ (10 ^ 12 : ℝ) / d) := by
  refine ⟨?_, ?_, S.tension⟩ <;> dominance only [S.budget]

/-- Unstructured constraint wave bound (note no depth loss). -/
lemma cop (hf : (A).J f a) :
    (A).J (fun v => (g v).cop T.s (q v).total (f v)) (a * (R^50 * W^4)) := by
  refine ((S.charge.cop_gap hf (S.dD_bound hf) ?_ ?_).add (S.circle S.pricedC hf)).congr ?_
  · dominance only [S.budget]
  · dominance only [S.budget]
  evt [hf.cat 2] with h
  filter_upwards [h] with z h
  rw [Tube.cop_zero _ _ h, sub_add_cancel]

lemma c_add_deriv :
    (A).J (fun v => (g v).dD T.s ((g v).cAdd T.s (q v)))
      (D * ℓ ^ (-0.5 : ℝ) * R ^ (2 * 10 ^ 11 : ℝ) / d) := by
  refine S.tier S.tension_mean S.c ?_ ?_ <;> dominance only [S.budget]

/-- On the `cAdd`, the derivative is cheap enough, and
this nonlinear error beats the target by almost half a power of ℓ. -/
lemma c_add_gap :
    (A).J (fun v z => (g v).cop T.s (q v).total ((g v).cAdd T.s (q v)) z -
      (g v).cop T.s 0 ((g v).cAdd T.s (q v)) z) (D * R ^ (10 ^ 20 : ℝ)) := by
  refine S.charge.cop_gap S.c_add S.c_add_deriv ?_ ?_ <;> dominance only [S.budget]

end Spot

/-! ## Driver

In the wave residual, besides the operator on cAdd, we have driver
(scaled wave on background tension) minus a divergence. This is zero
at background, so it suffices to estimate each change at the target.
-/

variable (T x j) in
@[price_unfold] def driving : ℋ ℝ :=
  D * ℓ ^ (-0.5 : ℝ) * R ^ (2 * 10 ^ 10 : ℝ)

local notation "err" => (driving T x j)

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

lemma driver_wave_alt :
    M Pu (fun i v z => Raw.wave ((g v).U' z.1 (Q i v z)) ((g v).dHess T.s z.1))
      (F^13) := by
  have hh : (A).Base (fun v => (g v).dHess T.s) (F^11) := S.promote S.dHess
  intro t
  unfold Box.Duo
  est_core [S.U_alt t, hh.lift t]
  dominance only

lemma driver_change :
    (A).J (fun v z => (g v).driver T.s (q v).total z - (g v).driver T.s 0 z) err := by
  have hd : (A).J (fun _ z => T.s.dep z.1) d := fun t => S.dep (S.sky t)
  have hg : (A).J (fun v z => grad4 (g v).background ((g v).emb z.1)) (F^10) :=
    fun t => S.gradBackground (S.sky t)
  have hb : (A).J (fun v z => (g v).background ((g v).emb z.1)) (F^5) :=
    fun t => S.background (S.sky t)
  simp only [Tube.driver, add_sub_add_comm]
  refine Phase.J.add (Phase.J.add ?_ ?_) ?_
  · exact S.driver_wave_alt.gap.mono (by dominance only [S.budget])
  · simp only [← smul_sub]
    exact (hd.smul (S.charge.drift_alt hg).gap).mono (by dominance only [S.budget])
  · exact (S.pot_alt hb).gap.mono (by dominance only [S.budget])

end Spot

/-! ## Divergence RHS

We also prepare a general comparison on the RHS field. This will be
applied separately to compare the full perturbation to

1. zero;
2. the mean perturbation (`rhsMean`).

Together, these give a two-tier estimate on the derivative.
-/

def rhsMean (g : Tube) (q : State) (x : X 4) :=
  g.revRhs x (q.p x) (q.η x)

namespace Site

variable {Z κ : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Axes Z κ]

lemma Compare.revRhs {S : Site T p g x} {L : Scene T p x Z κ}
    {u v : ℋ (Bool → Z → Ten ℝ)}
    (hu : S.Compare L u a) (hv : L.B.Duo a v 1) :
    L.B.Duo a (fun i z => (L.tube g z).revRhs (L.y z) (u i z) (v i z)) (F^18) := by
  unfold Tube.revRhs Box.Duo
  est_core [hu.G', hu.U', hu.ν', hv, S.Fhost L, S.put L]
  dominance only [S.rates]

lemma rhs_bg_free (S : Site T p g x) :
    Free T p x 1 (fun v => rhsBg (g v)) (F^18) :=
  ((Profile.zero (S := S) (L := preScene T p x)).diag.revRhs Box.R.null).single false

end Site

variable (q) in
abbrev ηAlt : ℋ (Bool → P → X 4 → Ten ℝ) :=
  pairZero (fun v => (q v).η)

variable (g q) in
def rhsAlt : ℋ (Bool → P → CirclePt → Ten ℝ) :=
  fun i v z => (g v).revRhs z.1 (Q i v z) (ηAlt q i v z.1)

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

omit fι in
lemma η_alt : M Pu (fun i v z => ηAlt q i v z.1) 1 := by
  refine .build true Phase.J.zero ((S.eta.lift.mono ?_).sub Phase.J.zero) ?_ <;>
    dominance only [S.budget]

lemma rhs_alt : M Pu (rhsAlt g q) (F^18) :=
  fun t => (S.compare_bg t).revRhs (S.η_alt t)

lemma rhs_full : (A).J (fun v => (g v).rhsField (q v).toFields) (F^18) :=
  S.rhs_alt.one false

lemma rhs_zero : (A).J (fun v z => rhsBg (g v) z.1) (F^18) :=
  S.rhs_alt.one true

lemma rhs_high :
    (A).J (fun v z => (g v).rhsField (q v).toFields z - rhsMean (g v) (q v) z.1)
      (F^18 * B₀) := by
  have he := S.eta.lift.mono (show T.K.g.Dom Pu 1 by dominance only [S.budget])
  intro t
  exact ((S.total_p.pair t).revRhs (Box.R.diag (he t))).gap

lemma rhs_low :
    (A).Base (fun v y => rhsMean (g v) (q v) y - rhsBg (g v) y) (F^18 * Pu) := by
  apply ((S.rhs_alt.gap.sub (S.rhs_high.mono ?_)).slice 0).rewrite
  · intro _ z
    exact (sub_sub_sub_cancel_left ..).symm
  · dominance only [S.budget]

lemma dD_rhs :
    M rel (fun i v => (g v).dD T.s (rhsAlt g q i v)) (R^19 * (1+gp)) := by
  refine .build true ?_ ?_ S.gradient_rates.2.2
  · exact (S.dD_free S.rhs_bg_free).mono (by dominance only [S.budget])
  · refine (S.tier S.rhs_low S.rhs_high ?_ ?_).congr ?_
    · dominance only [S.budget]
    · dominance only [S.budget]
    evt [S.rhs_full.cat 1, S.rhs_zero.cat 1] with hf hg
    filter_upwards [hf, hg] with z hf hg
    simp only [sub_add_sub_cancel']
    exact (dD_sub _ _ hf hg).symm

lemma dop_rhs :
    M rel (fun i v => (g v).dop T.s (Q i v) (rhsAlt g q i v)) (R^30 * (1+gp)) := by
  intro t
  unfold Tube.dop Box.Duo
  est_core [S.U_rel t, S.connection_alt t, S.rhs_alt.rel S.gradient_rates.2.1 t, S.dD_rhs t]
  dominance only [S.budget]

lemma driving_bound :
    (A).J (fun v z => (g v).driver T.s (q v).total z -
      (g v).dop T.s (q v).total ((g v).rhsField (q v).toFields) z) err := by
  refine (S.driver_change.sub (S.dop_rhs.gap.mono ?_)).congr ?_
  · dominance only [S.budget]
  evt [S.regular_around, S.rhs_zero.cat 1] with h hr
  filter_upwards [h, hr] with z h hr
  change _ = _ - ((g z.1).dop T.s (q z.1).total ((g z.1).rhsField (q z.1).toFields) z.2 -
    (g z.1).dop T.s 0 (fun w => rhsBg (g z.1) w.1) z.2)
  rw [driver_bg h hr, sub_sub_sub_cancel_right]

/-! ## Constraint wave residual -/

lemma cw_linear :
    (A).J (fun v z => (g v).cw T.s (q v) z -
      (g v).cop T.s 0 ((g v).cAdd T.s (q v)) z) err := by
  refine (S.driving_bound.add (S.c_add_gap.mono ?_)).congr ?_
  · dominance only [S.budget]
  evt [S.regular_around, S.total.cat 1, S.rhs_full.cat 1, S.c_add.cat 2] with h ht hr hc
  filter_upwards [h, ht, hr, hc] with z h ht hr hc
  rw [h.cw_eq ht hr hc, add_sub_assoc]

lemma c_parax :
    (A).J (fun v z => ((g v).linC T.s).circle T.s (q v).c z -
      ((g v).linC T.s).lead.apply T.s (q v).c z) err := by
  refine (fuse_h S.valid S.mem (S.wave_c.parax S.valid S.c_bound).2 j).mono ?_
  dominance only [carrier_rate T x j 1.5 (10^11), S.budget]

lemma c_src :
    (A).J (fun v => cSrc T.s (g v) (q v)) err := by
  unfold cSrc
  apply ((Phase.J.zero.sub S.cw_linear).sub S.c_parax).osc_of (fun v y =>
    -((g v).linC T.s).apply (Cyc.mean ((g v).tension T.s (q v).toFields)) y)
  evt [S.regular_around, S.tension_mean.lift.cat 2, S.c.cat 2] with h hm hc
  filter_upwards [h, hm, hc] with z h hm hc
  rw [show (g z.1).cAdd T.s (q z.1) =
      (fun w => Cyc.mean ((g z.1).tension T.s (q z.1).toFields) w.1) + (q z.1).c from rfl,
    h.cop_add (by exact CAt.const _) hm hc, Tube.cop_zero _ _ hm, Tube.cop_zero _ _ hc]
  unfold Lin.circle
  abel

end Spot

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
