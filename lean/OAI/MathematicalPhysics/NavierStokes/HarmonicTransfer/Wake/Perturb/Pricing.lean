module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wake.Perturb.AlgebraOfResiduals
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Back

/-!
# Pricing the nonlinear sources

To solve the residual equations, we can keep a fixed reference kit
and solution *also* for setting up the iteration. See Solution.
Here we estimate the perturbation to the equations:

* effect of kit changes, for fixed run (trial changes);
* then, at the fixed reference kit, effect of changing the run
  (up to the principal linear part in this change).

## Coarse estimates for kit changes

Compare the residuals holding the trial velocity and density changes
fixed, but perturbing the kit. The only largeness allowed is in
far-field axial velocities (in the narrow problem); put all
corresponding derivatives in pairs that pay together.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Wake.Perturb

open Analysis.AsymptoticField Ride Set TrigonometricField
open scoped FastPack

variable [Scale] [Challenge]

open Compact (Coord Weight)

abbrev error := Real.exp (-400)

abbrev Limit (w : World) (u : Coord → Wt) (a : ℝ) (f : PhysQ) :=
  TrainBound w.width f u a

structure Changes (w : World) (u : Coord → Wt) (r : Reference)
    (x : Kit PhysQ) (y : Run PhysQ) : Prop where
  residual : (x.residual y - r.x.residual y).All (Limit w u error)
  rr : Limit w u error (x.rr y - r.x.rr y)
  old : Limit w u error (x.rr₀ - r.x.rr₀)

/-! ## Pairs separated by a small cost -/

structure Pair (w : World) (u : Coord → Wt) (f f' : PhysQ) (a : ℝ) : Prop where
  base : Limit w u a f'
  gap : Limit w u (radius * a) (f - f')

variable {w : World} {u : Coord → Wt} {a b : ℝ} {f f' g g' : PhysQ}

namespace Pair

lemma up (hf : Pair w u f f' a) (h : a ≤ b) : Pair w u f f' b :=
  ⟨hf.base.mono h, hf.gap.mono (mul_le_mul_of_nonneg_left h (by tfast))⟩

lemma refl (hf : Limit w u a f) : Pair w u f f a :=
  ⟨hf, by rw [sub_self]; exact zero_bound (mul_nonneg (by tfast) hf.nonneg)⟩

lemma left (hf : Pair w u f f' a) : Limit w u a f := by
  rw [← sub_add_cancel f f']
  exact (hf.gap.mono (mul_le_of_le_one_left hf.base.nonneg (by tfast))).add_same hf.base

lemma add (hf : Pair w u f f' a) (hg : Pair w u g g' b) :
    Pair w u (f + g) (f' + g') (max a b) :=
  ⟨hf.base.add hg.base, by
    rw [add_sub_add_comm]
    exact (hf.up (le_max_left ..)).gap.add_same (hg.up (le_max_right ..)).gap⟩

lemma sub (hf : Pair w u f f' a) (hg : Pair w u g g' b) :
    Pair w u (f - g) (f' - g') (max a b) :=
  ⟨hf.base.sub hg.base, by
    rw [sub_sub_sub_comm]
    exact (hf.up (le_max_left ..)).gap.sub_same (hg.up (le_max_right ..)).gap⟩

lemma mul (hf : Pair w u f f' a) (hg : Pair w u g g' b) :
    Pair w u (f * g) (f' * g') (a * b) :=
  ⟨hf.base.mul hg.base, by
    rw [← sub_add_sub_cancel (f * g) (f' * g), ← sub_mul, ← mul_sub]
    exact ((hf.gap.mul hg.left).mono (mul_assoc ..).le).add_same
      ((hf.base.mul hg.gap).mono (mul_left_comm ..).le)⟩

lemma square (hf : Pair w u f f' a) : Pair w u (f^2) (f'^2) (a^2) := by
  simpa only [sq] using hf.mul hf

lemma two : Pair w u 2 2 1 := refl twice

variable [Weight u]

lemma dt (hf : Pair w u f f' a) : Pair w u (dt f) (dt f') (‖physK‖ * a) :=
  ⟨hf.base.dt, by rw [← map_sub]; exact hf.gap.dt.mono (mul_left_comm ..).le⟩

lemma dz (hf : Pair w u f f' a) : Pair w u (dz f) (dz f') (‖physK‖ * a) :=
  ⟨hf.base.dz, by rw [← map_sub]; exact hf.gap.dz.mono (mul_left_comm ..).le⟩

omit [Weight u] in
lemma da (hf : Pair w u f f' a) : Pair w u (PhysQ.da f) (PhysQ.da f') (‖physK‖ * a) :=
  ⟨hf.base.da, by rw [← map_sub]; exact hf.gap.da.mono (mul_left_comm ..).le⟩

lemma dq (hf : Pair w u f f' a) : Pair w u (PhysQ.dq f) (PhysQ.dq f') (‖physK‖ * a) :=
  ⟨hf.base.dq, by rw [← map_sub]; exact hf.gap.dq.mono (mul_left_comm ..).le⟩

end Pair

lemma inverse (hf : Limit w u 1 f) (h : ‖f - 1‖ < 1) : Limit w u 1 (Ring.inverse f) :=
  inverse_induction h hf (TrainBound.closed ..) TrainBound.one
    (fun _ _ => TrainBound.sub_same) (fun _ _ ha hb => (ha.mul hb).mono (by tfast))

lemma Pair.inverse (hf : Pair w u f f' 1) (h : ‖f - 1‖ < 1) (h' : ‖f' - 1‖ < 1) :
    Pair w u (Ring.inverse f) (Ring.inverse f') 1 := by
  have k := Perturb.inverse hf.left h
  have k' := Perturb.inverse hf.base h'
  refine ⟨k', ?_⟩
  rw [Ring.inverse_sub_inverse (iff_of_true (near_unit h) (near_unit h')),
    ← neg_sub f]
  exact ((k.mul hf.gap.neg).mul k').mono (by tfast)

/-- Pair with boosted error. -/
structure PairU (w : World) (u : Coord → Wt) (f f' : PhysQ) : Prop where
  base : Limit w u 1 f'
  gap : Boost w.width (f - f') u radius

namespace PairU

lemma left (hf : PairU w u f f') : Boost w.width f u 1 := by
  rw [← sub_add_cancel f f']
  exact (hf.gap.up (by tfast)).add_same (Boost.of_bound hf.base)

variable [Weight u]

lemma dz (hf : PairU w u f f') : Pair w u (dz f) (dz f') ‖physK‖ :=
  ⟨hf.base.dz.mono (by tfast), by
    rw [← map_sub]; exact (FarLaw.dz w hf.gap).mono (by tfast)⟩

omit [Weight u] in
lemma da (hf : PairU w u f f') : Pair w u (PhysQ.da f) (PhysQ.da f') ‖physK‖ :=
  ⟨hf.base.da.mono (by tfast), by
    rw [← map_sub]; exact (FarLaw.da w hf.gap).mono (by tfast)⟩

lemma dq (hf : PairU w u f f') :
    Pair w u (Grid.damp * PhysQ.dq f) (Grid.damp * PhysQ.dq f') ‖physK‖ :=
  ⟨(FarLaw.dq w (Boost.of_bound hf.base)).mono (by tfast), by
    rw [← mul_sub, ← map_sub]; exact (FarLaw.dq w hf.gap).mono (by tfast)⟩

lemma adv (hf : PairU w u f f') (hg : Pair w u g g' a) :
    Pair w u (f * TrigonometricField.dz g) (f' * TrigonometricField.dz g') (‖physK‖ * a) := by
  refine ⟨(hf.base.mul hg.base.dz).mono (one_mul ..).le, ?_⟩
  rw [← sub_add_sub_cancel (f * TrigonometricField.dz g)
    (f' * TrigonometricField.dz g), ← sub_mul, ← mul_sub, ← map_sub]
  apply (FarLaw.advection w hf.gap hg.left).add_same
  exact (hf.base.mul hg.gap.dz).mono (by rw [one_mul, mul_left_comm])

lemma dz_flux (hf : PairU w u f f') (hg : Pair w u g g' a) :
    Pair w u (TrigonometricField.dz (g * f)) (TrigonometricField.dz (g' * f')) (‖physK‖ * a) := by
  rw [pd_mul, pd_mul, mul_comm (TrigonometricField.dz g), mul_comm (TrigonometricField.dz g')]
  exact ((hf.adv hg).add (hg.mul hf.dz)).up
    (max_le le_rfl (mul_comm ..).le)

end PairU

lemma Limit.from_gap_unit (hf : Limit w u a (f - 1)) (h : a ≤ 1) :
    Limit w u 1 f := by
  rw [← sub_add_cancel f 1]
  exact (hf.mono h).add_same TrainBound.one

def drift (y : Run PhysQ) : PhysQ := y.du + Grid.speed * Grid.pitch * y.dv

section Maps

omit [Challenge]

variable (x : Kit PhysQ) (y : Run PhysQ)

lemma D_def (f) :
    x.D y f = dt f + x.u y * dz f + x.v y * PhysQ.da f + x.w y * PhysQ.dq f := rfl

lemma D_add (f g) : x.D y (f + g) = x.D y f + x.D y g :=
  Motion.D_add ((x.u y, x.v y), x.w y, x.m y) _ _

lemma D_mul (f g) : x.D y (f * g) = x.D y f * g + f * x.D y g :=
  Motion.D_mul ((x.u y, x.v y), x.w y, x.m y) _ _

lemma D_alt (f) :
    x.D y f = dt f + x.u y * dz f + x.v y * PhysQ.da f +
      drift y * (Grid.damp * PhysQ.dq f) := by
  simp only [D_def, show x.w y = Grid.damp * drift y from rfl]
  ring

/-- Advection difference. The physical counterpart of `Ride.Kit.adv` on packets. -/
def slip (y : Run PhysQ) (f : PhysQ) :=
  y.du * dz f + y.dv * PhysQ.da f + drift y * (Grid.damp * PhysQ.dq f)

lemma D_old (f) :
    x.D y f = x.D₀ f + slip y f := by
  simp only [D_alt, Kit.u, Kit.v, slip, Kit.D₀, Grid.dt_PhysQ, Grid.dz_PhysQ, Grid.da_PhysQ]
  ring

end Maps

structure Test (w : World) (u : Coord → Wt) (r : Reference)
    (x : Kit PhysQ) (y : Run PhysQ) : Prop where
  hr : r.Good
  hx : Near w.width r x
  hy : y.All (Limit w u 1)

namespace Test

variable {r : Reference} {x : Kit PhysQ} {y : Run PhysQ} (p : Test w u r x y)
include p

lemma nominal : Estimates w.width r.x :=
  (p.hr.near w.width).estimates p.hr

variable [Weight u]

lemma u₀ : PairU w u x.u₀ r.x.u₀ :=
  ⟨by rw [p.hr.u₀]; exact (Facts.speed _).reweight u,
   by rw [Kit.u₀, Kit.u₀, add_sub_add_left_eq_sub]; exact p.hx.change.b.reweight u⟩

lemma v₀ : Pair w u x.v₀ r.x.v₀ 1 :=
  ⟨(p.nominal.v₀.reweight u).mono (by tfast),
    (Bound.reweight p.hx.change.v u).mono (by tfast)⟩

lemma m₀ : Pair w u x.m₀ r.x.m₀ 1 :=
  ⟨p.nominal.m₀.reweight u, (Bound.reweight p.hx.change.m u).mono (by tfast)⟩

lemma dY : Pair w u x.dY r.x.dY 1 :=
  ⟨(p.nominal.dY.reweight u).mono (by tfast),
   (Bound.reweight p.hx.change.dY u).mono (by tfast)⟩

lemma axial : PairU w u (x.u y) (r.x.u y) :=
  ⟨p.u₀.base.add_same p.hy.du, by rw [Kit.u, Kit.u, add_sub_add_right_eq_sub]; exact p.u₀.gap⟩

lemma v : Pair w u (x.v y) (r.x.v y) 1 :=
  (p.v₀.add (.refl p.hy.dv)).up (by tfast)

lemma m : Pair w u (x.m y) (r.x.m y) 1 :=
  (p.m₀.add (.refl p.hy.dm)).up (by tfast)

lemma drift_limit : Limit w u 1 (drift y) :=
  (p.hy.du.add ((((Facts.speed _).reweight u).mul
    ((Facts.pitch _).reweight u)).mul p.hy.dv)).mono (by tfast)

lemma drift_w : Pair w u (x.w y) (r.x.w y) 1 :=
  (.refl ((((Facts.damp _).reweight u).mul p.drift_limit).mono (by tfast)))

lemma Y₀ : Pair w u (2 * x.Y₀) (2 * r.x.Y₀) 1 :=
  ⟨Limit.from_gap_unit (p.nominal.Y₀.reweight u) (by tfast), by
    rw [← mul_sub]
    exact (twice.mul (Bound.reweight p.hx.change.Y u)).mono (by tfast)⟩

lemma Y : Pair w u (2 * x.Y) (2 * r.x.Y) 1 := by
  rw [Kit.Y, Kit.Y, mul_add, mul_add]
  exact (p.Y₀.add (Pair.two.mul p.dY)).up (by tfast)

lemma i₀ : Pair w u (Ring.inverse (2 * x.Y₀)) (Ring.inverse (2 * r.x.Y₀)) 1 :=
  p.Y₀.inverse (mild p.hr p.hx).old (mild p.hr (p.hr.near w.width)).old

lemma i : Pair w u (Ring.inverse (2 * x.Y)) (Ring.inverse (2 * r.x.Y)) 1 :=
  p.Y.inverse (mild p.hr p.hx).area (mild p.hr (p.hr.near w.width)).area

lemma zt : Pair w u (dt x.Z₀) (dt r.x.Z₀) 1 :=
  ⟨by rw [p.hr.Z₀, map_zero]; exact zero_bound (by tfast),
    by rw [← map_sub]; exact (Bound.reweight p.hx.change.Zt u).mono (by tfast)⟩

lemma zz : Limit w u radiusZ (dz x.Z₀) := by
  have h := Bound.reweight p.hx.change.Zz u
  rwa [show (x - r.x).Z₀ = x.Z₀ - r.x.Z₀ from rfl, p.hr.Z₀, sub_zero] at h

lemma zz_pair : Pair w u (dz x.Z₀) (dz r.x.Z₀) 1 := by
  rw [p.hr.Z₀, map_zero]
  exact ⟨zero_bound (by tfast), by rw [sub_zero]; exact p.zz.mono (by tfast)⟩

lemma boosted_zz (hf : PairU w u f f') :
    Pair w u (f * dz x.Z₀) (f' * dz r.x.Z₀) 1 := by
  rw [p.hr.Z₀, map_zero, mul_zero]
  refine ⟨zero_bound (by tfast), ?_⟩
  rw [sub_zero]
  exact (hf.left.coarse.mul p.zz).mono (by tfast)

lemma za : Pair w u (PhysQ.da x.Z₀) (PhysQ.da r.x.Z₀) 1 :=
  ⟨by rw [p.hr.Z₀, map_zero]; exact zero_bound (by tfast),
    by rw [← map_sub]; exact (Bound.reweight p.hx.change.Za u).mono (by tfast)⟩

lemma zq : Pair w u (Grid.damp * PhysQ.dq x.Z₀) (Grid.damp * PhysQ.dq r.x.Z₀) 1 :=
  ⟨by rw [p.hr.Z₀, map_zero, mul_zero]; exact zero_bound (by tfast),
    by rw [← mul_sub, ← map_sub]; exact (Bound.reweight p.hx.change.Zq u).mono (by tfast)⟩

lemma dz_Z : Pair w u (dz x.Z) (dz r.x.Z) ‖physK‖ := by
  rw [Kit.Z, Kit.Z, map_add, map_add]
  exact (p.zz_pair.add p.dY.dz).up (by tfast)

lemma da_Z : Pair w u (PhysQ.da x.Z) (PhysQ.da r.x.Z) ‖physK‖ := by
  rw [Kit.Z, Kit.Z, map_add, map_add]
  exact (p.za.add p.dY.da).up (by tfast)

lemma H₀ : Pair w u x.H₀ r.x.H₀ 1 :=
  ((p.zt.add (p.boosted_zz p.u₀)).add (p.v₀.mul p.za)).up (by tfast)

lemma DZ₀ : Pair w u (x.D y x.Z₀) (r.x.D y r.x.Z₀) 1 := by
  rw [D_alt, D_alt]
  exact (((p.zt.add (p.boosted_zz p.axial)).add (p.v.mul p.za)).add
    ((Pair.refl p.drift_limit).mul p.zq)).up (by tfast)

lemma D₀ (hf : Pair w u f f' a) :
    Pair w u (x.D₀ f) (r.x.D₀ f') (‖physK‖ * a) :=
  ((hf.dt.add (p.u₀.adv hf)).add (p.v₀.mul hf.da)).up (by simp)

lemma D (hf : Pair w u f f' a) :
    Pair w u (x.D y f) (r.x.D y f') (‖physK‖ * a) :=
  (((hf.dt.add (p.axial.adv hf)).add (p.v.mul hf.da)).add
    (p.drift_w.mul hf.dq)).up (by simp)

lemma H : Pair w u (x.H y) (r.x.H y) ‖physK‖ := by
  rw [Kit.H, Kit.H, Kit.Z, Kit.Z, D_add, D_add]
  exact (p.DZ₀.add (p.D p.dY)).up (by tfast)

lemma rr₀ : Pair w u x.rr₀ r.x.rr₀ ‖physK‖ :=
  (((p.i₀.mul (p.D₀ p.H₀)).sub (p.i₀.mul p.H₀).square).sub p.v₀.square).up (by tfast)

lemma rr : Pair w u (x.rr y) (r.x.rr y) (‖physK‖^2) :=
  (((p.i.mul (p.D p.H)).sub (p.i.mul p.H).square).sub p.v.square).up (by tfast)

lemma ct₀ : Pair w u x.cont₀ r.x.cont₀ ‖physK‖ :=
  ((p.m₀.dt.add (p.u₀.dz_flux p.m₀)).add (p.m₀.mul p.v₀).da).up (by tfast)

lemma ct : Pair w u (x.cont y) (r.x.cont y) ‖physK‖ :=
  (((p.m.dt.add (p.axial.dz_flux p.m)).add (p.m.mul p.v).da).add
    (p.m.mul p.drift_w).dq).up (by tfast)

lemma slip₀ : Pair w u (slip y x.u₀) (slip y r.x.u₀) ‖physK‖ :=
  ((((Pair.refl p.hy.du).mul p.u₀.dz).add ((Pair.refl p.hy.dv).mul p.u₀.da)).add
    ((Pair.refl p.drift_limit).mul p.u₀.dq)).up (by tfast)

omit p [Challenge] in
lemma residual_du (x : Kit PhysQ) (y : Run PhysQ) :
    (x.residual y).du =
      x.D y y.du + slip y x.u₀ + (x.rr y * dz x.Z - x.rr₀ * dz x.Z₀) - x.fz := by
  simp only [Kit.residual, Run.du, Grid.dz_PhysQ, Kit.u]
  rw [D_add, D_old]
  abel

lemma mass : Limit w u error ((x.residual y).dm - (r.x.residual y).dm) := by
  simp only [Kit.residual, Run.dm]
  rw [sub_sub_sub_comm]
  exact ((p.ct.sub p.ct₀).gap.sub (Bound.reweight p.hx.change.fm u)).mono (by tfast)

lemma velocity : Limit w u error ((x.residual y).du - (r.x.residual y).du) := by
  rw [residual_du, residual_du, sub_sub_sub_comm]
  have b := (p.D (.refl p.hy.du)).add p.slip₀
  have c := b.add ((p.rr.mul p.dz_Z).sub (p.rr₀.mul p.zz_pair))
  exact (c.gap.sub (Bound.reweight p.hx.change.fz u)).mono (by tfast)

lemma angle : Limit w u error ((x.residual y).dv - (r.x.residual y).dv) := by
  simp only [Kit.residual, Run.dv]
  rw [sub_sub_sub_comm]
  have a := (p.D (p.Y.mul p.v)).add (p.rr.mul p.da_Z)
  have b := (p.D₀ (p.Y₀.mul p.v₀)).add (p.rr₀.mul p.za)
  exact ((a.sub b).gap.sub (Bound.reweight p.hx.change.fa u)).mono (by tfast)

lemma changes : Changes w u r x y where
  residual := ⟨p.velocity, p.angle, p.mass⟩
  rr := p.rr.gap.mono (by tfast)
  old := p.rr₀.gap.mono (by tfast)

end Test
end HarmonicTransfer.Wake.Perturb

/-!
## Cost of the nonlinear residual

There are two corrections, of quite different sizes:
* The velocity increment advects the *reference* velocity
  via corrected derivatives, enough to gain strictly beyond
  integration. The same gain applies to its effect on the
  corrected area.
* When one increment advects another they are both tiny:
  pay for full wide symbols and full integration.

The same analysis handles dependence through radial acceleration,
keeping track of material derivatives of the increment. Density
comes with a more permissive budget.
-/

namespace HarmonicTransfer.Wake.Perturb

open Analysis.AsymptoticField Ride Set TrigonometricField
open scoped FastPack

variable [Scale]

open Compact (Coord Weight)

/-- Principal operator with the beam damping in the axial component. -/
def winds (r : Reference) (y : Run PhysQ) : Run PhysQ :=
  (wind r true y.du, wind r false y.dv, wind r false y.dm)

abbrev save := Real.exp (-0.0001)
abbrev load := Real.exp 15

@[mk_iff]
structure Price (w : Width) (u : Coord → Wt) (a : ℝ) (F : Run PhysQ) : Prop where
  du : Fare w F.du u a
  dv : Fare w F.dv u (a * save)
  dm : Fare w F.dm u (a * load)

/-- The small box gives existence with estimates; compare
for uniqueness in the large box. -/
inductive Size
  | small
  | large

def Size.radius : Size → ℝ
  | .small => Real.exp (-360)
  | .large => Real.exp (-50)

/-! ## Change formulas -/

section Difference

variable (x : Kit PhysQ) (y e : Run PhysQ)

lemma u_plus : x.u (y + e) = x.u y + e.du := (add_assoc ..).symm
lemma v_plus : x.v (y + e) = x.v y + e.dv := (add_assoc ..).symm
lemma m_plus : x.m (y + e) = x.m y + e.dm := (add_assoc ..).symm

lemma w_plus : x.w (y + e) = x.w y + x.w e := by
  simp only [Kit.w, Run.du, Run.dv, Prod.fst_add, Prod.snd_add]
  rw [mul_add (Grid.speed * _), add_add_add_comm, mul_add]

lemma s_plus : x.s (y + e) = x.s y + 2 * x.Y * e.dv := by
  rw [Kit.s, v_plus, mul_add]; rfl

lemma D_plus (f) : x.D (y + e) f = x.D y f + slip e f := by
  simp only [D_def, u_plus, v_plus, w_plus, slip, show x.w e = Grid.damp * drift e from rfl]
  ring

lemma H_plus : x.H (y + e) = x.H y + slip e x.Z := D_plus x y e _

lemma slip_Q (f : PhysQ) : slip y f = y.du * Qz f + y.dv * Qa f := by
  simp only [slip, drift, Qz, Qa, Grid.dz_PhysQ, Grid.da_PhysQ, Grid.dq_PhysQ, crossDamp]
  ring

lemma slip_sub (f g : PhysQ) : slip y (f - g) = slip y f - slip y g := by
  simp only [slip, map_sub, mul_sub]
  abel

lemma slip_speed :
    slip y Grid.speed = Grid.damp * y.du + crossDamp * y.dv := by
  simp only [slip, ← Grid.dz_PhysQ, ← Grid.da_PhysQ, ← Grid.dq_PhysQ,
    Grid.Straight.axis, Grid.Straight.angle, Grid.Straight.slope,
    mul_zero, add_zero, zero_add, mul_one, drift, crossDamp]
  rw [mul_comm _ Grid.damp, mul_add, ← mul_assoc Grid.damp]

lemma residual_z :
    (x.residual (y + e)).du - (x.residual y).du -
      (x.D y e.du + Grid.damp * e.du) =
    slip e (x.u y - Grid.speed) + crossDamp * e.dv + slip e e.du +
      (x.rr (y + e) - x.rr y) * dz x.Z := by
  simp only [Kit.residual, Run.du, sub_sub_sub_cancel_right, Grid.dz_PhysQ]
  simp only [u_plus, D_add, D_plus, slip_sub, slip_speed, sub_mul]
  abel

lemma residual_a :
    (x.residual (y + e)).dv - (x.residual y).dv - x.D y e.dv =
    slip e (x.s y) + x.D y (2 * x.Y) * e.dv + (2 * x.Y - 1) * x.D y e.dv +
    slip e (2 * x.Y * e.dv) + (x.rr (y + e) - x.rr y) * PhysQ.da x.Z := by
  simp only [Kit.residual, Run.dv, sub_sub_sub_cancel_right, Grid.da_PhysQ]
  simp only [s_plus, D_add, D_plus, D_mul x y (2 * x.Y), sub_mul, one_mul]
  abel

def scatter (x : Kit PhysQ) (e : Run PhysQ) :=
  dz e.du + PhysQ.da e.dv + PhysQ.dq (x.w e)

lemma divergence_plus : x.divergence (y + e) = x.divergence y + scatter x e := by
  simp only [Kit.divergence, Grid.dz_PhysQ, Grid.da_PhysQ, Grid.dq_PhysQ, scatter,
    u_plus, v_plus, w_plus, map_add]
  abel

lemma residual_m :
    (x.residual (y + e)).dm - (x.residual y).dm - x.D y e.dm =
    slip e (x.m (y + e)) + e.dm * x.divergence y + x.m (y + e) * scatter x e := by
  simp only [Kit.residual, Run.dm, sub_sub_sub_cancel_right]
  rw [cont, cont, D_plus, divergence_plus, mul_add, m_plus, D_add, add_mul]
  abel

end Difference

variable [Challenge]

structure Deviation (w : World) (u : Coord → Wt) (r : Reference)
    (k : Size) (e : Run PhysQ) : Prop where
  hr : r.Good
  tight : Tight w.width r
  du : Limit w u k.radius e.du
  dv : Limit w u (k.radius * save) e.dv
  dm : Limit w u (k.radius * load) e.dm
  price : Price w.width u k.radius (winds r e)

namespace Deviation

variable {w : World} {u : Coord → Wt} {r : Reference} {k : Size} {e : Run PhysQ}
  (p : Deviation w u r k e)

include p

lemma Dv : Fare w.width (r.x.D r.y e.dv) u (k.radius * save) := by
  have h : Fare w.width (wind r false e.dv) u (k.radius * save) := p.price.dv
  rw [wind, ite_eq_right (by decide), add_zero] at h
  exact h

lemma cheap {f} (hf : Soft (SmallFare w.width) f) [Weight u] :
    Fare w.width (slip e f) u (k.radius * cutback) := by
  rw [slip_Q]
  exact ((Fare.bound_mul p.du (hf.z.reweight u)).add
    (Fare.bound_mul p.dv (hf.a.reweight u))).up (by cases k <;> tfast)

variable [Weight u]

lemma nominal : r.y.All (Limit w u 1) :=
  let h := (p.hr.success w.width).bound
  ⟨h.du.reweight u, h.dv.reweight u, h.dm.reweight u⟩

lemma Y : Limit w u (Real.exp (-0.3)) (2 * r.x.Y - 1) :=
  ((p.hr.near w.width).estimates p.hr).Y.reweight u

lemma new : (r.y + e).All (Limit w u 1) :=
  ⟨p.nominal.du.add_same (p.du.mono (by cases k <;> tfast)),
   p.nominal.dv.add_same (p.dv.mono (by cases k <;> tfast)),
   p.nominal.dm.add_same (p.dm.mono (by cases k <;> tfast))⟩

lemma area : Limit w u 1 (2 * r.x.Y) :=
  p.Y.from_gap_unit (by tfast)

lemma inv : Limit w u 1 (Ring.inverse (2 * r.x.Y)) :=
  inverse p.area (mild p.hr (p.hr.near w.width)).area

lemma density : Limit w u 1 (r.x.m (r.y + e)) :=
  (((p.hr.near w.width).estimates p.hr).m₀.reweight u).add_same p.new.dm

lemma pay_drift : Limit w u k.radius (drift e) :=
  (p.du.add ((((Facts.speed _).reweight u).mul ((Facts.pitch _).reweight u)).mul p.dv)).mono
    (by cases k <;> tfast)

lemma pay_w : Limit w u k.radius (r.x.w e) :=
  (((Facts.damp _).reweight u).mul p.pay_drift).mono (by cases k <;> tfast)

lemma pay_scatter : Limit w u (‖physK‖ * k.radius) (scatter r.x e) :=
  ((p.du.dz.add p.dv.da).add p.pay_w.dq).mono (by cases k <;> tfast)

lemma coarse {f a} (hf : Limit w u a f) :
    Limit w u (k.radius * (‖physK‖ * a)) (slip e f) := by
  have hv := p.dv.mono (show k.radius * save ≤ k.radius by cases k <;> tfast)
  exact ((p.du.mul hf.dz).add_same (hv.mul hf.da)).add_same
    (p.pay_drift.mul ((((Facts.damp _).reweight u).mul hf.dq).mono (one_mul ..).le))

lemma slip_Z : Limit w u k.radius (slip e r.x.Z) :=
  (p.cheap p.tight.Z).trainBound.mono (by cases k <;> tfast)

lemma Du : Limit w u k.radius (r.x.D r.y e.du) := by
  rw [← add_sub_cancel_right (r.x.D r.y e.du) (Grid.damp * e.du)]
  exact p.price.du.trainBound.sub_same
    ((((Facts.damp _).reweight u).mul p.du).mono (one_mul ..).le)

lemma D_slip : Limit w u k.radius (r.x.D r.y (slip e r.x.Z)) := by
  rw [slip_Q, D_add, D_mul, D_mul]
  exact (((p.Du.mul (p.tight.Z.z.reweight u).trainBound).add
    (p.du.mul (p.tight.DQz.reweight u).trainBound)).add
      ((p.Dv.trainBound.mul (p.tight.Z.a.reweight u).trainBound).add
        (p.dv.mul (p.tight.DQa.reweight u).trainBound))).mono (by cases k <;> tfast)

lemma DH :
    Limit w u k.radius (r.x.D (r.y + e) (r.x.H (r.y + e)) - r.x.D r.y (r.x.H r.y)) := by
  rw [H_plus, D_add, D_plus, D_plus, add_assoc, add_sub_cancel_left]
  exact ((p.cheap p.tight.H_soft).trainBound.add
    (p.D_slip.add (p.coarse p.slip_Z))).mono (by cases k <;> tfast)

omit p [Weight u] in
lemma sq_gap {f g} (hf : Limit w u 1 f) (hg : Limit w u k.radius (g - f)) :
    Limit w u k.radius (g^2 - f^2) := by
  have h : Limit w u 1 g := by
    rw [← sub_add_cancel g f]
    exact (hg.mono (by cases k <;> tfast)).add_same hf
  rw [sq_sub_sq]
  exact ((h.add_same hf).mul hg).mono (one_mul ..).le

lemma rr :
    Limit w u k.radius (r.x.rr (r.y + e) - r.x.rr r.y) := by
  rw [Kit.rr, Kit.rr, sub_sub_sub_comm, sub_sub_sub_comm
    (Ring.inverse _ * r.x.D _ _) _ (Ring.inverse _ * r.x.D _ _), ← mul_sub]
  refine (((p.inv.mul p.DH).mono (one_mul ..).le).sub_same
    (sq_gap ((p.inv.mul (p.tight.H.reweight u).trainBound).mono (by tfast)) ?_)).sub_same
    (sq_gap ((p.hr.motion_v _).reweight u) ?_)
  · rw [← mul_sub, H_plus, add_sub_cancel_left]
    exact (p.inv.mul p.slip_Z).mono (one_mul ..).le
  · rw [v_plus, add_sub_cancel_left]
    exact p.dv.mono (by cases k <;> tfast)

lemma mass :
    Fare w.width
      ((r.x.residual (r.y + e)).dm - (r.x.residual r.y).dm - (winds r e).dm)
      u (k.radius * save * load) := by
  have h : (winds r e).dm = r.x.D r.y e.dm := add_zero _
  rw [h, residual_m]
  exact (((Fare.of_bound (p.coarse p.density)).add
    (Fare.bound_mul p.dm (p.tight.div.reweight u))).add
    (Fare.of_bound (p.density.mul p.pay_scatter))).up (by cases k <;> tfast)

lemma angle :
    Fare w.width
      ((r.x.residual (r.y + e)).dv - (r.x.residual r.y).dv - (winds r e).dv)
      u (k.radius * save * save) := by
  have h : (winds r e).dv = r.x.D r.y e.dv := add_zero _
  rw [h, residual_a]
  have a := (p.cheap p.tight.s).add ((p.tight.DY.reweight u).mul_bound p.dv)
  have b := (a.add (Fare.bound_mul p.Y p.Dv)).add (Fare.of_bound (p.coarse (p.area.mul p.dv)))
  exact (b.add (Fare.bound_mul p.rr (p.tight.da.reweight u))).up (by cases k <;> tfast)

omit p in
lemma cross : Fare w.width crossDamp u 1 :=
  (((damp_fare _).reweight u).mul_bound (((Facts.speed _).reweight u).mul
    ((Facts.pitch _).reweight u))).up (by tfast)

lemma axial :
    Fare w.width
      ((r.x.residual (r.y + e)).du - (r.x.residual r.y).du - (winds r e).du)
      u (k.radius * save) := by
  have h : (winds r e).du = r.x.D r.y e.du + Grid.damp * e.du := rfl
  rw [h, residual_z]
  have a := (p.cheap p.tight.b).add (cross.mul_bound p.dv)
  exact ((a.add (Fare.of_bound (p.coarse p.du))).add
    (Fare.bound_mul p.rr (p.tight.dz.reweight u))).up (by cases k <;> tfast)

lemma reference :
    Price w.width u (k.radius * save) (r.x.residual (r.y + e) - winds r e) := by
  have g : Price w.width u (k.radius * save)
      (r.x.residual (r.y + e) - r.x.residual r.y - winds r e) := ⟨p.axial, p.angle, p.mass⟩
  rwa [(p.hr.success w.width).equation, sub_zero] at g

end Deviation

namespace Price

variable {w : Width} {u : Coord → Wt} {a b : ℝ} {F G : Run PhysQ}

omit [Challenge]

lemma norm (h : Price w u a F) : ‖F‖ ≤ max a (max (a * save) (a * load)) := by
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le_max h.du.trainBound.norm (max_le_max h.dv.trainBound.norm h.dm.trainBound.norm)

lemma up (h : Price w u a F) (hab : a ≤ b) : Price w u b F :=
  ⟨h.du.up hab, h.dv.up (mul_le_mul_of_nonneg_right hab (by tfast)),
   h.dm.up (mul_le_mul_of_nonneg_right hab (by tfast))⟩

lemma add (h : Price w u a F) (g : Price w u a G) : Price w u a (F + G) :=
  ⟨h.du.add_same g.du, h.dv.add_same g.dv, h.dm.add_same g.dm⟩

lemma neg (h : Price w u a F) : Price w u a (-F) :=
  ⟨h.du.neg, h.dv.neg, h.dm.neg⟩

lemma smul (h : Price w u a F) (c : 𝓡) : Price w u (‖c‖ * a) (c • F) :=
  ⟨h.du.rsmul c, (h.dv.rsmul c).up (mul_assoc ..).ge, (h.dm.rsmul c).up (mul_assoc ..).ge⟩

lemma zero : Price w u 0 0 :=
  ⟨Fare.zero, Fare.zero.up (zero_mul _).ge, Fare.zero.up (zero_mul _).ge⟩

end Price

namespace Deviation

variable {w : World} {u : Coord → Wt} {r : Reference} {k : Size}
  {e : Run PhysQ} {x : Kit PhysQ}

lemma changes [Weight u] (p : Deviation w u r k e) (hx : Near w.width r x) :
    Changes w u r x (r.y + e) :=
  Test.changes ⟨p.hr, hx, p.new⟩

lemma success (p : Deviation w pWeight r .small e)
    (hx : Near w.width r x)
    (hs : (r.y + e).All Silent) (he : x.residual (r.y + e) = 0) :
    Success w.width r x (r.y + e) := by
  have h := p.hr.success w.width
  have c := p.changes hx
  have b : Limit w pWeight output (x.rr (r.y + e) - r.x.rr r.y) := by
    rw [← sub_add_sub_cancel (x.rr _) (r.x.rr (r.y + e))]
    exact (c.rr.add p.rr).mono (by tfast)
  refine ⟨he, hs, ?_, p.new, ?_, b, ?_⟩
  · rw [add_sub_cancel_left]
    exact ⟨p.du.mono (by tfast), p.dv.mono (by tfast), p.dm.mono (by tfast)⟩
  · rw [← sub_add_cancel (x.rr _) (r.x.rr r.y)]
    exact (b.mono (by tfast)).add_same h.rr
  · rw [← sub_add_cancel x.rr₀ r.x.rr₀]
    exact (c.old.mono (by tfast)).add_same h.old_rr

theorem gain [Weight u] (p : Deviation w u r k e)
    (hx : Near w.width r x) :
    Price w.width u (k.radius * save) (winds r e - x.residual (r.y + e)) := by
  rw [← neg_sub, ← sub_add_sub_cancel (x.residual _) (r.x.residual (r.y + e))]
  have h := (p.changes hx).residual
  have g : Price w.width u (k.radius * save)
      (x.residual (r.y + e) - r.x.residual (r.y + e)) :=
    ⟨(Fare.of_bound h.du).up (by cases k <;> tfast),
      (Fare.of_bound h.dv).up (by cases k <;> tfast),
      (Fare.of_bound h.dm).up (by cases k <;> tfast)⟩
  exact (g.add p.reference).neg

end Deviation

end HarmonicTransfer.Wake.Perturb

end

end OAI.MathematicalPhysics.NavierStokes
