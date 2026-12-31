module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.DerivativeRateCalculusForPackets
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Edge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Billing
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Ride.Dynamics
import OAI.Analysis.AsymptoticField.AnalyticDisc.Family
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CylindricalReduction
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Ride

open Analysis.AsymptoticField Packet Compact ElasticDrive
open scoped FastPack

/-! ## Stiff estimates

For the broader wake solver near a narrow ride we collect
estimates of the **corrected** derivatives — those which mask
the fast phase. These benefit from the gain for the conservative
derivatives (see Compact). They make the velocity update
contractive after the scalar transport inverse.
-/

section

variable {R : Type} [CommRing R] [Grid R]

/-- Cross-component of the gauge velocity (M). -/
def crossDamp : R := Grid.damp * (Grid.speed * Grid.pitch)

/-- Corrected axial derivative. -/
def Qz (f : R) := Grid.dz f + Grid.damp * Grid.dq f

/-- Corrected angular derivative. -/
def Qa (f : R) := Grid.da f + crossDamp * Grid.dq f

def Kit.divergence (x : Kit R) (r : Run R) :=
  Grid.dz (x.u r) + Grid.da (x.v r) + Grid.dq (x.w r)

structure Soft (P : R → Prop) (f : R) : Prop where
  z : P (Qz f)
  a : P (Qa f)

/-- Estimates for scalar advection and its linearization, in a
class `P` of fields small with axial decay. -/
structure Stiff (P : R → Prop) (x : Kit R) (r : Run R) : Prop where
  q : Grid.dq x.Z = 0
  div : P (x.divergence r)
  b : Soft P (x.u r - Grid.speed)
  v : Soft P (x.v r)
  s : Soft P (x.s r)
  DY : P (x.D r (2 * x.Y))
  Z : Soft P x.Z
  H : P (x.H r)
  H_soft : Soft P (x.H r)
  DQz : P (x.D r (Qz x.Z))
  DQa : P (x.D r (Qa x.Z))

variable {P : R → Prop} {x : Kit R} {r : Run R}
theorem Stiff.dz (h : Stiff P x r) : P (Grid.dz x.Z) := by simpa [Qz, h.q] using h.Z.z
theorem Stiff.da (h : Stiff P x r) : P (Grid.da x.Z) := by simpa [Qa, h.q] using h.Z.a

end

variable [Scale]

abbrev budget (z : 𝓡) := Real.exp (-0.001) / max ‖B‖ (zSpan z)

abbrev Suppressed (f : Qpkt) :=
  CompactSym .narrow f ∧ ∀ z, WOver f pWeight (ZPatch z) (.const (budget z))

/-! ## Inputs

Distinguish

* core: `‖z‖ ≤ ‖B‖ / ‖K‖`,
* window: `‖z‖ ≤ ‖B‖`,
* upstream: left of window.

"Outside" (out) means outside the **core**.
-/

/-- Cost hypotheses for the area perturbation. -/
structure AreaBounds (f : Qpkt) : Prop where
  bound (z) :
    WOver f pWeight (ZPatch z)
      (.kr (‖A‖ / ‖K‖ * ‖D‖^500) (‖A‖ * ‖D‖^500))
  out (z) (hz : ‖B‖ / ‖K‖ < ‖z‖) :
    WOver f pWeight (ZPatch z)
      (.kr (Real.exp (-12)) (‖A‖ * ‖D‖^500))
  up (z) (hz : ZLeft ‖B‖ z) :
    WOver f pWeight (ZPatch z) (.const (Real.exp (-4.999)))
  up_tt (z) (hz : ZLeft ‖B‖ z) :
    WOver (dt (dt f)) pWeight (ZPatch z) (.const (Real.exp (-4.999) * zGain z ^ 2))
  up_zt (z) (hz : ZLeft ‖B‖ z) :
    WOver (dz (dt f)) pWeight (ZPatch z) (.const (Real.exp (-4.999) * zGain z ^ 2))
  up_zz (z) (hz : ZLeft ‖B‖ z) :
    WOver (dz (dz f)) pWeight (ZPatch z) (.const (Real.exp (-4.999) * zGain z ^ 2))

/-- Cost hypotheses for a (reduced) pressure perturbation, weaker
downstream in the masked version. -/
structure PressBounds (μ : Bool) (f : Qpkt) : Prop where
  bound (z) :
    WOver f pWeight (ZPatch z)
      (.kr (‖A‖ * ‖D‖^200) (‖A‖ * ‖D‖^200 * maskGain μ z))
  out (z) (hz : ‖B‖ / ‖K‖ < ‖z‖) :
    WOver f pWeight (ZPatch z)
      (.kr (Real.exp (-12)) (‖A‖ * ‖D‖^200 * maskGain μ z))
  up (z) (hz : ZLeft ‖B‖ z) :
    WOver f pWeight (ZPatch z)
      (.const (Real.exp (-4.999) * zGain z ^ 2))

abbrev tiny : ℝ := Real.exp (-10)
abbrev Tiny (f : Qpkt) := WOver f pWeight Set.univ (.const tiny)

structure OldBounds (x : Kit Qpkt) : Prop extends Free x where
  Y : WOver (2 * x.Y₀ - 1) pWeight Set.univ (.kr tiny (Real.exp (-0.3)))
  Y_z : Tiny (dz x.Y₀)
  Y_t : dt x.Y₀ = 0
  Y_a : da x.Y₀ = 0
  Y_q : dq x.Y₀ = 0

/-- Density budget relative to a local majorant `M(q)` (not M
of the speed gauge), allowed zero. -/
structure Budget (M : 𝓡 → ℝ) (x : Kit Qpkt) : Prop where
  nonneg (q) : 0 ≤ M q
  le_one (q) : M q ≤ 1
  m₀ (z q) : WOver x.m₀ pWeight (QPatch z q)
    (M q • Cost.kr (‖eps‖ * ‖D‖^120) 1)

/-- Eligibility for the direct solver with mask flag μ, symbol
width w and majorant M. Area, pressure, and their output estimates
use particle startup weight `pWeight`. -/
structure Ready (μ : Bool) (w : Width) (M : 𝓡 → ℝ) (x : Kit Qpkt) : Prop where
  sym : x.All (CompactSym w)
  area : AreaBounds x.dY
  pressure : ∃ p, CompactSym w p ∧ dq p = 0 ∧ PressBounds μ p ∧
    x.fz = -gz p ∧ x.fa = -da p
  dY_q : dq x.dY = 0
  old : OldBounds x
  budget : Budget M x
  dY_silent : Silent x.dY
  fz_silent : Silent x.fz
  fa_silent : Silent x.fa

/-! ## Outputs -/

/-- Bounds for velocity and angular momentum changes. -/
structure VelBounds (f : Qpkt) : Prop where
  bound (z) :
    WOver f pWeight (ZPatch z) (.const (‖K‖ * ‖A‖ * ‖D‖^210))
  up (z) (hz : ZLeft ‖B‖ z) :
    WOver f pWeight (ZPatch z) (.const (Real.exp (-4.84) * zGain z))
  pre (z) (hz : ZLeft (‖B‖ / ‖K‖) z) :
    WOver f pWeight (ZPatch z)
      ((‖K‖ * ‖A‖ * ‖D‖^210) • Cost.kr (Real.exp (-1)) 1)

/-- Better acceleration bound near resonance. -/
structure AccelBounds (f : Qpkt) : Prop where
  bound (z) :
    WOver f pWeight (ZPatch z) (.const (‖K‖ * ‖A‖ * ‖D‖^520))
  up (z) (hz : ZLeft ‖B‖ z) :
    WOver f pWeight (ZPatch z) (.const (Real.exp (-4.98) * zGain z ^ 2))

  band (z q) (hq : ‖q - 1‖ ≤ ‖D‖^2 / ‖K‖) :
    WOver f pWeight (QPatch z q) (.const (‖A‖ * ‖D‖^520))

/-- Bounds for density change. K is on the scale ε even through
the wide core. Less is asserted in the wake — we no longer need
a quadratic approximation there. -/
structure MassBounds (M : 𝓡 → ℝ) (f : Qpkt) : Prop where
  bound (z q) :
    WOver f pWeight (QPatch z q) (M q • Cost.kr (Real.exp (-0.005)) (‖eps‖ * ‖D‖^220))
  core (z q) (hz : ¬ ZRight ‖D‖ z) :
    WOver f pWeight (QPatch z q) (M q • Cost.const (‖eps‖ * ‖D‖^220))
  up (z q) (hz : ZLeft ‖B‖ z) :
    WOver f pWeight (QPatch z q) (M q • Cost.const (Real.exp (-2)))
  plate (z q) (hz : ‖z‖ ≤ ‖D‖) (hq : ‖q - 2‖ < 1) :
    WOver f pWeight (QPatch z q) (M q • Cost.kr (‖A‖ * ‖D‖^220) (‖eps‖ * ‖D‖^220))
  travel (z q) (hz : ¬ ZRight ‖B‖ z) :
    WOver (Compact.travel f) pWeight (QPatch z q)
      (M q • Cost.kr (‖eps‖ * ‖D‖^220) (‖K‖ * ‖A‖ * ‖D‖^220))

abbrev ZeroOnZ (Z : Set 𝓡) (f : Qpkt) := Agree (Column Z) f 0

/-- Output for one direct problem. Among extra estimates:
on low labels, gain for the axial derivative of velocity; an
angular momentum K-component peak bound; `slip` for inversion
of advection in the compact class (if testing wide, through a
bit of wake); `stiff` corrected derivative bounds. -/
structure Good (μ : Bool) (w : Width) (M : 𝓡 → ℝ) (x : Kit Qpkt) (r : Run Qpkt) : Prop where
  ready : Ready μ w M x
  sym : r.All (CompactSym w)
  silent : r.All Silent
  equation : (x.residual r).All (ZeroOnZ (active μ))
  du : VelBounds r.du
  dv : VelBounds r.dv
  du_z (z) (hz : ‖z‖ ≤ ‖D‖) :
    WOver (dz r.du) pWeight (ZPatch z) ⟨Real.exp (-0.4), 1, 1⟩
  dv_z (z) (hz : ‖z‖ ≤ ‖D‖) :
    WOver (dz r.dv) pWeight (ZPatch z) ⟨Real.exp (-0.4), 1, 1⟩
  s : VelBounds (x.s r)
  rr_sym : CompactSym w (x.rr r)
  rr : AccelBounds (x.rr r)
  dm : MassBounds M r.dm
  m (z q) : WOver (x.m r) pWeight (QPatch z q) (.const (M q))
  up_Du (z) (hz : ZLeft ‖B‖ z) :
    WOver (x.D r (x.u r)) pWeight (ZPatch z) (.const (Real.exp (-4.8) * zGain z ^ 2))
  up_Dv (z) (hz : ZLeft ‖B‖ z) :
    WOver (x.D r (x.v r)) pWeight (ZPatch z) (.const (Real.exp (-4.8) * zGain z ^ 2))
  angular_peak : ‖kp (x.s r)‖ ≤ Real.exp (-0.429)
  stiff : w = .narrow → Stiff Suppressed x r
  slip {w' z q f R a} [Weight R]
    (hz : w' = .narrow ∨ ¬ ZRight (Real.exp 0.141) z)
    (hf : CompactSym w' f) (ha : 0 ≤ a)
    (h : WOver f R (QPatch z q) (.const a)) :
    WOver (x.D r f - travel f) R (QPatch z q) (.const (budget z * a))

/-! ## Comparisons and specification -/

/-- Comparison, including rr, possibly weaker on density. -/
structure Linked (motion density : Qpkt → Qpkt → Prop)
    (x x' : Kit Qpkt) (r r' : Run Qpkt) : Prop extends Run.Rel motion density r r' where
  kit : Kit.Rel motion density x x'
  rr : motion (x.rr r) (x'.rr r')

abbrev AtFront (f g : Qpkt) := Agree (Column front) f g

/-- Agree up to core; both have no high labels there. -/
structure Pre (f g : Qpkt) : Prop where
  agree : Agree (Column precore) f g
  no_k : Agree (Column precore) (kp f) 0

/-- Agree up to core on non-high labels. -/
abbrev PreRest (f g : Qpkt) :=
  Agree (Column precore) (f - kp f) (g - kp g)

/-- Vanish beyond transport distance. -/
abbrev Short (f : Qpkt) := ZeroOnZ {z | ‖emissionTimescale‖ < ‖z‖} f

class Solver where
  solve : Bool → Kit Qpkt → Run Qpkt

export Solver (solve)

/-- Horizontal solver specification.
`Direct μ w` means: if no mask, then narrow.
Returns good solutions, with analytic dependence, reality, locality
(comparison on front; comparison of non-high density in the absence
of high motion on precore), support and vertical rate control. -/
class SolverLaw [Solver] : Prop where
  good {μ w M x} (d : Direct μ w) (hx : Ready μ w M x) :
    Good μ w M x (solve μ x)
  rig {μ w} (d : Direct μ w) (M) :
    RigOn (solve μ) {x | Ready μ w M x}
  real {μ w M x} (d : Direct μ w) (hx : Ready μ w M x)
      (h : x.All (fun f => star f = f)) :
    (solve μ x).All (fun f => star f = f)
  front {μ w M x μ' w' M' x'}
      (d : Direct μ w) (hx : Ready μ w M x)
      (d' : Direct μ' w') (hx' : Ready μ' w' M' x')
      (h : Kit.Rel AtFront AtFront x x') :
    Linked AtFront AtFront x x' (solve μ x) (solve μ' x')
  pre {μ w M x μ' w' M' x'}
      (d : Direct μ w) (hx : Ready μ w M x)
      (d' : Direct μ' w') (hx' : Ready μ' w' M' x')
      (h : Kit.Rel Pre PreRest x x') :
    Linked Pre PreRest x x' (solve μ x) (solve μ' x')
  short {μ w M x} (d : Direct μ w) (hx : Ready μ w M x)
      (hy : Short x.dY) (hz : Short x.fz) (ha : Short x.fa) :
    (solve μ x).All Short ∧ Short (x.rr (solve μ x))
  y_rate {μ w M x} (d : Direct μ w) (hx : Ready μ w M x)
      (hy : x.All Qpkt.YRate) :
    (solve μ x).All Qpkt.YRate ∧ Qpkt.YRate (x.rr (solve μ x))

/-! ## A few consequences -/

variable {μ : Bool} {w : Width} {M : 𝓡 → ℝ} {x : Kit Qpkt} {r : Run Qpkt}

private theorem norm_of_patches {f c}
    (h : ∀ z, WOver (f : Qpkt) pWeight (ZPatch z) c) : ‖f‖ ≤ c.top :=
  WOver.norm (w := pWeight) (fun _ hy _ => h _ _ hy (mem_zPatch_self _))

theorem VelBounds.norm {f} (h : VelBounds f) : ‖f‖ ≤ ‖K‖ * ‖A‖ * ‖D‖^210 :=
  (norm_of_patches h.bound).trans (by cost_le)

theorem Ready.near₀ (h : Ready μ w M x) : ‖2 * x.Y₀ - 1‖ < 1 :=
  h.old.Y.norm.trans_lt (by cost_le)

theorem Ready.near (h : Ready μ w M x) : ‖2 * x.Y - 1‖ < 1 := by
  rw [Kit.Y, mul_add, add_sub_right_comm, two_mul x.dY]
  have e := (norm_of_patches h.area.bound).trans_lt (show _ < 1 by cost_le)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.near₀
    ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt e e)))

namespace Good

variable (h : Good μ w M x r)
include h

theorem compact_v : CompactSym w (x.v r) := by rw [h.ready.old.v_eq]; exact h.sym.dv

theorem compact_u : CompactSym w (x.u r) := by
  rw [h.ready.old.u_eq]
  exact compact_speed.add h.sym.du

theorem compact_m : CompactSym w (x.m r) := h.ready.sym.m₀.add h.sym.dm

theorem spin_sym : CompactSym w (x.s r) := by
  rw [Kit.s, two_mul]
  have y := h.ready.sym.Y₀.add h.ready.sym.dY
  exact (y.add y).mul h.compact_v

end Good

theorem Ready.fm_silent (h : Ready μ w M x) : Silent x.fm := by
  rw [h.old.mass]
  exact fun _ _ _ _ => rfl

theorem Good.residual_zero (h : Good μ w M x r) (full : μ = false) :
    x.residual r = 0 := by
  have vanish {f} (hf : ZeroOnZ (active μ) f) : f = 0 :=
    Pack.ext fun _ => TrigonometricField.ext fun _ hx => hf _ _ hx
      (by rw [full, active_false]; trivial)
  exact Prod.ext (vanish h.equation.du) (Prod.ext (vanish h.equation.dv) (vanish h.equation.dm))

theorem Good.horizontal (h : Good μ w M x r) (full : μ = false) :
    x.D r (x.u r) + x.rr r * dz x.Z = x.fz :=
  h.ready.old.horizontal (h.residual_zero full)

theorem Good.azimuthal (h : Good μ w M x r) (full : μ = false) :
    x.D r (x.s r) + x.rr r * da x.Z = x.fa :=
  h.ready.old.azimuthal (h.residual_zero full)

section
theorem Ready.residual_play {μ w M x} (h : Ready μ w M x) (r) :
    (Kit.play x).residual (Run.play r) = Run.play (x.residual r) :=
  (x.play_residual r (near_unit h.near₀) (near_unit h.near)).symm

theorem Good.residual_full {w M x r} (h : Good false w M x r) :
    (Kit.play x).residual (Run.play r) = 0 := by
  rw [h.ready.residual_play, h.residual_zero rfl, map_zero]

end

/-! ## Adding small errors -/

variable {f g : Qpkt}

theorem PressBounds.add_small (hf : PressBounds μ f)
    (h : WOver g pWeight Set.univ (.const (Real.exp (-16)))) : PressBounds μ (g + f) :=
  let b z := h.restrict (Set.subset_univ (ZPatch z))
  { bound z := ((b z).add (hf.bound z)).mono (by unfold maskGain; split <;> cost_le)
    out z e := ((b z).add (hf.out z e)).mono (by unfold maskGain; split <;> cost_le)
    up z e := ((b z).add (hf.up z e)).mono (by cost_le) }

theorem AreaBounds.add_small (hf : AreaBounds f)
    (hg : CompactSym w g)
    (h : WOver g pWeight Set.univ (.const (Real.exp (-16)))) : AreaBounds (g + f) :=
  let b z := h.restrict (Set.subset_univ (ZPatch z))
  let d z := (b z).zbill hg
  let t z := (d z).dt.zbill hg.dt
  { bound z := ((b z).add (hf.bound z)).mono (by cost_le)
    out z e := ((b z).add (hf.out z e)).mono (by cost_le)
    up z e := ((b z).add (hf.up z e)).mono (by cost_le)
    up_tt z e := by
      rw [map_add, map_add]; exact ((t z).dt.add (hf.up_tt z e)).mono (by cases w <;> cost_le)
    up_zt z e := by
      rw [map_add, map_add]; exact ((t z).dz.add (hf.up_zt z e)).mono (by cases w <;> cost_le)
    up_zz z e := by
      rw [map_add, map_add]
      exact (((d z).dz.zbill hg.dz).dz.add (hf.up_zz z e)).mono (by cost_le) }

end HarmonicTransfer.Ride

/-!
## Precore comparison algebra

Comparing two horizontal solutions on the precore region, we are
especially interested in the case of motion with no K parts. There
the density evolves separately on K parts and on non-K parts.
-/

namespace HarmonicTransfer.Ride

open Analysis.AsymptoticField Packet Compact
open scoped FastPack

variable [Scale] {f f' g g' : Qpkt}

theorem kp_mul_left {s} (hf : Agree s (kp f) 0) (g : Qpkt) :
    Agree s (kp (f * g)) (f * kp g) := by
  intro i x hx hxs
  have h j (hne : f j x ≠ 0) : (i - j).isK ↔ i.isK := by
    have hj : ¬ j.isK := fun hj => hne <| by
      have hg := hf j x hx hxs
      rw [kp_apply, ite_eq_left hj] at hg
      exact hg
    rw [Label.isK_iff, not_not] at hj
    simp only [Label.isK_iff, map_sub, hj, sub_zero]
  rw [kp_apply]
  split
  next hi =>
    rw [mul_at, mul_at]
    refine tsum_congr fun j => ?_
    by_cases hj : f j x = 0
    · rw [hj, zero_mul, zero_mul]
    rw [kp_apply, ite_eq_left ((h j hj).mpr hi)]
  next hi =>
    refine (mul_at_zero (fun j k e => ?_)).symm
    by_cases hj : f j x = 0
    · rw [hj, zero_mul]
    have : ¬ k.isK := by
      rw [show k = i - j by rw [← e]; abel, h j hj]
      exact hi
    rw [kp_apply, ite_eq_right this, TrigonometricField.zero_apply, mul_zero]

namespace Pre

theorem symm (h : Pre f f') : Pre f' f where
  agree := h.agree.symm
  no_k := (h.agree.symm.part _).trans h.no_k

theorem zero : Pre 0 0 := ⟨.refl _ _, by rw [map_zero]⟩

theorem add (h : Pre f f') (k : Pre g g') : Pre (f + g) (f' + g') where
  agree := h.agree.add k.agree
  no_k := by
    rw [map_add]
    exact (h.no_k.add k.no_k).trans (.of_eq (add_zero _))

theorem sub (h : Pre f f') (k : Pre g g') : Pre (f - g) (f' - g') where
  agree := h.agree.sub k.agree
  no_k := by
    rw [map_sub]
    exact (h.no_k.sub k.no_k).trans (.of_eq (sub_zero _))

theorem mul (h : Pre f f') (k : Pre g g') : Pre (f * g) (f' * g') where
  agree := h.agree.mul k.agree
  no_k := (kp_mul_left h.no_k g).trans ((k.no_k.mul_left f).trans (.of_eq (mul_zero _)))

theorem single (a : TrigonometricField qSlab) : Pre (Pack.single 0 a) (Pack.single 0 a) := by
  refine ⟨.refl _ _, ?_⟩
  intro i x _ _
  rw [kp_apply]
  split
  next hi => rw [Pack.single_apply, ite_eq_right hi.ne_zero.symm]; rfl
  rfl

theorem one : Pre 1 1 := by rw [← Pack.single_zero_one]; exact single _

theorem speed : Pre speed speed := single _
theorem damp : Pre damp damp := single _
theorem pitch : Pre pitch pitch := single _

end Pre

namespace PreRest

theorem refl (f) : PreRest f f := Agree.refl _ _

private theorem add_rest (f g : Qpkt) : f + g - kp (f + g) = (f - kp f) + (g - kp g) := by
  rw [map_add]
  abel

private theorem sub_rest (f g : Qpkt) : f - g - kp (f - g) = (f - kp f) - (g - kp g) := by
  rw [map_sub]
  abel

theorem add (h : PreRest f f') (k : PreRest g g') : PreRest (f + g) (f' + g') := by
  rw [PreRest, add_rest, add_rest]
  exact Agree.add h k

theorem sub (h : PreRest f f') (k : PreRest g g') : PreRest (f - g) (f' - g') := by
  rw [PreRest, sub_rest, sub_rest]
  exact Agree.sub h k

private theorem rest_mul_left (h : Pre f f') (g) :
    Agree (Column precore) (f * g - kp (f * g)) (f * (g - kp g)) := by
  rw [mul_sub]
  exact Agree.sub (.refl _ _) (kp_mul_left h.no_k g)

theorem mul (h : PreRest f f') (k : Pre g g') : PreRest (f * g) (f' * g') := by
  rw [mul_comm, mul_comm f']
  exact ((rest_mul_left k f).trans (k.agree.mul h)).trans (rest_mul_left k.symm f').symm

end PreRest

end HarmonicTransfer.Ride

end

end OAI.MathematicalPhysics.NavierStokes
