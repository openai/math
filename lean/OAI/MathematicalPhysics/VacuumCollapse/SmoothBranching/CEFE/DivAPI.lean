module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Split
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Compatibility of the exterior systems

We give precise formulas for transformation under splitting, and
Bianchi/divergence identities. The latter (e.g. `div_split`) take
the following form: the exterior derivative of any of the four
residual forms is a universal polynomial in pointwise values, **linear
in** the tuple consisting of all residual forms together with source
errors (asymmetry, trace, conservation). In this generality these are
particularly useful for recovering the full equations of motion
from reduced equations.

See Zc2, Rf2 of the manuscript; [CV], "A potential for the rescaled
curvature"; [ADS], "A divergence formulation..." (`aprobe`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false
noncomputable section
open scoped FastInstances FastInstances.Normed

/-! ## Triangular transformations on residuals -/

/-- Change H from divergence version back -/
def corrH (a : Frm LorAlg) (r : Res) : Tri HP :=
  r.H + w12 packAct a (de r.F)

/-- Change H to divergence version -/
def toDiv (a : Frm LorAlg) (r : Res) : Res :=
  (r.E, r.F, r.G, r.H - w12 packAct a (de r.F))

/-- Unsplit residuals from split residuals (common H) -/
def toUnsplit (a : Frm LorAlg) (r : Res) : Res :=
  (r.E,
   r.F + w11 insertJ r.E a,
   r.G + w21 TAlg.op r.F a +
     w12 (fun I b => I.Ω • b) r.E (lSquare a),
   r.H)

/-! ## Derivative and errors -/

def DivRes := Two Tcr × Tri TAlg × LorAlg × HP
cefe_inst DivRes as Two Tcr × Tri TAlg × LorAlg × HP

def DivRes.dE (r : DivRes) := r.1
def DivRes.dF (r : DivRes) := r.2.1
def DivRes.dG (r : DivRes) := r.2.2.1
def DivRes.dH (r : DivRes) := r.2.2.2

def Res.W (r : Res) : Tri Slot := fun i => (r.G i, r.H i)

def divOf (p : Frm Res) : DivRes :=
  (d₁ (fun i => (p i).E), d₂ (fun i => (p i).F),
   d₃ (fun i => (p i).G), d₃ (fun i => (p i).H))

/-- Exterior derivatives of a residual field -/
def divRes (r : V 4 → Res) (z : V 4) := divOf (parts r z)

/-- Source asymmetry (wedge), trace discrepancy and conservation
error -/
abbrev SrcErr := LorAlg × ℝ × V 4

def srcErr (I : Tcr) (A : Frm TAlg) (Y : Current) (c : ℝ) (dY : V 4) : SrcErr :=
  (asymSource (legs A) Y, traceSource (legs A) Y - I.Ω * c, consError I A Y c dY)

def srcErrAt (I : Tcr) (A : Frm TAlg) (Y : V 4 → Current) (z : V 4) (c : ℝ) :=
  srcErr I A (Y z) c (d₃ (parts Y z))

def algErr (I : Tcr) (b : LorAlg) (t : ℝ) : Slot :=
  ((-I.s) • b.dual, - b.dual.act I.n, (-t) • I.n)

/-- Common right hand side of Bianchi in divergence form.
For unsplit, m has only b component, T is the input source
and this directly applies. For split, T includes the wave
current and the conservation error needs a correction. -/
def divModel (I : Tcr) (U : Frm TAlg) (m : Two Slot) (T : Current)
    (r : Res) (err : SrcErr) : DivRes :=
  let dE := map₂ (fun f : TAlg => f.act I) r.F - w11 TAlg.act U r.E
  let dF :=
    w12 couple r.E m + (fun i => couple I (r.W i)) - w12 TAlg.br U r.F
  let dW :=
    w22 slotAct r.F m + w13 feed r.E T +
    feed I err.2.2 + algErr I err.1 err.2.1 -
    w13 slotAct U r.W
  (dE, dF, dW)

def Raw.div (x : Raw) (Y : Current) (r : Res) (err : SrcErr) : DivRes :=
  divModel x.I x.A (pair₂ x.r 0) Y r err

def currentLeak (a : Frm LorAlg) (r : Res) : V 4 :=
  -w13 pairCurrent a (r.H + (2:ℝ)⁻¹ • w12 packAct a (de r.F))

def Split.divDiv (u : Split) (Y : Current) (r : Res) (err : SrcErr) : DivRes :=
  divModel u.I u.U u.m (Y + u.J) r
    (err.1, err.2.1, err.2.2 + currentLeak u.a r)

def Split.div (u : Split) (da : Two LorAlg) (Y : Current) (r : Res) (err : SrcErr) : DivRes :=
  let dr := u.divDiv Y (toDiv u.a r) err
  (dr.dE, dr.dF, dr.dG,
    dr.dH + (w22 packAct da (de r.F) -
      w13 packAct u.a (fun i => (dr.dF i).e)))

open scoped ContDiff

/-- Splitting, current identity and Bianchi identities -/
class DivAPI : Prop where
  toDiv_res (u : Split) (d : SplitD) (Y : Current) :
    toDiv u.a (u.res d Y) = u.resDiv d Y

  unsplit_raw {u : V 4 → Split} {z : V 4}
      (hu : ContDiffAt ℝ 1 u z)
      (ha : ContDiffAt ℝ 2 (fun y => (u y).a) z) (Y : Current) :
    unsplitAt (raw u) z Y = toUnsplit (u z).a (resAt u z Y)

  d_ell {u : V 4 → Split} {z : V 4}
      (hu : DifferentiableAt ℝ u z) :
    d₂ (parts (fun y => (u y).ell) z) = (u z).dEll (splitD u z)

  /-- The conservation law for the wave current in terms
  of *undifferentiated* fields and divergence-form residuals -/
  d_current {u : V 4 → Split} {z : V 4}
      (hu : DifferentiableAt ℝ u z) (Y : Current) :
    consError (u z).I (u z).U (u z).J 0 (d₃ (parts (fun y => (u y).J) z)) +
      w22 pairCurrent (u z).b (u z).ell =
    currentLeak (u z).a (resDivAt u z Y) +
      (u z).I.Ω • w13 LorAlg.act (u z).a Y

  /-- Unsplit compatibility -/
  div_raw {X : V 4 → Raw} {z : V 4}
      (hX : ContDiffAt ℝ 2 X z)
      {Y : V 4 → Current} (hY : DifferentiableAt ℝ Y z)
      (c : ℝ) :
    divRes (fun y => unsplitAt X y (Y y)) z =
      (X z).div (Y z) (unsplitAt X z (Y z)) (srcErrAt (X z).I (X z).A Y z c)

  /-- Split compatibility in divergence form -/
  div_split_div {u : V 4 → Split} {z : V 4}
      (hu : ContDiffAt ℝ 2 u z)
      {Y : V 4 → Current} (hY : DifferentiableAt ℝ Y z)
      (c : ℝ) :
    divRes (fun y => resDivAt u y (Y y)) z =
      (u z).divDiv (Y z) (resDivAt u z (Y z)) (srcErrAt (u z).I (u z).A Y z c)

  /-- Split compatibility. Here coefficients can involve a derivative. -/
  div_split {u : V 4 → Split} {z : V 4}
      (hu : ContDiffAt ℝ 2 u z)
      {Y : V 4 → Current} (hY : DifferentiableAt ℝ Y z)
      (c : ℝ) :
    divRes (fun y => resAt u y (Y y)) z =
      (u z).div (splitD u z).da (Y z) (resAt u z (Y z)) (srcErrAt (u z).I (u z).A Y z c)

/-! ## Consequences for vanishing -/

section
open scoped VRing

variable (a : Frm LorAlg) (r : Res)

lemma toUnsplit_neg :
    toUnsplit (-a) (toUnsplit a r) = r := by vring

lemma toDiv_neg :
    toDiv (-a) (toDiv a r) = r := by vring

lemma toUnsplit_zero :
    toUnsplit a 0 = 0 := by vring

lemma toDiv_zero :
    toDiv a 0 = 0 := by vring

private def lift (s : ResSp) : Res :=
  (join 0 s.1, (0, s.2.1), join s.2.2.1 0, join s.2.2.2 0)

private lemma spatial_lift :
    (toUnsplit a (lift r.spatial)).spatial = (toUnsplit a r).spatial := by
  vring

lemma toUnsplit_spatial_zero (h : r.spatial = 0) :
    (toUnsplit a r).spatial = 0 := by
  rw [← spatial_lift, h, show lift 0 = 0 by vring, toUnsplit_zero]
  rfl

lemma toDiv_spatial_zero (h : r.spatial = 0) :
    (toDiv a r).spatial = 0 := by
  have g : (toDiv a (lift r.spatial)).spatial = (toDiv a r).spatial :=
    by vring
  rw [← g, h, show lift 0 = 0 by vring, toDiv_zero]
  rfl

lemma toUnsplit_eq_zero :
    toUnsplit a r = 0 ↔ r = 0 :=
  ⟨fun h => by rw [← toUnsplit_neg a r, h, toUnsplit_zero], fun h => by rw [h, toUnsplit_zero]⟩

lemma toDiv_eq_zero :
    toDiv a r = 0 ↔ r = 0 :=
  ⟨fun h => by rw [← toDiv_neg a r, h, toDiv_zero], fun h => by rw [h, toDiv_zero]⟩

lemma toUnsplit_spatial_eq_zero :
    (toUnsplit a r).spatial = 0 ↔ r.spatial = 0 := by
  refine ⟨fun h => ?_, toUnsplit_spatial_zero a r⟩
  rw [← toUnsplit_neg a r]
  exact toUnsplit_spatial_zero _ _ h

lemma toDiv_spatial_eq_zero :
    (toDiv a r).spatial = 0 ↔ r.spatial = 0 := by
  refine ⟨fun h => ?_, toDiv_spatial_zero a r⟩
  rw [← toDiv_neg a r]
  exact toDiv_spatial_zero _ _ h

end

open DivAPI
variable [DivAPI]

theorem resDiv_zero (u : Split) (d : SplitD) (Y : Current) :
    u.resDiv d Y = 0 ↔ u.res d Y = 0 := by rw [← toDiv_res, toDiv_eq_zero]

theorem unsplit_zero {u : V 4 → Split} {z : V 4}
    (hu : ContDiffAt ℝ 1 u z)
    (ha : ContDiffAt ℝ 2 (fun y => (u y).a) z) (Y : Current) :
    unsplitAt (raw u) z Y = 0 ↔ resAt u z Y = 0 := by
  rw [unsplit_raw hu ha, toUnsplit_eq_zero]

theorem unsplit_spatial_zero {u : V 4 → Split} {z : V 4}
    (hu : ContDiffAt ℝ 1 u z)
    (ha : ContDiffAt ℝ 2 (fun y => (u y).a) z) (Y : Current) :
    (unsplitAt (raw u) z Y).spatial = 0 ↔ (resAt u z Y).spatial = 0 := by
  rw [unsplit_raw hu ha, toUnsplit_spatial_eq_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
