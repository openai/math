module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.ForceDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Helix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Poly.Interp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Observe -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCanonDevice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Spectrometer specification, for sharp force estimates

The carrier phase variation and observed label variation preserve
eikonal/transport, and the observed polynomials describe changes
of helicity readings. Only on the face is this description promised.
Here "on the face" means estimates after restriction `x ↦ foot x`.
Thus usable at jet level. Main estimate: `Lit.spectrum`.

Proof organization:
- Eikonal/transport; sharp direction via label chart.
- Derivatives of the oriented payload program; face-jet test against
  the coefficient tables.
- Nominal and reset response at the foot (`T_test`, `dT_test`).
- Cheap bad helicity; good-helicity calibration at nominal order.
- Tensor-grid extraction of signal coefficients and thus sharp
  reset-variation bounds.
- Good helicity at variation order with measured shift.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Fifth.Canon
open scoped Est EvRW Price

open ER
open Ep (K)
open scoped Accelerate FastAdditive

public section
namespace Spectrum

variable [Epoch]

/-- Carrier phase variation. This is fixed along tiny frequency arcs. -/
def phaseDot [Cur] (b : Base) (s : Sight) (f : Face)
    (δ : Base) (c : GFix) (df : FaceCoef) : X 4 → ℝ := /-impl-/
  Device.Panel.phase ⟨b, s, f⟩ ⟨δ, c, df⟩

section
variable [Cur]

@[expose] section
variable (p : Polar) (u v : Burst) (w : Window)

def dPhi (a : Bool) : X 4 → ℝ :=
  phaseDot u.b (p.eye a) (w.row (a, true)) v.b w.chart (w.dRow (a, true))

/-- Change of modulation divided by L. -/
def dBeta (a : Bool) (x : X 4) : ℝ :=
  gradY (p.beta a) ((p.eye a).Y x) ⬝ᵥ (readObs p u v w a).δY x

/-- Change of ray vector `g⁻¹ dΦ`. -/
def dVec (a : Bool) (x : X 4) : X 4 :=
  Raw.mv (invTen (u.b.g x)) (grad4 (dPhi p u v w a) x -
    Raw.mv (w.chart.metric u.b v.b x) ((p.eye a).vec u.b x))

/-- Change of normalized direction. -/
def dN (a : Bool) (x : X 4) : X 4 :=
  let dP := grad4 (dPhi p u v w a) x
  dP - (dP ⬝ᵥ (w.row (a, true)).frame.n x) • (p.eye a).cov x

/-- Stripped amplitude jet. Derivative components still include
LF phase differentiation. -/
def jet (i : Slot) (x : X 4) : FaceJet :=
  (if i.2 then ex (-p.modPhase i.1 x) else 1) • faceJet (u.face p i) x

/-- Nominal reading. Nominal LF modulation already stripped. -/
def T (i : Slot) (hel : Bool) (x : X 4) : ℂ :=
  Helix.read u.b (p.eye i.1) (w.row i).frame (p.pos i) hel K.val x
    (jet p u i x)

/-- Variation reading. As for `T`, nominal LF modulation already stripped; also
accounts for scalar reset and carrier rephasing. For use on the face. -/
def dT (i : Slot) (hel : Bool) (x : X 4) : ℂ :=
  let s := p.eye i.1
  let f := (w.row i).frame
  let k := Helix.imag (p.pos i) * (K.val : ℂ)
  let fac := w.reset + k * (dPhi p u v w i.1 x - w.chart.v x ⬝ᵥ s.cov x : ℝ)
  Helix.read u.b s f (p.pos i) hel K.val x (jet p v i x)
    + Helix.readChart u.b s f v.b w.chart hel x (jet p u i x)
    - fac * T p u w i hel x

/-- Leading nominal good-helicity reading: payload times a unit (`M` or its conjugate). -/
def lead (t : Payload) (i : Slot) (x : X 4) : ℂ :=
  turn (p.pos i) (M (p.eye i.1) (w.row i) x) * t i ((p.eye i.1).Y x)

/-- Per-slot discrepancy before modulation variation. -/
def shift (i : Slot) (x : X 4) : ℂ :=
  let o := readObs p u v w i.1
  let bias : ℂ := o.bias x - w.reset
  if i.2 then
    let ξ := p.L • gradY (p.beta i.1) ((p.eye i.1).Y x)
    let q := o.p w.reset x
    (if p.positive i.1 then q ξ else star (q (-ξ))) - bias
  else bias

end

end

/-- Coarse and eikonal info on all of World in the setting Lit. -/
structure Channel (d : ℝ) (p : ℋ Polar) (u v : ℋ Burst) (w : ℋ Window)
    (a : Bool) (x : ℋ (X 4)) : Prop where
  phi : K.Sym d 0.09 (dPhi p u v w a) x
  beta : K.Sym d 0.11 (dBeta p u v w a) x
  foot : Ev (dBeta p u v w a ((p.eye a).foot x) = 0)
  eikonal : K.Negl (dVec p u v w a x ⬝ᵥ (p.eye a).cov x +
    (p.eye a).vec u.b x ⬝ᵥ grad4 (dPhi p u v w a) x)
  transport : K.Negl (dVec p u v w a x ⬝ᵥ p.freq a x +
    (p.eye a).vec u.b x ⬝ᵥ grad4 (dBeta p u v w a) x)

/-- Sharp face info. Estimates at x.

The nominal good-helicity reading at the foot gives `lead` to leading order;
the variation gives `shift * lead`. “Positive” after turning:
in the negative-charge slot, this means the other helicity. -/
structure Data (e d r : ℝ) (p : ℋ Polar) (u v : ℋ Burst) (w : ℋ Window)
    (t : ℋ Payload) (i : Slot) (x : ℋ (X 4)) : Prop where
  lead_cost : K.Sym d 0 (lead p w t i) x
  shift_cost : K.Sym d r (shift p u v w i) x
  positive : K.Sym d (-0.95 * e) (fun y =>
    T p u w i (p.pos i) ((p.eye i.1).foot y) - lead p w t i y) x
  variation : K.Sym d (r - 0.95 * e) (fun y =>
    dT p u v w i (p.pos i) ((p.eye i.1).foot y) -
      shift p u v w i y * lead p w t i y) x
  negative : K.Sym d (-0.869) (fun y =>
    T p u w i (!p.pos i) ((p.eye i.1).foot y)) x
  negative_var : K.Sym d 0.194 (fun y =>
    dT p u v w i (!p.pos i) ((p.eye i.1).foot y)) x

/-- Rough regularity required on amplitude jets. -/
@[expose] def Regular (d : ℝ) (p : ℋ Polar) (u v : ℋ Burst) : Prop :=
  ∀ i x, World x → K.Sym d 10000 (jet p u i) x ∧ K.Sym d 10000 (jet p v i) x

end Spectrum
end

variable [Epoch] [ladder : Ladder]
variable {e d r : ℝ} {p : ℋ Polar} {u v : ℋ Burst} {w : ℋ Window}
variable {t : ℋ Payload} {x : ℋ (X 4)}

include ladder

/-! ## Eikonal/transport variations -/

-- begin internal

open Device
open scoped EstAuto

omit [Epoch] ladder in
lemma dot_grad4 (v : X 4) (f : X 4 → ℝ) (x : X 4) :
    v ⬝ᵥ grad4 f x = fderiv ℝ f x v := (fderiv_eq_sum f x v).symm

omit [Epoch] ladder in
lemma gradY_dot (f : X 3 → ℝ) (x v : X 3) :
    gradY f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [dotProduct_comm]
  exact (fderiv_eq_sum f x v).symm

-- end internal

namespace Polar.Ok
variable {b : ℋ Base} (h : Polar.Ok e d b p) (hx : World x)
include h

include hx in
omit ladder in
public lemma dot_freq (a : Bool) (v : ℋ (X 4)) :
    Ev (v ⬝ᵥ p.freq a x =
      gradY (p.beta a) ((p.eye a).Y x) ⬝ᵥ fderiv ℝ (p.eye a).Y x v) := /-impl-/ by
  evt [(h.drift a x hx).1.diff le_top, ((h.eye a).Y_reg x hx).1.diff le_top] with hb hy
  rw [Polar.freq, dot_grad4, gradY_dot, fderiv_fun_comp _ hb hy]
  rfl

-- begin internal

omit ladder in
lemma wd : 0.8 * Ep.l ≤ d := by price only [h.slow, show 0 < Ep.l from Epoch.tiny_pos _]

lemma zd : Ep.z ≤ d := z_le.trans h.wd

include hx

lemma Yw (a : Bool) : K.Wander d (-d) (p.eye a).Y x :=
  (h.eye a).Y_wander hx h.zd

omit ladder in
lemma gradY_sym (a : Bool) : K.Sym d 0 (gradY (p.beta a)) ((p.eye a).Y x) :=
  .pi (fun i => ((h.drift a x hx).kpd i).kmono (by price))

-- end internal

end Polar.Ok

public theorem Polar.Ok.freq_sym {b : ℋ Base} (h : Polar.Ok e d b p) (hx : World x) (a : Bool) :
    K.Sym d 0 (p.freq a) x := /-impl-/ by
  exact .pi (fun i =>
    (((h.Yw hx a).kthenD (h.drift a x hx)).kpd i).kmono (by price))

-- begin internal

omit ladder in
lemma alongY {b : ℋ Base} {s : ℋ Sight} (hs : Sight.Ok s b) (hx : World x) :
    K.Negl (fderiv ℝ s.Y x (s.vec b x)) := by
  have h := hs.along x hx
  simp_rw [jac_mv] at h
  exact h

-- end internal

public theorem Polar.Ok.transport {b : ℋ Base} (h : Polar.Ok e d b p) (hx : World x) (a : Bool) :
    K.Negl ((p.eye a).vec b x ⬝ᵥ p.freq a x) := /-impl-/ by
  evrw [h.dot_freq hx a ((p.eye a).vec b x)]
  intro r
  est [((h.Yw hx a).kthen (h.gradY_sym hx a)).kval, alongY (h.eye a) hx r]

namespace Lit
open scoped Dominance

open Spectrum

-- begin internal

abbrev panel (p : Polar) (u : Burst) (w : Window) (i : Slot) : Panel :=
  ⟨u.b, p.eye i.1, w.row i⟩

abbrev edit (v : Burst) (w : Window) (i : Slot) : Edit :=
  ⟨v.b, w.chart, w.dRow i⟩

-- Here and below parenthesized RHS to avoid generating unexpanders for local shorthand.

local notation "P" => (panel p u w)
local notation "V" => (edit v w)

-- end internal

section
variable (h : Lit e d p u v w) (hx : World x)
include h hx

-- begin internal

section
omit ladder hx

lemma pol : Polar.Ok e d u.b p := h.valid.polar
lemma base : Base.Ok u.b := h.pol.reg.toOk
lemma eye (a : Bool) : Sight.Ok (p.eye a) u.b := h.pol.eye a

lemma ready (i : Slot) : Ready (P i) (V i) :=
  ⟨⟨h.base, h.eye _, h.window.row i⟩, h.window.clean.sized,
    h.window.clean.chart, h.window.dRow i⟩

end

-- end internal

public theorem metric_sym : K.Sym d 0.004 (w.chart.metric u.b v.b) x := /-impl-/
  (h.ready (true, true)).metric_sym hx h.pol.zd

-- begin internal

section
variable (a : Bool)

local notation "s" => (p.eye a)
local notation "vec" => (Sight.vec s u.b)
local notation "dvec" => (dVec p u v w a)
local notation "label" => (Obs.δY (readObs p u v w a))

lemma phi_sym : K.Sym d 0.05 (dPhi p u v w a) x :=
  ((h.ready (a, true)).phase_sym hx).kcost h.pol.wd

lemma label_sym : K.Sym d 0.06 label x :=
  ((h.ready (a, true)).label_sym hx).kcost h.pol.wd

lemma beta_sym (hy : K.Sym d r label x) : K.Sym d r (dBeta p u v w a) x := by
  unfold dBeta
  est [(h.pol.Yw hx a).kthen (h.pol.gradY_sym hx a)]

lemma transportY :
    K.Negl (fderiv ℝ (s).Y x (dvec x) + fderiv ℝ label x (vec x)) := by
  have ht := (h.ready (a, true)).along_label hx
  simp_rw [Sight.alongD_eq, Panel.negTransport, sub_neg_eq_add] at ht
  apply ht.congr
  evt []; exact add_comm ..

lemma transported :
    K.Negl (dvec x ⬝ᵥ p.freq a x + vec x ⬝ᵥ grad4 (dBeta p u v w a) x) := by
  let B : ℋ (X 3 → X 3 →L[ℝ] ℝ) := fderiv ℝ (p.beta a)
  have hb : K.Sym d 0 B ((s).Y x) :=
    (h.pol.drift a x hx).kfderiv.kmono (by price)
  have hl := h.label_sym hx a
  have hn : K.Negl (B ((s).Y x) (fderiv ℝ (s).Y x (dvec x) + fderiv ℝ label x (vec x)) +
      fderiv ℝ B ((s).Y x) (fderiv ℝ (s).Y x (vec x)) (label x)) := by
    intro r
    est [hb.kval, h.transportY hx a r, hb.drift.kfderiv.kval,
      alongY (h.eye a) hx (r - d - 0.06), hl.kval]
  evrw [h.pol.dot_freq hx a (dvec x)]
  unfold dBeta
  simp_rw [dot_grad4, gradY_dot]
  apply hn.congr
  evt [hb.1.diff le_top, (h.pol.Yw hx a).1.diff le_top, hl.1.diff le_top] with hb hy hl
  have hc : DifferentiableAt ℝ (fun x => B ((s).Y x)) x := hb.comp x hy
  rw [map_add, add_assoc, fderiv_clm_apply hc hl, fderiv_fun_comp x hb hy]
  rfl

local notation "dP" => (grad4 (dPhi p u v w a))
local notation "g" => (tensor u.b.g)
local notation "dg" => (GFix.metric w.chart u.b v.b)

omit h hx ladder [Epoch] in
lemma dVec_eq [Cur] :
    dvec x = (g x).inv.mv (dP x - Raw.mv (dg x) (vec x)) := by
  unfold dVec Raw.mv invTen
  rw [unpack_pack_eq (Mat.Symm.inv (unpack_swap _))]
  rfl

lemma eikonal : K.Negl (dvec x ⬝ᵥ (s).cov x + vec x ⬝ᵥ dP x) := by
  have he : K.Negl (vec x ⬝ᵥ dP x - Raw.mv (dg x) (vec x) ⬝ᵥ vec x / 2) :=
    (h.ready (a, true)).along_phase hx
  apply (he.add he).congr
  evt []
  have ht : (g x).inv.tp = (g x).inv :=
    (Mat.Symm.inv (unpack_swap _)).tp_eq
  rw [dVec_eq, dotProduct_comm ((g x).inv.mv _), ← Mat.dot_tp_mv, ht, sub_dotProduct]
  unfold Sight.vec
  rw [dotProduct_comm (dP x)]
  ring

/-! Sharper control of direction `dN` via the label equation.
Subtract a multiple of the ray tangent from the ray vector variation so
that component 1 vanishes. Then known label components determine the
remainder. All equations upgraded to jets via world interpolation. -/

lemma vec_sym : K.Sym d 0 vec x :=
  ((h.eye a).vec_sym h.base hx).kcost h.pol.zd

lemma dvec_sym : K.Sym d 0.06 dvec x :=
  ((h.ready (a, true)).vector_sym hx).kcost h.pol.wd

local notation "ratio" => (fun y => dvec y 1 * (vec y 1)⁻¹)

lemma ratio_sym : K.Sym d 0.06 ratio x :=
  (((h.dvec_sym hx a).apply 1).kmul
    (((h.vec_sym hx a).apply 1).kinv₀ ((h.eye a).transverse x hx))).kmono (by price)

local notation "dY" => (fderiv ℝ (Sight.Y s))

lemma sharp_dY (hy : K.Sym d r label x) :
    K.Sym d (r+d) (fun y => dY y (dvec y)) x := by
  have hd := h.pol.zd
  have hr : K.Sym d (r+d) (fun y => dY y (dvec y) + fderiv ℝ label y (vec y)) x := by
    apply hx.renew (a := 0.06 + d) h.pol.wd
    · intro y hw
      est [(h.pol.Yw hw a).kfderiv, h.vec_sym hw a, h.dvec_sym hw a,
        (h.label_sym hw a).drift.kfderiv]
    · intro y hw
      exact h.transportY hw a _
  simpa only [add_sub_cancel_right] using hr.sub
    ((hy.drift.kfderiv.keval (h.vec_sym hx a)).kmono (by price))

lemma sharp_W (hy : K.Sym d r label x) :
    K.Sym d (r+d) (fun y => dvec y - ratio y • vec y) x := by
  have hs := h.eye a
  have he : K.Sym d (r+d - 0.06) (fun y => dY y (vec y)) x :=
    hx.renew h.pol.wd
      (fun _ hw => (h.pol.Yw hw a).kfderiv.keval (h.vec_sym hw a))
      (fun _ hw => alongY hs hw _)
  have hf : K.Sym d (r+d) (fun y => (dY y (dvec y - ratio y • vec y), (0 : ℝ))) x := by
    simp_rw [map_sub, map_smul]
    est [h.sharp_dY hx a hy, h.ratio_sym hx a]
  have hb := (hs.forward_wander hx h.pol.zd).kthen
    (hs.back_wander hx h.pol.zd).kfderiv
  refine hx.sym_congr ?_ ((hb.keval hf).kmono (by price))
  intro y hw
  evt [hs.back_fderiv hw, (hs.transverse y hw).ne_zero] with hb hv
  simpa [mul_assoc, hv] using hb (dvec y - ratio y • vec y)

lemma sharp_dP (hy : K.Sym d r label x) (hm : K.Sym d r dg x) :
    K.Sym d (r+d) (fun y => dP y - ratio y • (s).cov y) x := by
  have hd := h.pol.zd
  have hk : K.Sym d (r+d)
      (fun y => (g y).mv (dvec y - ratio y • vec y) + Raw.mv (dg y) (vec y)) x := by
    have hk' (z : ℋ (X 4 → X 4)) (hz : K.Sym d (r+d) z x) :
        K.Sym d (r+d) (fun y => (g y).mv (z y) + Raw.mv (dg y) (vec y)) x := by
      unfold Mat.mv Raw.mv unpack
      est [(h.base.tensor_sym hx).kcost hd, h.vec_sym hx a]
    exact hk' _ (h.sharp_W hx a hy)
  refine hx.sym_congr ?_ hk
  intro y hw
  evt [(h.base.metric y hw).ne_zero] with hg
  rw [Mat.mv_sub, Mat.mv_smul, dVec_eq, Mat.mv_inv_mv hg]
  unfold Sight.vec
  rw [Mat.mv_inv_mv hg]
  abel

lemma sharp_direction (hy : K.Sym d r label x) (hm : K.Sym d r dg x) :
    K.Sym d (r+d) (dN p u v w a) x := by
  let n : ℋ (X 4 → X 4) := (w.row (a, true)).frame.n
  have hn (y : ℋ (X 4)) (hw : World y) : K.Sym d 0 n y :=
    ((h.window.row (a, true)).pol.n_reg y hw).kcost h.pol.zd
  have hc (y : ℋ (X 4)) (hw : World y) : K.Sym d 0 (s).cov y :=
    ((h.eye a).cov_sym hw).kcost h.pol.zd
  have he : K.Sym d (r+d - 0.06) (fun y => (s).cov y ⬝ᵥ n y - 1) x :=
    hx.renew (a := 0) h.pol.wd (fun y hw => by est)
      (fun y hw => (h.window.row (a, true)).pol.norm y hw _)
  have hk : K.Sym d (r+d) (fun y =>
      let z := dP y - ratio y • (s).cov y
      z - (z ⬝ᵥ n y + ratio y * ((s).cov y ⬝ᵥ n y - 1)) • (s).cov y) x := by
    dsimp only
    est [h.sharp_dP hx a hy hm, h.ratio_sym hx a]
  refine hx.sym_congr ?_ hk
  intro y _
  evt []
  dsimp [dN, n]
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  module

end

-- end internal

public theorem channel (a : Bool) : Channel d p u v w a x := /-impl-/ by
  refine ⟨(h.phi_sym hx a).kmono (by price),
    (h.beta_sym hx a (h.label_sym hx a)).kmono (by price), ?_,
    h.eikonal hx a, h.transported hx a⟩
  have hy : Ev ((readObs p u v w a).δY ((p.eye a).foot x) = 0) :=
    (h.ready (a, true)).label_foot hx
  evt [hy]
  rw [dBeta, hy, dotProduct_zero]

public theorem shift_foot (i : Slot) :
    Ev (shift p u v w i ((p.eye i.1).foot x) = shift p u v w i x) := /-impl-/ by
  have hh := h.ready (i.1, true)
  have hb : Ev ((readObs p u v w i.1).bias ((p.eye i.1).foot x) =
      (readObs p u v w i.1).bias x) := hh.bias_foot hx
  have ho : Obs.Ok (readObs p u v w i.1) (p.eye i.1) := hh.obs_ok
  evt [hb, ho.foot x hx, (h.eye i.1).foot_eq hx] with hb he hy
  simp only [shift, hb, he.2, hy.1]

public theorem disc_four : DiscBound e d p u v w x 4 := /-impl-/ by
  have hw (a : Bool) (z : ℋ ℝ) (hz : Ev (|z| ≤ |x 1|)) :
      World ((p.eye a).atV x z) :=
    (h.eye a).closed x hx z (by dominance only [hz, hx.coord 1])
  have hi := h.pol.hi
  refine ⟨by price, ?_, ?_, ?_⟩
  · intro a ξ hξ
    exact (((h.ready (a, true)).poly_sym hx h.window.reset (hξ.mono hi)).kcost
      h.pol.wd).kmono (by price)
  · intro a z hz
    exact (h.label_sym (hw a z hz) a).kmono (by price)
  · intro a z hz
    exact (h.metric_sym (hw a z hz)).kmono (by price)

/-- Normalized direction is cheap wherever label and metric variations are. -/
public theorem direction (a : Bool)
    (hm : K.Sym d r (w.chart.metric u.b v.b) x)
    (hy : K.Sym d r (readObs p u v w a).δY x) :
    K.Sym d (r+d) (dN p u v w a) x ∧ K.Sym d r (dBeta p u v w a) x := /-impl-/
  ⟨h.sharp_direction hx a hy hm, h.beta_sym hx a hy⟩

end

-- begin internal

open Filter Topology

/-! ## Expansion with payload

Incoming measurements read the positive-oriented amplitude from Fits.
Here positive means the negative-charge slot data is conjugated (`turn`).
Compute normalized derivatives of the payload program with the oscillatory
factor removed. `Q` uses a recursive Leibniz formula; the derivative term
in this recursion gains e-d compared with the principal term. -/

section
omit [Epoch] ladder
lemma turn_turn {E : Type} [InvolutiveStar E] (b : Bool) (z : E) :
    turn b (turn b z) = z := by cases b <;> simp [turn]

/-- Change the sign of the helicity index if the charge is negative. -/
def index (b h : Bool) := if h then b else !b

lemma turn_mul (b : Bool) (z w : ℂ) : turn b (z*w) = turn b z * turn b w := by
  cases b <;> simp [turn]

lemma turn_add (b : Bool) (z w : ℂ) : turn b (z+w) = turn b z + turn b w := by
  cases b <;> simp [turn]

lemma turn_sub (b : Bool) (z w : ℂ) : turn b (z-w) = turn b z - turn b w := by
  cases b <;> simp [turn]

section

variable (b : Base) (s : Sight) (fr : PolFrame) (δ : Base) (c : GFix) (pos hel : Bool)
  (k : ℝ) (z : X 4) (j : FaceJet)

lemma turn_read :
    turn pos (Helix.read b s fr pos (index pos hel) k z j) =
      Helix.read b s fr true hel k z (turn pos j) := by
  cases pos
  · cases hel <;> exact Helix.star_read ..
  · cases hel <;> rfl

lemma turn_readChart :
    turn pos (Helix.readChart b s fr δ c (index pos hel) z j) =
      Helix.readChart b s fr δ c hel z (turn pos j) := by
  cases pos
  · cases hel <;> exact Helix.star_readChart ..
  · cases hel <;> rfl

lemma turn_input [Cur] (r q : ℝ) :
    turn pos (r + Helix.imag pos * (K.val : ℂ) * (q / K.val : ℝ)) =
      r + Complex.I * q := by
  have hk : (K.val : ℂ) ≠ 0 := by exact_mod_cast K.pos.ne'
  cases pos <;> simp [turn, Helix.imag] <;> field_simp

end

section
variable {E G κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E κ]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [StarAddMonoid G] [StarModule ℝ G] [ContinuousStar G]
  {z : ℋ E} {g : ℋ (E → G)}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.kturn (hg : K.Sym d r g z) (b : ℋ Bool) :
    K.Sym d r (fun y => turn b (g y)) z := by
  have h : Ev (b = true) ∨ Ev (b = false) :=
    Ev.or_iff.mp (by evt []; exact Bool.eq_false_or_eq_true b)
  rcases h with h|h <;> evrw [h]
  · exact hg
  · let L : G →L[ℝ] G :=
      { toFun := star, map_add' := star_add
        map_smul' := by simp [star_smul], cont := continuous_star }
    exact hg.clm L

lemma sym_turn_iff (b : ℋ Bool) :
    K.Sym d r (fun y => turn b (g y)) z ↔ K.Sym d r g z :=
  ⟨fun h => by simpa only [turn_turn] using h.kturn b, fun h => h.kturn b⟩

end
end

section
omit [Epoch] ladder

variable (p : Polar) (t : Payload) (i : Slot)

/-- Signed positive-orientation modulation frequency (zero on a bias slot). -/
def multiplier : ℝ :=
  if i.2 then if p.pos i then p.L else -p.L else 0

def frequency (y : X 3) : X 3 :=
  multiplier p i • gradY (p.beta i.1) y

def envelope (y : X 3) : ℂ :=
  ex (multiplier p i * p.beta i.1 y)

def Qrec : List (Fin 3) → X 3 → ℂ
  | [] => fun y => turn (p.pos i) (t i y)
  | j :: l => fun y => pd j (Qrec l) y + Complex.I * frequency p i y j * Qrec l y

def Q (k : Token) := Qrec p t i (List.ofFn k.2)

lemma star_ex (z : ℝ) : star (ex z) = ex (-z) := by
  simp [ex, ← Complex.exp_conj]

lemma turn_program :
    turn (p.pos i) (p.program t i) =
      (fun y => envelope p i y * turn (p.pos i) (t i y)) := by
  funext y
  unfold turn Polar.program envelope multiplier
  split <;> simp only [*, Pi.star_apply] <;>
    split <;> simp [star_ex, show ex 0 = 1 by simp [ex]]

lemma pd_envelope (j : Fin 3) {z : X 3} (hb : CAt 1 (p.beta i.1) z) :
    PD j (envelope p i) z
      (fun y => envelope p i y * (Complex.I * frequency p i y j)) := by
  unfold envelope ex frequency gradY
  change PD j _ z (fun y => _ * (Complex.I * ((multiplier p i * pd j (p.beta i.1) y : ℝ) : ℂ)))
  est

end

/-- In the payload expansion we keep these hypotheses fixed (also through
the last step, which adds a discrepancy bound). -/
structure Tested (e d : ℝ) (p : ℋ Polar) (u v : ℋ Burst) (w : ℋ Window) (t : ℋ Payload) :
    Prop extends Lit e d p u v w where
  reg : Regular d p u v
  fits : Fits d p u v w t

namespace Tested
variable (h : Tested e d p u v w t) (hx : World x)
include h hx

variable (i : Slot)

local notation "σ" => (p.pos i)
local notation "Y" => (Sight.Y (p.eye (Prod.fst i)))

section
omit ladder

omit hx in
lemma mult_bd : K.Bd e (multiplier p i) := by
  have hh : Ev (‖multiplier p i‖ ≤ ‖p.L‖) := by
    evt []; unfold multiplier; split_ifs <;> simp
  dominance only [hh, h.pol.freq]

lemma frequency_sym :
    K.Sym d e (frequency p i) (Y x) :=
  ((Gauge.Sym.kconst (h.mult_bd i)).ksmul (h.pol.gradY_sym hx i.1)).kmono (by price)

omit hx in
lemma d_le : d ≤ e := by
  price only [h.pol.gap, h.pol.slow, show 0 < Ep.l from Epoch.tiny_pos _]

lemma Qrec_sym (l : List (Fin 3)) : K.Sym d (e * l.length) (Qrec p t i l) (Y x) := by
  induction l with
  | nil => simpa [Qrec] using (h.fits.cost i x hx).kturn σ
  | cons j l ih =>
    have hg := h.d_le
    simp_rw [List.length_cons, Nat.cast_add, Nat.cast_one, Qrec]
    est [ih.kpd j, h.frequency_sym hx i]

lemma pds_program_local (l : List (Fin 3)) :
    Ev (pds l (turn σ (p.program t i)) =ᶠ[𝓝 (Y x)]
      (fun y => envelope p i y * Qrec p t i l y)) := by
  induction l with
  | nil => evt []; simp [turn_program, Qrec]
  | cons j l ih =>
    evt [ih, (h.Qrec_sym hx i l).1 1 le_top, (h.pol.drift i.1 x hx).1 1 le_top]
      with ih hq hb
    refine (pd_congr_ev j ih).trans ?_
    refine ((pd_envelope p i j hb).mul (PD.leaf hq)).ev.trans ?_
    apply Filter.Eventually.of_forall
    intro y
    rw [Qrec]; ring

lemma pds_program (k : Token) :
    Ev (pds (List.ofFn k.2) (turn σ (p.program t i)) (Y x) =
      envelope p i (Y x) * Q p t i k (Y x)) := by
  evt [h.pds_program_local hx i (List.ofFn k.2)] with he
  exact he.self_of_nhds

lemma Q_sym (k : Token) : K.Sym d (e * k.1) (Q p t i k) (Y x) := by
  simpa [Q] using h.Qrec_sym hx i (List.ofFn k.2)

lemma Q_error (k : Token) :
    K.Sym d (e * k.1 + d - e) (fun y =>
      Q p t i k y - mon k (frequency p i y) * turn σ (t i y)) (Y x) := by
  obtain ⟨n, α⟩ := k
  induction n with
  | zero =>
    simp only [Q, List.ofFn_zero, mon, Fin.prod_univ_zero, Qrec, one_mul, sub_self]
    est
  | succ n ih =>
    let k : Token := ⟨n, fun j => α j.succ⟩
    change K.Sym d (e * (n+1 : ℕ) + d - e) _ _
    have hf : K.Sym d e (fun y => Complex.I * frequency p i y (α 0)) (Y x) := by
      est [h.frequency_sym hx i]
    have hd := (h.Q_sym hx i k).kpd (α 0)
    have hm := hf.kmul (ih k.2)
    have he : e * k.1 + d = e * (n+1 : ℕ) + d - e := by dsimp [k]; push_cast; ring
    have hh := hd.add (hm.kmono (by dsimp [k]; price))
    simp_rw [mul_sub, ← mul_assoc, ← add_sub_assoc] at hh
    rw [← he]
    simp_rw [Q, List.ofFn_succ, Qrec, mon, Fin.prod_univ_succ]
    exact hh

end

/-! ## Face-jet test on the payload -/

section
omit ladder h hx

def test (p : Polar) (t : Payload) (i : Slot) (c : FaceCoef) (x : X 4) : FaceJet :=
  ∑ k ∈ tray, Q p t i k ((p.eye i.1).Y x) • c k.1 k.2 x

def residue [Cur] (p : Polar) (t : Payload) (i : Slot) (u : Burst)
    (c : FaceCoef) (x : X 4) :=
  turn (p.pos i) (jet p u i x) - test p t i c x

lemma eval_tray (c : FaceCoef) (s : Sight) (x : X 4) (J : X 3 → ℂ) :
    c.eval s x J =
      ∑ k ∈ tray, pds (List.ofFn k.2) J (s.Y x) • c k.1 k.2 x := by
  unfold FaceCoef.eval
  rw [← depth_eq, Finset.sum_sigma']
  rfl

lemma turn_jet [Cur] :
    turn σ (faceJet (u.face p i) x) =
      envelope p i (Y x) • turn σ (jet p u i x) := by
  have h1 (z : ℝ) : ex z * ex (-z) = 1 := by simp [ex, ← Complex.exp_add]
  have h2 : ex 0 = 1 := by simp [ex]
  unfold turn jet Polar.modPhase envelope multiplier
  split_ifs <;> simp only [star_smul, star_ex, neg_mul, zero_mul, smul_smul, h1, h2, one_smul]

end

omit ladder in
lemma residue_bd {b : ℋ Burst} {c : ℋ FaceCoef} (hr : Reads p c b t i) :
    K.Bd (-8) (residue p t i b c x) := by
  have he : Ev (∀ k ∈ tray, pds (List.ofFn k.2) (turn σ (p.program t i)) (Y x) =
      envelope p i (Y x) * Q p t i k (Y x)) := by
    unfold Ev
    exact (eventually_all_finset _).mpr (fun k _ => h.pds_program hx i k)
  have hm : K.Bd (-8) (envelope p i (Y x) • residue p t i b c x) := by
    apply (hr x hx).congr
    evt [he]
    rw [turn_jet, residue, smul_sub, test, Finset.smul_sum, eval_tray]
    exact congrArg (_ - ·) (Finset.sum_congr rfl (fun k hk => by rw [he k hk, smul_smul]))
  have hn : Ev (‖envelope p i (Y x) • residue p t i b c x‖ = ‖residue p t i b c x‖) := by
    evt []
    rw [norm_smul, envelope, ex, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  dominance only [hm, hn]

lemma test_sym {c : ℋ FaceCoef}
    (hc : ∀ k ∈ tray, K.Sym d (r - gain k) (c k.1 k.2) x) :
    K.Sym d r (test p t i c) x := by
  apply Gauge.Sym.sum
  intro k hk
  exact (((h.pol.Yw hx i.1).kthen (h.Q_sym hx i k)).ksmul (hc k hk)).kmono
    (by unfold gain; price only [h.pol.hi])

lemma test_nom : K.Sym d 0.005 (test p t i (w.row i).coef) x :=
  h.test_sym hx i (fun _ hk => ((h.ready i).coef_sym hx hk).kcost h.pol.wd)

lemma test_var : K.Sym d 1.04 (test p t i (w.dRow i)) x :=
  h.test_sym hx i (fun _ hk => ((h.ready i).df_sym hx hk).kcost h.pol.wd)

lemma residue_nom : K.Sym d (-8) (residue p t i u (w.row i).coef) x :=
  hx.renew h.pol.wd
    (fun y hw => ((h.reg i y hw).1.kturn σ).sub ((h.test_nom hw i).kmono (by price)))
    (fun _ hw => h.residue_bd hw i (h.fits.nominal i))

lemma residue_var : K.Sym d (-8) (residue p t i v (w.dRow i)) x :=
  hx.renew h.pol.wd
    (fun y hw => ((h.reg i y hw).2.kturn σ).sub ((h.test_var hw i).kmono (by price)))
    (fun _ hw => h.residue_bd hw i (h.fits.variation i))

/-! ## Response to the face-jet test

Use the convention of orienting a reading by `turn`, so Q tests the
positive-charge table (at either helicity). On the face we have the
correct adjustment factor from phaseDot, common to both rows of a beam
even when they use separate nominal data. Thus the dT-test uses D.
-/

local notation "foot" => (Sight.foot (p.eye (Prod.fst i)))

omit ladder hx in
lemma agree :
    Ev ((P (i.1, true)).q (V (i.1, true)) = (P i).q (V i) ∧
        (readObs p u v w i.1).p w.reset = (P i).poly (V i) w.reset) := by
  evt [h.window.agree] with ha
  change _ ∧ (P (i.1, true)).poly (V (i.1, true)) w.reset = _
  rcases ha with ha|⟨hb, hc, hr, hd⟩
  · rcases i with ⟨a, _|_⟩
    · simp only [panel, edit, (ha a).1, (ha a).2, and_self]
    · exact ⟨rfl, rfl⟩
  · have he (j) : V j = still := by unfold edit; rw [hb, hc, hd]; rfl
    rw [he, he i, hr]
    exact ⟨by ext; rw [Panel.q_still, Panel.q_still],
      by ext; rw [Panel.poly_still, Panel.poly_still]⟩

omit ladder in
lemma turn_factor :
    Ev (turn σ (w.reset + Helix.imag σ * (K.val : ℂ) *
      (dPhi p u v w i.1 (foot x) - w.chart.v (foot x) ⬝ᵥ (p.eye i.1).cov (foot x) : ℝ)) =
      (P i).factor (V i) w.reset (foot x)) := by
  have hp : Ev (dPhi p u v w i.1 (foot x) =
      (P (i.1, true)).phaseDatum (V (i.1, true)) (foot x)) :=
    (h.ready (i.1, true)).phase_foot hx
  evt [hp, h.agree i] with hp he
  rw [hp, Panel.phaseDatum, he.1, add_sub_cancel_left]
  exact turn_input ..

omit ladder h hx in
lemma residue_eval [Cur] {L : FaceJet → ℂ} (hL : IsLinearMap ℂ L)
    (z : X 4) (hy : Y z = Y x) (b : Burst) (c : FaceCoef) :
    L (residue p t i b c z) =
      L (turn σ (jet p b i z)) -
      ∑ k ∈ tray, Q p t i k (Y x) * L (c k.1 k.2 z) := by
  unfold residue test
  let A := hL.mk' L
  change A _ = A _ - _
  rw [map_sub, map_sum, hy]
  simp_rw [map_smul]
  rfl

local notation "N" => (Panel.N (P i))
local notation "D" => (Panel.D (P i) (V i) w.reset)

lemma T_test (hel : Bool) : K.Sym d (-8) (fun y =>
    turn σ (T p u w i (index σ hel) (foot y)) -
    ∑ k ∈ tray, Q p t i k (Y y) * N hel k (foot y)) x := by
  have hs := h.eye i.1
  have hz := hs.foot_world hx
  have hn := (h.ready i).read_sym hz h.pol.zd (h.residue_nom hz i) true hel
  refine hx.sym_congr ?_ (hs.trace_sym h.pol.wd hx hn)
  intro y hw
  evt [hs.foot_eq hw] with he
  rw [Sight.trace, T, turn_read]
  exact residue_eval (t := t) (p := p) (x := y) i (Helix.read_linear ..) _ he.1 _ _

lemma dT_test (hel : Bool) : K.Sym d (-6) (fun y =>
    turn σ (dT p u v w i (index σ hel) (foot y)) -
    ∑ k ∈ tray, Q p t i k (Y y) * D hel k (foot y)) x := by
  have hs := h.eye i.1
  have hz := hs.foot_world hx
  have hr := h.ready i
  have hm := h.residue_nom hz i
  have hv := h.residue_var hz i
  have hu := ((hr.read_sym hz h.pol.zd hv true hel).kmono (by price)).add
    (hr.readChart_sym hz h.pol.zd hm hel)
  have hk := ((hr.factor_sym hz h.window.reset).kcost h.pol.wd).kmul
    (hr.read_sym hz h.pol.zd hm true hel)
  have hd := ((hu.kmono (by price)).sub hk).kmono (show _ ≤ -6 by price)
  refine hx.sym_congr ?_ (hs.trace_sym h.pol.wd hx hd)
  intro y hw
  evt [hs.foot_eq hw, h.turn_factor hw i] with he hf
  dsimp only [Sight.trace, dT, T]
  rw [turn_sub, turn_add, turn_mul, turn_read, turn_read, turn_readChart, hf,
    residue_eval (x := y) i (Helix.read_linear ..) _ he.1,
    residue_eval (x := y) i (Helix.readChart_linear ..) _ he.1,
    residue_eval (x := y) i (Helix.read_linear ..) _ he.1,
    sub_add_sub_comm, mul_sub, sub_sub_sub_comm,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [← mul_add, mul_left_comm, ← mul_sub]
  rfl

lemma QY_sym (k : Token) : K.Sym d (e * k.1) (fun y => Q p t i k (Y y)) x :=
  (h.pol.Yw hx i.1).kthen (h.Q_sym hx i k)

lemma t_sym : K.Sym d 0 (fun y => turn σ (t i (Y y))) x :=
  ((h.pol.Yw hx i.1).kthen (h.fits.cost i x hx)).kturn σ

lemma lead_cost : K.Sym d 0 (lead p w t i) x :=
  (((((h.ready i).M_ok hx).1.kcost h.pol.wd).kturn σ).kmul
    ((h.pol.Yw hx i.1).kthen (h.fits.cost i x hx))).kmono (by price)

lemma N_foot {k : Token} (hk : k ∈ tray) (hel : Bool) :
    K.Sym d ((if hel then 0 else -0.87) - gain k) (fun y => N hel k (foot y)) x :=
  (h.eye i.1).trace_sym h.pol.wd hx
    (((h.ready i).N_sym ((h.eye i.1).foot_world hx) hk hel).kcost h.pol.wd)

lemma D_foot {k : Token} (hk : k ∈ tray) (hel : Bool) :
    K.Sym d ((if hel then 1.06 else 0.19) - gain k) (fun y => D hel k (foot y)) x :=
  (h.eye i.1).trace_sym h.pol.wd hx
    (((h.ready i).D_sym ((h.eye i.1).foot_world hx) h.window.reset hk hel).kcost h.pol.wd)

section
omit [Epoch] ladder h hx
variable {g u v : ℋ (X 4 → ℂ)} {a : ℝ}

lemma via_error (h : K.Sym d a (fun y => g y - u y) x) (hr : a ≤ r)
    (hu : K.Sym d r u x) : K.Sym d r g x := by
  simpa only [sub_add_cancel] using (h.kmono hr).add hu

lemma via_test (h : K.Sym d a (fun y => g y - u y) x) (hr : a ≤ r)
    (hu : K.Sym d r (fun y => u y - v y) x) : K.Sym d r (fun y => g y - v y) x := by
  simpa only [sub_add_sub_cancel] using (h.kmono hr).add hu

end

lemma negative : K.Sym d (-0.869) (fun y => T p u w i (!σ) (foot y)) x := by
  apply (sym_turn_iff σ).mp
  refine via_error (h.T_test hx i false) (by price) (.sum _ fun k hk => ?_)
  exact ((h.QY_sym hx i k).kmul (h.N_foot hx i hk false)).kmono
    (by simp only [gain, ↓reduceIte, Bool.false_eq_true]; price only [h.pol.hi])

lemma negative_var :
    K.Sym d 0.194 (fun y => dT p u v w i (!σ) (foot y)) x := by
  apply (sym_turn_iff σ).mp
  refine via_error (h.dT_test hx i false) (by price) (.sum _ fun k hk => ?_)
  exact ((h.QY_sym hx i k).kmul (h.D_foot hx i hk false)).kmono
    (by simp only [gain, ↓reduceIte, Bool.false_eq_true]; price only [h.pol.hi])

local notation "basis" => (fun y => turn σ (t i (Y y)) * N true blank (foot y))

lemma basis_sub : K.Sym d (-0.99) (fun y =>
    basis y - turn σ (lead p w t i y)) x := by
  have hz := (h.eye i.1).foot_world hx
  have hm := (h.eye i.1).trace_sym h.pol.wd hx
    (((h.ready i).N_sub_sym hz tray_blank true).kcost h.pol.wd)
  refine hx.sym_congr ?_ (((h.t_sym hx i).kmul hm).kmono (by simp [gain_blank]))
  intro y _
  evt []
  unfold Sight.trace
  rw [lead, turn_mul, turn_turn, mul_sub, Panel.principal_blank, mul_comm (M _ _ _)]

lemma positive_tail : K.Sym d (-0.95 * e) (fun y =>
    (∑ k ∈ tray, Q p t i k (Y y) * N true k (foot y)) - basis y) x := by
  classical
  simp_rw [← Finset.sum_erase_add _ _ tray_blank]
  have he [Cur] (y : X 4) : Q p t i blank (Y y) = turn σ (t i (Y y)) :=
    by simp [blank, Q, Qrec]
  simp_rw [he, add_sub_cancel_right]
  apply Gauge.Sym.sum
  intro k hk
  obtain ⟨hnb, hk⟩ := Finset.mem_erase.mp hk
  exact ((h.QY_sym hx i k).kmul (h.N_foot hx i hk true)).kmono
    (by simp only [gain, ↓reduceIte]; price only [h.pol.hi, Device.len_pos hnb])

lemma positive : K.Sym d (-0.95 * e)
    (fun y => T p u w i σ (foot y) - lead p w t i y) x := by
  apply (sym_turn_iff σ).mp
  simp_rw [turn_sub]
  exact via_test (h.T_test hx i true) (by price only [h.pol.hi])
    (via_test (h.positive_tail hx i) le_rfl
      ((h.basis_sub hx i).kmono (by price only [h.pol.hi])))

/-! ## Sharp coefficient extraction

Words are symmetric. The tensor product Vandermonde functional for
the multi-index `counts k` exactly selects its orbit.

`Grid.extract_sym` is the quantitative conclusion: if every evaluation
on the grid has price r after the `K^e` frequency rescaling, then coefficient
k has price `r - e |k|`. Applied to the signal polynomial this gives
`A_sharp` and `D_sharp`, including the latter's sharp blank coefficient
even when there is no modulation. -/

namespace Grid
omit ladder h hx

def counts (k : Token) (j : Fin 3) : ℕ :=
  Fintype.card { z // k.2 z = j }

omit [Epoch] in
lemma orbit {k l : Token} (he : counts k = counts l) :
    ∃ π : Equiv.Perm (Fin k.1), l = ⟨k.1, k.2 ∘ π⟩ := by
  obtain ⟨m, a⟩ := k
  obtain ⟨n, b⟩ := l
  let q (j : Fin 3) : { z // b z = j } ≃ { z // a z = j } :=
    Fintype.equivOfCardEq (congrFun he.symm j)
  have h : n = m := by simpa using Fintype.card_congr (Equiv.ofFiberEquiv q)
  subst n
  exact ⟨Equiv.ofFiberEquiv q,
    congrArg _ (funext fun z => (Equiv.ofFiberEquiv_map q z).symm)⟩

abbrev Node := Fin (depth + 1)

def coord (q : Node) : ℝ := q.val

def idx {k : Token} (hk : k ∈ tray) (j : Fin 3) : Node :=
  ⟨counts k j, by
    apply lt_of_le_of_lt (Fintype.card_subtype_le _)
    simpa using (tray_iff k).mp hk⟩

def weight {k : Token} (hk : k ∈ tray) (q : Fin 3 → Node) : ℝ :=
  ∏ j, Poly.dual coord (idx hk j) (q j)

def point (q : Fin 3 → Node) : X 3 := coord ∘ q

variable {k l : Token}

lemma select (hk : k ∈ tray) (hl : l ∈ tray) :
    ∑ q, weight hk q * ∏ j, coord (q j) ^ counts l j =
      if counts k = counts l then 1 else 0 := by
  have hc : Function.Injective coord := fun a b h => Fin.ext (Nat.cast_injective h)
  change ∑ q, weight hk q * ∏ j, coord (q j) ^ (idx hl j).val = _
  simp_rw [weight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j z => Poly.dual coord (idx hk j) z * coord z ^ (idx hl j).val)]
  simp_rw [Poly.dual_mono hc, Fin.ext_iff]
  dsimp [idx]
  split
  next h => simp [h]
  next h =>
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

lemma mon_point (R : ℝ) (q : Fin 3 → Node) (l : Token) :
    mon l (R • point q) =
      (Complex.I * R)^l.1 * Complex.ofReal (∏ j, coord (q j) ^ counts l j) := by
  have he : (∏ j, coord (q j) ^ counts l j) = ∏ z, point q (l.2 z) := by
    simpa only [counts, point, Function.comp_apply, Finset.prod_const, Finset.card_univ] using
      Fintype.prod_fiberwise' l.2 (point q)
  rw [he]
  simp only [mon, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← mul_assoc,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.ofReal_prod, mul_pow]

lemma select_mon (hk : k ∈ tray) (hl : l ∈ tray) (R : ℝ) :
    ∑ q, weight hk q * mon l (R • point q) =
      if counts k = counts l then (Complex.I * R)^l.1 else 0 := by
  simp_rw [mon_point, mul_left_comm _ ((Complex.I * R)^l.1), ← Finset.mul_sum,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, select hk hl]
  split <;> simp

def mult (k : Token) : ℂ :=
  (tray.filter (fun l => counts k = counts l)).card * Complex.I ^ k.1

lemma mult_ne (hk : k ∈ tray) : mult k ≠ 0 := by
  apply mul_ne_zero _ (pow_ne_zero _ Complex.I_ne_zero)
  norm_cast
  apply ne_of_gt
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩

lemma extract (hk : k ∈ tray) (a : Token → ℂ)
    (ha : ∀ π : Equiv.Perm (Fin k.1), a ⟨k.1, k.2 ∘ π⟩ = a k) (R : ℝ) :
    ∑ q, weight hk q * ∑ l ∈ tray, mon l (R • point q) * a l =
      (mult k * (R : ℂ)^k.1) * a k := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l ∈ tray, if counts k = counts l then (Complex.I * R)^k.1 * a k else 0 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [← Finset.sum_mul, select_mon hk hl]
      split
      next h =>
        obtain ⟨π, rfl⟩ := orbit h
        rw [ha]
      next => exact zero_mul _
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_pow, mult]
      ring

lemma extract_sym (hk : k ∈ tray) (a : ℋ (Token → X 4 → ℂ))
    (ha : ∀ π : Equiv.Perm (Fin k.1), Ev (a ⟨k.1, k.2 ∘ π⟩ = a k))
    (hs : ∀ ξ : X 3, K.Sym d r (fun y =>
      ∑ l ∈ tray, mon l (K.val ^ e • ξ) * a l y) x) :
    K.Sym d (r - e * k.1) (a k) x := by
  have he : Ev (∀ π : Equiv.Perm (Fin k.1), a ⟨k.1, k.2 ∘ π⟩ = a k) :=
    eventually_all.mpr ha
  have hu : K.Sym d r (fun y => ∑ q, weight hk q *
      ∑ l ∈ tray, mon l (K.val ^ e • point q) * a l y) x :=
    .sum _ fun q _ => (Gauge.Sym.kfixed _).kmul₀ (hs (point q))
  have hm : K.Bd (-(e * k.1)) ((mult k)⁻¹ * Complex.ofReal (K.val ^ (-(e * k.1)))) := by
    dominance only
  apply (((Gauge.Sym.kconst hm).kmul hu).kmono (by price)).congr
  evt [he]
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [extract hk (fun k => a k y) (fun π => congrFun (he π) y),
    Real.rpow_neg K.pos.le, Real.rpow_mul K.pos.le, Real.rpow_natCast,
    Complex.ofReal_inv, Complex.ofReal_pow]
  have hp : Complex.ofReal (K.val ^ e) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos K.pos e).ne'
  field_simp [hp, mult_ne hk]

end Grid

/-! ## Sharp shift and evaluation at the signed frequency

Here `signal` is the polynomial with the extra bias contribution
**removed**; evaluate at zero frequency for the bias slot. -/

local notation "A" => (Panel.A (P i) (V i) w.reset)
local notation "signal" => (Panel.signal (P i) (V i) w.reset)
local notation "slotFreq" => (fun y => frequency p i (Y y))

lemma N_unit : Ev (N true blank (foot x) ≠ 0) :=
  ((h.ready i).N_lo ((h.eye i.1).foot_world hx)).ne_zero

lemma N_main : K.Sym d 0 (fun y => N true blank (foot y)) x := by
  simpa [gain_blank] using h.N_foot hx i tray_blank true

lemma D_eq : Ev (∀ k, D true k (foot x) = A k x * N true blank (foot x)) := by
  evt [h.N_unit hx i] with hn
  exact fun _ => (div_mul_cancel₀ _ hn).symm

omit ladder hx in
lemma A_perm {k : Token} (hk : k ∈ tray) (π : Equiv.Perm (Fin k.1)) :
    Ev (A ⟨k.1, k.2 ∘ π⟩ = A k) := by
  have r := h.ready i
  have hl := (tray_len k).mp hk
  evt [r.face.coef.symm k.1 hl k.2 π, r.var.symm k.1 hl k.2 π] with ha hb
  funext y
  dsimp only [panel, edit] at ha hb
  simp only [Panel.A, Panel.D, Panel.U, Panel.N, ha, hb]

lemma shift_signal : Ev (turn σ (shift p u v w i x) = signal x (slotFreq x)) := by
  evt [h.N_unit hx i, h.agree i] with hn ha
  have hb : (readObs p u v w i.1).bias x = (P i).bias (V i) x := by
    change (P (i.1, true)).bias (V (i.1, true)) x = _
    rw [Panel.bias, ha.1]; rfl
  dsimp only [shift, frequency, multiplier]
  rw [ha.2, hb, ← Complex.ofReal_sub]
  have hp := (P i).poly_eq (V i) w.reset x hn
  have hz := (P i).signal_zero (V i) w.reset x hn
  cases hi : i.2 <;> cases hq : p.positive i.1 <;>
    simp [turn, Polar.pos, hi, hq, hp, hz]

lemma shift_basis : Ev (
    (∑ k ∈ tray, mon k (slotFreq x) * turn σ (t i (Y x)) * D true k (foot x)) =
    turn σ (shift p u v w i x) * basis x) := by
  evt [h.shift_signal hx i, h.D_eq hx i] with he hd
  rw [he, Panel.signal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hd]; ring

variable (sz : DiscBound e d p u v w x r)
include sz

lemma signal_sharp {ξ : ℋ (X 3)} (hξ : K.Bd e ξ) :
    K.Sym d r (fun y => signal y ξ) x := by
  have h0 := sz.polynomial i.1 0 .zero
  have hd := (sz.polynomial i.1 ξ hξ).sub
    ((Gauge.Sym.kfixed (2⁻¹ : ℂ)).kmul₀ h0)
  refine hx.sym_congr ?_ hd
  intro y hw
  evt [h.agree i, h.N_unit hw i] with ha hn
  rw [ha.2, Panel.poly_eq _ _ _ _ hn, Panel.poly_eq _ _ _ _ hn,
    Panel.signal_zero _ _ _ _ hn]
  ring

lemma A_sharp {k : Token} (hk : k ∈ tray) :
    K.Sym d (r - e * k.1) (A k) x :=
  Grid.extract_sym hk A (h.A_perm i hk)
    (fun _ => h.signal_sharp hx i sz (by dominance))

lemma D_sharp {k : Token} (hk : k ∈ tray) :
    K.Sym d (r - e * k.1) (fun y => D true k (foot y)) x := by
  refine hx.sym_congr ?_ (((h.A_sharp hx i sz hk).kmul (h.N_main hx i)).kmono (by price))
  intro y hw
  evt [h.D_eq hw i] with he
  exact (he k).symm

lemma shift_cost : K.Sym d r (shift p u v w i) x := by
  apply (sym_turn_iff σ).mp
  have hs : K.Sym d r (fun y => signal y (slotFreq y)) x := by
    have ht := (h.pol.Yw hx i.1).kthen (h.frequency_sym hx i)
    unfold Panel.signal
    exact .sum _ fun k hk =>
      ((sym_mon ht k).kmul (h.A_sharp hx i sz hk)).kmono (by price)
  refine hx.sym_congr ?_ hs
  intro y hw
  evt [h.shift_signal hw i] with he
  exact he.symm

lemma sharp_error : K.Sym d (r + d - e) (fun y =>
    (∑ k ∈ tray, Q p t i k (Y y) * D true k (foot y)) -
    turn σ (shift p u v w i y) * basis y) x := by
  have ht (k : Token) (hk : k ∈ tray) :=
    (((h.pol.Yw hx i.1).kthen (h.Q_error hx i k)).kmul
      (h.D_sharp hx i sz hk)).kmono (show _ ≤ r + d - e by price)
  refine hx.sym_congr ?_ (Gauge.Sym.sum tray ht)
  intro y hw
  evt [h.shift_basis hw i] with he
  simp_rw [sub_mul, Finset.sum_sub_distrib, he]

lemma variation :
    K.Sym d (r - 0.95 * e)
      (fun y => dT p u v w i σ (foot y) - shift p u v w i y * lead p w t i y) x := by
  apply (sym_turn_iff σ).mp
  simp_rw [turn_sub, turn_mul]
  refine via_test (h.dT_test hx i true) (by price only [sz.floor, h.pol.hi]) ?_
  refine via_test (h.sharp_error hx i sz) (by price only [h.pol.gap, h.pol.zd]) ?_
  simp_rw [← mul_sub]
  exact (((h.shift_cost hx i sz).kturn σ).kmul (h.basis_sub hx i)).kmono
    (by price only [h.pol.hi])

end Tested

-- end internal

variable (h : Lit e d p u v w) (hx : World x)
include h hx
variable (reg : Regular d p u v) (f : Fits d p u v w t)
include reg f

/-- Preliminary estimate on the variation jet, without face restriction. -/
public theorem jet_var (i : Slot) : K.Sym d 1.05 (jet p v i) x := /-impl-/ by
  have h : Tested e d p u v w t := ⟨h, reg, f⟩
  apply (sym_turn_iff (p.pos i)).mp
  have hh := (((h.residue_var hx i).kmono (by price)).add (h.test_var hx i)).kmono
    (show _ ≤ 1.05 by price)
  simpa only [Tested.residue, sub_add_cancel] using hh

/-- Sharp estimates on the readings (good helicity, cheap bad helicity),
including at reset-variation order with phase adjustment. Stated for
both slots, incorporating conjugations as dictated by the carrier signs. -/
public theorem spectrum (sz : DiscBound e d p u v w x r) (i : Slot) :
    Spectrum.Data e d r p u v w t i x := /-impl-/ by
  have h : Tested e d p u v w t := ⟨h, reg, f⟩
  exact ⟨h.lead_cost hx i, h.shift_cost hx i sz,
    h.positive hx i, h.variation hx i sz,
    h.negative hx i, h.negative_var hx i⟩

end Lit

end Fifth.Canon

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
