module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Cavity.BanksAsShallowGraphsInCollar
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.LayerPotentialPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.LocalEstimates

/-!
# Moving a trace

Move the evaluation bank trace through a thin swept ribbon,
then estimate both single-side changes and matched-side changes.
Main estimates at the end: `Raw.error_phi`, `Raw.error_vol`.

## Sweep

Stokes identity: first variation of normal flux across a
graph is an arclength derivative.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Cavity
open Analysis.AsymptoticField Set MovingLoop LayerPotential Gap
open scoped Matrix FastCol

section Sweep
open Filter Topology

variable [Scale]

/-- Rail height interpolation. -/
def slope (A B : Heights) (s : 𝓡) (u : Tag) := A u + s * (B u - A u)

@[simp] theorem slope_zero (A B) : slope A B 0 = A := by ext; simp [slope]
@[simp] theorem slope_one (A B) : slope A B 1 = B := by ext; simp [slope]

namespace Ribbon
-- Swept surface parameterized by meridian X, angle T and sliding parameter S.
abbrev Cell := Coord × 𝓡
abbrev X : Cell := (Xdir, 0)
abbrev T : Cell := (Adir, 0)
abbrev S : Cell := (0, 1)

/-- Flux 2-form. -/
def form (P V : Cell → AsymptoticVector3) (a b : Cell) (q : Cell) :=
  V q ⬝ᵥ dirDerivWithin univ a P q ⨯₃ dirDerivWithin univ b P q

theorem closed {P φ V q} (hp : RegularAt P q) (hv : RegularAt V q) (h : HarmonicAt P φ V q) :
    dirDerivWithin univ S (form P V T X) q + dirDerivWithin univ T (form P V X S) q =
    dirDerivWithin univ X (form P V T S) q := by
  have d i j k := ((hv.cdat i).dot (((hp.cd j).cdat i).cross ((hp.cd k).cdat i))).eqn
  unfold form
  rw [d, d, d, hp.dirDerivWithin_comm S T, hp.dirDerivWithin_comm S X, hp.dirDerivWithin_comm T X]
  simp only [dotProduct_add]
  rw [← cross_anticomm (dirDerivWithin univ X P q)
    (dirDerivWithin univ T (dirDerivWithin univ S P) q),
    ← cross_anticomm (dirDerivWithin univ S P q) (dirDerivWithin univ T P q)]
  simp only [dotProduct_neg]
  linear_combination h.cyclic S T X

end Ribbon

variable [MovingLoop]

theorem Ramp.mix {b A B} (ha : Ramp b A) (hb : Ramp b B) {s} (hs : ‖s‖ ≤ 1) :
    Ramp b (slope A B s) where
  reg := ha.reg.add ((.const s : RegularOn _ _).mul (hb.reg.sub ha.reg))
  period hp x := by simp [slope, ha.period hp, hb.period hp]
  jet {u} hu := ((ha.jet hu).add ((JetBound.const s).mul ((hb.jet hu).sub (ha.jet hu)))).mono
    (by trop [hs])
  size {u} hu := by
    unfold slope
    trop [ha.size (u := u) hu, hb.size (u := u) hu, hs]

variable [Wind]

/-- Sweep vector at angle zero. -/
def sweep (A B : Heights) (u : Tag) :=
  (B u - A u) • rev 0 (nu (tx u))

/-- Variation of potential trace under sliding. -/
def drip (w : Sheet → Site) (i : Side) (A B H : Heights) (u : Tag) :=
  Roll.velo w i H 0 u ⬝ᵥ sweep A B u

/-- Flux across azimuth and sweep vectors. Its arclength derivative is variation of flux trace. -/
def pour (w : Sheet → Site) (i : Side) (A B H : Heights) (u : Tag) :=
  Roll.velo w i H 0 u ⬝ᵥ Roll.loop H 0 u ⨯₃ sweep A B u

namespace Ribbon
variable (A B : Heights) (p : Sheet)

/-- Evaluate on sliding bank, in collar coordinates. -/
def strip (q : Cell) := pin (lane (slope A B q.2) p) q.1.2 q.1.1

/-- Evaluate on sliding bank, in physical coordinates. -/
def sheet (q : Cell) := world p.1 (strip A B p q)

variable (w : Sheet → Site) (i : Side)

-- Fields pulled back to sweep.
def label (q : Cell) := (w p).2 i (strip A B p q)
def vec (q : Cell) := (label A B p w i q).2

variable {A B p w}
variable {b : Batch} (ha : Ramp b A) (hb : Ramp b B) (hp : p ∈ b.base)
include ha hb hp

section
omit [Wind]

theorem regular_lane (s) : Regular (lane (slope A B s) p) :=
  (ha.slice_regular hp).add
    ((RegularOn.const s).mul ((hb.slice_regular hp).sub (ha.slice_regular hp)))

theorem regular_strip : Regular (strip A B p) := by
  have e : Regular (fun q : Cell => q.1.1) := by fun_prop
  have a := (ha.slice_regular hp).after e
  have d := (hb.slice_regular hp).after e
  exact reg_coord (f := Prod.fst) (by fun_prop)
    (a.add ((by fun_prop : Regular (fun q : Cell => q.2)).mul (d.sub a)))

end

variable [Params] [Room]

theorem wide {q : Cell} (hq : ‖q.2‖ ≤ 1) :
    Wide p.1 (strip A B p q) :=
  (ha.mix hb hq).wide hp ..

theorem regular_sheet : Regular (sheet A B p) :=
  (regular_world p.1).after (regular_strip ha hb hp)

theorem x_sheet (x θ s) :
    dirDerivWithin univ X (sheet A B p) ((x, θ), s) =
      dirDerivWithin univ 1 (bar p.1 (lane (slope A B s) p) θ) x := by
  have d : HasRegularDerivAlongAt x 1 (fun y => ((y, θ), s)) X := by jets; rfl
  exact (((regular_sheet ha hb hp).atPoint.cdat X).comp d).eqn.symm

theorem t_sheet (x θ s) :
    dirDerivWithin univ T (sheet A B p) ((x, θ), s) = rim p.1 (lane (slope A B s) p) θ x := by
  rw [← (bar_derivatives (regular_lane ha hb hp s) p.1 θ x).2]
  exact (((regular_sheet ha hb hp).atPoint (x := ((x, θ), s))).dirDerivWithin_left _).symm

theorem s_sheet (x θ s) :
    dirDerivWithin univ S (sheet A B p) ((x, θ), s) =
      (B (p, x) - A (p, x)) • rev θ (nu (p.1, x)) := by
  have e : (fun u => sheet A B p ((x, θ), u)) =
      fun u => surface p.1 (x, θ) +
        (A (p, x) + u * (B (p, x) - A (p, x))) • rev θ (nu (p.1, x)) :=
    funext fun u => world_coord ..
  rw [S, ← ((regular_sheet ha hb hp).atPoint (x := ((x, θ), s))).dirDerivWithin_right, e]
  apply HasRegularDerivAlongAt.eqn
  jets
  simp

/-- Sweep parameters where continuation is available. -/
def safe : Set Cell := {q | ‖q.2‖ ≤ 1}

/-- Flux 2-form on sweep. -/
def pull (A B : Heights) (p : Sheet) (w : Sheet → Site) (i : Side) :=
  form (sheet A B p) (vec A B p w i)

theorem vol_pull (w) (x s) :
    Roll.vol w i (slope A B s) (p, x) =
      (g (p.1, x))⁻¹ * pull A B p w i T X ((x, 0), s) := by
  rw [pull, form, t_sheet ha hb hp, x_sheet ha hb hp, Roll.vol, Flux, spine,
    map_smul, dotProduct_smul]
  rfl

theorem pour_pull (w) (x s) :
    pull A B p w i T S ((x, 0), s) = pour w i A B (slope A B s) (p, x) := by
  rw [pull, form, t_sheet ha hb hp, s_sheet ha hb hp]
  rfl

variable {σ} (h : Raw b σ w)
include h

theorem label_reg : RegularOn (label A B p w i) safe :=
  (h.brine.branch i).reg.comp
    ((RegularOn.const p).prod (regular_strip ha hb hp).onSet)
    (fun _ hq => ⟨hp, wide ha hb hp hq⟩)

theorem pull_reg (j k) : RegularOn (pull A B p w i j k) safe :=
  (label_reg i ha hb hp h).snd.dot
    (((regular_sheet ha hb hp).cd uniqueDiffOn_univ j).cross
      ((regular_sheet ha hb hp).cd uniqueDiffOn_univ k) |>.onSet)

omit ha hb hp h [MovingLoop] [Wind] [Params] [Room] in
theorem safe_open : IsOpen safe := by
  rw [show safe = Prod.snd ⁻¹' Metric.closedBall 0 1 by ext; simp [safe]]
  exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage continuous_snd

omit ha hb hp h [MovingLoop] [Wind] [Params] [Room] in
private theorem zero_vol (θ) (a b c) :
    rev θ a ⬝ᵥ rev θ b ⨯₃ rev θ c = 0 := by
  simp [dotProduct, Fin.sum_univ_succ, cross_apply, rev]
  ring

/-- Meridian–sweep entry zero (velocity everywhere coplanar). -/
theorem pull_zero : EqOn (pull A B p w i X S) 0 safe := by
  rintro ⟨⟨x, θ⟩, s⟩ hq
  obtain ⟨v, hv⟩ := h.water_rev hp i (wide ha hb hp hq)
  change vec A B p w i ((x, θ), s) = rev θ v at hv
  rw [pull, form, x_sheet ha hb hp, s_sheet ha hb hp, hv]
  rw [bar_dirDerivWithin (regular_lane ha hb hp s), ← rev_smul, zero_vol, Pi.zero_apply]

theorem harmonic {q} (hq : q ∈ safe) :
    HarmonicAt (sheet A B p) (fun y => (label A B p w i y).1) (vec A B p w i) q := by
  have hw := wide ha hb hp hq
  have hr := h.brine.reg b.isOpen hp i hw
  exact (h.brine.harm hp i hw).comp (f := strip A B p) (x := q)
    (regular_world p.1).atPoint hr.fst hr.snd (regular_strip ha hb hp).atPoint

/-- Closed-form identity simplifies. -/
theorem closed_pull {q} (hq : q ∈ safe) :
    dirDerivWithin univ S (pull A B p w i T X) q =
    dirDerivWithin univ X (pull A B p w i T S) q := by
  have hr := (label_reg i ha hb hp h).regAt (safe_open.mem_nhds hq)
  have e : pull A B p w i X S =ᶠ[𝓝 q] 0 := (pull_zero i ha hb hp h).eventuallyEq_of_mem
    (safe_open.mem_nhds hq)
  have d := closed (regular_sheet ha hb hp).atPoint hr.snd (harmonic i ha hb hp h hq)
  change dirDerivWithin univ S (pull A B p w i T X) q + dirDerivWithin univ T (pull A B p w i X S) q =
    dirDerivWithin univ X (pull A B p w i T S) q at d
  rwa [dirDerivWithin_congr_near e, show dirDerivWithin univ T 0 q =
    (0 : 𝓡) from dirDerivWithin_const .., add_zero] at d

end Ribbon

/-- Variation along a ramp path: f is the quantity, d is the derivative. -/
structure Slide (A B : Heights) (f d : Heights → 𝓡) : Prop where
  reg : RegularOn (fun s => f (slope A B s)) {s | ‖s‖ ≤ 1}
  deriv {s} : ‖s‖ ≤ 1 → HasRegularDerivAlongAt s 1 (fun t => f (slope A B t)) (d (slope A B s))

open Ribbon

namespace Raw
variable [Params] [Room]
variable {b : Batch} {σ w} (h : Raw b σ w)
  {A B} (ha : Ramp b A) (hb : Ramp b B) (i : Side) {p} (hp : p ∈ b.base) (x : 𝓡)

omit [MovingLoop] [Wind] [Params] [Room] in
private theorem line_cd (x s) :
    HasRegularDerivAlongAt s 1 (fun y => ((x, 0), y)) Ribbon.S := by jets; rfl

include h ha hb hp

theorem phi_slide : Slide A B (fun H => Roll.phi w i H (p, x))
    (fun H => drip w i A B H (p, x)) where
  reg := (label_reg i ha hb hp h).fst.comp (f := fun s => ((x, 0), s))
    (by fun_prop) (fun _ hs => hs)
  deriv {s} hs := by
    have hq : ((x, 0), s) ∈ safe := hs
    have d := (((label_reg i ha hb hp h).fst.regAt
      (safe_open.mem_nhds hq)).cdat Ribbon.S).comp (line_cd x s)
    refine d.of_eq ?_
    rw [(harmonic i ha hb hp h hq).grad, s_sheet ha hb hp]
    rfl

/-- Flux variation: the ribbon identity. -/
theorem vol_slide : Slide A B (fun H => Roll.vol w i H (p, x))
    (fun H => up (pour w i A B H) (p, x)) := by
  constructor <;> simp_rw [vol_pull i ha hb hp]
  · exact (RegularOn.const _).mul ((pull_reg i ha hb hp h _ _).comp
      (f := fun s => ((x, 0), s)) (by fun_prop) (fun _ hs => hs))
  · intro s hs
    have hq : ((x, 0), s) ∈ safe := hs
    have r a c := (pull_reg i ha hb hp h a c).regAt (safe_open.mem_nhds hq)
    have d := ((r Ribbon.T Ribbon.X).cdat _).comp (line_cd x s)
    have cx : HasRegularDerivAlongAt x 1 (fun y => ((y, 0), s)) Ribbon.X := by jets; rfl
    have e := (((r Ribbon.T Ribbon.S).cdat _).comp (f := fun y => ((y, 0), s)) cx).eqn
    simp only [pour_pull i ha hb hp] at e
    refine ((HasRegularDerivAlongAt.const _).mul d).of_eq ?_
    rw [closed_pull i ha hb hp h hq, ← e, zero_mul, zero_add]
    rfl

end Raw
end Sweep

/-!
## Single-side estimates from lifting

When a displacement changes by size `L`, potential changes by
at most `fee / ‖r‖ * L`. Flux change is **smaller**, by the
square radius, thanks to transverse motion using only the axial
velocity in the ribbon integrand.
-/

section Estimates

variable [Scale]

namespace Slide
variable {A B : Heights} {f d : Heights → 𝓡}

theorem sub (h : Slide A B f d) {g e} (hg : Slide A B g e) :
    Slide A B (fun y => f y - g y) (fun y => d y - e y) :=
  ⟨h.reg.sub hg.reg, fun hs => (h.deriv hs).sub (hg.deriv hs)⟩

theorem bound [MovingLoop] (h : Slide A B f d) {b} (ha : Ramp b A) (hb : Ramp b B) {M}
    (hd : ∀ H, Ramp b H → ‖d H‖ ≤ M) : ‖f B - f A‖ ≤ M := by
  have e {s : 𝓡} (hs : s ∈ uIcc 0 1) : ‖s‖ ≤ 1 := by simpa using dc_norm_step hs
  simpa using fee_mvt (h.reg.mono @e)
    (fun s hs => ⟨_, h.deriv (e hs), hd _ (ha.mix hb (e hs))⟩)

end Slide

variable [MovingLoop]

/-- Near same meridian label (in slot units). -/
@[expose] public def close (t x y : 𝓡) := ‖y - x‖ < ‖g (t, x)‖⁻¹

variable [Wind] [Params] [Room]

section
variable {t x y : 𝓡}

omit [Wind] [Params] [Room] in
public theorem close.weight (h : close t x y) :
    weight (t, y) = weight (t, x) := by
  simp only [MovingLoop.weight, norm_g_eq (q := (t, y)) (p := (t, x)) (by simp) h]

public theorem close.radius (h : close t x y) :
    ‖r (t, y)‖ = ‖r (t, x)‖ := norm_r_eq (by simp) h

end

variable {A B H : Heights}

theorem sweep_le (A B : Heights) (u : Tag) :
    ‖sweep A B u‖ ≤ ‖B u - A u‖ := by
  rw [sweep, norm_smul, Gap.rev_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) (nu_le _)

theorem sweep_reg {b} (ha : Ramp b A) (hb : Ramp b B) :
    RegularOn (sweep A B) b.line :=
  (hb.reg.sub ha.reg).smul (reg_rev (.const 0)
    (Room.regular_nu.after (f := tx) (by unfold tx; fun_prop)))

theorem sweep_jet {b} (ha : Ramp b A) (hb : Ramp b B) {u} (hu : u.1 ∈ b.base) :
    JetBound (b.cap u) (sweep A B) u 1 :=
  (((hb.jet hu).sub (ha.jet hu)).smul (jet_rev (.const 0 (by simp))
    ((Room.jet_nu _).comp (Batch.tx_jet hu)))).mono
    (by simpa using Room.r_upper (tx u))

theorem drip_le (w i u) {M} (hv : ‖Roll.velo w i H 0 u‖ ≤ M) :
    ‖drip w i A B H u‖ ≤ M * ‖B u - A u‖ :=
  (norm_dotProduct_le _ _).trans (mul_le_mul_of_nonneg hv (sweep_le ..)
    (norm_nonneg _) (norm_nonneg _))

theorem loop_sweep {b} (hh : Ramp b H) (A B) {u} (hu : u.1 ∈ b.base) :
    ‖Roll.loop H 0 u ⨯₃ sweep A B u‖ ≤ ‖r (tx u)‖ * ‖B u - A u‖ :=
  (norm_crossProduct_le _ _).trans (mul_le_mul_of_nonneg (hh.loop_jet 0 hu).norm
    (sweep_le ..) (norm_nonneg _) (norm_nonneg _))

namespace Raw
variable {b : Batch} {σ w} (h : Raw b σ w)
  (ha : Ramp b A) (hb : Ramp b B) (hh : Ramp b H)
  (i : Side)
include h ha hb hh

theorem pour_reg : RegularOn (pour w i A B H) b.line :=
  (h.velo_reg hh i 0).dot ((hh.loop_reg 0).cross (sweep_reg ha hb))

theorem pour_jet {u} (hu : u.1 ∈ b.base) :
    JetBound (b.cap u) (pour w i A B H) u fee :=
  ((h.velo_jet hh i 0 (u := u) hu).dot ((hh.loop_jet 0 hu).cross
    (sweep_jet ha hb hu))).mono (by trop [fee_pos, r_norm_pos (tx u)])

omit ha hb in
theorem pour_size {u} (hu : u.1 ∈ b.base) :
    ‖pour w i A B H u‖ ≤ fee * ‖r (tx u)‖ * ‖B u - A u‖ := by
  unfold pour
  rcases (Room.r_upper (tx u)).eq_or_lt with he | he
  · apply (norm_dotProduct_le _ _).trans
    trop [he, fee_pos, (h.velo_jet hh i 0 (u := u) hu).norm, loop_sweep hh A B (u := u) hu]
  · have hv : ‖Roll.velo w i H 0 u 2‖ ≤ fee :=
      h.water_axial hu i (hh.wide hu 0 u.2)
    have hr : ‖(locus u.1.1 (lane H u.1) u.2).1‖ = ‖r (tx u)‖ :=
      (hh.wide hu 0 u.2).r_eq
    rw [Roll.loop, rim, sweep, Room.nu_narrow he, rev_eq]
    simp only [one_smul, zero_smul, add_zero, map_smul, LinearMap.smul_apply, az_cross_spoke,
      dotProduct_smul, dotProduct_neg, dot_pole]
    trop [hv, hr]

omit hh

variable {p} (hp : p ∈ b.base) (x : 𝓡)
include hp

theorem phi_change :
    ‖Roll.phi w i B (p, x) - Roll.phi w i A (p, x)‖ ≤
      (fee / ‖r (p.1, x)‖) * ‖B (p, x) - A (p, x)‖ := by
  exact (h.phi_slide ha hb i hp x).bound ha hb fun _ hh =>
    drip_le _ _ _ (h.velo_jet hh i 0 hp).norm

public theorem funded_change (hf : Funded b σ p bound) :
    ‖Roll.phi w i B (p, x) - Roll.phi w i A (p, x)‖ ≤ bound * ‖B (p, x) - A (p, x)‖ := by
  exact (h.phi_slide ha hb i hp x).bound ha hb fun _ hh =>
    drip_le _ _ _ (h.funded i (hh.maps 0 (show (p, x) ∈ b.line from ⟨hp, trivial⟩)) hf).norm

/-- Local height difference controls flux change. -/
public theorem vol_change {M} (hm : ∀ y, close p.1 x y → ‖B (p, y) - A (p, y)‖ ≤ M) :
    ‖Roll.vol w i B (p, x) - Roll.vol w i A (p, x)‖ ≤ fee * ‖r (p.1, x)‖ * M := by
  refine (h.vol_slide ha hb i hp x).bound ha hb fun _ k => ?_
  refine up_bound (h.pour_reg ha hb k i) hp (fun y => h.pour_jet ha hb k i hp) ?_
  intro y hy
  rw [← close.radius hy]
  exact (h.pour_size k i hp).trans (mul_le_mul_of_nonneg_left (hm y hy)
    (mul_nonneg fee_pos.le (norm_nonneg _)))

omit hb

theorem vol_shift :
    ‖Roll.vol w i A (p, x) - Roll.vol w i 0 (p, x)‖ ≤
      ‖r (p.1, x)‖ ^ 2 * fee * shift := by
  have k y (hy : close p.1 x y) : ‖A (p, y) - (0 : Heights) (p, y)‖ ≤ ‖r (p.1, x)‖ * shift := by
    rw [Pi.zero_apply, sub_zero, ← hy.radius]
    exact ha.size hp
  exact (h.vol_change (Ramp.zero b) ha i hp x k).trans_eq (by ring)

/-- Stronger inner flux bound, from bore gain and ribbon estimate. -/
public theorem inner_flux :
    ‖Roll.vol w .inner A (p, x)‖ ≤ ‖r (p.1, x)‖ ^ 2 * fee := by
  have hv : ‖Roll.vol w .inner 0 (p, x)‖ ≤ ‖r (p.1, x)‖ ^ 2 * fee := by
    change ‖Flux p.1 (w p) .inner 0 x‖ ≤ _
    rw [flux_zero, norm_mul, pow_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.inner_face hp (x, 0)) (norm_nonneg _)
  trop [h.vol_shift ha .inner hp x, hv, shift_lt, fee_pos]

end Raw
end Estimates

/-!
## Matched shift of both branches

Compared with independent shifts, cancellation here restores
the disk weight where passes are dense: the jump of velocities
at a common height is small by the traces at zero height and the
jet bound. No higher-order jump formulas needed.
-/

/-- Contraction gain. -/
public abbrev gain := scalePowerNorm (-0.3)

public theorem gain_pos : 0 < gain := Real.exp_pos _
public theorem gain_lt : gain < 1 := by trop

variable [Scale] [MovingLoop] [Wind] [Params] [Room]
namespace Raw

variable {b : Batch} {σ w} (h : Raw b σ w)
  {p} (hp : p ∈ b.base)
include h hp

private theorem height_diff (i) {x} (hx : ‖r (p.1, x)‖ = 1)
    {v} (hv : ‖v‖ ≤ shift) :
    ‖water (w p) i (coord (x, 0) v) - water (w p) i (coord (x, 0) 0)‖ ≤ ‖v‖ * fee := by
  let f (s) : Spot := (p, coord (x, 0) s)
  let g (u : Spot) := water (w u.1) i u.2
  have hw {s} (hs : s ∈ uIcc 0 v) : f s ∈ Gap.wide b.base := by
    refine ⟨hp, of_shift ?_⟩
    change ‖s‖ ≤ ‖r (p.1, x)‖ * shift
    rw [hx, one_mul]
    exact (dc_norm_step hs).trans hv
  change ‖g (f v) - g (f 0)‖ ≤ _
  unfold f
  rw [← vertical_zero]
  refine line_bound (isOpen_wide b.isOpen) (h.brine.branch i).reg.snd
    (fun r hr => by rw [vertical_zero]; exact hw hr) ?_
  intro r hr
  rw [vertical_zero]
  have j : JetBound (b.tube (f r)) g (f r) (fee / ‖MovingLoop.r (p.1, x)‖) := h.vel i (hw hr)
  rw [hx, div_one] at j
  exact (j.cd ⟨Batch.zero hp, by simp [f, vertical, coord, hx]⟩).norm

variable {H A : Heights}

/-- When radius of order one, exploit cancellation of velocities at the
same graph. Vertical motion contributes order shift squared to LHS; that
is affordable even where disk weight is small. -/
private theorem velo_delta (hh : Ramp b H) {x} (hx : ‖r (p.1, x)‖ = 1) :
    ‖Roll.velo w .outer H 0 (p, x) - Roll.velo w .inner H 0 (p, x)‖ * shift ≤
      weight (p.1, x) * fee * gain := by
  have hd := h.delta_bound hp (x, 0) le_rfl (by
    simp only [hx, mul_one]; exact (h.ready.f.jet (u := (p, x)) hp).norm)
  change ‖water (w p) .outer (coord (x, 0) 0) - water (w p) .inner (coord (x, 0) 0)‖ ≤
    weight (p.1, x) * fee at hd
  have hv : ‖H (p, x)‖ ≤ shift := by simpa [tx, hx] using hh.size (u := (p, x)) hp
  have k i : ‖Roll.velo w i H 0 (p, x) - water (w p) i (coord (x, 0) 0)‖ ≤ ‖H (p, x)‖ * fee :=
    h.height_diff hp i hx hv
  let v i := Roll.velo w i H 0 (p, x)
  let f i := water (w p) i (coord (x, 0) 0)
  change ‖v .outer - v .inner‖ * _ ≤ _
  change ‖f .outer - f .inner‖ ≤ _ at hd
  change ∀ i, ‖v i - f i‖ ≤ _ at k
  rw [show v .outer - v .inner =
    (v .outer - f .outer) + (f .outer - f .inner) - (v .inner - f .inner) by abel]
  trop [hd, hv, k .outer, k .inner, weight_lo (p.1, x)]

private theorem drip_delta (ha : Ramp b A) (hh : Ramp b H) {x} (hx : ‖r (p.1, x)‖ = 1) :
    ‖drip w .outer 0 A H (p, x) - drip w .inner 0 A H (p, x)‖ ≤ weight (p.1, x) * fee * gain := by
  rw [drip, drip, ← sub_dotProduct]
  refine (norm_dotProduct_le _ _).trans (le_trans ?_ (h.velo_delta hp hh hx))
  gcongr
  exact (sweep_le ..).trans (by simpa [tx, hx] using ha.size (u := (p, x)) hp)

private theorem drip_single (ha : Ramp b A) (hh : Ramp b H) (i x) :
    ‖drip w i 0 A H (p, x)‖ ≤ fee * shift := by
  refine (drip_le _ _ _ (h.velo_jet hh i 0 hp).norm).trans ?_
  rw [Pi.zero_apply, sub_zero]
  trop [ha.size (u := (p, x)) hp, r_norm_pos (tx (p, x))]

private theorem pour_delta (ha : Ramp b A) (hh : Ramp b H) (x) :
    ‖pour w .outer 0 A H (p, x) - pour w .inner 0 A H (p, x)‖ ≤
      weight (p.1, x) * ‖r (p.1, x)‖ ^ 2 * fee * gain := by
  have k := ha.size (u := (p, x)) hp
  unfold tx at k
  rcases (Room.r_upper (p.1, x)).eq_or_lt with hx | hx
  · rw [pour, pour, ← sub_dotProduct, hx, one_pow, mul_one]
    refine (norm_dotProduct_le _ _).trans (le_trans ?_ (h.velo_delta hp hh hx))
    gcongr
    exact (loop_sweep hh _ _ hp).trans (by simpa [tx, hx] using k)
  · rw [MovingLoop.neck_weight (p := (p.1, x)) (neck hx)]
    have d i := h.pour_size (A := 0) (B := A) hh i (u := (p, x)) hp
    simp only [tx, Pi.zero_apply, sub_zero] at d
    trop [k, d .outer, d .inner]

variable (ha : Ramp b A)
include ha

/-- Potential jump error at matched heights. -/
theorem shift_phi (x) :
    ‖Roll.phi w .outer A (p, x) - Roll.phi w .inner A (p, x) - (σ p).j x‖ ≤
      weight (p.1, x) * fee * gain := by
  have e : Roll.phi w .outer 0 (p, x) - Roll.phi w .inner 0 (p, x) = (σ p).j x :=
    (h.split hp (x, 0)).1
  have z i := h.phi_slide (Ramp.zero b) ha i hp x
  rw [← e]
  refine ((z .outer).sub (z .inner)).bound (Ramp.zero b) ha fun _ hh => ?_
  rcases (Room.r_upper (p.1, x)).eq_or_lt with hx | hx
  · exact h.drip_delta hp ha hh hx
  · rw [MovingLoop.neck_weight (p := (p.1, x)) (neck hx)]
    trop [h.drip_single hp ha hh .inner x, h.drip_single hp ha hh .outer x]

omit h ha [Params] [Wind] [Room] in
private theorem up_sub {f g : Heights} (hf : RegularOn f b.line) (hg : RegularOn g b.line) (x) :
    up (fun u => f u - g u) (p, x) = up f (p, x) - up g (p, x) := by
  have hx := b.open_line.mem_nhds (x := (p, x)) ⟨hp, trivial⟩
  have a := hf.regAt hx
  have c := hg.regAt hx
  rw [up_eq (a.sub c), up_eq a, up_eq c, ((a.cdat _).sub (c.cdat _)).eqn, smul_sub]

/-- Flux jump error at matched heights. -/
theorem shift_vol (x) :
    ‖Roll.vol w .outer A (p, x) - Roll.vol w .inner A (p, x) - (σ p).f x‖ ≤
      weight (p.1, x) * ‖r (p.1, x)‖ ^ 2 * fee * gain := by
  have e : Roll.vol w .outer 0 (p, x) - Roll.vol w .inner 0 (p, x) = (σ p).f x := by
    change Flux _ _ _ 0 x - Flux _ _ _ 0 x = _
    rw [flux_zero, flux_zero, ← mul_sub, ← sub_dotProduct]
    exact (h.split hp (x, 0)).2.1
  have hz := Ramp.zero b
  have z i := h.vol_slide hz ha i hp x
  rw [← e]
  refine ((z .outer).sub (z .inner)).bound hz ha fun _ hh => ?_
  have k i := h.pour_reg hz ha hh i
  rw [← up_sub hp (k _) (k _)]
  refine up_bound ((k _).sub (k _)) hp
    (fun _ => (h.pour_jet hz ha hh _ hp).sub (h.pour_jet hz ha hh _ hp)) ?_
  intro y hy
  rw [← close.weight hy, ← close.radius hy]
  exact h.pour_delta hp ha hh y

variable {B} (hb : Ramp b B)
  (hn : ∀ y, ‖B (p, y) - A (p, y)‖ ≤ weight (p.1, y) * ‖r (p.1, y)‖ * shift)
include hb hn

/-- Potential jump error for evaluation on two actual banks. -/
public theorem error_phi (x) :
    ‖Roll.phi w .outer B (p, x) - Roll.phi w .inner A (p, x) - (σ p).j x‖ ≤
      weight (p.1, x) * fee * gain := by
  rw [← sub_add_cancel (Roll.phi w .outer B (p, x)) (Roll.phi w .outer A (p, x)),
    add_sub_assoc, add_sub_assoc]
  trop [h.phi_change ha hb .outer hp x, hn x, h.shift_phi hp ha x, r_norm_pos (p.1, x)]

/-- Flux jump error for evaluation on two actual banks. -/
public theorem error_vol (x) :
    ‖Roll.vol w .outer B (p, x) - Roll.vol w .inner A (p, x) - (σ p).f x‖ ≤
      weight (p.1, x) * ‖r (p.1, x)‖ ^ 2 * fee * gain := by
  have d := h.vol_change ha hb .outer hp x (M := weight (p.1, x) * ‖r (p.1, x)‖ * shift)
    (fun y hy => by simpa only [hy.weight, hy.radius] using hn y)
  rw [← sub_add_cancel (Roll.vol w .outer B (p, x)) (Roll.vol w .outer A (p, x)),
    add_sub_assoc, add_sub_assoc]
  trop [d, h.shift_vol hp ha x]

end Raw
end HarmonicTransfer.Cavity

end

end OAI.MathematicalPhysics.NavierStokes
